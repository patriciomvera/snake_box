import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s2742718 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3391859) (lf 155653) (lf 155653)) (lf 3691307015) (lf 1925327) (lf 140203907735783)) (node (node (lf 9887797121270329483268) (lf 100066161770526) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12819226767) (lf 1761491) (lf 16712130793)) (node (node (lf 47832446984211) (lf 15772074038) (lf 47832446984211) (lf 47832446984211)) (lf 12685107355) (lf 140202833862875) (lf 3350935)) (node (node (lf 846764701413179532) (lf 138553901154406) (lf 846764701413179532) (lf 846764701413179532)) (lf 35738356260913) (lf 66527500755045) (lf 3375425))) (node (node (node (lf 1409359877) (lf 3473789) (lf 1409359877) (lf 1409359877)) (lf 1333122666856742920) (lf 13758931085) (lf 13577312605488510795824)) (node (node (lf 96217938911367) (lf 12215148598) (lf 96217938911367) (lf 96217938911367)) (lf 62126769446929) (lf 5839052823) (lf 68727732019261)) (node (node (lf 118208171532435) (lf 17046683712) (lf 118208171532435) (lf 118208171532435)) (lf 68723839311917) (lf 8265145767599913156766) (lf 3277079)) (node (lf 8191210140627843104918) (lf 1728707) (lf 136905372803301) (lf 3244363))) (node (node (node (lf 1543577607) (lf 9664200720) (lf 1543577607) (lf 1543577607)) (lf 1417261) (lf 16040845519) (lf 9445818464106941382832)) (node (node (lf 82814444134824463330082835) (lf 1335403) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12282388627) (lf 104576584825608357357961242) (lf 141304358985967)) (node (node (lf 87970997764232) (lf 16912449603) (lf 87970997764232) (lf 87970997764232)) (lf 1135011022429913260) (lf 1859683) (lf 3408169)) (node (lf 123705863954589) (lf 12027736546106338197510) (lf 62129722662989) (lf 3178845))) (node (node (node (lf 13355901063) (lf 100066027552796) (lf 13355901063) (lf 13355901063)) (lf 15906349229) (lf 123709085573265) (lf 1859763)) (node (node (lf 99516339626131) (lf 125356405981236) (lf 99516339626131) (lf 99516339626131)) (lf 1396149973036711958) (lf 53332690034775) (lf 141304358904033)) (node (node (lf 18143888236565) (lf 15772418144) (lf 18143888236565) (lf 18143888236565)) (lf 69823216672815) (lf 1892455) (lf 3473717)) (node (lf 1859747) (lf 14027366537) (lf 139104127590573) (lf 3178857)))) (node (node (node (node (lf 1106053) (lf 3408249) (lf 1106053) (lf 1106053)) (lf 56628540137479) (lf 1679437) (lf 140203907735727)) (node (node (lf 112710479093893) (lf 117658348077086) (lf 112710479093893) (lf 112710479093893)) (lf 1450033) (lf 14430134419) (lf 8523849851)) (node (node (lf 47832446984199) (lf 139650191573046) (lf 47832446984199) (lf 47832446984199)) (lf 9224227824150620029082) (lf 123710025162911) (lf 3482023)) (node (node (lf 52228882915351) (lf 16643981419) (lf 52228882915351) (lf 52228882915351)) (lf 11806208975238779502624) (lf 8121032807) (lf 3506497))) (node (node (node (lf 4630683653) (lf 3383707) (lf 4630683653) (lf 4630683653)) (lf 385059) (lf 5436465223) (lf 141303419363565)) (node (node (lf 97316511015049) (lf 1597475) (lf 97316511015049) (lf 97316511015049)) (lf 97318457409680) (lf 1108007568553951430) (lf 1711436586065559612)) (node (node (lf 118209782210711) (lf 15033983072) (lf 118209782210711) (lf 118209782210711)) (lf 68723570810909) (lf 53332690051105) (lf 3293467)) (node (lf 18144022470673) (lf 1679557) (lf 1117024664621465828) (lf 3293521))) (node (node (node (lf 4764852231) (lf 123154966773776) (lf 4764852231) (lf 4764852231)) (lf 4094009381) (lf 1712209) (lf 1007667)) (node (node (lf 14161191059) (lf 16643981347) (lf 14161191059) (lf 14161191059)) (lf 1387141674136125476) (lf 14698569883) (lf 140203773386943)) (node (node (lf 50029859676187) (lf 123159664394326) (lf 50029859676187) (lf 50029859676187)) (lf 35738356244511) (lf 1876069) (lf 3162411)) (node (lf 10805813393) (lf 15503909063) (lf 68726792429645) (lf 3514795))) (node (node (node (lf 1140924423) (lf 117658213859356) (lf 1140924423) (lf 1140924423)) (lf 7449485359) (lf 14027432081) (lf 16712130791)) (node (node (lf 12147990677) (lf 131953475846196) (lf 12147990677) (lf 12147990677)) (lf 9076653868811560468630) (lf 53332690001951) (lf 141303956250849)) (node (node (lf 51129505521677) (lf 139653010145376) (lf 51129505521677) (lf 51129505521677)) (lf 105015911309471) (lf 13208337187768711561254) (lf 3408183)) (node (lf 3557072901) (lf 127556637982856) (lf 9298226494919463764140) (lf 3211631)))) (node (node (node (node (lf 1204359) (lf 3506553) (lf 1204359) (lf 1204359)) (lf 819750800901554310) (lf 5436448781) (lf 140203773255855)) (node (node (lf 43432789794823) (lf 15771877406) (lf 43432789794823) (lf 43432789794823)) (lf 62126769446959) (lf 1720468) (lf 8523833403)) (node (node (lf 14429642899) (lf 15033172032) (lf 14429642899) (lf 14429642899)) (lf 68723839311931) (lf 140202699612375) (lf 3178761)) (node (node (lf 86441664369572614550798350) (lf 17046683755) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 1441187618913386528) (lf 8121098345) (lf 3227973))) (node (node (node (lf 13221568645) (lf 3506559) (lf 13221568645) (lf 13221568645)) (lf 1532077) (lf 7449862223) (lf 132507057856689)) (node (node (lf 7674638256168252850316) (lf 14362632278) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3959857203) (lf 1108007568553853078) (lf 140754468946108)) (node (node (lf 10134659209) (lf 15436636262) (lf 10134659209) (lf 10134659209)) (lf 103916399665309) (lf 12986944728738600452128) (lf 3522845)) (node (lf 53328528793617) (lf 15369543813) (lf 876643) (lf 3424599))) (node (node (node (lf 9597689991) (lf 131951059927056) (lf 9597689991) (lf 9597689991)) (lf 11879686309) (lf 53331750395921) (lf 2056439)) (node (node (lf 7748434236364146507923) (lf 17046683683) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1387141674136010772) (lf 53332555816989) (lf 9445881521099197104318)) (node (node (lf 102815008792731) (lf 15772336214) (lf 102815008792731) (lf 102815008792731)) (lf 69823350956087) (lf 13134568226422339960868) (lf 3309867)) (node (lf 1335331) (lf 127007486173319) (lf 110016824868412175078228012) (lf 3424613))) (node (node (node (lf 9731907719) (lf 15771861020) (lf 9731907719) (lf 9731907719)) (lf 7449468943) (lf 16175079633) (lf 17114783959)) (node (node (lf 1482901) (lf 12214337590) (lf 1482901) (lf 1482901)) (lf 16644489396) (lf 69825364451415) (lf 3162371)) (node (node (lf 85837127663781805736280076) (lf 131956697071716) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 140200551833775) (lf 9076870068535266394310) (lf 3522871)) (node (lf 55528894275589) (lf 647235) (lf 62129856897071) (lf 3375473)))) (node (node (node (node (lf 1597587) (lf 3375485) (lf 1597587) (lf 1597587)) (lf 2617548809) (lf 14027432133) (lf 62129856946225)) (node (node (lf 113809185431687) (lf 139648580960286) (lf 113809185431687) (lf 113809185431687)) (lf 62126769446957) (lf 1761367) (lf 16980598971)) (node (node (lf 12282159239) (lf 1925184) (lf 12282159239) (lf 12282159239)) (lf 35738221977645) (lf 122609976598687) (lf 3244303)) (node (node (lf 122606218043535) (lf 139654083887216) (lf 122606218043535) (lf 122606218043535)) (lf 680003) (lf 15638257893) (lf 3293511))) (node (node (node (lf 13221666949) (lf 9663963152) (lf 13221666949) (lf 13221666949)) (lf 1925295) (lf 16040730831) (lf 9445818464107210014928)) (node (node (lf 1543675923) (lf 15302156388) (lf 1543675923) (lf 1543675923)) (lf 12282405043) (lf 23086432352) (lf 1720444884832075870)) (node (node (lf 10805747849) (lf 16107044931) (lf 10805747849) (lf 10805747849)) (lf 139100905971885) (lf 140752589668512) (lf 3522847)) (node (lf 53330676293661) (lf 1630279) (lf 1925347) (lf 3227993))) (node (node (node (lf 10134610055) (lf 86871887822876) (lf 10134610055) (lf 10134610055)) (lf 12684992677) (lf 15101206735) (lf 2056419)) (node (node (lf 1243008891726479364) (lf 12080144436) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 103915996881045) (lf 68725987057693) (lf 141304359002353)) (node (node (lf 981871590655615122) (lf 139652339056726) (lf 981871590655615122) (lf 981871590655615122)) (lf 34638576148511) (lf 1062977070778040484) (lf 3178801)) (node (lf 811043) (lf 15637995717) (lf 139104396091597) (lf 3408231))) (node (node (node (lf 1122437) (lf 139648446742556) (lf 1122437) (lf 1122437)) (lf 11879702671) (lf 8855446076609906966672) (lf 16577650871)) (node (node (lf 12147925125) (lf 123157516910646) (lf 12147925125) (lf 12147925125)) (lf 8254873627) (lf 52232641437727) (lf 3260675)) (node (node (lf 103914654638229) (lf 15435915366) (lf 103914654638229) (lf 103914654638229)) (lf 1144019321196298414) (lf 9076870068535266164902) (lf 3178813)) (node (lf 1026919682161262724) (lf 1794253) (lf 69826438291503) (lf 3482023))))) (node (node (node (node (node (lf 286725) (lf 3539315) (lf 286725) (lf 286725)) (lf 6912663591) (lf 1794243) (lf 132507192058063)) (node (node (lf 86321394720901) (lf 10603724830) (lf 86321394720901) (lf 86321394720901)) (lf 16040583343) (lf 1794259) (lf 17249018089)) (node (node (lf 30238650327047) (lf 131953610063926) (lf 30238650327047) (lf 30238650327047)) (lf 12819325083) (lf 123710025195679) (lf 3391749)) (node (node (lf 1302559) (lf 139653412798566) (lf 1302559) (lf 1302559)) (lf 35738356260897) (lf 7047274597) (lf 3408193))) (node (node (node (lf 2483101701) (lf 3506557) (lf 2483101701) (lf 2483101701)) (lf 1333122667527847944) (lf 15906480269) (lf 13577312605488242360368)) (node (node (lf 113810124955783) (lf 524323) (lf 113810124955783) (lf 113810124955783)) (lf 91882494649641645491191824) (lf 47834326425623) (lf 68726792364093)) (node (node (lf 118209782145171) (lf 14362001475) (lf 118209782145171) (lf 118209782145171)) (lf 68723839311901) (lf 9371954918371161129118) (lf 3293463)) (node (lf 8191210140627843072142) (lf 1859779) (lf 16175145189) (lf 3293515))) (node (node (node (lf 2617319431) (lf 9664225296) (lf 2617319431) (lf 2617319431)) (lf 3288703013) (lf 14966972559) (lf 9445818463007429755056)) (node (node (lf 10134659219) (lf 1925283) (lf 10134659219) (lf 10134659219)) (lf 6863008549520194945170) (lf 14967070931) (lf 141304358887647)) (node (node (lf 1269787) (lf 16913031292) (lf 1269787) (lf 1269787)) (lf 1135011022429847708) (lf 6913040483) (lf 3424553)) (node (lf 10805829777) (lf 14430101703) (lf 62129722662957) (lf 3318163))) (node (node (node (lf 13356032135) (lf 10469507100) (lf 13356032135) (lf 13356032135)) (lf 15906218125) (lf 132505178595473) (lf 1728691)) (node (node (lf 10537312403) (lf 126455917625396) (lf 10537312403) (lf 10537312403)) (lf 1396146124410372118) (lf 69825498701915) (lf 141304224751857)) (node (node (lf 51129505521691) (lf 131956428636256) (lf 51129505521691) (lf 51129505521691)) (lf 69823216672799) (lf 61029808365639) (lf 3506485)) (node (lf 1351717) (lf 127557309087940) (lf 130307497500845) (lf 3260777)))) (node (node (node (node (lf 1204357) (lf 3424633) (lf 1204357) (lf 1204357)) (lf 88859811120685952352403462) (lf 5436448837) (lf 140203773452495)) (node (node (lf 918828891648401540) (lf 123155906297886) (lf 918828891648401540) (lf 918828891648401540)) (lf 4362477615) (lf 14698569875) (lf 8389615707)) (node (node (lf 10256777031044682629126) (lf 548928) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1548349) (lf 140202833862863) (lf 3514795)) (node (node (lf 52228882882575) (lf 16644923512) (lf 52228882882575) (lf 52228882882575)) (lf 1441187619047702576) (lf 66528037642341) (lf 3522881))) (node (node (node (lf 78582687194285503361908741) (lf 3408255) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 10994736881380318609442) (lf 6376005711) (lf 141303419363537)) (node (node (lf 6493974569610265067656) (lf 1335363) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 131953275027628) (lf 999917328870719638) (lf 1711436585126035516)) (node (node (lf 118209782145159) (lf 15301640259) (lf 118209782145159) (lf 118209782145159)) (lf 68723570745373) (lf 6510338081) (lf 3391773)) (node (lf 35736342749213) (lf 15369609413) (lf 1925227) (lf 3342673))) (node (node (node (lf 2617434119) (lf 125353990062096) (lf 2617434119) (lf 2617434119)) (lf 7315234853) (lf 62128917192783) (lf 811059)) (node (node (lf 10403111059) (lf 16644333688) (lf 10403111059) (lf 10403111059)) (lf 1387141674136125460) (lf 16846119067) (lf 9445881521099734106334)) (node (node (lf 10404369013426366930962) (lf 125358687682646) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 69823350956091) (lf 13134568226422340206660) (lf 3195179)) (node (lf 15100813469) (lf 14430036103) (lf 68726792429613) (lf 3539297))) (node (node (node (lf 1140924421) (lf 123155772080156) (lf 1140924421) (lf 1140924421)) (lf 4228243495) (lf 132506252353741) (lf 16712130775)) (node (node (lf 1286293) (lf 136351522422836) (lf 1286293) (lf 1286293)) (lf 1499317) (lf 69825498701903) (lf 1157564759124410608)) (node (node (lf 51131384569877) (lf 126459138850916) (lf 51131384569877) (lf 51131384569877)) (lf 140200551866551) (lf 13208364209916567142438) (lf 3424567)) (node (lf 6778429477) (lf 127557309087880) (lf 1957999) (lf 3244399)))) (node (node (node (node (lf 1335431) (lf 3539321) (lf 1335431) (lf 1335431)) (lf 1035927981531652258) (lf 6241755205) (lf 8855513644349823500462)) (node (node (lf 43433863667727) (lf 131951999451166) (lf 43433863667727) (lf 43433863667727)) (lf 4362477613) (lf 14094467220) (lf 8255135803)) (node (node (lf 10671546503) (lf 15301640256) (lf 10671546503) (lf 10671546503)) (lf 33539064504349) (lf 122610245099679) (lf 3293449)) (node (node (lf 86441664369572614550765582) (lf 17047576702) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 1597507) (lf 13282196226605860044900) (lf 3293509))) (node (node (node (lf 11074117765) (lf 3539327) (lf 11074117765) (lf 11074117765)) (lf 1925293) (lf 7449731087) (lf 141303419347153)) (node (node (lf 7674638256168252850312) (lf 15033172003) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3557187603) (lf 9076798001593970114710) (lf 139105000063164)) (node (node (lf 1237141) (lf 876611) (lf 1237141) (lf 1237141)) (lf 139100906021045) (lf 123710025113761) (lf 3359007)) (node (lf 53330676293663) (lf 15369609413) (lf 1007723) (lf 3490135))) (node (node (node (lf 10134560903) (lf 136349106503696) (lf 10134560903) (lf 10134560903)) (lf 12685025453) (lf 62128917192721) (lf 2023651)) (node (node (lf 1220629) (lf 17046986878) (lf 1220629) (lf 1220629)) (lf 12685058213) (lf 68725718605853) (lf 9445881518900173848766)) (node (node (lf 120407194837147) (lf 131955757547606) (lf 120407194837147) (lf 120407194837147)) (lf 35738356146207) (lf 130307766132933) (lf 3326251)) (node (lf 303139) (lf 127008023044231) (lf 139104396091621) (lf 3457381))) (node (node (node (lf 1122439) (lf 131951865233436) (lf 1122439) (lf 1122439)) (lf 91277957943850287122137102) (lf 15101206673) (lf 17114783927)) (node (node (lf 99516339626117) (lf 12214362166) (lf 99516339626117) (lf 99516339626117)) (lf 1531963) (lf 52232909938719) (lf 3187075)) (node (node (lf 85837127663780156267462668) (lf 136354743648356) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 140200551833759) (lf 9076870068535266394278) (lf 3359035)) (node (lf 125906229502117) (lf 745551) (lf 69826572574799) (lf 3408241)))) (node (node (node (node (lf 873787397950718084) (lf 3391869) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288653833) (lf 15906513101) (lf 62129722499121)) (node (node (lf 96217938927759) (lf 12080021539) (lf 96217938927759) (lf 96217938927759)) (lf 4362477585) (lf 5839151175) (lf 17114816731)) (node (node (lf 14429642887) (lf 16107044928) (lf 14429642887) (lf 14429642887)) (lf 35738221977629) (lf 140202699579551) (lf 3490067)) (node (node (lf 122608365592719) (lf 138555109113976) (lf 122608365592719) (lf 122608365592719)) (lf 811075) (lf 136905372803303) (lf 3342663))) (node (node (node (lf 13221798021) (lf 10939924496) (lf 13221798021) (lf 13221798021)) (lf 1532067) (lf 14966972615) (lf 9445818464107210014896)) (node (node (lf 1812111379) (lf 15435874339) (lf 1812111379) (lf 1812111379)) (lf 12550840499) (lf 1794139) (lf 1720444884832075838)) (node (node (lf 1319061) (lf 16107724912) (lf 1319061) (lf 1319061)) (lf 139100905971869) (lf 1153045214564843680) (lf 3211559)) (node (lf 53330676293649) (lf 56630687948871) (lf 2056427) (lf 3277145))) (node (node (node (lf 11208351879) (lf 10469269532) (lf 11208351879) (lf 11208351879)) (lf 11611185293) (lf 16174948559) (lf 2056403)) (node (node (lf 10537312403) (lf 13087703092) (lf 10537312403) (lf 10537312403)) (lf 846776247694688404) (lf 68725718491165) (lf 141304359002337)) (node (node (lf 981886983818403986) (lf 125359358771296) (lf 981886983818403986) (lf 981886983818403986)) (lf 69823216705591) (lf 1044961022799544484) (lf 3375413)) (node (lf 1351843) (lf 13356277897) (lf 139104396091565) (lf 3424615))) (node (node (node (lf 1187977) (lf 10603487262) (lf 1187977) (lf 1187977)) (lf 12819226791) (lf 1728595) (lf 2039929)) (node (node (lf 1237015) (lf 125356540198966) (lf 1237015) (lf 1237015)) (lf 94905178124558541550665754) (lf 69825364418591) (lf 3293443)) (node (node (lf 6936696433977169445004) (lf 15772467302) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1144019321196298398) (lf 9076870067985174806694) (lf 3277117)) (node (lf 1368103) (lf 1925325) (lf 110620845065368920025317422) (lf 3506545))))) (node (node (node (node (node (lf 286727) (lf 3252619) (lf 286727) (lf 286727)) (lf 6912532487) (lf 1925339) (lf 132507192058031)) (node (node (lf 95118293082253) (lf 10603749406) (lf 95118293082253) (lf 95118293082253)) (lf 16040452239) (lf 1728659) (lf 140754200477928)) (node (node (lf 47830836371463) (lf 136351656640566) (lf 47830836371463) (lf 47830836371463)) (lf 12550824091) (lf 123710025162959) (lf 3416479)) (node (node (lf 17044242358287) (lf 16107044971) (lf 17044242358287) (lf 17044242358287)) (lf 35738356162593) (lf 66528037642343) (lf 3440961))) (node (node (node (lf 4630585349) (lf 3539325) (lf 4630585349) (lf 4630585349)) (lf 1333122667527831560) (lf 1062963875027648652) (lf 13577312604388730732592)) (node (node (lf 927837190414786694) (lf 1335360) (lf 927837190414786694) (lf 927837190414786694)) (lf 132503030849681) (lf 52232641372183) (lf 1711436586065690716)) (node (node (lf 100615985488007) (lf 14362894422) (lf 100615985488007) (lf 100615985488007)) (lf 33538661785629) (lf 9371950412022486253726) (lf 3326231)) (node (lf 8191210140077751713934) (lf 1613893) (lf 16712016101) (lf 3342667))) (node (node (node (lf 4764803079) (lf 13087408144) (lf 4764803079) (lf 4764803079)) (lf 4094042157) (lf 16040714383) (lf 1007715)) (node (node (lf 10403094675) (lf 16107044899) (lf 10403094675) (lf 10403094675)) (lf 1482805) (lf 16846151899) (lf 141304358887615)) (node (node (lf 17044376608787) (lf 17046683715) (lf 17044376608787) (lf 17044376608787)) (lf 1564735) (lf 15504023779) (lf 3457321)) (node (lf 15100813471) (lf 15503843527) (lf 68727060930637) (lf 3408225))) (node (node (node (lf 7305658333200028598407) (lf 10469531676) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288719399) (lf 15101206733) (lf 1126035161941164210)) (node (node (lf 12147925139) (lf 12080472116) (lf 12147925139) (lf 12147925139)) (lf 1396149973036613654) (lf 53332690001999) (lf 141304224751841)) (node (node (lf 51129237069845) (lf 136354475212896) (lf 51129237069845) (lf 51129237069845)) (lf 69823216607263) (lf 13208364209916567371846) (lf 3522869)) (node (lf 3557138469) (lf 114362498449544) (lf 8855504637150434525356) (lf 3178861)))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 1335429) (lf 1335429)) (lf 127005338427527) (lf 6241787981) (lf 140203773452463)) (node (node (lf 918828892453707908) (lf 125354929586206) (lf 918828892453707908) (lf 918828892453707908)) (lf 3288719377) (lf 14161584277) (lf 8389615675)) (node (node (lf 10671546515) (lf 1597504) (lf 10671546515) (lf 10671546515)) (lf 35738222026805) (lf 123710025097375) (lf 3547567)) (node (node (lf 86441664234464075638292494) (lf 16912449643) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 1441187619047702560) (lf 7584161893) (lf 3547567))) (node (node (node (lf 10000343173) (lf 3441023) (lf 10000343173) (lf 10000343173)) (lf 1433773) (lf 7449747535) (lf 141303419363505)) (node (node (lf 7674566190327676371080) (lf 1597603) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1466419) (lf 1108007568553951382) (lf 140754468946156)) (node (node (lf 7896026205551422750854) (lf 15302418532) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 95507501207548606221221916) (lf 6510321697) (lf 3440925)) (node (lf 53328528793629) (lf 1876165) (lf 893035) (lf 3359063))) (node (node (node (lf 4764917767) (lf 126453501706256) (lf 4764917767) (lf 4764917767)) (lf 7315365933) (lf 53331750412305) (lf 679987)) (node (node (lf 12013756563) (lf 16912449571) (lf 12013756563) (lf 12013756563)) (lf 1387137825643986964) (lf 1126021967331868826) (lf 9445881521099734106302)) (node (node (lf 10404369013426501148690) (lf 126458199326806) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 35738356211759) (lf 13134568226422340206628) (lf 3244331)) (node (lf 123705863938193) (lf 15503777927) (lf 110016382146554406048989228) (lf 3375461))) (node (node (node (lf 1188959098322862084) (lf 125354795368476) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 7449468967) (lf 123709085556881) (lf 16712130743)) (node (node (lf 12147925125) (lf 138550545711156) (lf 12147925125) (lf 12147925125)) (lf 2039991) (lf 53332689936415) (lf 1157564759124345056)) (node (node (lf 85835946946058649289785356) (lf 15301697636) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 140200551866527) (lf 13208364209366475784230) (lf 3473719)) (node (lf 6778298373) (lf 127557309071496) (lf 69826572574823) (lf 3285391)))) (node (node (node (node (lf 1597575) (lf 3187075) (lf 1597575) (lf 1597575)) (lf 1035923583015338118) (lf 7315497029) (lf 9372026984762365821102)) (node (node (lf 9961593105863934074886) (lf 136350046027806) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 3288702993) (lf 14094467220) (lf 17114833147)) (node (node (lf 12282224791) (lf 15435874368) (lf 12282224791) (lf 12282224791)) (lf 68723570860085) (lf 140202699612319) (lf 3326217)) (node (node (lf 105014166282395) (lf 136355548954736) (lf 105014166282395) (lf 105014166282395)) (lf 565315) (lf 132506789404901) (lf 3342661))) (node (node (node (lf 13221601413) (lf 85771570872336) (lf 13221601413) (lf 13221601413)) (lf 1433763) (lf 14027448519) (lf 141303419314353)) (node (node (lf 7674638256168252833928) (lf 15033720928) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3959873587) (lf 8120967255) (lf 140754468831420)) (node (node (lf 1319063) (lf 1925187) (lf 1319063) (lf 1319063)) (lf 139100906021021) (lf 140752589668560) (lf 3408159)) (node (lf 35736342732817) (lf 125907840311429) (lf 1941739) (lf 3539287))) (node (node (node (lf 11208302727) (lf 138548129792016) (lf 11208302727) (lf 11208302727)) (lf 11879686285) (lf 12396644407632502292496) (lf 2023635)) (node (node (lf 29139004465171) (lf 100067638165556) (lf 29139004465171) (lf 29139004465171)) (lf 12685058197) (lf 68725987057741) (lf 9408965512754617893054)) (node (node (lf 120407060603027) (lf 136353804124246) (lf 120407060603027) (lf 120407060603027)) (lf 69823350956079) (lf 130307497435301) (lf 3457325)) (node (lf 319523) (lf 8486466157489704943750) (lf 132507057823949) (lf 3539301))) (node (node (node (lf 9731907717) (lf 136349911810076) (lf 9731907717) (lf 9731907717)) (lf 11879702695) (lf 16174948497) (lf 16577781975)) (node (node (lf 10537312389) (lf 13087719478) (lf 10537312389) (lf 10537312389)) (lf 4228358203) (lf 69825364451359) (lf 3227907)) (node (node (lf 85837127663781805736230924) (lf 138553766936676) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 140200551768223) (lf 8781695141208057757862) (lf 3391803)) (node (lf 810742502000967812) (lf 12175328519692063703106) (lf 69826572574767) (lf 3441009)))) (node (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (lf 1333091880531165192) (lf 14027432077) (lf 13577312605488510992464)) (node (node (lf 113810124972175) (lf 12080930868) (lf 113810124972175) (lf 113810124972175)) (lf 7583834161) (lf 6376054855) (lf 17114816699)) (node (node (lf 14429905047) (lf 16643981376) (lf 14429905047) (lf 14429905047)) (lf 68723839311925) (lf 140202699514015) (lf 3178773)) (node (node (lf 7010483411371519295630) (lf 139654620758136) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 1614019) (lf 16175145191) (lf 3162443))) (node (node (node (lf 7231862348606289805445) (lf 98965710602256) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1925307) (lf 16040714439) (lf 8892402629997261095088)) (node (node (lf 1812127763) (lf 15436374118) (lf 1812127763) (lf 1812127763)) (lf 12148170899) (lf 6376104027) (lf 1720444884831944766)) (node (node (lf 1220745) (lf 16643981379) (lf 1220745) (lf 1220745)) (lf 139100905906333) (lf 1153045214564843680) (lf 3227943)) (node (lf 10805829789) (lf 56630687883271) (lf 1941613) (lf 3293529))) (node (node (node (lf 13355835527) (lf 10940022812) (lf 13355835527) (lf 13355835527)) (lf 15906218149) (lf 14027448465) (lf 2056371)) (node (node (lf 12147925139) (lf 117659824472116) (lf 12147925139) (lf 12147925139)) (lf 1499191) (lf 12839366271999406604316) (lf 141304358969585)) (node (node (lf 981886983952621714) (lf 126458870415456) (lf 981886983952621714) (lf 981886983952621714)) (lf 69823216705567) (lf 1062975421309026468) (lf 3391797)) (node (lf 1368227) (lf 15637995657) (lf 132507057627309) (lf 3457383))) (node (node (node (lf 1155085) (lf 10940039198) (lf 1155085) (lf 1155085)) (lf 11745419407) (lf 5839151123) (lf 25233924200)) (node (node (lf 30238650327059) (lf 126456051843126) (lf 30238650327059) (lf 30238650327059)) (lf 12819341499) (lf 69825364353055) (lf 3318163)) (node (node (lf 720662262378037388) (lf 131956831289446) (lf 720662262378037388) (lf 720662262378037388)) (lf 1144019321196232862) (lf 1908841) (lf 3277119)) (node (lf 3691372583) (lf 1695939) (lf 110621361578709332567638062) (lf 3539313))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3375481) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628540203047) (lf 1053962173398220994) (lf 140203907735759)) (node (node (lf 112710479126669) (lf 13087522846) (lf 112710479126669) (lf 112710479126669)) (lf 8781505959783715618958) (lf 14698602707) (lf 2056315)) (node (node (lf 47832447049751) (lf 138550679928886) (lf 47832447049751) (lf 47832447049751)) (lf 16845856923) (lf 140202833862871) (lf 3449251)) (node (node (lf 34636696870935) (lf 16108052592) (lf 34636696870935) (lf 34636696870935)) (lf 35738221944865) (lf 7584161895) (lf 3473729))) (node (node (node (lf 2483200005) (lf 3359103) (lf 2483200005) (lf 2483200005)) (lf 385069) (lf 1695823) (lf 132507192107241)) (node (node (lf 927837191354310790) (lf 548899) (lf 927837191354310790) (lf 927837191354310790)) (lf 132503030833297) (lf 12617996332616565440534) (lf 1711436586065690684)) (node (node (lf 118208171532423) (lf 15033172035) (lf 118208171532423) (lf 118208171532423)) (lf 68723570810925) (lf 1843297) (lf 3162395)) (node (lf 1318945) (lf 1459208065340948484) (lf 16712081641) (lf 3178833))) (node (node (node (lf 1543626759) (lf 117657408552976) (lf 1543626759) (lf 1543626759)) (lf 7315267629) (lf 8781650092566125265038) (lf 1007699)) (node (node (lf 12013707411) (lf 16107462768) (lf 12013707411) (lf 12013707411)) (lf 33538661834789) (lf 14967070875) (lf 141304358756543)) (node (node (lf 32437673631771) (lf 17047249022) (lf 32437673631771) (lf 32437673631771)) (lf 35738356244535) (lf 8634112179769926238370) (lf 3522857)) (node (lf 123705863954577) (lf 13893165191) (lf 68727060930605) (lf 3490145))) (node (node (node (lf 1122313) (lf 13087506460) (lf 1122313) (lf 1122313)) (lf 4228259887) (lf 16174948557) (lf 17114800375)) (node (node (lf 10537312389) (lf 15772057652) (lf 10537312389) (lf 10537312389)) (lf 12282290327) (lf 69825498701911) (lf 141304224686305)) (node (node (lf 51129505521685) (lf 138553498501216) (lf 51129505521685) (lf 51129505521685)) (lf 96111964126363120197550110) (lf 13208364209916567371814) (lf 3359031)) (node (lf 6778363941) (lf 1044949476048404616) (lf 9298240007368015970476) (lf 3309933)))) (node (node (node (node (lf 1597573) (lf 3473785) (lf 1597573) (lf 1597573)) (lf 127005875298439) (lf 7315529805) (lf 131407143362735)) (node (node (lf 1171471) (lf 126454441230366) (lf 1171471) (lf 1171471)) (lf 7583703087) (lf 1720516) (lf 8523833435)) (node (node (lf 12282159251) (lf 14362001472) (lf 12282159251) (lf 12282159251)) (lf 35738222026781) (lf 140202833862815) (lf 3383707)) (node (node (lf 86441664369572614550798358) (lf 16913358972) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1441187619047604256) (lf 8121032805) (lf 3178821))) (node (node (node (lf 11074084997) (lf 3473791) (lf 11074084997) (lf 11074084997)) (lf 1417379) (lf 7449731143) (lf 141303419347177)) (node (node (lf 7674638247921714299016) (lf 14362001443) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3691421747) (lf 1108003719927611542) (lf 1153060609606910140)) (node (node (lf 10805764245) (lf 15435874371) (lf 10805764245) (lf 10805764245)) (lf 95509714816837451367415836) (lf 6510223393) (lf 3490077)) (node (lf 35736342749201) (lf 1613957) (lf 909419) (lf 3408215))) (node (node (node (lf 4765048839) (lf 15771762704) (lf 4765048839) (lf 4765048839)) (lf 90673421238059478307602444) (lf 62128917192781) (lf 1666398938913718322)) (node (node (lf 14161240211) (lf 16912769148) (lf 14161240211) (lf 14161240211)) (lf 11363464594523139899412) (lf 68725987057755) (lf 9445881521099733975230)) (node (node (lf 87421711769747) (lf 14362173526) (lf 87421711769747) (lf 87421711769747)) (lf 35738356211743) (lf 13134550210374361710628) (lf 3260715)) (node (lf 15100813457) (lf 127008023109831) (lf 110016824881924623630434348) (lf 3391845))) (node (node (node (lf 9731907719) (lf 126454307012636) (lf 9731907719) (lf 9731907719)) (lf 7449600047) (lf 132505178579089) (lf 17114783975)) (node (node (lf 1220741) (lf 139650057355316) (lf 1220741) (lf 1220741)) (lf 2039989) (lf 69825498701855) (lf 1157564758855909600)) (node (node (lf 85837127663781805736280084) (lf 15772450916) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 105015642808479) (lf 131407277777063) (lf 3506487)) (node (lf 55528894341157) (lf 745549) (lf 62129856897103) (lf 3342703)))) (node (node (node (node (lf 1335443) (lf 3219847) (lf 1335443) (lf 1335443)) (lf 3288653861) (lf 7315628109) (lf 1974385)) (node (node (lf 87420906365063) (lf 138549069316126) (lf 87420906365063) (lf 87420906365063)) (lf 7583703085) (lf 1605780) (lf 16980599003)) (node (node (lf 14429708439) (lf 876608) (lf 14429708439) (lf 14429708439)) (lf 68723570860061) (lf 140202699579599) (lf 3326221)) (node (node (lf 105014032031887) (lf 138554572243056) (lf 105014032031887) (lf 105014032031887)) (lf 581699) (lf 136904835916005) (lf 3211591))) (node (node (node (lf 11074183301) (lf 86871082516496) (lf 11074183301) (lf 11074183301)) (lf 1532079) (lf 14966989007) (lf 132506789224625)) (node (node (lf 1204243) (lf 15301640227) (lf 1204243) (lf 1204243)) (lf 3691405331) (lf 23086432342) (lf 2089087)) (node (node (lf 1237129) (lf 1925315) (lf 1237129) (lf 1237129)) (lf 103915996946589) (lf 123709957996704) (lf 3490079)) (node (lf 53328528777233) (lf 15369543813) (lf 1958123) (lf 3178841))) (node (node (node (lf 13355786375) (lf 139647641436176) (lf 13355786375) (lf 13355786375)) (lf 15906250925) (lf 12396716465226540220432) (lf 2023603)) (node (node (lf 29139004465157) (lf 12080119860) (lf 29139004465157) (lf 29139004465157)) (lf 12148056213) (lf 53332555702301) (lf 141304359002361)) (node (node (lf 120407194820755) (lf 138552827412566) (lf 120407194820755) (lf 120407194820755)) (lf 69823350956063) (lf 1062977070778040516) (lf 3457327)) (node (lf 417827) (lf 14027382981) (lf 132507057823917) (lf 3359079))) (node (node (node (lf 9731907717) (lf 138548935098396) (lf 9731907717) (lf 9731907717)) (lf 12819243183) (lf 132506252353681) (lf 16577781943)) (node (node (lf 12147990677) (lf 117659958689846) (lf 12147990677) (lf 12147990677)) (lf 8254906427) (lf 69825364418639) (lf 3252619)) (node (node (lf 88521223348365) (lf 139653278580836) (lf 88521223348365) (lf 88521223348365)) (lf 860289795624386718) (lf 9076843046387410583718) (lf 3522875)) (node (lf 1026915284114751620) (lf 1695949) (lf 69826438291535) (lf 3457393)))) (node (node (node (node (lf 872488965) (lf 3441021) (lf 872488965) (lf 872488965)) (lf 1333122667527847972) (lf 15906480325) (lf 13577312605488510992432)) (node (node (lf 113811198713999) (lf 12214255651) (lf 113811198713999) (lf 113811198713999)) (lf 7583703057) (lf 6376054807) (lf 2072701)) (node (node (lf 100615985488019) (lf 16912449600) (lf 100615985488019) (lf 100615985488019)) (lf 35738221912093) (lf 9371954918371161194702) (lf 3227927)) (node (node (lf 8191075032088930599054) (lf 139654889193596) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1630403) (lf 16712016103) (lf 3195211))) (node (node (node (lf 1105927) (lf 100065222246416) (lf 1105927) (lf 1105927)) (lf 1053944579064430754) (lf 13893165199) (lf 9445818464107209818288)) (node (node (lf 5570224147) (lf 1925155) (lf 5570224147) (lf 5570224147)) (lf 12550856883) (lf 8255135771) (lf 1720444884026638398)) (node (node (lf 1319049) (lf 16644595832) (lf 1319049) (lf 1319049)) (lf 851282596235411612) (lf 140752589553824) (lf 3375401)) (node (lf 88521357631633) (lf 12027664488512300269574) (lf 68727060930661) (lf 3539291))) (node (node (node (lf 11208417415) (lf 98966515908636) (lf 11208417415) (lf 11208417415)) (lf 12684992653) (lf 132506252353743) (lf 1859795)) (node (node (lf 1220755) (lf 123157382692916) (lf 1220755) (lf 1220755)) (lf 1396149973036711974) (lf 1826911) (lf 141304358969569)) (node (node (lf 1286173) (lf 15033262176) (lf 1286173) (lf 1286173)) (lf 34638307647519) (lf 1062977070777794724) (lf 3424565)) (node (lf 1466531) (lf 15638077637) (lf 139104127590605) (lf 3539303))) (node (node (node (lf 24740957888517) (lf 98966650126366) (lf 24740957888517) (lf 24740957888517)) (lf 16040452263) (lf 6107586579) (lf 17249018103)) (node (node (lf 47830836371475) (lf 12214689846) (lf 47830836371475) (lf 47830836371475)) (lf 12685107379) (lf 123710025195735) (lf 3326211)) (node (node (lf 846764701413228692) (lf 136354877866086) (lf 846764701413228692) (lf 846764701413228692)) (lf 1144019320927797406) (lf 62129454243941) (lf 3350935)) (node (lf 6912598055) (lf 1794255) (lf 110621361574202983892762670) (lf 3359091))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26860d5834f0719 0x243c4d1c4b51221 0x23dc25a88f8934b 0x26a618586b2934f) (w 0xd8c4d5c6890d79 0x96412d817a935b 0x26c632386bc935f 0x1fcc3e7c81d0f9d)) (q (w 0x19c428b84a89367 0x1eb641487ac936b 0x26de2b4864b05c5 0x26b24dcc8290ecd) (w 0x207440d49bb89de 0x26fe0fe82de937b 0x1bdc3a6822b06c2 0x2924e0c0070dea))) (q (q (w 0x17b435d49c3850a 0x23404c80ae938b 0x196c3654099880e 0xc040ae49c78caa) (w 0xb824e4c17d0302 0x1dbc35e89cb8c92 0x1ecc383870b105a 0x140c20347078f62)) (q (w 0x196c24849cd8a1a 0xb824e8c6ad139f 0x1ab24e9c107055e 0x19c425649d58d2a) (w 0x209a4ecc11713af 0x277640c89db9052 0x277e08681130035 0x12ae25586550961)))) (q (q (q (w 0x124a258c5050786 0x1fca4f0c0f9075e 0xafc0ad49e3937a 0x1b5c4ea49e58582) (w 0x247c372891093cf 0x27ae2a1856493d3 0x201a395c81d0e55 0x12424f6c8271052)) (q (w 0x203439649ef81e2 0x20743c1472d8ebe 0x27ce36b891e93e3 0x205c3cf49f59242) (w 0x27de23885348f3f 0x193a4fcc6950d61 0x1ac23ffc70f0ffe 0x27ee36d86950672))) (q (q (w 0x167c4fec6d70d09 0x20343af49ff8cd2 0x28064fa891c8ebf 0xfa2501c9b90eb5) (w 0x174c2ab4a05875a 0x1cb41674a07875a 0x1f243e3417582ea 0x1cb64f8875c859f)) (q (w 0x53625f82f90299 0x12b217cc3c9095d 0x144c26644bf8a12 0x28261d4848e8f8f) (w 0x12aa505c6950d5d 0xd4435e4a0d8796 0x28464148780941f 0x1e02509c6db13f1))))) (q (q (q (q (w 0x3c442f4a159372 0x28661d48496942f 0xb7a50dc1bd033d 0x11c429f4a1d8ece) (w 0x288615782cc943f 0x288e333866b12b1 0x12aa512c8290fe1 0x3c44754a278a36)) (q (w 0x28ae2e986b49453 0x1cba37ec6fd0e45 0x3c4477470b8e16 0x1cbe07888e88e47) (w 0xfd43a887c30f45 0x39400d4a2d8456 0x28c61e5801a945f 0x1d4a519c30b0d61))) (q (q (w 0x5023a9c22b0e02 0x20744044a3581d6 0x12042484a378eba 0x28ee325854e9473) (w 0x276251ec33b0d61 0x6f40a049d98a36 0x1c7e402871e947f 0xfaa50bc0eb142d)) (q (w 0x1c92520c3e90832 0x20743ae47258e02 0x232c49f801a9487 0x29161e584ae927f) (w 0x209a1b5c36b047d 0x291e1c78a119422 0x28c2524c72d0721 0x72c4884a31873e)))) (q (q (q (w 0x72c0de888a9497 0x293e2de86b4949b 0x1e14528c80d1015 0xe3c52ac67d14a7) (w 0x296627f8a0c94af 0x50252dc1c50a71 0x20a43eb4a5d8396 0x1af2530c7cd14bf)) (q (w 0x29842b44a638d1e 0x299e34b84cc94cb 0x14f23a8c7510455 0x209a534c1c50a1e) (w 0x29ae35d8a25944a 0x1fdc33e8709101d 0x122c0aa84cc8e13 0x21f4443801a94db))) (q (q (w 0x221e08b811b0222 0x22c449289df1111 0x43c00d4887910e 0x277e4a389090232) (w 0x207a537ca150719 0x203440f475f8ebe 0x1d7e3af86a894e3 0x3e45174a7385a2)) (q (w 0xa7452482d081f3 0x28642034a2f83d6 0x29d61cf84910906 0x29d407780df0035) (w 0x1ec0a04a75873e 0x29e60d3839094ef 0x124a53dc1b70a61 0x12042564a7d876e)))))) (q (q (q (q (q (w 0x2a064dc881894ff 0x146c4ec865b0da9 0x2a1629686a89507 0x20a43c08819071a) (w 0x1a241a882df0ece 0x1aa454082de950f 0x2352540c68906a2 0xb7a544c2ed05de)) (q (w 0x1e041c64a8b86a2 0xd4453782de951b 0x27c64f8881a951f 0x20743a04a91871a) (w 0xb2410f8a938eba 0x2a560f5829d0b1a 0x1dc4253870d0f69 0x7741e28a74952f))) (q (q (w 0xc745434a7580c6 0x84411c8a749533 0x29d603181dd05da 0xb2254dc3ad0ab5) (w 0x1d7e19484d90ebe 0x1e7e1fa879f0fd1 0x20343d84a9d8bf6 0x6cc1ab838e8f63)) (q (w 0x2a8634a86ca953f 0x1dae416880d0ed5 0x1bd2551c6bd05be 0x2a96003874d100a) (w 0x155c2ad825d0bcd 0x2aa619c823e954f 0x2aa23a1c80d0e85 0x206c3544aa98666)))) (q (q (q (w 0xedc5534aab8e0a 0x2abe15782c8955b 0x19142a64ab1863a 0x2ad60a984cc9567) (w 0xb7a55bc5df0aad 0xcf411f4ab9855e 0x7ac2a74335866a 0x67c18183789577)) (q (w 0x1c0437f43798346 0x1c0615e80d08dff 0x1eca55ec2bf0cc9 0x1dc1f647b38f92) (w 0x2b060f5821e957f 0xd4455c4ac38b1a 0x2b1e1a88aa2958b 0x1aa2564c6970cc9))) (q (q (w 0xd8c5514acb8d12 0x240a566c68909de 0x1aa2567c8fb0b7e 0x1cb41c64a919522) (w 0x18e2569c2cb15a3 0x17a456ac64104ae 0x9d41084ad78c72 0x1a7634e823e95b3)) (q (w 0xe4456dc9f10d4d 0x171c3534add863a 0x2b8630c86a695bf 0x1bd637b86f5000d) (w 0x1fba37bc70f1439 0x1054352470f8ea6 0x2b8e15c88e6943b 0x1dc23a3c70d0e8d))))) (q (q (q (q (w 0x2b9616f87718e1a 0x8aa3b2c70d0ec9 0x1d341154aa5954a 0x2b9e32582de8e9b) (w 0xfd2574c6450a95 0xcc411f47a18f42 0x27c43554337866e 0x1fde3fc87f695d7)) (q (w 0x2bb64ba86d712ed 0x2bbe36b86dd132d 0x2bbc4cf86e31331 0x1a6c28a8ab495e3) (w 0x2bd614e8ac295e7 0x1ff257bc7cf0e81 0x1c363c586250e1a 0xb6a066c0cd0585))) (q (q (w 0x17842ac4af9855a 0x2bf632486bc95f7 0x1bc637986f1000d 0x1d12379c7830721) (w 0x16ec34e47458ff2 0x2bfe1a782e48d3b 0x2b62580c6950d99 0xd2c3874ad983ba)) (q (w 0x1ae435e826f0bf6 0x2c1615782e29607 0xfb2583c0d30921 0xedc2ad4b098892) (w 0x1a241a88a909617 0x2b7614e8adc961b 0x2ae2587c3730da9 0x53c0bf4a6f94de)))) (q (q (q (w 0x2c4e32486a89623 0x1d7440d8b158596 0x205439347058e0a 0x1d760a780d08e4f) (w 0x1214160881b81c6 0x2c6632482ca962f 0x2c5641187631629 0x1d9c58dc8290e7d)) (q (w 0x2c7614d88548ecf 0xb2258fc34f1571 0x16fc3524ad195a2 0x2c8e18083409643) (w 0x187a592c29b0721 0xb92512c6b9144a 0x1a12593c38f142a 0x142429b4b298cd2))) (q (q (w 0x2cb61d284969657 0x1d1c10f4b2f8a96 0x2cce24084929663 0x1af259ac8290f99) (w 0x2ce627d8b3786ae 0xb3459dc64b0a99 0x190420d863a967b 0x29ae535861e967f)) (q (w 0x1ae204dc09b0165 0x5245164b418bda 0x2cd44134149828e 0x2cd6406882c904f) (w 0x19a42cb85450aed 0x1836306823e9687 0x2d163538a710fa1 0x19e40918489095d))))))) (q (q (q (q (q (q (w 0x2d2624084ae968f 0x15be31f856f0c85 0x6025a5c43d0c29 0x17e45164b4d84b6) (w 0xe7c07c4b4f8bee 0x1fd640687f481f3 0x28b25a8c7db0c3e 0x171c1ad836109e2)) (q (w 0x1aec35c842b081e 0x1fc441686230c3e 0x1f5c3ed8829101a 0x17b434482030ad6) (w 0x2d465a8856696a7 0x2d562a185ed0b7e 0x129a4d6c4fb1359 0x19142b24b578c9a))) (q (q (w 0x2d6e232853e96b3 0x261a3e8c80d0fa1 0x16f43574b5d8b4e 0x2cd659a87da96bf) (w 0x236c47389cd10fd 0x1f763fc87dc939b 0x1f5a5b0c45f0a79 0x16fc35347d79636)) (q (w 0x267c27d88969637 0x1fe43e94b6392ae 0x2d9601884968fa7 0x1aa4538ca711015) (w 0x5460a8830896cf 0x263a184c5d30d5d 0x15c2bb4b698d5e 0x2db626f81a296d7)))) (q (q (q (w 0x18925b7c0f10925 0x1b325b8c6a513c6 0x19d42bd4b738cb2 0x2dde2408b6e96eb) (w 0x1a5bcc4230119 0x19bc2b946ff8dfe 0x2df627f84aa96f7 0x2dfe2c8858f12e1)) (q (w 0x2e0648181071125 0x14f21b5c37106d5 0x15f41f64b838892 0x2e1e50886be970b) (w 0xfaa5c4c5430acd 0x1fd44054b8b879a 0x202e28389d68feb 0x2e3600580090259))) (q (q (w 0x2e3e41887b3094d 0x21425c8c5ed0c3d 0x1e2a5c9c29d0536 0xcc0c0478b8f1a) (w 0x2e5e2a18568972b 0x265a5ccc09d088d 0xfaa5cdc855053e 0x2aa5cec4710b3a)) (q (w 0x19925cfc05500b6 0x20343ed40c98192 0x203626f85388fb7 0x1ce25d0c5450ae1) (w 0x154c35647398f1a 0x2e961e68b9c9747 0x21825d3c6891671 0x291a5d4c9070646))))) (q (q (q (q (w 0x125a523cba706ae 0x2eb65bf8bab875a 0x2ebe44b8107120d 0x2ec635686590ab9) (w 0x1b4636886510da5 0x4b615c82bd0259 0x7da369c4fb1355 0x270a5d9c03304b6)) (q (w 0x76c5d949c3888a 0x84e0ee82129767 0xf52161c1df0585 0x16dc30943d5873e) (w 0x151e1d185468c27 0x852108c1dd0421 0x16dc30a421583ba 0x17962da85e48c2b))) (q (q (w 0x17a22f3c5b50bcd 0x76c0fb45e98b6a 0x7d60ed81f483ef 0x1a120fcc1db03f1) (w 0xc140664bb58cd6 0x2d2e2db8b4a819b 0x173a2e8c5ad0ba1 0x16b42e645cf8b5a)) (q (w 0x82e0ea820a8b9b 0xf021dfc397077d 0x16bc2fe43c1872e 0xe9e1ca83a68bfb) (w 0x17ea2ffc5af0bfd 0x234c4ef45fb8b5e 0x2bfe0838afe93bf 0x2d3a5aac57f16a9)))) (q (q (q (w 0x5404c4b4f8b5e 0x2d4e2c38b528133 0x1a4e0c1d31381 0x1be400346fb8df6) (w 0xae381802a800f 0x8aa060c71b0181 0x1d2c11546f98e92 0x8ae3a7822a8e07)) (q (w 0x9ca127c755049d 0x1dcc17d42738eae 0x1d263ba82fa8e37 0xfd217dc77705f5) (w 0x1e8c1fa474b8f3a 0xfd63d283f48e9f 0x193a260c7bf0981 0x200c32747559002))) (q (q (w 0x1cce41487328c9f 0xaa38dc8290e35 0x20743a4402b903a 0x1d5640e87548e93) (w 0x9ca127c7f9049d 0x1f2439b42738ff2 0x3063e480c08e6f 0xbea398c78d0e61)) (q (w 0x205437c42fb8f1a 0x1d2e40a874a8df3 0x1cf2381c8170e05 0x20143c8473d900a) (w 0x1dce40287b88eaf 0x1a3bac7ed0fc5 0x1fb411540078fda 0x1c4e3e187128457)))))) (q (q (q (q (q (w 0x1e4a394c7c30e51 0x1f0c3cc47778f86 0x1e463e187a88f1b 0x1bea3c9c7c30f79) (w 0x1f0c3a746fb8f86 0x1c563bf87148e9f 0x6a38bc77f0e2d 0xff400d477f926e)) (q (w 0xe861d0801a87fb 0x6a1cec39d0035 0xe4c00d47999152 0xe7e1cf801a8727) (w 0x6a1d1c3a30035 0x24b400d44038806 0x1e8e486801a8f3b 0x6a3d2c9430035))) (q (q (w 0x24ec00d47a9928e 0x1ef6492801a8f73 0x6a3dfc8f50035 0x24a400d47c39262) (w 0x1f8e46d801a8f93 0x6a3f6c8450035 0x64203401b90ce 0x1fe645684068033)) (q (w 0x101a007c00f080d 0x230c3fc4015802a 0x1dfe461877e880f 0x3322a3c1e10a8d) (w 0x7443cc40cd83be 0xe4e45583928f33 0x1e721d1c1e10745 0x22943d1479d9172)))) (q (q (q (w 0x1e9646787a48f47 0x1ee23d4c8d30f51 0x22c43de47b9918e 0x1efe45087be8f7b) (w 0x1f223e1c8bd0f85 0x22743f147c9916a 0x1fb641d87ec8fc7 0x26200dc85d0035)) (q (w 0x7ac59e40998012 0x5400783a08ff3 0x12144e386071003 0x46408787a29007) (w 0x205652a8390900b 0xd3c4e98a150711 0x20760f58550902f 0x20a60f58a3b0591))) (q (q (w 0x1764401850b1001 0x274424284830b6a 0xd5c52b48018922 0x20ee0398ba49007) (w 0x125c24283af0741 0xc7443b48458922 0xac4552485d8636 0xb2c0f488678566)) (q (w 0xeb41f648a985a2 0x20a2456c4710b46 0x24fa414ca430f9e 0x262c00780150032) (w 0x11c41d883ec91b7 0x43c1ce48f58b46 0x43c49f490d8232 0x2cec16449258232))))) (q (q (q (q (w 0x207c3b287d11253 0x16342df86a7104a 0x41c170492d83d6 0x19dc2bb4931869e) (w 0x20cc3b882e0926f 0x41c1578363135a 0x140428580149277 0x251e13086b09287)) (q (w 0x107c32d8a3b8bca 0x2cee4e88491092e 0xb2a59ec36313a5 0x28de157867d146e) (w 0x20525d2ca530719 0x2e9433e4bb78636 0x1d3a5dcc357174b 0x238a279c4f909e6))) (q (q (w 0x24225ddc8e90bda 0x24c25dec357069e 0x2f064818bbf855e 0x268252bc2a114ad) (w 0x162c4704bc394aa 0x162c4814bc591d2 0xc8c42f4bc791f6 0x28ec3564bc9863a)) (q (w 0x142c22f85349477 0x27bc242839c9797 0x107c51d4bcd892e 0x2f3e4ea8695091e) (w 0x1f8a40bc31b102d 0x18925e8c119021e 0x1f4c2a64bd38fea 0x24b416486450ec2)))) (q (q (q (w 0x2f562df81eb0b1a 0x12525ebc65d0d61 0x19245ea4bd9874a 0x1e3c1d3492d925a) (w 0x15342a5874b03da 0x191434584d50896 0x1fdc58d86ab0c4a 0x1e0c3c387cf137a)) (q (w 0xa742df858d0722 0x153432286a48f1f 0x15ea5eac7cf137a 0x17925edc6750792) (w 0x8145524bdd84ba 0x1a543674bdf83fe 0x2f8e0fd821e97c3 0x150c2f682030acd))) (q (q (w 0x2f9e2718a6297cb 0x2fa6225844f07e9 0x2e225f5c65d0d65 0xaec0a84bed8406) (w 0x2fc614e839097df 0x2fce2d685af0c3d 0x2fd60ea81d3043d 0xaf4244812101a1)) (q (w 0x1742070c0e1029e 0xb822e8c74f0fce 0x16344b94bf7856e 0x146c5f04bf98b22) (w 0x19c45f04bfb8ce2 0x2ffe34c86b097fb 0xcbe197822b0ef5 0x12a23bdc4210119)))))))) (q (q (q (q (q (q (q (w 0x80c2b44c018a36 0x1afa602c5431807 0x1242603c36309de 0xf0c4da4c0981ee) (w 0x5400c87a29817 0x192416f4c0d801e 0x304610082e2981f 0x264c00780150f51)) (q (w 0x20c03b80b49827 0x150c2f68564982b 0xd761ae86bc982f 0x74c0ec854d116d) (w 0x1ce639c818e9833 0x24ac4a085bf0a95 0x263260dc3950736 0x30762d685b30d4e))) (q (q (w 0x1a92196c7790659 0x120460447798b66 0x308634686a8983f 0x9a435d4c23862e) (w 0x1f942e74c2584ce 0x1d62613c5ad0e96 0x12a2151c2a30df2 0x1e523acc6750792)) (q (w 0xa4614c3a70dfe 0x1b645504c2b872a 0x30be1b98be0985b 0x30c633c812914fd) (w 0x2ff2619c5b10a99 0x192c2b44c358db2 0x30e613382de986f 0x8823bcc5ad0ef1)))) (q (q (q (w 0x1aaa61dc1d503a6 0xc446104c3d848a 0x102c57486a49843 0x1342b44c3f8b92) (w 0x9a41328b889883 0x31163e9880e9887 0xe9a620c04b1881 0x18043204c478816)) (q (w 0x312e2a1854a9893 0xfbe1f983ef08ad 0x1ae21f9cbd705b5 0x1af25ebc5b30b5e) (w 0x152a626c34b0d22 0x18043684c4f8c96 0x314e1e4857098a3 0x1ab262ac5431881))) (q (q (w 0x16b46194c578b7a 0x172c12286a69867 0x316e1a5838c98b3 0xe72574cae90d4d) (w 0x2acc62c4c5d8076 0x9c1104ab38b96 0x6400a879c98bf 0x91c61e4c61801e)) (q (w 0x307e60f8860987b 0x12aa62ec1db18b9 0x24646064c6389be 0x31960f18550981b) (w 0x1eaa631c3b918c5 0x104404084570e2e 0x115e34886ba8103 0x203a38bc6071541))))) (q (q (q (q (w 0x176c50547ab8fba 0x118c0584c678672 0x1b644fc40b1813a 0x31ae0fd82e898d3) (w 0x1732636c019073d 0x17ea637c74f0fce 0x7b42a74c718fde 0x316e1888c5a98e7)) (q (w 0x31d614582930ea1 0x1ef2633c6d918cd 0x254400c800f002a 0xf2c09584ae98ef) (w 0xea41f24c798cf2 0x144402988db08ce 0x19c460584a9095e 0xe32029c3cb0902))) (q (q (w 0x31345164c7b8f16 0x2e1e5c3838e98fb 0x283a63fcb350d7d 0x26e44ed82e10c92) (w 0x320e3eb82229903 0x1af2642c65b091d 0x10bc2b44c8793b6 0x80c2a1858317da)) (q (w 0x322e1d484929913 0x1ae23acc4810eb1 0xee42554c8d8bd6 0xf241f54c8f81f6) (w 0x119c46d4c918b3a 0x1a643574c9388b6 0x325e00a8c5c992b 0x180436586590ae5)))) (q (q (q (w 0x15c264cc59b0dba 0x180453a86cb0cb2 0x326636e859b1932 0x2a4264dc7710fbd) (w 0xe32548c4d90646 0x138c3a74adb95b6 0x1bdc39f44e389d6 0x2bde57b854e993b)) (q (w 0x304e4c980191825 0x303264fc0d31471 0x15a2650c5130a32 0x160c2a182031906) (w 0x282e36b8a0a9907 0x328e259865f0aed 0x31b2652c3d3095d 0x1ee2636c3c30796))) (q (q (w 0x329e4c38019002a 0x32a63c089b905c1 0x1a924f0c48113c1 0xe945844cab8d16) (w 0x32b657583909613 0x12aa657c3210b8e 0x1c41f54cb18792 0x77c56484069967)) (q (w 0x32021d1c3a3073e 0x1dc1f54ac986a2 0x9fc108407788ea 0xfaa640c5770ae2) (w 0x11e265ac07108ea 0xfaa65bc3eb1482 0x151a65cccb7086e 0x1e041c745478b72)))))) (q (q (q (q (q (w 0x2c9a65dc3511592 0x3942494cbd8406 0x3306101821e997f 0x2a84661c2830c25) (w 0xc2c5af4bfd97fa 0x2e2410b861e96bf 0xe82662c7f70a9a 0x1a2435c4cc78912)) (q (w 0x332e12880aa9993 0x2752666c60715ad 0xd5c5c34ccf8bb2 0x1b743424cd189de) (w 0x199c4fe4cd38cce 0x335621c861493fb 0x1c3e103870f0bf9 0xb7a027c04f077d))) (q (q (w 0xb8a66bc34d040e 0x10a42b242098412 0x14442544cd9885a 0x18042ce857099b7) (w 0x29d653a857299bb 0x33863338cdf8ae2 0x19f2671c31d0d4d 0xeb40fb4ce58b02)) (q (w 0x15562aa849499cf 0x14f2674c08d0169 0x292675c50d08b2 0x140c0d0819f0502) (w 0x1d54415419f87fe 0x17b43448a2499db 0x199c30986cc944b 0x20ac4de8b1a99df)))) (q (q (q (w 0xdec11b837e99e3 0x110c02c80a686f7 0x16fc3448a6a814f 0x29ae3398b0086ff) (w 0x1ab2679c4df0d79 0x174c3564cf58dce 0x12fe08b84be99ef 0x2c2a5b5c05516d5)) (q (w 0x4742564cf9805e 0x1a24555882a99f7 0x33f622986249557 0x1afa67fc0730741) (w 0xd5c2778d018bda 0x339e1d78ce69a07 0x1562682c0850169 0x15142ab4d078a8a))) (q (q (w 0x339c24b4d098b2e 0x165c2a28cde9a17 0x12042474d0d8cd2 0x34463338be09a1f) (w 0x1aea689c3ad091d 0x4ac5a44d15966a 0x150c2bf854c9a2f 0xc8461e83909a33)) (q (w 0x7540eb82de987b 0x34764dc88069a37 0x123a68fc5450cc9 0xc744964d21875e) (w 0x21940a988849a47 0x13ec38384a69a4b 0x349e09d85388e0f 0x20641c58ae10d75))))) (q (q (q (q (w 0x1d543ff87831056 0xe6c1cc82af063a 0x2e3a570c3510d12 0xe5c0838ba709f6) (w 0x18243684b8f8732 0x34ae1d784969a53 0x31142a54d2d81ea 0xe542c58c458cfa)) (q (w 0x11cc29b4d2f8736 0x6bc0da8d249a63 0x34d62df8d2e9a67 0x1a241a887ff1519) (w 0x14d40d386e1128a 0xabc1cd83990a6e 0x12d44914d37863a 0x34ee1e285709a73))) (q (q (w 0x153a69ec66f0c16 0x18043654d3f8b1e 0x1ce43da4d418cde 0x350e24089d88e73) (w 0x35160e581c502b1 0x1c1a629c67518a5 0x1c1e0838399072e 0xe641cb8739094d)) (q (w 0x125c01881408e73 0x181c28586d09a8f 0x6400783929a93 0x35361d684929a97) (w 0x34fa6a7c675095d 0x35461cd839503d6 0x1d546a9c8090cf9 0x1f3c6a94d558d12)))) (q (q (q (w 0x7d26accd511aaf 0x155c03c8d5b84ba 0x15141d688ad1536 0x163c49c892f1256) (w 0x35762be85910b12 0xbe26afc60b0af5 0xe5c60142f98cea 0x355c2a74d618736)) (q (w 0x181c28e86d09aaf 0x35962a28a9a9ac7 0xb2a6b3c3ad0abd 0x13a439c4d698eca) (w 0x3bc6954d6b820e 0x125c1d783929a57 0x24ba6b6c39301de 0xe5455d4d6f8b3e))) (q (q (w 0x2cc43ea4d718736 0xe6434387fe9663 0x1d943ea4d738736 0x12ba6bbc2cd1aeb) (w 0x70c53b4d798786 0x35f60f582c89af7 0xe346bfc7831486 0x334a6c0c2af0636)) (q (w 0x33c2484d838b4e 0xbbc46c40c5818a 0x344636b8d10819f 0x35b26c2c59f1651) (w 0x6ec42140c5818a 0x22141a78d6a9adb 0xb226b5c1a7037a 0x334c4a24d879aea))))))) (q (q (q (q (q (q (w 0x362e654838c9b13 0x2c7a6c6c29b071d 0xbbc48588d90406 0xf242cf8a409b1f) (w 0x364e3448a0e9b23 0x1a126cac481097d 0x274a6cbc6670dbe 0x248c1a78107152e)) (q (w 0xe5c2878507110a 0x364a6ccc4df0732 0x2514676c68919da 0xe6c1cc84df1b32) (w 0x16943424d9b855e 0x271459a85649b3b 0x367e1cd83970bda 0x3686334859b0d09))) (q (q (w 0x368e1b184fb0e71 0x2e0a594c5971651 0x199c3424b83834e 0x306c5308d609b4b) (w 0x35c40f58d769837 0x369e24084a89aef 0x36a625480610959 0xe3a6d5c41f0bc9)) (q (w 0x36a26d6c34f0366 0x367a6d7c66b0902 0x46c5224d9f8b0e 0x152a6d8c4810cd6) (w 0x36c406246a18d42 0x36d621b80149b67 0x12ac21b84870029 0x19ac1f58a41095e)))) (q (q (q (w 0x1a126dbc05500be 0x36ee3358db98dd2 0x12ba6dec5d30ab1 0x70429c4dbf80be) (w 0x1ce41a7890a9b83 0x187239cc107034e 0x1a126e1c54b1366 0x348c46c4dc58b2e)) (q (w 0x371e4a0892b05de 0x7d2502c3cd1409 0x372e2ad8dc98bc6 0x132400a83b30aae) (w 0x1b0417780cd0cca 0x371c2a28d0d0c16 0x19a40628009126a 0x24e42cf86d71216))) (q (q (w 0x19a42cf868519a6 0x23642c68d709b9b 0x343449c82ef1256 0x1afc4a085eb0dc6) (w 0x20c448583511b26 0x139c3d787b30f9e 0x35ac6c088649063 0x6e46c04d6b834e)) (q (w 0x35ac0a080eb10ca 0xfa41a883ad1256 0xf34039890b11b2 0x20c425380fb05de) (w 0xe641cb84e70b3e 0x360657080ce9ad7 0x1ba44a089391216 0x25146b589270dca))))) (q (q (q (q (w 0x50c4798dcd1b0a 0x35ae6d98923018a 0x373622484df0a69 0x125c32a85530d09) (w 0x11ac00a4dcf93a2 0x14e429f84c7086e 0x351408981a29ba3 0xc0c6774dd38022)) (q (w 0x5742928237060e 0x14fc6e884c7086e 0x1ce2183c0110a72 0x1ce6442814309be) (w 0x199c3658cc30d9d 0x1b2c6d189448d97 0x116423880150996 0x69c39c853508ca))) (q (q (w 0x249c0a18935060e 0xc1e4918885020e 0x25144a08b8f1215 0x221418386df0dca) (w 0x367a183c9271246 0x24e4485868906a2 0x1b9437489451282 0x1dc454547398dbe)) (q (w 0x33be3248cc38fbe 0xe5c2f68d9f0ada 0x15b61a882030736 0x367e23881c50a7d) (w 0xc1c6cf856d1271 0x35ac49789270e72 0x242c47980c51b66 0x169c67586ca9b47)))) (q (q (q (w 0x1a546888685032a 0x24e20cac50f0cce 0x15f42d285a71836 0x199c0ca86850d97) (w 0xc1c39c8da3128a 0x23cc6d980c5124e 0x2a8a0cacd6b125e 0x23641a882af0406)) (q (w 0x139c34482ef1216 0xc1c6d28944860f 0x155a39cc9410d96 0x281c4954c1b875a) (w 0x1db43ee8d610b06 0x80c2b68ac51272 0x251448582ef11b2 0x281e34286530cce))) (q (q (w 0xbbc4858af511b1 0x35843ef87470406 0x16942d3892b1272 0x248c39c8a070afa) (w 0x35ac49788f31b66 0x139c6c94739832a 0x1afc1a8890a9b47 0xb2a6d2c4e70bda)) (q (w 0xc1c4a04dd1855e 0x2cd46b043078dc6 0xc1c49c85871b4a 0xb2c0698496860f) (w 0xeb4157831d0eca 0x35846e388d90fbe 0x36964a0858705de 0x1b7436b89391216)))))) (q (q (q (q (q (w 0x65439c8307128a 0x36cc4918d6b125e 0xc6c165419591e6 0x1ce61d68b32860f) (w 0x28226b5c5190029 0xbe44974db38902 0x1a64265815a9bab 0x1a6607584908997)) (q (w 0x35ac0ac4dd78902 0xf2c6d984ab098e 0x120408d86990022 0x196c3584d6b926a) (w 0x35ae6b580c49bb3 0x34e26edc4c90921 0x35ae0ca893d1ad6 0x56c19f84c913dd))) (q (q (w 0x1ac4356830104c2 0x281449744cb8996 0x15f42c585851256 0x3c446c831b146e) (w 0x44c039814101a6 0xd443838885038a 0x1b6c37389451272 0x24f406280110996)) (q (w 0x249c43288f3032a 0x36d2265c90b1ad6 0x1ab429f8539083e 0x36d60398140940b) (w 0xd4438388850226 0x281436d890b128a 0x376c24884970cb6 0x31449a81cb01d6)))) (q (q (q (w 0x35ac49384cb11e6 0x131c28481588997 0x19f43d58564940b 0x446eb8a048f57) (w 0x132c491811b141a 0x132e6b58927018a 0x1baa506c11b14b1 0x71429c853708e2)) (q (w 0x250435b8b8f110a 0xc8c6924a59898e 0xa841c78391069e 0x11cc49c88431a66) (w 0x131c29c85370dc2 0x268450a89309a4b 0x7140e5888510ca 0x24ac0698d4c9a67))) (q (q (w 0x24e45218d350596 0x14e469286e10f06 0x2364157831d1a66 0x250452c894513de) (w 0x248c26384c9127a 0x3a446c44c9941a 0x5042558d9b140a 0x1cc008811b0796)) (q (w 0x250c2be8a40940b 0x2e3c40389450cfa 0x44c25388850f5a 0x24d41cb80fb00c2) (w 0x283626f80730732 0x236450680f10281 0x52506c0731b36 0x374c02e80a31482))))) (q (q (q (q (w 0x2f2451b83030afa 0x3ac46c815902b6 0x1cc49a80d301e2 0x35145028923141a) (w 0xb1417840a38022 0x236468582da82b3 0x8c4182830102b2 0x28c0a0811302ba)) (q (w 0x24f44a08d4500e6 0x249c26584c90022 0x23cc06281951ad6 0x3c45d540a39216) (w 0x56e2408d12818b 0x248c0cac48113dd 0xc16403867c8607 0x132e6b084c994be))) (q (q (w 0x15ca502c59d125e 0xaa413a827716e6 0x19bc3008ad50c82 0xa6c40189450dc2) (w 0x73c442890b1086 0x364a13ac1a7038a 0x25044a2880713b6 0x1b9c370867d1216)) (q (w 0x9d429b853f09be 0x23cc50284cb125e 0x314495858f08e2 0x132e242849084eb) (w 0x352a421c48105f1 0x174c64a4a05802a 0x281649a8a04941b 0x179a47ac07911e9)))) (q (q (q (w 0x12146a64a5984c6 0x32562868536971f 0xd443838885038a 0x1b6c22c89451216) (w 0x211459d83a9002a 0x248c69a8941092e 0x24d445584810906 0x3c4248892b1272)) (q (w 0x9d613a80c511e6 0x349627f85051409 0x13326a2c3510715 0x1b426a5c5010d36) (w 0x24aa6b5c4370872 0xe646aa4d9b8b1e 0x1d543b44d558736 0x376e22c8a049ba7))) (q (q (w 0x221418d8d5d1785 0x72c0e288651216 0x357622c853711b2 0x2a5e0838a971679) (w 0x141444289451246 0x357426f850d0a16 0x357646c8399072e 0x37761cc8397152d)) (q (w 0x15f451b831b1215 0x21941c9807307da 0x34c07780eb01be 0x281450c84650752) (w 0x9d46ae88d90a06 0x36644854ddf91e6 0x377c4428ddd128a 0x137c479827511b2))))))))) (q (q (q (q (q (q (q (q (w 0x13fc6d98a049bbb 0x9d46ae8ddd1246 0x196c3564ddd91e6 0x377e20c841b091e) (w 0x299e502848314cd 0x3ac4324de19bbe 0x34c3ad82cb0652 0x133434384910ffe)) (q (w 0x378e1cd83990906 0x24e42358d371215 0x2e1451b4d379a6a 0x2194194846500e6) (w 0x34c07780eb0742 0xecc5048497090a 0x378c5028d371256 0xabc6ae8ddd1156))) (q (q (w 0x28c479827511b2 0x242c18d8d32970b 0x1194075853710ca 0x248a699c2af1432) (w 0x25045338d331b66 0x28c6ae8ddd170a 0x9d6479827511b2 0x24e2533c07307a9)) (q (w 0x242c4a289411b02 0x2e1636f86e50dd2 0x7142924d338a6a 0x24e4570890a9a6f) (w 0x1b9437489451282 0x4ec51c4ae18dbe 0x7144858d990a4a 0xbbc46c8ae10a7e)))) (q (q (q (w 0x24f41fc83f71a66 0x32ea570c8f304ea 0xc8456f4d33853a 0x35760e0853695bf) (w 0xabc6c0c35105c1 0x37762b6890a9b33 0x2a5e4a28a971109 0xe641cb85010a06)) (q (w 0x142c54b4de389be 0xe5c6f18a050a1a 0x349449184df0732 0x24f45708535019e) (w 0x179a54bc8f304ea 0x2e144794ae184c2 0x2a5e13a893d152e 0x1a14365c6cb1add))) (q (q (w 0x24f4479869f170a 0x19542664b8584ea 0x376c5c280a30ca2 0xffc6f04b85952e) (w 0x1b9454b80a31bb6 0x9d449e8b851282 0x22141b1870684eb 0x28142808503128a)) (q (w 0x9d469284371246 0x2a5c2328a9711e6 0x1f3c6b880ce84eb 0x24bc4958d610fb2) (w 0x15f4479859f0b4a 0x25146ee892e952f 0x2a5c34286670cd2 0xa743114a9791e6))))) (q (q (q (q (w 0x14bc3fb8620970b 0x1afc5c385bd105e 0x34341d685eb1a12 0x35ec6b6838e8c43) (w 0x35dc3ea80d30f16 0x1884495858d1ae2 0x24bc41884a701f6 0xabc442829d0ada)) (q (w 0xe5c17788d90e0e 0x242c1a884e70732 0x23cc54b8275124e 0xb240f18a9a8c43) (w 0xe2c383c7831486 0x2364157831d053a 0x242c6e3894105de 0x2a5c31089450dae))) (q (q (w 0x242c6e3854511e6 0x2a5c31089450dae 0xc7416448318b3e 0x78c55888d89a4b) (w 0x15144a08a9b05de 0x251436b890b1b8e 0x1d944798a970c42 0x4ec24b47b58f6a)) (q (w 0x129c07d81a1075a 0x343444286c30f6a 0x20c46e38345069e 0x28c1cc83970b3e) (w 0x251436b890b11e6 0x23ca3daca970c42 0x251436b890b1b4a 0x24bc418ca970c42)))) (q (q (q (w 0x1c1c1c847b58f6a 0xabc18e829d0a56 0x24bc2a282ef11b2 0x23cc3658dc71062) (w 0x250413a89271216 0x2a5c31089450dae 0x363c6ea46218f6a 0x350c6a688850266)) (q (w 0x122417c46cb8902 0x32046db85768e0f 0x1ed62cf83c90cd6 0x15e449581fb15e9) (w 0x20cc35f85eb1a1a 0xb8456487710e7e 0xf242cf80fb09be 0xabc33582f90eb2))) (q (q (w 0xd4431089230902 0x2a5c48586d7128a 0x15b4497483191e6 0x1b5c48589451062) (w 0x1b2a2b6c8f3152e 0x34c165875b1372 0x248c24082af1a9a 0x250418e88f30c42)) (q (w 0x185c13a856d0dda 0x327c6b446cb952e 0x15fc2a587d51063 0xc74365892b0b7e) (w 0x1884491839b072a 0x15b44a088f3055e 0x1b0c3ac46cb9216 0x1bb4691892b1a1a)))))) (q (q (q (q (q (w 0x2504365892f1216 0x2a5c30b82750ada 0x1ed22b6c6211246 0x15b406746218a8a) (w 0xc74418864e8adb 0x251448589410d12 0xabc5da8cd30dc6 0xe6c1cc82ef11b2)) (q (w 0x15b449c85a711e6 0xe642738cec8d97 0xabc13a89270736 0x24e42d38d8911e6) (w 0x33c36589230ada 0x281c334892e819f 0x1b8c2d388f30d0a 0x33c4a0856d1272))) (q (q (w 0x21c05a40cf9216 0xeb41f1456d88de 0x20c61e283ea8d97 0xe4a503c1b90719) (w 0x1c3a54bc11b0222 0x1a345cb856503de 0x1f3c3aa8a5f0a9e 0x19f46aa8809100e)) (q (w 0xe641f883970b02 0xe6c1ca8933114e 0xabc067893d1a6a 0x3bc53e439591e6) (w 0xfc62408c0a8733 0x9d449384b50605 0xe4a181c0cf127a 0x3bc06f8a97148a)))) (q (q (q (w 0x24aa1c9c4811472 0x123c49783ad072a 0x236424083930cea 0x249c69c89410606) (w 0xc0e067893d04ea 0x24f413a84b5124d 0x1f3c6a84393819e 0xb8a1cac0cf127a)) (q (w 0x7ec17c870f81f6 0x33c6a8893c8eab 0x15e432f8754914f 0xabc2be83c90ae2) (w 0xe4c491867511e6 0x1da4067893d0cfa 0x1f1c44247559012 0x25145028c07090e))) (q (q (w 0x1d542f586010c06 0x9d449380a30bb2 0xe5441583931246 0xabc45387cd1ae6) (w 0x24f2051c8f30606 0x24ba3aac0cf1a5e 0x1d5449c80a319ca 0x24f42de83951012)) (q (w 0x1b644ea40a3819e 0x6e454643958606 0x1acc4328d730636 0xc0c13a89271bae) (w 0x23cc15783931246 0x28c1ca894506a2 0x6e4569475591e6 0x375c248886501a6))))) (q (q (q (q (w 0xd443aa830b0902 0xe4c4918275124e 0xe544a288f3055e 0x28da13ac90b0146) (w 0xe4c491830b193e 0x1acc47980cf127a 0x24f433e88071ae6 0x23cc18182af019e)) (q (w 0x28c13a89390b16 0x2362051c0cf127a 0x248c49580a3032a 0x56c49140a38726) (w 0x3532051c0a30726 0x121c25640cf827a 0x19e408e8a7e84eb 0x156c6ad85568607))) (q (q (w 0xfb21cac65f0727 0x6e45db475588e2 0xe5407784968f8f 0x28c1758865891e) (w 0x23ce06f8b8e914f 0x6cc4a08a13124d 0xe3c442830b063a 0xba41a283730716)) (q (w 0x123c05186730cc6 0x251433e88130f16 0x15a42b281fb0bda 0xa7433e880714be) (w 0x168c2cc8939125e 0x229c2be839b072e 0x24f417588d91216 0xe2a1cdc0a305da)))) (q (q (q (w 0x6ac40a4885868a 0x4cc24b48a7853a 0x19e4174439b8736 0x174c36c86ac9217) (w 0x163c6ac492f8d2a 0xbac17688d9127a 0xbb405149338146 0x24f41cd8d9a9273)) (q (w 0x120440549419272 0x251636d89d49017 0x24ac49c8d591279 0x23621cdc9410736) (w 0xe6e051839b05d6 0xe6c1d689331255 0x1c5e28587168737 0x7d239ec73d0415))) (q (q (w 0x554068492b84b6 0x19cc58741558916 0xfdc22f8ccc8917 0xdb45f749338dc2) (w 0x8fc34e83371273 0x331a4a0c2a7054a 0x19d425584ad07a6 0xd1c05c8aa4940b)) (q (w 0x29f616f8cd705c6 0xf8c1f6843d14cd 0x105c25e83f494cf 0x18043378578951b) (w 0x2ac601d81f4952f 0x1564587c55704b2 0x2fbe19d8862971f 0x20da5ccc45d1731))))))) (q (q (q (q (q (q (w 0x52603c1bb0366 0x29aa605c45908ca 0xbf411f4a6b86d6 0x1ac43568261193f) (w 0x261c0078ca6998f 0x9c37f8a8c994f 0xb2435482cb0d4e 0x219e43382ca951b)) (q (w 0x3336338848719b5 0x12aa66dc113147d 0x4246084ced823a 0x34be3a886fb1823) (w 0x34d614284450c25 0x2fd269cc4290781 0x34926a8ca8b0ece 0x227a6aac1d303ae))) (q (q (w 0x19ac53f4d5985da 0x137c27388af1ab7 0xbb444f83511546 0x1a2445181d703aa) (w 0x354614e8d509ac3 0xe3c03381a70281 0x26e43a28781043a 0xa7454583510eda)) (q (w 0x75c0ea82ed113e 0x1b8c4628d6983a6 0x34c4518d61119a 0xc745248d549ac3) (w 0x8745498d549493 0x74c0ea82ef1136 0x228c033829d1527 0x1b5c46686dd118a)))) (q (q (q (w 0x226a6b6cd6111a2 0x5040d382ef1492 0x23346b6829d1146 0x234436e86d7118a) (w 0x292606988a31ac2 0x1b7c4628d6911a1 0x228c52488b30dd2 0x1e041c54a4981a6)) (q (w 0x17b42cf88ba9ac3 0xee41d788c507d2 0x1afc46684a70dc6 0xd4427389ab1362) (w 0x35b6177889a9ad3 0x1b5c6b7c8cd1aaa 0x290c4518d6911a2 0x20cc3b787b30ed2))) (q (q (w 0x75c0ea82e30ee2 0x22cc3728d6e9ad3 0xb8c3b48a431ad2 0x44c44f88af0f32) (w 0x75408a8117021a 0x4dc07d88a303ae 0x13bc0d98d329ad3 0x1b8c46888b3118a)) (q (w 0x355446686d70dca 0xd3c17287691486 0x21ec0ea82ed113e 0x35b445180fb1ad2) (w 0x12d44574a499492 0xc8c0d58ba49a67 0x35b663c87989ad3 0x35be3a2880f0cf9))))) (q (q (q (q (w 0x18f26b8c1ab0719 0x23cc3cc4d7388e2 0x36260e780b29aef 0x3c3cc4d8f88ee) (w 0x2a2a6cdc9430032 0xa745fa4da58ece 0x19f26e3c5911b6f 0x36946e34d1d9a3a)) (q (w 0x1b9c36d88c511a2 0x296a6d2c1d703aa 0x234443d8dd58a1e 0x1cfc4dc8a8b15fe) (w 0x1e626edc1d703aa 0x377600780150032 0x37860e784770a7d 0x2fd4462829b1072))) (q (q (w 0x376e6d28ddb1b8e 0x7cc3028a0d047d 0x174c2ac863905a6 0x22ec45b84710a8a) (w 0x16442c4858f118a 0x228c6d28ddb0afa 0x65445782ef1192 0xbac44f88bf03a2)) (q (w 0xd1458088d083e7 0x159c68d85eb0bda 0xeb469f88b685a7 0x12d44578b77074a) (w 0x7640e987690f9e 0x2c02302c1f31166 0x1b2506c6010cde 0x17f414d87ef0e2a)))) (q (q (q (w 0x15a41dd822117ea 0x34ca69fc5890ace 0xd3c468887b17f6 0x181468d8a8b068a) (w 0x22cc0eb81d51146 0x227c17788c903e6 0x75469f460585d6 0x7640e980050006)) (q (w 0x297c40987470452 0x4443cc4003900e 0x22bc42189e10236 0xbbc4648005896a) (w 0x75454542299166 0x16f44d44bfb83ae 0x142c488ba9a67 0x1417788c8800b))) (q (q (w 0x2312002c1f31166 0x1b8c45188d11aa2 0x34fe0eb81d50dae 0x202445b87cf0a9d) (w 0x2ddc33e83a5075a 0x34fc46484b5115e 0xbac44f81d903a6 0x1430281f31166)) (q (w 0x7ce63f8566800b 0x22ea302c76b0d75 0x16f46834c7f8c42 0x1b5432d84b29aa3) (w 0x1a2427386b88967 0x376e25a88c89b4b 0x23d46bb4de385de 0x35de45d88b71076)))))) (q (q (q (q (q (w 0x19f42c4858f175a 0x22cc07882ef1192 0x314445d4bad9bc6 0x2314001850f0dc2) (w 0x371c468834510f6 0x1d1c5fd8d1b15fe 0x7545d688130ee2 0xbac44f82ef1192)) (q (w 0x2b1a001cde31166 0x137c28388d10d12 0x1446681d703aa 0xc45782eb113e) (w 0xbbc2c488c8800b 0x146c2594ac79176 0x17ac1dc867110f6 0x234407d8345069e))) (q (q (w 0xb8c68d85670ad2 0x201c3b88a5f17f6 0x22ec563867d1026 0x23240ec81d703aa) (w 0x22bc175889f05de 0x8a611484b38006 0x12cc563c6751b29 0x2eb61148003115e)) (q (w 0x12a408d865f1901 0x22bc25986750956 0x15f411480050006 0x346c4dc88070cfa) (w 0x23245d6887b069e 0xf24175889f05de 0xe00188af0966 0x228a002c4410029)))) (q (q (q (w 0xc7445140038006 0x75c16480031136 0x290c001889b03a6 0xc6aa889a8453) (w 0x6e442d44b39486 0x50436f80eb1166 0x15f40d380670d0a 0xa746db83911526)) (q (w 0xc743338d83118a 0x22da549c0031136 0x2eb61d688c50b16 0x2b144688a9305e1) (w 0x1e0c001889b1146 0x227c17180fb0e82 0x75c0ea82290ed2 0x2fee2c8867c9527))) (q (q (w 0x16242c78d771165 0x371c462867d096a 0x2a4c17688c91146 0x8a611488090e82) (w 0x155a549c4b51165 0x18046704c518836 0x35de56288d09aab 0x1792527c30b149d)) (q (w 0xb226cac42304c6 0x2a2c3b48a431466 0x19b4333889f11a2 0x74c0eb81d50ca2) (w 0x8a446680031136 0x2cb26f1c6851146 0x290c1664de581a6 0x75c0ea8a8b0ed2))))) (q (q (q (q (w 0x3564001889b03a6 0x378c36b88d11492 0x35664518229119a 0x2fd416483811145) (w 0x1dc43a387651a36 0xc44d81d303ae 0x3564176889f0afa 0x26e46c18d769a37)) (q (w 0xb2454a875b118a 0x196c357830b1146 0x227c69f81d703aa 0x16f411488cd05da) (w 0x76468d87d50a9a 0x226c6ac857d03a6 0x153c1d2848f0006 0x7640e98d1b0faa))) (q (q (w 0x22da68dcd590afa 0x346e6ac8d1b0b4a 0x234425a8dd51165 0x226c68d88c9158a) (w 0xb8c083887b0006 0x377269fc1d703aa 0x14e46ef850d0a06 0x228a6acc8bf0a7e)) (q (w 0x1b6c5494d3f9a7e 0x34fc4518ac511a2 0x232411488cd03aa 0x34fe001889b1a36) (w 0x22cc3738bad092d 0x8a4466867d096a 0x12425d6cd1b1192 0xc2c5d68d779bb2)))) (q (q (q (w 0x201c51082c901a6 0x34fc3b489b91486 0x8a446681d303ae 0x376a5d6c0031136) (w 0x10dc29f4d3f9a36 0x216c18d88a29bab 0x226c1858d7701d6 0xd5c1c64ddb8006)) (q (w 0x140445f8d9a9bbb 0x30642c588c49b37 0x366c2ef85d9116e 0xdac5358be10882) (w 0x284c4ea85bd04c2 0x74645f81d10ce6 0x20e260cc1c51ab1 0x69c0d7853f08e6))) (q (q (w 0x234460c887b1bba 0x1f4c3c188a303a2 0x376c16487611486 0x74c0eb8d3f1166) (w 0x346c4648229119a 0x2eb444f80031136 0x16446b78dc683a3 0x233437388a3118a)) (q (w 0x74468d88c90452 0x74668d88c91526 0x334a0a8c2bf02a1 0x166c6aa42298b36) (w 0x34840718d6c90f7 0x1d7c44f885b1472 0x234418e8689150e 0x1ba436e88cd1166)))))))) (q (q (q (q (q (q (q (w 0x74c0eb81d50dc6 0x226c0e888af0902 0x169c5da48b38006 0x22ce0e888af1166) (w 0x228a468c0d30925 0xb4c44f48b39166 0xb4417688bb1492 0x26e452f87610b2e)) (q (w 0x2a5439f8745116e 0x228c14e831b17ea 0x75c0ea869910b6 0xc44d81d903a6) (w 0x120445988c50cd6 0x7662be81d1115e 0x231425987411b6d 0x764466857d1166))) (q (q (w 0x1a6442d41d99146 0x226c0e982d10636 0x74445784810006 0x161c63f88b685a7) (w 0x1d843a28bf515ea 0x228c524829d05a6 0x7540ec8bb505da 0x22bc001889b117e)) (q (w 0x76645988c503a2 0xb4e1d8807907d1 0x12259c1110e0d 0xbe42558a41090e) (w 0x12cc3cc811b16d6 0x15141e4857105a6 0x74445788bf0cea 0x474171889e800b)))) (q (q (q (w 0x22bc0eb81d501f6 0x1445b41d183a2 0x160ec88c90b1e 0xb4e0e784770a79) (w 0x15f42c480051175 0x20e2002c1d91192 0xc6c14d885b0392 0x1dc40e881411146)) (q (w 0x19c16481d5043e 0xb3406987471876 0x232433e88130eca 0xc44d81d703b2) (w 0x29a001c00503a6 0x108c52c40058332 0x66636c8a0c814f 0x2e5a0e8c6e11795))) (q (q (w 0x16045c441d38b02 0x75e2c08c5483ab 0x337a0ecc66f1931 0x19e468b47078cd2) (w 0x20e62c38be48f33 0x205a42dc57f182d 0x100449948178356 0x200637088009137)) (q (w 0x2f3244fc6db179d 0x16b42e848a381e2 0x22be0dc8a908ba3 0x3342459c67117f9) (w 0x90c55948b78366 0x22fe14c8cae9177 0x15d62ba86530af1 0x27e22bcc58317d9))))) (q (q (q (q (w 0x103461f48c58dae 0x16242c7896a9193 0x24ce2a18aba919b 0x1ad41f9865b0aa9) (w 0x6464b45558d62 0x3dc4e78a3c941b 0x29266ca8180947b 0xbd405c8c411549)) (q (w 0x87c16682c904ce 0x1d1c3b28ab905c6 0xc10182af0ee2 0x87c12282c894b3) (w 0xabc3a3876514b2 0x327410f42458406 0x80c2c18c4304de 0x2e437d4a598af2))) (q (q (w 0x153c17180291882 0x290c3e789b9059a 0x28c15787410e7e 0x160c0f5854305ba) (w 0xb32548c0030406 0xabc3b282450042 0xe9a122c2dd0146 0x15340128a93882a)) (q (w 0x88412287d50a9e 0x160c3a887771522 0xabc52c85430406 0xc2bc85af03d6) (w 0x1a4c23f864e94b3 0x1e843ab83a688ff 0x30a2349c4150c9f 0x91c52c869308fe)))) (q (q (q (w 0x1f542a7854d082a 0x322416e80a3048a 0x11410f85790b5e 0x80c2c185690442) (w 0x17f223fc0030a86 0x1fac2d7874d0b86 0x7c416646938006 0x2a4636d8aa08eaf)) (q (w 0x2a962ed82a70c85 0x2ace1668d750a9d 0x159a55dc673185d 0x15e44ae4ae795ce) (w 0x25bc6304b9791f2 0x1a543398664975b 0x176c19c86b49797 0x46c08887a88673))) (q (q (w 0x3e607c8490979b 0x2f3e08082b705c5 0x2f9627784e912b1 0x2f9444484e71131) (w 0x20dc0db885897cb 0x6b40d88834836f 0x16dc30641ad836e 0x2a620d8c66f0af6)) (q (w 0x375429c41b7855e 0x2a663e787f88c1b 0xabc5f6cca90715 0x97c64f4bf586a2) (w 0x286c0be817f0502 0x12c08542818342 0x19f250dc2e105be 0x170c5164bfd93da)))))) (q (q (q (q (q (w 0xc2a7854d082a 0xd8c08382e4982f 0x1a3c27886b89833 0x30be3cd83c09853) (w 0xc27884f71459 0x20943c5838a9877 0x315656f8299187f 0x1252630c6db1575)) (q (w 0x1b8c3424c7f8cbe 0x2c0a64cc66b192f 0xc0a44b038006 0x2d4e0018b528293) (w 0x22a25a7c003169d 0xc5ef48a98006 0x1bc600186f097bf 0x1bfa003c003000d))) (q (q (w 0xc37a46ff8006 0x1bee00186fa8deb 0x1d4a3a8c0030ea1 0xc3a647538006) (w 0x1be600186f88e9b 0x8aa381c0030e05 0xc63e422b8006 0x28b60018a2c98fb)) (q (w 0xa8a63ac00318e9 0xc19742a38006 0x30ae0018c2a865f 0x219a53ec00314f9) (w 0xc54648678006 0xe0018d2e951b 0x24fa64ec66911f9 0xfa264fc0db01ce)))) (q (q (q (w 0x6cc5694ca9875e 0x32be1ab84ef15fa 0x28e44a58d651299 0x19f425a85890afa) (w 0x2652668c1eb03c6 0x16642d1897f0bda 0x25cc6a6865f1536 0x13bc35f81eb19a2)) (q (w 0x1e1452880d306ae 0x1e0c52182c903c6 0x13bc57e81b3071a 0x1e82668ccaf06ae) (w 0x337e22784b70ee6 0x2ee05c80bb031d 0x3640a587270e39 0x16bc0f286f88297))) (q (q (w 0x64c13886bd0d22 0x13bc1ab86bf0366 0x345e33d84b68e4f 0x1c643d084510129) (w 0x345c25380490dea 0x59429887270f6e 0x64c13884330296 0x9c2d789b1031e)) (q (w 0x1ccc0d980bb0f5a 0x1af434886bf17ce 0x1d32024c35709de 0x63e2d7809583ca) (w 0x1f84138c5930445 0x17e4134826d03d6 0x1e84228806d031e 0x1c442d7842d17d2))))) (q (q (q (q (w 0x1e842198190831f 0x63c29884d702ca 0x16bc08286f50dfe 0x1af43488be70d7e) (w 0x6cc05d871d01b2 0x12dc013835709de 0x9c20c7c67b0f6e 0x2542fc826903d6)) (q (w 0x12dc3dd87730eea 0x594298842d19be 0x10402381910296 0x63c37881050096) (w 0x9c33d85af0092 0x2f9c39981b30176 0x13bc35e86910d7e 0x1d0c167839b06ae))) (q (q (w 0xe343c087850f12 0x334465783570366 0x13bc57e81b315a2 0x1bd43f5404786ae) (w 0x7ac4a540498bf6 0x2ee63d8832812b 0x11e0d98357008e 0x24cc2a684150b9d)) (q (w 0x7ca0a5c1eb0a86 0x63e2a185ed0afe 0x1afa138c6f10e21 0x19a44c1443389ce) (w 0x543e444518cce 0x12de4b08019001e 0x31d22c9c6ff07e9 0x173e1c68391068e)))) (q (q (q (w 0x2ae2388c64b0acd 0x48c25646058c0a 0xb3238cc4890cf2 0x9840c0472783d6) (w 0x1f0426e477384c6 0x10ac30e44dd8e96 0x201c4ed85f30d72 0xcfa3a5c80f0fee)) (q (w 0x17ea3bac22d046e 0x28544d047b784d2 0x306a3ddc34f05c2 0x1f062dc85b50b32) (w 0x15c23f0c0fb1085 0x16e42db857300c6 0x26c61018ab88fd7 0x306a63dc6891389))) (q (q (w 0x19f260dc5b90b6a 0x8925b3c68916ce 0x16ec3564caf9ade 0x171c5164cd18b6a) (w 0x80c1b182e499bf 0x45c08e88911202 0x80c1114d1781f6 0x34be0f582d09a37)) (q (w 0xb241ad824d14b1 0x26e452182af1362 0x1f3c2a6873f14be 0x160c2a181eb0e82) (w 0x2cc6598854c9a7f 0x262a6aacd3f043d 0x306c4b74d59896a 0x120433c86649acb))))))) (q (q (q (q (q (q (w 0x35b615c85b90b76 0x30ba6b7c66f0d99 0x1a243524c2f8dfe 0x366e359898e9b2b) (w 0x2ac62ac8ab10aad 0x36de2dc85b50466 0x12426e3c0df073d 0x17c1084dd58caa)) (q (w 0x8cc2ce82aa9bb7 0x6ac4014ddd8472 0xebc6e381409bc7 0x25841f681cf05ce) (w 0x254425a807b08ea 0xaa415582110792 0x37742b987eb0ae2 0x8e446185b70466))) (q (q (w 0xc2c16d42e78b72 0xbc43c580f10716 0x19f41f6881319ce 0xaa42c7847300f6) (w 0x195c14482390466 0x2404337899306a2 0x12d44b089190cee 0x25443e0896f1bba)) (q (w 0xb9e4c582e70cea 0xb9c155859b0e0d 0x16e411c85b70466 0xe3c0d9889085cf) (w 0x41c0d98cba8caf 0x2bf416f47c189ce 0x201c3b88cbb93b6 0xc746cd4dc79026)))) (q (q (q (w 0x366e18585b50b76 0x93466c8cd71459 0x1924322868f081e 0x27145c8862308ae) (w 0x24d42d585850bda 0x26e4173897b0512 0x24641a889db14be 0x263c18e88e69bbb)) (q (w 0x264c28d86d49bcf 0x16ec28386d49bd3 0x366c1c54deb8b6e 0x37be25282e49bdb) (w 0xd3c1a88de91121 0x37a62db85bb068a 0x936124824d0a99 0x37a41a886711325))) (q (q (w 0x35962c08d649bd3 0x36da396c72d0715 0x7ac6aa4df185de 0x239a6aac5830406) (w 0x37c44b78d5505de 0x37c614482e712f6 0x2f7a6f9c07b07d5 0x24026fac2b10566)) (q (w 0x2a2a6f8cdf105da 0x204c3b88203186e 0x224261bc80714be 0xc0c25f84df166e) (w 0x1e6a59bc4810cf2 0x129421783bf0dfe 0x1aec0208023056e 0x2a2c61b821f05ca))))) (q (q (q (q (w 0x80c1a88d931a36 0x204c3a387710d12 0x162433e880713b6 0x2d1c65a839c894b) (w 0xba203bc3e300ee 0x1c64160850906fa 0x19e411e82390246 0xf2c1d7877e86fb)) (q (w 0xf2c1be877f157e 0x240435b88c300ee 0x18e4373898f094a 0x16dc2da82a908ee) (w 0x258411c82330556 0xb9c4bd8df11316 0xdf649a82891232 0xb9c20083d51be5))) (q (q (w 0x24cc17588e68e33 0x1d541d28c1b12de 0x24041be871900e2 0x19f440487cf094a) (w 0x11dc31c86e7131e 0x24d42da85b712c2 0x8cc15582a90512 0xb9c4bd85890472)) (q (w 0xdf648c8df11316 0x262c252c4b512a1 0x242a38cc37d1be2 0x1d561a28bb715c6) (w 0x69c0df838f10e2 0x242e09489190512 0xa240dc8755071d 0xf2c3bf47559232)))) (q (q (q (w 0x29dc06d80e700ee 0x4a4485875510e2 0x204c61b878b1202 0xb9c4bd85891186) (w 0xdf448c8df11316 0x8cc15582a908ea 0x37ca03bc7190472 0x2a7c44880770772)) (q (w 0x11d433e88130f16 0x8cc15582a90512 0xb9c4bd85890472 0xdf448c8df11316) (w 0xdf60f5896e80ef 0x1c6617588e71b6e 0xa241a283730cad 0x47429046579232))) (q (q (w 0x1d562028401022a 0x16dc23b86e10c71 0x3a453b4abf8b6a 0x6e447380fb10e2) (w 0xe3c55c82e5034e 0x3a648c82891bd2 0x1292138c27100d9 0x1c6448040e981d2)) (q (w 0x1e2c144821f01d2 0x19f440987470ee2 0x2584173897b0b12 0xaac03b8993157e) (w 0x2b8e11c82330552 0xbac1568d2511cd 0x1b543aa871905d2 0x80c48086730cae)))))) (q (q (q (q (q (w 0x263c3c5876515c6 0x18e433e86d91026 0x16dc2dd858908ea 0xb9c4bd89190b6a) (w 0x1dc4c98abf12c2 0x8e411982a90556 0x1c64669898a8e33 0x8cc15580771326)) (q (w 0x19c425240778472 0x240410180e88e33 0x1dc438c86cd0cae 0x262c33e88130f16) (w 0xaa4155861716ba 0x8e42db85bb0466 0x1dc2be82e712f6 0x195e31a82aa81d3))) (q (q (w 0x1dc11c823301d2 0x1c6628786d481d3 0x195a3aac3451122 0x195e03b82390466) (w 0x143c480834f1121 0xd1436686d10ce6 0xaaa55fc5b70b76 0x8e411982a91bc2)) (q (w 0x3a607489610cae 0x8cc155861716b9 0x12aa32bc0770472 0x371c33e4ae3822e) (w 0x137c1018dc6968f 0x261c31a86370a7a 0x2a7c6ee81a712c2 0x1e2c3fb8d45071e)))) (q (q (q (w 0xa244098807101e 0xd44173897b00ee 0x195c4c580e91326 0x1dc2be867d1232) (w 0x19f229ec6571316 0x195c4c58c1b8afa 0x318c6e34d2580ee 0x45c1018d25186e)) (q (w 0x15f41a8853d1122 0x2464173897b00ee 0x379a29ec0e91326 0x16d42dd82eb0d5e) (w 0x18d429e89010616 0x1dc11c82330556 0x1e2c48c82890716 0xc745b44c639026))) (q (q (w 0x2da62da85bb0616 0x2da416580d314ed 0xba415682b911ce 0xd5c44881291216) (w 0xaac31a8c63068a 0x15f411c82330552 0x246432b898b00ee 0x240433c80e91326)) (q (w 0x204c3b2878b0a7a 0x262c03b857d0cfa 0xd5c1c542b98cae 0x45429ec8911b36) (w 0x19f4409878b0512 0x195c4c580770afa 0x242e07489931232 0x68c43880a91469))))) (q (q (q (q (w 0x10044b0851f0372 0x3a448c82b9080a 0xd1429f8891034e 0xe440d3838b06ae) (w 0x15f433e88130f16 0x195c4c5828900ee 0xaa407489931232 0x18d431b890b16d2)) (q (w 0xbac47382390466 0x8cc155891900ee 0xcfc35940a98472 0x1dc46f7463781d6) (w 0x204c61b8dc71217 0x19f4631c20306a2 0x15f405489011a4b 0x262c173897b00ee))) (q (q (w 0x3a44c989190cae 0x14fa03bc2b912a2 0x2a625a8961039e 0x3a611c82330555) (w 0x18d4054879912a1 0xaa40748475196a 0x85403182130466 0x2a603b82e70472)) (q (w 0x141c6f5830306ed 0x350c338823d0472 0x84c031879881d3 0x18c6df42b9842a) (w 0x36fe26481d28caf 0x17f46eec7530fdd 0x2a4176898a9bcf 0xb9c03b82390426)))) (q (q (w 0x2a6336868480ef 0x84e56087d71711 0x19a42b987eb0421 0x26e414e8d6085cf) (w 0x16ec356898e8faf 0x298452c47eb8b6a 0xb9a530c1eb1a32 0xb9e2dc82390b6e)) (q (w 0x24b4193831514c1 0x36dc4b78a618b7e 0x25ec1778ac191ce 0x18ec4c387eb05ce) (w 0x24042da85b700ee 0xa98152 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,421967749017640905964235237204143015870468),(2,122607224676495),(3,1805979735667294212),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(21,126033025614159698469126149),(35,4685909879624235917343),(36,2271904729128194831414527776571396),(39,1468220762757849127),(41,9408956502805039865976),(59,1925297),(64,33852911673054519103692804),(74,1026938368556441637),(76,38884340957047103400135936313234882695),(77,62870636662092569238446216),(81,1491011),(83,138554573168781),(84,140754200387816),(88,72845418376549429549342860),(93,1724914395572043808),(96,129660319644891343849947155),(98,1876149),(100,9224480046619869487251),(102,100067639189659),(103,15369650313),(112,968373436358566035),(116,140203504967895),(124,945865335302799494),(150,7896021713497137275014),(164,2150128559605231334346751075393563),(165,7383678546518012172229535873802284),(166,1270082716897075218),(168,75564874335441879613825181),(170,8080475631340185878675),(172,16644489269),(173,1876183),(186,1866130252360779871084523250941964),(199,38387564200851427920691238),(202,1761461),(204,1148557009375518910),(207,557139212270719285252192338054),(214,711654512695975969),(216,631419243840446821342454792354),(219,38388006895667805359087654),(232,140203907621071),(233,13208413748962578186278),(234,13208413752811003355174),(235,13208413748962577801223),(236,1148554810352263390),(249,314470019275912684102266372134),(250,98967590576260),(251,125355869642884),(252,125356406513796),(260,11437445226701466550279),(261,10847144912193109417990),(264,100067236438150),(265,33249297426095924404682790),(266,126455515504774),(276,140204444623079),(277,1806001728584532012),(290,71951726636971403119211591078567510025),(294,13134550210374361653293),(295,128452353101016640017170444),(312,2435051291319650533380),(313,128452426897000134244352014),(314,1108007568822427798),(320,4746633541599332956700443394883732),(337,277330607695589446404865884176),(348,126458267025575),(353,837769598330101906),(359,3514721),(361,1153054010859307153),(380,127008023134358),(381,130870721258093759498174490),(385,14899929271),(386,27649843304),(387,11363487112521276694548),(388,9445872513900143747260),(406,117268165960611931365933084),(407,307041168527758110209454997532),(410,9335106447525364908189),(411,8633927506343123763357),(412,1153060609002479789),(430,14093884496543291498527),(437,9408893424920318804130),(444,628940642055360348704992313486),(445,139650796011678),(446,129207917518885),(447,314474553079809160784839688240),(457,8560320698773868544132),(458,8560320690527531335812),(460,15369650309),(461,67),(462,887298196832829572),(463,896305396087570564),(464,950348591616016516),(465,5132058759699407531524040141357188),(467,178125984538628),(479,1468220762757849094),(480,1468229558850871302),(490,1035945575865442438),(503,1513271053555212304),(504,17114521807),(505,9445872479811256221844),(506,15053020595190753755202),(510,932334193106534532),(513,986377388634980484),(515,119860593524899),(537,14093884489946423287870),(552,136905774579814),(555,1720444884026376251),(575,7261835529744121302002566739296260),(581,9408965508355497320607),(594,129206978551905),(597,122060220711062),(600,123709488226454),(601,15503909011),(603,1008926177124515936),(607,1108009217821393055),(608,130568489947322884614144026),(612,24093073512),(613,1212563),(622,262472305979671133941301526556),(625,122408425186410819356295234),(633,122407650373614628820762655),(670,96722736250523541941166128),(675,15436906723),(682,9445872502351714492564),(694,72845344589573134576918664),(695,77380144848956314797605031),(698,1071984270166769830),(700,1612349146651205687),(713,262470492037476332790507159556),(742,13429734148748914294828),(743,122113314174702019414515744),(744,307042076661112988414421516332),(754,1080994217999302828),(755,1135039063399170220),(756,1135037413527748780),(765,13503521126143398363182),(766,13503584177088541343790),(767,13503584176538181550126),(770,38387896273748508990152742),(774,140752589545632),(777,1080995317645164718),(778,1144046262788145326),(784,9187532518029124100278),(795,76473782525613928797798549),(807,32039854985043497856811012),(811,1108003719927357575),(841,980486596373007170792585642030),(844,1720477),(846,1148555905367113890),(848,881451091441421184915596673085),(869,127558718456006),(872,1153061708313116862),(873,14093884498192089202719),(888,1751936540138848260),(889,1873533183140954144),(890,1787965337157812228),(891,1860020734655873062),(892,1751958533056086060),(893,1823994134176776196),(894,3318039),(895,1842008532686258180),(896,7748447747163028619411),(897,1769972931565568044),(898,15385147558008749203476),(899,1121527164670107874),(900,24764162152),(901,3514653),(902,11843318661460032880688),(903,1396198901304148006),(904,13208364209916566986790),(905,3318025),(906,3350793),(907,77380661434359820882550991),(908,77078245480485829981225119),(909,124826092160020613624643610),(911,3252503),(913,139647976980532),(914,3350807),(915,1387164214124494868),(916,3318043),(917,3416349),(918,1391648023146627120),(919,131951395471412),(920,3547421),(921,3383583),(923,3514655),(924,15369691284),(926,14647174191377277050886),(929,3449129),(930,3481897),(931,3547433),(932,126035017979635242799349786),(933,113945944521174806136946767),(934,1783483730447679532),(935,14942340130748496445506),(936,1819512527466643500),(937,1842030525603495980),(938,631424986976139924706102337566),(939,11363649242107861958661),(940,15503966423),(942,63475173286816934754680979),(943,37783433305389451108974621),(946,3547445),(947,2548009),(949,3137847),(952,3547447),(953,1067448230181314708),(954,103915929854108),(955,3318085),(956,208915598762076),(957,887303695062114436),(959,129202415255684),(965,3547457),(966,3318087),(967,2535581006945598197911548173189152),(968,3318097),(969,3318105),(972,118210789040263),(974,1026900988382969956),(975,13540387581146570522690),(976,14610298737421724516418),(977,80273342496832),(978,1134987379439861884),(980,1143994578694602878),(981,4464607518978239905862),(982,3383639),(984,3449175),(985,3514711),(986,9187532518028922773686),(987,13503521126143398363185),(988,1080944183911415920),(989,19647258425752038611853334),(990,963850593599782998),(991,819735405523927094),(992,38386973832963681350451231),(993,1035908187637710950),(995,36573843402994765661601821),(996,1008886589873487968),(999,3416421),(1000,3449189),(1001,3481957),(1003,1400681610881777724),(1005,3449191),(1006,3481959),(1008,15503908887),(1009,810728206269186100),(1014,657604719426961424),(1018,3088753),(1019,3481969),(1020,107605761626497342771732500),(1023,1860053722890649650),(1024,9408979020803848028308),(1025,38387859353240412604334111),(1026,100615448461376),(1029,140202833797270),(1030,140752589160543),(1034,4464580475937112850464),(1035,26296534901074886576562205),(1037,7748434239113395355795),(1038,13134568226422339960885),(1043,3137893),(1044,15385052987364913676341),(1048,1044962121103302792),(1052,13208440776058035019831),(1053,132506655137927),(1057,15503909014),(1058,10872848518),(1069,13208440776058035019846),(1070,1134992872366907445),(1074,127558718357684),(1075,51177427936563469212387987540404125700),(1085,1148554810352263394),(1090,1441256888481579056),(1091,83021986971678),(1101,77078319244940828349309135),(1103,9408979020254294057170),(1105,99516675047556),(1107,36574175475913290294747165),(1108,6247244621162532862840330510303238),(1110,132506520920200),(1111,4612235510912603635741),(1113,633902378470248625024578281678),(1115,4685968444011913281567),(1117,114861087508177387602190381),(1119,4612194975767178092576),(1122,140204713124028),(1124,114861087508177387602452557),(1126,126459139006569),(1128,14094467093),(1133,1117012568181407864),(1145,1876115),(1146,132506520920197),(1157,130869725246509817381969958),(1158,887309742778802308),(1170,1116993323036344440),(1172,881506399244266231986502672420),(1173,98967120617604),(1174,563012082606768181),(1175,140204713058533),(1176,11437373174605322534943),(1177,13134550211474074665013),(1179,8560329705973257527462),(1180,77078245219249011094184093),(1181,4686035992508094652447),(1183,1116972980930379896),(1184,5172611206758950477435745191829649),(1185,9408893443614701092999),(1186,140204713017569),(1187,1153060609606918317),(1232,11806208974138932191261),(1233,123153423196224),(1234,123159664599104),(1235,1008923976489967670),(1236,139105000063037),(1237,1720444885033271358),(1238,14093884498192089145375),(1239,6383316631413488566420),(1240,1396172513494884405),(1241,3023205),(1242,1148536116574019782),(1243,886458763716739087168616841238),(1244,3383607),(1245,14093884498192760234015),(1246,3416445),(1247,1396149973036711983),(1248,3456788386828252150479121184780894575161032708),(1249,131401304367238),(1250,14093884496544566927422),(1251,1153061708313116883),(1252,65892360838755939798630540),(1253,1396183508611162134),(1254,8302039248048467902494),(1255,2056340),(1256,140754468831380),(1257,11437373172956055117855),(1258,140754603188460),(1259,1148539965200285846),(1260,140202162667679),(1261,3383679),(1262,3137917),(1263,1143997327339405366),(1264,14429888645),(1265,3121521),(1266,981885336094474395),(1267,140204713124076),(1268,1157562001754161216),(1269,13208364209916567396422),(1270,3137913),(1271,1720501),(1272,3121473),(1273,1157565308677881920),(1274,1157562001888608320),(1275,140753663434974),(1276,140754603188412),(1277,1148557008301367469),(1278,140204713124072),(1279,140204713124071),(1280,1157494381789249600),(1281,2548021),(1282,8523395679379461947524),(1283,11806353092076257116189),(1284,1720525),(1285,1148557009912430780),(1286,8634058124478226407589),(1287,14093884496543291547703),(1288,3137857),(1289,140204712927420),(1290,2629943),(1291,9999646748),(1292,1679508),(1293,767606847874518221259964399634),(1294,14020088513049064480837),(1295,140753663434912),(1296,1387138925356941332),(1297,136905774579798),(1298,314474553079800153585719427120),(1299,1148536115768320150),(1300,136349442048052),(1301,1153060609002873020),(1302,262470492037476332793191841836),(1303,34155880939183128199823380),(1304,968383332164452484),(1305,140754468945981),(1306,87971467542664),(1307,4464580473187998277652),(1308,1761428),(1309,9445872513900076630220),(1310,140754468380829),(1311,716158662482231432),(1312,127557107761288),(1313,3416373),(1314,1108003719927218311),(1315,38388006850631808615448607),(1316,72544293960492768682025108),(1317,88521222914112),(1318,88521222914078),(1319,140754467790909),(1320,3449209),(1321,3088705),(1322,21542936680),(1323,36574175475913290428973073),(1324,108202661339683947196882988),(1325,140752589668511),(1326,1013396237888684168),(1327,3383655),(1328,4612194981816908046389),(1329,1720444882952871998),(1330,13171443699621292458022),(1331,8818588628804915822788),(1332,1153061707440586911),(1333,633902378470239620021729198242),(1334,1126021967331434643),(1335,19647332235249081842450464),(1336,3121529),(1337,37783433282875301464145940),(1338,75264709141079201391853767),(1339,87970997764241),(1340,1441240395807162416),(1341,106389051217826614903808017),(1342,3456759802610970310560007358970267057571020804),(1343,135254830145686),(1344,314474552304843223513463930918),(1345,9408947493956518133919),(1346,14020088513049399885857),(1347,314474552489310664250559447078),(1348,16710549556),(1349,11437553318590417354790),(1350,34714098371530974360876913147404806476809793323014),(1351,38385793119740276106379296),(1352,9408979023553500029150),(1353,178128199131140),(1354,34155880939183128199970854),(1355,9408924972660920205478),(1356,126041880375620437686001684),(1357,127558718603428),(1358,2271904730338006202848682145497134),(1359,11806488217657465503775),(1360,9445881522749001547998),(1361,38387896201690914952200230),(1362,77380587593332631719485585),(1363,623994323983129723818510745796),(1364,9335106447525834768546),(1365,1724948484660625468),(1366,623994323983129723818510745733),(1367,1387141674270367780),(1368,8707908163813707776172),(1369,257522057164172478927826354196),(1370,9224371956382669463709),(1371,9335097462319832735940),(1372,1396149973036736550),(1373,9445881522747390484639),(1374,9224480046622017282231),(1375,9445881512851986194495),(1376,71032952002326325233508407),(1377,10920981453922841788454),(1378,11437553318590417379366),(1379,127008694263967),(1380,15237582613718174720022),(1381,1711437685778513980),(1382,38388006895662307465281567),(1383,8855464076159572877366),(1384,19647332235247982129479712),(1385,19647332235247982129446932),(1386,9445818464106941382829),(1387,5192920853161189796119410466488524),(1388,100067437764742),(1389,37783433354935644885319712),(1390,37783433377477282723438624),(1391,14020088513050473668653),(1392,1135039063399170237),(1393,122060220711071),(1394,1950092727203282982),(1395,886458763938104537795170590758),(1396,940942028867007175288410374204),(1397,1445724207111176252),(1398,9482747975546707083364),(1399,1157565308677881968),(1400,1157562001888608368),(1401,1148538315596882077),(1402,10920981453923647135782),(1403,10957834409676634619940),(1404,846776246755033139),(1405,9335097462319832473764),(1406,1720444882952634419),(1407,11437373174605322436639),(1408,9445881522749001547966),(1409,63473212966840620113051787592276123692),(1410,1396146124611698710),(1411,1720341),(1412,127552476291141),(1413,1044961022799282309),(1414,38388006873149807557795872),(1415,71335183677961894706446501),(1416,6936696435076882399379),(1417,1711436584052031539),(1418,15790975927630359339028),(1419,824246153520529555),(1420,1387176309222187028),(1421,14020088513050473963580),(1422,1134986279256596529),(1423,11437274089915827929119),(1424,14020088513050473963612),(1425,1135011022027194523),(1426,1441187618913255441),(1427,19647332212727234408218646),(1428,140754200355045),(1429,1013428127618302111),(1430,1212485),(1431,13134748372606659633250),(1432,32644834507279760959520804),(1433,14430011540),(1434,3137895),(1435,945857222707936097189965545537),(1436,14093884496542821785631),(1437,1153060608935755924),(1438,11437553330685045284895),(1439,9445818464106941358256),(1440,14093884496544566927454),(1441,1121523316177813670),(1442,1607853794636169276),(1443,38387859353256356462649382),(1444,135254360244374),(1445,1144046262788087982),(1446,6936754985170774499476),(1447,314470321470415540720478142508),(1448,279807698323500495343442067494),(1449,21104030014092485154287791127778484272),(1450,38388006967746293204910118),(1451,12617996332615759978518),(1452,13208422760010325221446),(1453,140752589529248),(1454,136904970150000),(1455,1153060609605869629),(1456,9445818456959444705440),(1457,9372081014208897974367),(1458,9933234309),(1459,4686036011203080978492),(1460,1153050701585686581),(1461,9076843046387410083975),(1462,7010483411371250794591),(1463,14094467253),(1464,309521886228293921513503588400),(1465,9445881518900173889726),(1466,8781690634858913120422),(1467,14430011573),(1468,1067447680156934276),(1469,9408911461862038323366),(1470,1013430327111630998),(1471,131956697145449),(1472,8855256897381701705751),(1473,1153045214563803169),(1474,13577312605488242360385),(1475,38387453479834795660148768),(1476,13208364209916567396390),(1477,1044962121102721159),(1478,963870386419851397),(1479,8707908163813707849908),(1480,111225861386506744800010288),(1481,131951059542065),(1482,6936718953624775065733),(1483,108207347366689597001867360),(1484,8781650092015765151889),(1485,1135039057157390385),(1486,1085494518890414216),(1487,6494006103054195196039),(1488,9076870068535266418886),(1489,9445872513899606876357),(1490,4464580475937247166496),(1491,14093884498192089227295),(1492,9297978754048064987190),(1493,1876116),(1494,1026940575633997924),(1495,9297978755151536250903),(1496,9445872506202756776100),(1497,15302172813),(1498,140754200363223),(1499,36573843258872980180303901),(1500,38387859353240413409640479),(1501,8855473082259450224692),(1502,1144014365272825887),(1503,11437373174605322559519),(1504,767595366621231942009599991839),(1505,36573843258876828940754973),(1506,8855464075059792781364),(1507,8855464076159304409142),(1508,810733703222796349),(1509,9408979012556504359090),(1510,1144032512986611838),(1511,1396163716931960851),(1512,824257697989820468),(1513,13909353997715502661680),(1514,126035128867289459990429732),(1515,210015244607582),(1516,14094073925),(1517,1071983720075550886),(1518,1080994217999302821),(1519,262474420603587145679784525828),(1520,9445881522749001416894),(1521,1333157305902301220),(1522,1144031963700273247),(1523,1720444883154198590),(1524,123314603042287727034376258),(1525,139104060145843),(1526,19647332235249081641205782),(1527,1139514621720789020),(1528,1441214007528095776),(1529,1657386792460812336),(1530,38385793119740276307787798),(1531,1396149973036482579),(1532,136354743591017),(1533,25233924209),(1534,25703686248),(1535,140754468438203),(1536,9408947481311798935711),(1537,13208337187768711561271),(1538,13208337187768912887863),(1539,711647912471830561),(1540,14094344349),(1541,1053966022494265479),(1542,119860593524800),(1543,1396183508611162150),(1544,1396163716932059143),(1545,1144034165945630846),(1546,7674638256169058181253),(1547,3969686470582679748221268326546125840978395172),(1548,11437553330685045162015),(1549,25234841721),(1550,208924121587772),(1551,968373987589931036),(1552,1711436584052072507),(1553,1711436584052023325),(1554,1720444884831576111),(1555,307042983687519092713074475052),(1556,1720444884026613847),(1557,342311506240749574),(1558,9408979023553701462238),(1559,30830486412040401280090116),(1560,122060220588191),(1561,1603340298196131876),(1562,9408979020803647135934),(1563,113945944440104512735682615),(1564,11437229051170506792998),(1565,2576128491667288936085707345477676),(1566,114859759342597481028755488),(1567,1715907196317302832),(1568,13208337187768711176199),(1569,13208337187768912715823),(1570,4464598511778850947140),(1571,178126320082948),(1572,77380661380308928101482672),(1573,13134568226422474448964),(1574,1720444882952659003),(1575,13134568226422339960883),(1576,8560320698774741164228),(1577,1071984270166999255),(1578,37783433377453643022172205),(1579,140754468946029),(1580,14020088513049668231213),(1581,11806488233050628382752),(1582,108312969494662),(1583,10920940886889431367685),(1584,9408979012007553851551),(1585,113945944440104513876533303),(1586,13134824933800324931652),(1587,1148557009375109293),(1588,140204713058492),(1589,9076653868811560337447),(1590,70730204196258027511496836),(1591,2271899778577775274351287710793772),(1592,15053047628335000698926),(1593,13134550210374361710597),(1594,1819512527936503857),(1595,981902380337037398),(1596,118211594346631),(1597,14093884498193834369086),(1598,519972560299795235629690440237428496515116),(1599,15235317908),(1600,74357498236005667501949062),(1601,3800484181233130405896),(1602,2056388),(1603,1860056473280430142),(1604,1612345298226110519),(1605,14094540948),(1606,1720506457818873950),(1607,122060219670551),(1608,1085494518219407496),(1609,1117025213370474616),(1610,1013424279260496031),(1611,1139547611433148648),(1612,1139547611097530583),(1613,2941239),(1614,1121532109115932726),(1615,1116979029250982008),(1616,1004420928095117376),(1617,609136625549340423124380074134),(1618,9076838533990616055943),(1619,1080983771162443888),(1620,127556637491333),(1621,1711436585126035547),(1622,37782916774043986845630496),(1623,544992732737994760),(1624,127008492937366),(1625,1044949476047986823),(1626,1085495066833854599),(1627,72544109475047531231707272),(1628,72544109475056877080543368),(1629,124833028428544996094173222),(1630,31132238211059700178616342),(1631,115461875736723),(1632,10920940922625841299492),(1633,13245334237813953413158),(1634,70622499260159227230391534353090650210),(1635,77380587633866126736605346),(1636,1720444885033402462),(1637,52292129844532700460974216),(1638,140202431144134),(1639,1153061709319905485),(1640,17181941995),(1641,140204444623080),(1642,1144046262788169902),(1643,11437445232199360462895),(1644,13208337187768711651407),(1645,716158662347915399),(1646,9408947495606859612358),(1647,20771479616327491572077834781940203566),(1648,9408961004756541432034),(1649,14020088513050138124341),(1650,206716307038309),(1651,13221855397),(1652,4219246330294658346999938901147780),(1653,1153045213557817503),(1654,122060220711095),(1655,13245334269700461748262),(1656,14130768977492731273276),(1657,1720497661725851710),(1658,1139548160853377249),(1659,1153060609606951141),(1660,1044961022799061125),(1661,1108007568553951415),(1662,111225344855152483302244369),(1663,950348591616041092),(1664,14093884491596093440062),(1665,115457101755155197662339103),(1666,62870636653085369849487496),(1667,1062977070912282788),(1668,1121526065091354820),(1669,11544076436),(1670,136905171460325),(1671,1761476),(1672,1148557009912316094),(1673,1876178),(1674,1616862093402554430),(1675,11438039789819988533351),(1677,10920940922625841299464),(1678,20871848040),(1679,9224480049372071608498),(1680,1720453),(1681,563012082606809141),(1682,38387859353261305942777911),(1683,140752589668501),(1684,9445881516150320775343),(1685,133),(1686,1286277),(1687,1387164214594281492),(1688,123709957603473),(1689,139104999022653),(1690,131957436235919),(1691,76775091584784699926102177),(1692,1468229559052197894),(1693,9076870068535266394319),(1694,1148545463832297679),(1695,10957937993567776989237),(1696,9445881521099398504670),(1697,17114521759),(1698,11806488200064943972400),(1699,87970997764229),(1700,9445881516150522241214),(1701,1148541614736162970),(1702,15369650324),(1703,1040449725517054102),(1704,1044962122512236653),(1705,27918278760),(1706,4685936921012873895984),(1707,4464580495730872451108),(1708,136355213221975),(1709,136904097587350),(1710,1013431975908991133),(1711,77078097838972647616594086),(1713,9445881516149314142367),(1714,1058473463901921383),(1715,129757943210148),(1716,37783396443433098956496925),(1717,1153061706366836926),(1718,129207046168757),(1719,9445881521099197178046),(1720,11806208975238779363357),(1721,8892402629997261234352),(1722,2924853),(1723,140754468438164),(1724,1108003719927685270),(1725,87421241950353),(1726,1387164214594281522),(1727,1445711009750097970),(1728,11437553318590417354774),(1729,17114800369),(1730,17181909223),(1731,1607818055877279780),(1732,8301971678658546483336),(1733,19647332235249081641074710),(1734,1441187619047473169),(1735,8892344050210917433480),(1736,1121523315238346888),(1737,14093884498192558989367),(1738,1711437685778645084),(1739,140204444549345),(1740,11437553318590417379350),(1741,129196978839605),(1742,140754200477925),(1743,140753663434911),(1744,140754200436967),(1745,115457101809195093984813111),(1746,14093884498193632993367),(1747,135254830145734),(1748,1108007568553951367),(1749,1080994217999245484),(1750,11806353092075787255839),(1751,136904097587335),(1752,16711868551),(1753,1761485),(1754,87970997764231),(1755,129208187396276),(1756,1121531563320606945),(1757,1121528813937500375),(1758,9335137996365948010660),(1759,4464580496830585421862),(1760,1153045214564442269),(1761,279807698323500494243930701892),(1762,1153058410315178213),(1763,13909417040410885677094),(1764,8744788127965018103940),(1765,586853704768434610782174871684),(1766,140752588628049),(1767,9445872513349582479508),(1768,1387141674270367764),(1769,1400686560898859058),(1770,2023572),(1771,1761437),(1772,140754468626620),(1773,100067236438167),(1774,1652879341253935148),(1775,140754468610253),(1776,140753663434897),(1777,38387859353240412604325917),(1778,565269),(1779,311994743918519647700338982956),(1780,1058464114294644791),(1782,11806974588824834187312),(1785,127557309087889),(1786,262474420603564631530274086916)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2742718,get4 s2742718 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2742718 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25ba173c6890d4d 0x36dc473829d1aaa 0x246417682ef1202 0x1b8c4c386d71326) (w 0x16dc054870712f6 0xebc46847eb8b72 0x6dc36e899291a3 0x239c5608203130e)) (q (w 0x25ec17682ef1202 0x2a42dc85b70e0e 0x2b063f5898f1232 0x20cc68cc7711361) (w 0x261a6b0c35118f6 0xc7405486e9125a 0x2b044b082ef11ce 0x2a648c87eb131e))) (q (q (w 0xbbc0548db712dd 0x1fae2678b4e8153 0x159a560c1e305a1 0x1f446624b4f842e) (w 0x206440f882114be 0x2d740544cc58a86 0x187c1c089c496bb 0x26f43f8882f1636)) (q (w 0x16fc3ec8a5f0fba 0x28b21c0c6890bda 0xe2a6dbc5c30b82 0x280c1644deb8616) (w 0x165c6be896e9bdf 0x26e452189b112f6 0x37c61c587810f06 0x239c14e8b69055e)))) (q (q (q (w 0x246417682ef1202 0x264c366834516ba 0x1a0434185b70b76 0x30fc58d46818152) (w 0x31ec508838a96bb 0x26c40f58dee9bef 0x166c2d0897b12de 0x1a0c5b4868106a2)) (q (w 0x239c15789190152 0x37be176890105de 0x37bc4c3829d1be1 0x239c1a88b69055e) (w 0xbb417789191202 0x2a605486830d02 0x2542340c1e30ab9 0xdc0fa4b699ada))) (q (q (w 0x37c615a82de9bdf 0x13ae27585f70d71 0x206a35cc6f90fc9 0x47e24282c1023e) (w 0x206e10283bd03a5 0x1bd26fcc34b08ad 0xe2a6fdc74d0402 0x16d44a24dfd853a)) (q (w 0x1c661b987189bff 0x380634584bd0d49 0x19cc2db85bb0e31 0x380e3448b408e33) (w 0x1992702cbfd1355 0x29fc07d82e1055a 0x381e2dc85bb0902 0x382619082990715))))) (q (q (q (q (w 0x382e2dc85b50ab9 0x1714352840d0c39 0x203c3fb8809137a 0x381c33a897a8d4b) (w 0xd541a587509c0f 0x2d665ac89c49c1b 0x16d42dd89a90715 0x24644c7878b053a)) (q (w 0x262c409867c9c1f 0x24041a88e0f0152 0x3342707c91905d6 0x383c4c38cd18dce) (w 0x1bac29c4e0f931e 0x2a434f86b70c2e 0x1ec0524e1189be 0x8e4078814100a2))) (q (q (w 0x71411c83790802 0x80400e804880a3 0xb943bf82b703fa 0x3ec086811305c2) (w 0x1adc49a8c6300a2 0x10c426f88130ee2 0x71470886890d76 0x276c6c989ad1122)) (q (w 0x2a44c5867d100e 0x2464175890106a2 0x30dc70340499c1e 0x137c25583b906a2) (w 0x1244a889191b26 0x201c4ed82eb1202 0x262c33e88130ee2 0x3152028ce0f0152)))) (q (q (q (w 0x1fbc3a685fb0642 0x345c10086ff0dea 0xad434489350b56 0xb9413682e1056e) (w 0x1dfc00e835101f6 0x1dc4028811b0222 0x1aec6c984311026 0x2464175890106a2)) (q (w 0x19f440389db0d12 0x2544054898b1c1e 0x3240a040498092 0xba40fd822300ce) (w 0xb0414e85b90b76 0x7a40f28bde80a3 0x24d42d582250446 0x32606f8140814b))) (q (q (w 0x19dc4bd80a500ce 0xa7447380b700a2 0x34bc4b740519232 0xe44388e0b0636) (w 0xde606980e7006e 0xc41128e0b06f9 0xde40a08067005e 0x239c14e80510efe)) (q (w 0x204c3b287471232 0x16ec119863680a3 0x258402485b5047a 0xd2c0288db5131e) (w 0x263c6688987068a 0x124054898b0cfa 0xa746f6891912c2 0x204c3c58cd1130e)))))) (q (q (q (q (q (w 0x12447389190cfa 0x263c054898b12c2 0xde6668898e80a3 0x14408a829d0a79) (w 0x239c33e88130f16 0x261c054898b0092 0x1464b0891906f2 0x224442782a11005)) (q (w 0x262c0d381c5039e 0x144178437d8152 0x24641bc898706fa 0x14605489610092) (w 0xba21bcc08b0301 0x2940fd897b0cee 0xe2c1a2834b0446 0x19f440987470f16))) (q (q (w 0x213a052c0a91316 0x19c052829b1af6 0x2dc16080df0282 0x71408a831d0efe) (w 0x201c4ed8ba71122 0x262c02488e70cfa 0x79445440a58152 0xdf649a85ab05a2)) (q (w 0x504438806f06f1 0xd541be80d302ce 0xfec11983910716 0x1bc0a04379807e) (w 0xa6c454884f01a6 0xfc1bc8293184a 0x1e2c49a85ab014a 0x2b2c34488130eca)))) (q (q (q (w 0x45440489bd063a 0x276c5d38891038a 0x124473867d100e 0x351a052c0a91316) (w 0x71408a80a501de 0x201c4ed8ba71122 0x2464054898b0cfa 0x8f4028869f0682)) (q (w 0x2964b080490466 0x276c0528b3712a1 0x258433e8689100e 0x14448c80a91316) (w 0x12f40b384dc814b 0x28dc35d838d0862 0x29448083511b26 0xc743538acb082e))) (q (q (w 0x26f44ed80510d12 0x204c40488070f16 0x24d42d589190cfa 0x262c4b0804911ce) (w 0x11dc2b740498152 0xa6c4c3884f0dc2 0x1541118215053a 0x1dc2da823900ce)) (q (w 0x6d452b405183f6 0x6c41ee8572814b 0x213c14d8d1b12f6 0x230c2db823300f6) (w 0x375403385b9047a 0x204c3a380f100a2 0x2a44c589190cfa 0x2682028c2eb1202))))) (q (q (q (q (w 0x72c44888710646 0x1440a04379838a 0xbac480837901e2 0x262c33e88130f16) (w 0x24646ff898f0152 0x15cc1ec849680a3 0xde62dc85b70af6 0x80c57f875505c9)) (q (w 0x16dc2dd837912f6 0x1446ed8dd501f6 0x204c3b880f10472 0x2a44c589190cfa) (w 0x1244c982eb1202 0x11dc31f405192c2 0xa6c4c3884f0dc2 0x1dc2da85b7053a))) (q (q (w 0x574479896e86f3 0x261c075817f1a46 0x69c0d586e110e2 0xde41c58391157e) (w 0xc744488405047a 0x262c33e88130f16 0x37fc4c783410152 0x246411e82330e32)) (q (w 0x2a4178415d91ce 0x1244c9896102ba 0x3a44a8405180a2 0x2584024899300a2) (w 0x16446b989868093 0x262c03b85b50b6e 0x1242be89610152 0x14614d8bb68093)))) (q (q (q (w 0x2d0403bc6450acd 0x133c51640e98bda 0x8f608486f482bb 0x366378871d01b1) (w 0xd06135826f0acd 0xde602480a91ab1 0xab4635437d96d2 0xb2c468877e87bb)) (q (w 0xba21fdc2ad0582 0x204c3b283fb0572 0x210c2408c790cfa 0x19e408e8239068a) (w 0xdf4473837912a2 0x29da11cc0a91316 0x6e4427887101d6 0xe2c1c6829b034e))) (q (q (w 0x12433e88130f16 0x24641bc8951023a 0x8e611c80a91316 0xe2c55c82170591) (w 0xae63c587710eca 0x213c08b80eb1af5 0x6e40dd889110e2 0x204c3c5838d0366)) (q (w 0x8e44808de90cfa 0x124054898b1232 0x1bea11cc37912a2 0x2f6c4bd437d8402) (w 0x16e42db81fb0406 0xb7c6738af887f7 0x3c411983fb16ee 0x1dc46b689011bd2))))))) (q (q (q (q (q (q (w 0xc2c1bc89511026 0x262c33e88e70472 0x8e448c8d9b0152 0x150c12282208467) (w 0x6ec6c6423983d6 0x262c2528048848b 0x35944bd8c530152 0x2a44c582330afa)) (q (w 0x1d42024c5b70b72 0x188a054c74f03ce 0x3182119c4310856 0x1b6c5f043798a1e) (w 0x10062e586a687f7 0x2612202c68d0d4d 0xa74111442b8c3a 0x14f61018afe894b))) (q (q (w 0x15be0f5831b05a1 0x287a200c3210801 0x85c5c445ab8dce 0x167423883e28b6b) (w 0x16e615a87508b6f 0x8922ddc0730f49 0xbac47c45fb853a 0x1c6614e8bf28c6f)) (q (w 0x1c761dd81ff1459 0x31923aac20f0aed 0xfce35a83f30b7a 0x8923bfc02118bd) (w 0x241a3f7c021004e 0x16c43ff484f85d6 0x167454b45b18b66 0x7140e7883690e3)))) (q (q (q (w 0xa36146874c9123 0x230e0f2831905a1 0x1afa1aec69106b9 0x7944e048d18bea) (w 0x25c03248e7855e 0x24660e58a1e9203 0xdaa49ac67305d1 0x24d649a8049114a)) (q (w 0x157a146c2950519 0x88214ac5d30b46 0x1d34146826504e2 0x1d32132c39b0dea) (w 0x20f2138c34906a6 0x99410f428d9b1e 0x1ffa132c39b17be 0x258a2afc2df05ee))) (q (q (w 0x2ec23ffc6db0db2 0x174c515830b1582 0x25860e2885892a3 0x24aa4b7c6e71221) (w 0x24ae2ae80338066 0x24844bdc6db1221 0x79419282d0930f 0x263e08080c09317)) (q (w 0x3060a280ff0181 0x23a207fc1b51029 0x1e920a2c8df0dce 0x213c47649938232) (w 0x2a5e2ca85569383 0x88255fc10117ed 0x17840fa4ac1804a 0x5ac0b3838c95f3))))) (q (q (q (q (w 0x2a5e2a28a9682d7 0x26211fc049047d 0x12455640998092 0xcd60248334955b) (w 0x2a9a19bc049066d 0x12456b4aa78092 0xdae024836a95af 0x3a554c0491551)) (q (w 0x12400a400f8092 0x660248018802b 0x31b24a1c0491285 0x1246634b378092) (w 0x1ed602487b496d3 0x1882535c04914d5 0x1244a046218092 0x2f6e0248c0a9283))) (q (q (w 0x2832140c0490501 0xad42af40498092 0x283608687a48abf 0x1f8a5efc63711bd) (w 0xa743124bf3801e 0x302e1a6875097ef 0x2202196c6f90659 0x1efa629c2eb037a)) (q (w 0x1e9262ac00f0032 0x2f6c0078c5f8032 0x304a630c46508b2 0x1f0a635c46508b2) (w 0x31b60078019002a 0x331e00c801517e5 0x2aa4668c3751a51 0x345e2a1854c99cf)))) (q (q (q (w 0x1aaa694c375047d 0x19241644d59863a 0x2b5e3008ad69acb 0x317e007801518bd) (w 0x35b618683190ea1 0x153a6b2cd650d51 0x34d40d14d738a86 0x21404385e49b37)) (q (w 0x21aa043c1810d66 0x20d22f2ca4d12c2 0x20da4b0c1bd0386 0x25864b088590392) (w 0x339e36c8ce718d1 0x376e06d80e70f91 0x8fa6f4c1cb10c5 0x14821b4c36f06d2))) (q (q (w 0x14865f08b010882 0x3c00c80150035 0x37fe12c86b49bdb 0xf9a140c14f0501) (w 0x147425b4e078836 0x1b844cb4e0b8a2a 0x264c4834e0f8db6 0xc640f782c89327)) (q (w 0x315600a8c549c23 0x1532709c2a1176d 0x4341404e158b7a 0x385e2fa86ba8503) (w 0x2232140c0170501 0x14346634e19838a 0x1edc1c54e1b8a06 0x30941c54e1d8d76)))))) (q (q (q (q (q (w 0x38862fa861e9c3f 0x2da2711cb4b0ae5 0xeec0a44e2586e2 0x389e37286b08293) (w 0x68a4f1c9e31635 0x236a714c27d04f6 0x24e2715c46108da 0x236a49cc23f0d3a)) (q (w 0x55c0cf4e2d8a1a 0x38be1dc84a6833f 0x38c63ce810d1119 0x38ce2ac841f0bcd) (w 0x34dc29a4e358ab6 0xfdc1fc841b0a7e 0x15ca71bca3b0d5a 0x313c1704e398bd6))) (q (q (w 0x30966128e20989f 0x38ee17086490d75 0x38f62f882070acd 0x30ea66fc5c519bd) (w 0x191460b4e3f8b96 0x1894216861e982f 0x390e148838e9c83 0x2a42308c6110da9)) (q (w 0x236a548c60b0cde 0x387a722c5010a16 0xa447104e1f86aa 0x28360898a0c9c8f) (w 0xfa41f6843507a9 0x68c69a86d49c93 0x44c08687a89a6b 0x393668a8b889c97)))) (q (q (q (w 0x368a35cc6b90b99 0x14fa4eecacb13ba 0x140446d4e4f88d6 0x394e0a9817c9ca3) (w 0x164e1de83bb0b25 0xe3a72ac6610af5 0xe2a72bc1bb0542 0x2740594e598e1a)) (q (w 0x396e3fb8624813b 0x33f272ecb5b12c9 0xd1c6054cfd8542 0x397e19a8a129817) (w 0x23f2730c3571a01 0xcd43584e6385da 0x323664687069ccb 0x239a733ca5f08fd))) (q (q (w 0x1d1c73348e783d2 0x7ac2a687d50f9a 0x157a733c2af0a86 0x11045f0455f9372) (w 0xb42366c6950d9a 0x262c4544be18616 0xb4452787f89cd3 0x293e30185748ff3)) (q (w 0x235a735c25903e9 0x180c3204e6d85de 0x17d42f98c169cdf 0x305e1ae86bf0d7a) (w 0x2be62ab8af90ab5 0x15da738c073127d 0x163c4ad405f80be 0x163c6de88b89ce7))))) (q (q (q (q (w 0x36f62be81db03c2 0x266273ac58f12ed 0x162c4ad4e778b22 0x163c4704e7992c6) (w 0x39f62c888e89cf7 0x3a273fc59112f9 0x15da740ca5f13b6 0xf142ba4e239c46)) (q (w 0x67428189e49d07 0x36f446349e58346 0xf145274dbd8b22 0x2ade1d58ab6949f) (w 0x8fa737c45b1cdd 0x94c31d4e8586da 0xa9404d42538bb6 0x18ee03c8e708137))) (q (q (w 0x8fa69dc6031a75 0x1824535415182a2 0x345a738c335067a 0x284457e4d178b06) (w 0x2a3c744c38d1d0f 0x6ec0364e8b86a2 0x194c5c783089d1b 0x168437185d30ca2)) (q (w 0x2ac412885588613 0x194e08a82e884a3 0x15d21b6c36d1a51 0x34a62f58b8f83f6) (w 0x341a747c1150281 0x4546bd4d078b2a 0x184e3098b009d23 0x2d405682790555)))) (q (q (q (w 0x2f5c4138c328557 0x2bd43b38ab8904f 0x2aea3b3c34d03fa 0xda40a84abb9c16) (w 0x1ab20a8c6b30bc2 0xd544544e0b8bbe 0x26c43b58d009d27 0x239e47382c89d2b)) (q (w 0x14fa74bc41b1475 0x1b343094e998396 0xbf617e833e8c27 0x2bea74bce970d59) (w 0x203257dc5e11bfe 0x1b9429f4dff8396 0x1cf41384e9b838a 0x3a761a7873d86a6))) (q (q (w 0xdcc08a8d9b0915 0x366e72885388917 0x89418c80430e79 0x1d1c1c8838f15ea) (w 0x16340f5829d0f16 0x39460f282c88e7b 0x2b4a74fc72d05a1 0x2bf41654e879d0e)) (q (w 0x1e043c189db1486 0x17843404ea18716 0x3a7e1a283691d3e 0xabc1a8872d0595) (w 0x1dee01a877a9d47 0x1c5a527c59d149d 0x160c49947178db6 0x246637389189267)))))))) (q (q (q (q (q (q (q (w 0x34c2752c5910e31 0x167469d4d31839e 0x2e462c28b909a77 0xe0268dc5891a35) (w 0x19d465143818afe 0x30be1cb8c2e9947 0x3024c7c2b7131d 0xcdc49c40c188fa)) (q (w 0x67e008819e866f 0x2aea49cc6d91ce1 0x16b466f4abb86f2 0x36de2d68db699bf) (w 0x52a2c9c3970b25 0x160c109414b8b06 0x399e2c18e668427 0x331223fc1eb08fd))) (q (q (w 0xe5c38e4cc58b0e 0x1c765eb8b02872f 0xa024c7c47d131d 0xcd40a8428181b6) (w 0xcd63728d8482a3 0x2c0e1d283b907c5 0x33aa406c1a71019 0x192c5724ceb838a)) (q (w 0x17b468081f31066 0x18e6533863883e7 0x26c2533c6971c6d 0x1d1423f4ae59406) (w 0x12842b44e3794be 0x39c63b487d905ca 0x1976328865d05d1 0xfaa716c5031c59)))) (q (q (q (w 0x182c5cc4ea780e6 0x161c10f4ea98a3a 0x17fe6ee85fe9d57 0x366a0a9c1530341) (w 0x259436d8e5d0c1a 0x3776743838c9b37 0x1d9c57a837d1ad9 0x32ee4dc8cba86fb)) (q (w 0x184628e83750c21 0x338272ec0750281 0x3a1e2a285970c16 0x3ab65fb87f70ed9) (w 0x3682757c0771389 0x645f94eb18dc6 0x2fce28585011286 0x2572759c58f1119))) (q (q (w 0x16444b14eb58b12 0x176c12986ae9d6f 0x1b640cc860106d6 0x140c29c42538d2a) (w 0x1abe22c8c948bb7 0x2c3e2a28b0f1a0d 0x3256470858111c5 0x2ffe5548bff047d)) (q (w 0x341e45c85811179 0x784469860116f5 0x19643584b7b83ba 0x23a42c288e29d73) (w 0x167464b88ca9d77 0x290c3e787f8992f 0x12143ae47f983d6 0x2a665218a988ebb))))) (q (q (q (q (w 0x82a75ec6e50d09 0x9ac381873b0086 0x28bc1c7830d0632 0x1a5c51d420b853a) (w 0x97401b8d0a8e77 0x2be654d855715f2 0x3b062a28ebf875a 0x3afa761c037092d)) (q (w 0x14da762c5450b32 0xea46064ec788c2 0x3b2e07184ca9d93 0x2c2a480c0711201) (w 0x14e2766c3b71d86 0x2752767cb5b1c5a 0x24024a3c695128e 0x25a2480c20f079a))) (q (q (w 0x2a62768c6e70db2 0xd5470b4ed38b1e 0x3b5e762886c9dab 0x3b662a285991535) (w 0x157276dc4370165 0x30ea76ec5df0766 0x385c2a7854d082a 0x192432582c715fa)) (q (w 0xb4416682b1058f 0xc3c18f87509dbf 0xc4c19287509dc3 0x3b8e1d48c54864b) (w 0x1764504865b19e9 0x3b9e15882ca9dcb 0x3ba61d6847307d9 0x2c42775c0e30fc5)))) (q (q (q (w 0x90c1c84b1181c6 0x331a121c31905a2 0x28b2776c60d1bbe 0xf342ba4eef8812) (w 0x3bce32d8d129de3 0x101c00a80190739 0x331a1d9c3b70766 0x7940014ef58906)) (q (w 0x120c203839e9def 0xf341d783a9090a 0xfac1f68491078a 0x7741d04ef98b3e) (w 0x197c242857716d6 0x124424b803107b6 0x3be6334859f1df2 0xe441c6834b18e9))) (q (q (w 0x3bf624183b29df7 0xb7405182af1ded 0x3bfe53680189def 0xcfa77acd3d1de9) (w 0xe6c06c43018602 0xd840fe8ab881b3 0x1f1e14e87c69e03 0x2fda781c4d71459)) (q (w 0x1ab429f85bd0892 0x230c7498ea09e0b 0x279604b89e49d27 0x3a860f58ec50f39) (w 0xd40188e8f1391 0x73c5c98bb69393 0x11146f64e8f834e 0xea4107857b00ca)))))) (q (q (q (q (q (w 0x19dc00d8073079a 0x17ee75085fa9d8b 0x17ea750c1cb1b69 0x19c750839d1b7a) (w 0x125c76281cb0282 0x124424184850cbe 0x36d442245fb9a56 0x231c43981cb1d43)) (q (w 0x111403245fb8bf6 0x54222c3d10af6 0x19dc10780730752 0x37c07787c89d8b) (w 0x6c18d8dd09e0f 0x25c0564f098f7e 0x224470985e49e17 0x384e0e281a71126))) (q (q (w 0x3c3620c84390029 0x3744787c31b10d5 0x123a788c0d301d6 0x101c789c3a1073a) (w 0x5478ac00f0032 0x3c660f589289e2f 0x33dc356895b0b7a 0x2f660698bd89e37)) (q (w 0x153278ec7f91052 0x16f42e9895b03d6 0x20a46f282d09e3f 0x256c73981eb1bcb) (w 0x31c63a98c709e43 0x3c8e06a80d70df5 0x34c10583831dbd 0x2b0c11280670282)))) (q (q (q (w 0xa7418c839b03d6 0x35f41ee8ac28417 0xf7601f88a88707 0x35f2192cf230649) (w 0xabc6be472d8e5a 0x3b7e24184909587 0x2962791c0df0921 0xacc6154f2594be)) (q (w 0x120c2474f2785a2 0x3cae06f87b89e53 0x1f7439380d708fd 0x1da43b68a430e8a) (w 0x16545874f2d855e 0x2f6440e4b0f8ba6 0x101c241866497b3 0x2f2a797c1df03c2))) (q (q (w 0xbfc33242bf857e 0x24bc4a38547067e 0x1a540cc85210906 0x23c418d886085ff) (w 0x1ac473282fe8a43 0xbfe34a8b010c12 0x8c6116823106ed 0x2da25e5c2fd1189)) (q (w 0x1c9a1bac69506ea 0x1f543a387650efe 0x160c0f58e671a2e 0x1a12732c203055e) (w 0x19b464e4e678b4e 0x39945af8d7c8cdb 0xc243424c9d855e 0x78443d88bc9e63))))) (q (q (q (q (w 0x28ec20f84969e67 0x3c6a79ac69513aa 0x204c3b28f1d0cb6 0x207278dc8090f9e) (w 0x16f424a8f37874a 0xc2c35886b50cb6 0x1fe40698f1b1e73 0xc9278dc8090f9e)) (q (w 0xabc7808a211822 0x192c70a8cf49e77 0x1f3c78e8d7d0cb6 0x1fe40698f3903d6) (w 0x20243b28e158f9e 0x35d41684f399026 0x125406989509aeb 0x15746f7849492a3))) (q (q (w 0x2aec1b582fe9e7b 0xbfe66788b50ce6 0x26e41ba89311115 0xb244ae875b0332) (w 0xbfc47c82af1cca 0x12644a389d50b7a 0x237c0f58911116a 0xdd62808d4085ff)) (q (w 0x2cba70aca431c29 0x80c73887cf01e2 0x9ec0d8895d0a86 0x2c0425b843b068a) (w 0x195432f8483138e 0x333c4ea85bd13de 0x182453588f90666 0x31a445a8c671552)))) (q (q (q (w 0x6c64b2895b1ce6 0x3cba13dc51d19a1 0x313a199c80103a2 0x1e2c3c087d51372) (w 0xa6c083834f0712 0x25dc73a88571132 0xc2c2de83331242 0x195432d83a5083e)) (q (w 0x27440d381cf038a 0x16ac4f784971aee 0xbac484443b81e2 0x195432d841f0666) (w 0x3c44f7849713a2 0x313e32a8a08965f 0x3cd2668c3ad1e51 0x1a641804f3f81e2))) (q (q (w 0x284c2418d4b13de 0x271c4f782fc8603 0x14d40e584391ad6 0x15ea6a5c50b0c1a) (w 0x836307820d07a2 0x3cd46b5c13b0a7d 0x14d27a0c6951d2e 0xc2c17f4f4388b2)) (q (w 0x205a17fc6950d62 0x194475e4f458536 0x373e6e784909e8f 0x3ca27a4c29d102d) (w 0x32125d1c6971746 0x154e35a86b10aa6 0x3d1a7a5c4070741 0x184a2a9c6b10aa6))))))) (q (q (q (q (q (q (w 0x251c0bc82fd0eea 0x142c54842fd9426 0xce619c8bfe8eeb 0x8e63a382030471) (w 0x3a12548cae51939 0x173a13dcd6304f6 0xa2c1c745cf9dc2 0x173e2e7834d17ff)) (q (w 0x275418585bd1251 0x24a634a81eb0d62 0x125c089810d0739 0x3c46b1cd2b1d42) (w 0x345c10b81d49d0b 0x3d1e0758d6283ab 0x2574144859d1cdd 0x1e2c1a88c63071e))) (q (q (w 0xd545ff4e6f9026 0x6ac742888a97ff 0x3c6c46f8a3d10d6 0xbfa742c1a7116a) (w 0x12da0d8c95b0362 0x125c2418e6f0752 0xbac07889ef11f2 0x25a44ad8f1b11be)) (q (w 0x2444739867d0362 0x19f474284b50cf6 0x12d44ad8e731222 0x2ec416c84948363) (w 0xa96152823e85b3 0x204c3b283ad12a1 0xb145878eb50cfa 0x6c467b865b096a)))) (q (q (q (w 0x237c1d682d885ff 0x174c67b865b05fe 0x6c451584b50362 0x2e442f681d48363) (w 0x201c52f88090f9e 0x1fe20eac80f0fee 0x36216cc7cf17b2 0xabc6088203179e)) (q (w 0xbfe1018a370efe 0xf9224acbef11ad 0x1ec1f6495180f6 0x2d0417b83669457) (w 0x1a1c62b42f79a02 0x2c3e64286b086cf 0x3a025d8c20d0029 0x8ac3be4bd98406))) (q (q (w 0x2c0432a8b6e8457 0x107c2de861f0bd6 0x24a451d89d511be 0x258c14e895b0d2a) (w 0x1f3c3fb838b068a 0x2024407878b0eca 0x244414e867d1026 0x6c425a89631d6e)) (q (w 0xc2c40a477d8616 0xb241a68ef697df 0x1e2c3b887650716 0x19f406a80d71026) (w 0xcfc1578a3705e6 0x57c185895f11be 0x222c55d88f9018a 0x258c14e8bef0356))))) (q (q (q (q (w 0x251c0d88eb71222 0x25a43be89d50bbe 0xbfc47c42f3896a 0x17ac6b78a6b12ba) (w 0x1fdc1c5861f068a 0x203c3c587710e8e 0x28f446f867d1026 0x251c2de82f310d6)) (q (w 0xc2c75b88b513aa 0x25a4488829d0d2a 0xbce25a81b112c6 0x276c5a083671721) (w 0xbfe40787f7100e 0x196432d83ad1e79 0xd9e5c885bd0d5a 0x1df669581f51db1))) (q (q (w 0x35406b82050dfd 0x17440f2898b043e 0x30a4311840f07ea 0x1d943a385ed1722) (w 0x1fdc40389db1026 0xe0a2e8c67d101e 0xbac46f8f1d0caa 0xe2c47c8345022a)) (q (w 0x1e2c3a387651a8a 0x6ac40988091116 0xa744ad88150cfa 0xbfc27b85d093ab) (w 0x2bea535c67d0d3e 0x25742a2877d0b32 0x257c49388df14d6 0x24444ea8549053a)))) (q (q (q (w 0x3adc4b1830b05e6 0x275406284b50362 0x2444179830b1d6e 0x2aee25a81b112c6) (w 0x3c7478c865b18ad 0xd9c4ae4afb8f9e 0x1fdc57d895b0efa 0x204c404880f0eca)) (q (w 0x28f419e88df0cfa 0xc2c75b8abb10d6 0x258c488829d05e6 0x25a2179c4b50362) (w 0xcf625a82f313f2 0xb621b3c0f10aa9 0x1ad435885bd0cb6 0x3adc33e880905e6))) (q (q (w 0xfca16cc1b1096a 0x283c61d80f10816 0x2fdc31b86b10d0e 0x16f418f830f1c8e) (w 0x257c49386b513aa 0x258c4d1833d05e6 0x201c4ed88090f9e 0x3adc33e880f0fee)) (q (w 0x237c51e886b0362 0xb6625a895b05b2 0x17845c8877d12b9 0x268c14e833d0b7a) (w 0x1fdc16282d912c6 0x12d475b867d101e 0xcf617986b50362 0xbcc19e836711bd)))))) (q (q (q (q (q (w 0x302a16cc2d9096a 0xa661c8838d0532 0x7ac6be8f271051 0xcf652486b285e7) (w 0xd9e2f783bb13d5 0x26121ddcbd71321 0xa4c1c843f39d4a 0x9ac17b4555863e)) (q (w 0xbde4ed8e811a02 0x18de1d680c515f1 0xfb23bec395091d 0x3ac24b49d58b32) (w 0x11a422e8c1293d7 0x2aee1d689ea93f3 0xa2c4544af990f2 0xfc18d8bb70486))) (q (q (w 0x125c3dc88e901a6 0xeb41cd8d2b018a 0x192121c98511e6 0x6f47a34afb841e) (w 0x224c463887317af 0x315e0778f2a97df 0xa64770834d1c85 0x220c7a388628533)) (q (w 0x40411e4c85914a 0x16b42d7842a8203 0x10ae22e8830847b 0x154204ec45d0139) (w 0x3c8a418c023004a 0x3c1d04cf7890a 0x1acc0698be09a03 0x244a5f0c65918fe)))) (q (q (q (w 0x19f44b788d71e72 0x256c11c88de98ff 0x35be4af895d11f2 0x12d44b78c7f0361) (w 0x220c1b18dc69c87 0x10ec10181c50cfa 0x137c72188f1122a 0x25bc0d88a1f13ee)) (q (w 0x22320d8c8cd096a 0x1dc479c82af1262 0x21fa721c6e71026 0x1dc472188e30a7a) (w 0x385446a453d9026 0x14f2721c6e711f6 0x390c3738a1f038a 0x20244038a5f1ade))) (q (q (w 0x233425a867d1026 0x35be6928ed08a7b 0x12d44ae82d911f2 0xf1c2924e43919a) (w 0x211440084831d4e 0x11c407889ef038a 0x390c37389f7143e 0x391e24c81b10a7a)) (q (w 0x11c450f813f07d5 0x201c52f85690772 0x1b9c2a182030cfa 0x22d445c88a1117a) (w 0x391e46684b51c8e 0x12d416c8e4312dd 0x1b9c745843a9c87 0x2cbc5dc88809cdf))))) (q (q (q (q (w 0x110c14381fb1cde 0xc2c31386310a4a 0x2744400848306f6 0x3c44f781c51aee) (w 0xce426f81a70932 0x27dc50f88cd0dce 0x1b9c72381b10a7a 0x318c21d42879c86)) (q (w 0xa1c45088bd0cfa 0x390c37381b10a7a 0x35bc4b741b1919a 0x257416c8eb511f2) (w 0x3bcc67a4287896a 0x6c60d885d3050e 0x1be41aa85f90d75 0x52c35987e50d0e))) (q (q (w 0xbcc185830d0632 0x206c78f8d17082a 0x1a7c2a181eb1266 0x1d9425a895f0c2e) (w 0x297c40487cf1026 0x52e33e880713b6 0xa542ab81e317c1 0x256c2e983ad0b46)) (q (w 0x19f440987650296 0xb644b78ed111be 0x257475a82eb096a 0x212a0a5c1b1096a) (w 0xa1e373883d1c2a 0x52c25a88cd18fd 0xeb42d18638852b 0xbac14a43398ba6)))) (q (q (q (w 0x1b9c23883390362 0x35da14ac4990296 0xa6c40a830b0276 0x69c37381cf050e) (w 0x1b9c50f867d1012 0x233414a82eb050f 0x52c37384710672 0x8aa0a5c4990362)) (q (w 0xbdc0ff8691052e 0x276c7408b4105fe 0xc0460641b1900e 0x284c4a385df1a96) (w 0x3c459d422b928a 0x3c141858a78852b 0xbde14e86951426 0x14fa180cdf9072d))) (q (q (w 0x3cfc74b865505fa 0x1a5436d889f1e6a 0x3c846998d168673 0xdee3e7895b03d6) (w 0x312c01186f50d25 0x157c1d28bcf043e 0x11ec1018d1b1c7a 0x27bc47c8b97092e)) (q (w 0xdec46f82eb01e2 0x1d1c3b88543124e 0x20243e788130eca 0x201c52f83671036) (w 0x258c14e85890cfa 0x268c37786950d6e 0x19ec0a584b512b6 0x1054179436785b2))))))))) (q (q (q (q (q (q (q (q (w 0x7ac499831b1a2e 0x19145a0437b8f9e 0x174431184f719b2 0x1fdc40389db14be) (w 0x10ee2f6867d101e 0x178430e84490131 0xc2c35985bd0bbe 0xa7c14788491cd2)) (q (w 0x1a7c2f6843b0512 0x21ac2a4895f124e 0x1fdc4098765007e 0xd0204cc67d101e) (w 0xe2c734853d8c96 0x261c14e831b0596 0x1e2c3b28a5f0132 0x1cc33e8813100e))) (q (q (w 0x34c32d886b007e 0x344c4f587c911be 0x249c69580c51756 0x3ca447984b512be) (w 0xb642c48367075a 0x26625a814b12c6 0x235a1b3c48315e5 0x19f440487f9052a)) (q (w 0x162459d80d31226 0xbd417988d68ba3 0x23c41cb82eb08ae 0x216c41c8b891852) (w 0x276c2e185c11036 0x201c0ea876514be 0x17b433e88131012 0x17444c389171226)))) (q (q (q (w 0x7562c484b51236 0x25c439787f91aa5 0x2f6c75342f581a6 0x216c3f183b908af) (w 0xa5439180df14ce 0xbdc59d84991a56 0x1e2c3fc8a5f0fee 0x204c4048807101e)) (q (w 0x2cec17a80d30cfa 0x25dc535886c85ef 0xa5419c80eb11c2 0xbd414e82f712da) (w 0x19ec2d485891676 0x52c04c81d50736 0xe944f58872852b 0xbac474893306f6))) (q (q (w 0x1f3c52f89031036 0x20244038c630eca 0x25c44cc867d1026 0xf5217ac1d50b12) (w 0xfb41f4845917b6 0x8941d280671e52 0xc0217bc1eb1266 0x2e2461485c30b82)) (q (w 0x23bc5dd8b9110b6 0x2262180c3f3053a 0xe5a19cc8d31ac6 0x216c1a58b891852) (w 0x69c5de83390bda 0x1acc18583910716 0x312c2de85c30b82 0x27bc24b865b074a))))) (q (q (q (q (w 0xa7436d82eb01e2 0x1fdc1f982f70602 0x1d1c3e78a5f13b6 0x2024403880f0f16) (w 0x162424c867d1026 0xa7404c86db0296 0x23ec4868ea085ef 0x318c07581cb13d6)) (q (w 0xa7421d867d10da 0xc06695896d1172 0xea475383c71759 0x228c24b848317b6) (w 0xc0447080f113de 0xbdc45c89771a56 0x75414a86db05ea 0x2642c4869f0736))) (q (q (w 0x75633d814b0b52 0x1fdc17f8dcd0c45 0xf8a14ac5ed101e 0xa5202bc3ed00ae) (w 0xb44165864b169e 0x204c403876514be 0x19f217ac5ed0cfa 0x102c0154295852a)) (q (w 0x336451682650822 0x192432286910182 0x6c410282170436 0xeec5ec80e91682) (w 0x1874224853509be 0x297c4ed87f71852 0x201c408880f0e8e 0x17b41cd88131012)))) (q (q (q (w 0x19f414a828f052e 0x8ac49082f5092a 0x2c3c356830b0b7a 0x344c32d83ad0b12) (w 0xae48d8bab01a6 0xa7c02e8d891081 0x2f6c21d83e50512 0x1e8c46b886300e6)) (q (w 0x245c69580c513d6 0xe6c48d802b130e 0x15242c484b50d3e 0x344c24283ad1e52) (w 0x183474788728057 0x3063978ca713d6 0xbf433e87f51e09 0x352c66341b1858a))) (q (q (w 0x3ca45d581b1018a 0xeb458782610caa 0x344c32d86ad0bbe 0x2be4747853e8363) (w 0xa540d88c6b0e46 0x2eac2c480c1053a 0x52c01583ad1e52 0x344c32d86ad0bbe)) (q (w 0x2bf2060c1d50132 0x90c1658e93070a 0x1e2c3b289db09be 0x3a3c40988070a6e) (w 0x19f401f8bdb0636 0x34ac4f587b910e6 0xeb44c2872f1332 0x2eac0698d13090a)))))) (q (q (q (q (q (w 0x14f445441b18736 0xc6c01f838b0596 0xe6c6958af90f52 0x9646f7421b9186) (w 0x2e442de855d0d66 0x297c3fb83f30436 0x201c407878b0eca 0x1624162867d1026)) (q (w 0x86e14e80d3075a 0x177c76e8e6b0d65 0x2f6c1f283c7002a 0x34ac06287e300e6) (w 0x197c32d83ad1e52 0x86c115cd13090a 0x3ca45d585890362 0x121432f865b075a))) (q (q (w 0xba2015c02b1a26 0x1b6c01541b1824a 0x52c04c81d50182 0x3a9c1e38c6c8057) (w 0x211424183a917b6 0x26645e8491092e 0x21bc2b780f111c5 0x26604c80d301d6)) (q (w 0x2452060c05505d1 0x19f440987650132 0x39fc33d85a912d6 0x12d4015895d0296) (w 0x23f474f82e88133 0x28dc0308063111e 0x2edc18d83e50356 0xe84437807317b6)))) (q (q (q (w 0x22f4695822b13d6 0x198c32a83ad1e52 0x34c68984850cbe 0x26448a829d1756) (w 0xac4ae8e7f12fa 0x35c2015c4b50296 0xcf443540998636 0x13ec0838ac88297)) (q (w 0x116c233800e83ab 0x8ae36d8f408437 0x90e78384cb0f91 0xc2c18d85e50295) (w 0xabc78882c91262 0x52e25a895b03d6 0xe2c12681ab065d 0x9960d38d6284c3))) (q (q (w 0xb6a14ac30b0722 0x16f433183a518ca 0x3c435989ef092e 0x7f4130838e85eb) (w 0x2bfc1a7864b056a 0xa5417a42619262 0x237c07882611116 0x22d44af869f0296)) (q (w 0x204c3b287710f16 0x256c33e88090f9e 0x1ffc14e86951da2 0x12d44d182d912d2) (w 0xe2c2e18e9c8297 0x3ac19e830b1e32 0x1cf40d381ab10d6 0x10c3b2878b12be))))) (q (q (q (q (w 0x2bd414e81eb044a 0xcf2130c95b0e8e 0x1c9c43585e501a6 0xe0c156830b0636) (w 0x222c1b9811505d2 0x256c57a81fb04c2 0xa7434a87650e8e 0x15840a58bdf11f2)) (q (w 0x19f440487cf1026 0x1ffc015866f1da2 0x12d44d182d912d2 0x2f5c192886a8297) (w 0x3c045108c111afa 0x249c46f81eb055e 0x98625a88b512be 0x358a132c8b504c9))) (q (q (w 0xa6c42482958386 0x9840788265071e 0x22d41a881d51116 0x1d943b8878b100e) (w 0x12d44ad867d1026 0x52130c9a30296 0x120c1d083a91a76 0x3b2c4f58d2b0cbe)) (q (w 0x3c8418d886b0d32 0x1d9440488b511be 0x1adc377867d1026 0x268c33d82d90296) (w 0x12d413088f90cee 0x98447c82eb0056 0x52e25a8e73096a 0x2cf479d85e51909)))) (q (q (q (w 0x35f40698b3b130e 0xe6c25a82af1442 0x244c46b81eb122e 0x9964bd892884c3) (w 0x211432f84831d89 0xb1a16cc491092e 0x83c17485c3068a 0xb443d182ad0562)) (q (w 0x34c06f87271da6 0x2484695880505b2 0x984478867704ca 0x245c48988d703d6) (w 0x12d463f891b114a 0x1d943b8802b0736 0x276c40487cf1026 0x9860a5867d100e))) (q (q (w 0x99633d82dd05e1 0xa1e13082870295 0xac62fd8e8f1d41 0x34c075856f10f1) (w 0x242469589df0562 0x1d1c4bb88ef11a6 0x8ac33e88130eca 0x20a4699881c8563)) (q (w 0x124424b865b074a 0x46422242c78f9e 0x1e7447d820f00e6 0x120c1d482c7175a) (w 0x125c32a865f090a 0x82a163cd2b0922 0x218459c81191c26 0xb4432488730036))))))) (q (q (q (q (q (q (w 0x1e2c0f587270ade 0x1f3c40987650e8e 0xfcc40389db1012 0x82e33e880f0fee) (w 0xc6c73483550715 0x1e7476b829d007e 0x3ac1f9820b12e2 0x12d416380d301be)) (q (w 0x1fdc3c5839b0ac2 0x99414382b1101e 0x204c3b282611a56 0xac0a5867d1012) (w 0x1cc2228cc68417 0x197c24183a9041e 0x22742488497108a 0xb1e6958bd10cee))) (q (q (w 0x71435786151ca9 0x6d41c7834505d2 0x21fc48080a1107a 0x1cc1e680651bc6) (w 0x37c50b87e3041e 0xa7433b8bd1058e 0x34ac10588e911aa 0x994143822b0562)) (q (w 0x19f4409878b04c2 0x3032032c14b0056 0x2aa41d48845041a 0x19f440487cf05ea) (w 0x125c01588a51226 0x120c32f865501e2 0x28603289ef0cb6 0x27dc69d83331a6d)))) (q (q (q (w 0x125c1d486e70b56 0x8361e684568417 0x228c64083c51e5d 0x197c32d8655041a) (w 0x83669589ef0906 0x9863598bdd05b5 0x9964228bb11551 0x110440a81a70a6d)) (q (w 0x231c797857b053a 0x984185826503ba 0x82c10683d907be 0x197c24180a10752) (w 0x125c32a865b0cc6 0x126407889ef05d6 0x1960a580650056 0xcf2050c20f0361))) (q (q (w 0xe7c5ce41b18cb6 0x20ec42280df0272 0x36f45bf86e7143e 0x52c032802b1a56) (w 0x16642a2863680cb 0x35f2015c0650056 0x25da032c727064a 0x2b4209cc9831cca)) (q (w 0x20d20a5c31b0372 0xe42105c1b90376 0x8360dc831b1afe 0x1e02132ca63182d) (w 0x107c130428783aa 0x125c32d86630d66 0x98607b833b1812 0x1af2158c8290de5))))) (q (q (q (q (w 0x2612163c69106b6 0x1b5c36e898d15ba 0x1eaa16cc5b30b5a 0x29c433e42f18b12) (w 0x2394671891685eb 0x15f438c898485ef 0xbfe3018ba085fb 0x2bc444b885d008d)) (q (w 0x3d2444b4301923e 0x247c43b8af112ae 0x6cc5f8432f920e 0xad466f86a68667) (w 0x15142b981fb05be 0x13d447185eb11c2 0x1aec70b8b1b09fa 0x23a43448d93138a))) (q (q (w 0xd3c36f86e911de 0xcf627685308673 0x7f43a98cdf17d2 0x22fc324868b05be) (w 0x6ac45786ab1842 0x26f43c089b9069e 0x26843c482cf0f06 0x23a41c1c4d90646)) (q (w 0x237c4dd88ef0dba 0x26e44ed89bd0672 0x23944d087810f06 0xeb468443398646) (w 0x12ac1e488e2872f 0x8cc46e8587022e 0x2fa429884df09ca 0x23941cd875319be)))) (q (q (q (w 0xeec1a689be8777 0x1aac61086490d16 0x26f43fb82cf0d52 0x1e0c3c387891372) (w 0xa7445f83910f02 0x2c3447786dd11d2 0x21fc19181b909b2 0x1a0c46b8a890672)) (q (w 0xeee177839b0cfe 0xb9410880fb1c51 0x15c42b981fb00c6 0x137c2f588e10a8a) (w 0x26f46c986bb1636 0x1e043c189b913b6 0xa746fb838b11c6 0x23bc474868906a2))) (q (q (w 0x237c36f86e9038a 0xc8c19c887f0776 0x217c46b88ed1512 0xbb4341867f0736) (w 0x7f46fd433985de 0x59438d82df07bf 0x1e044dc839b0d52 0xb240f481e5137a)) (q (w 0x290c15782cb01aa 0xfce14e838b0f06 0x104634683df1571 0x26e41cd80d507e6) (w 0x7a40f282cb0f02 0x1e0c52182af0592 0x338a1f9c29d0716 0x21e42ac86890b7a)))))) (q (q (q (q (q (w 0x21b443786df0a8a 0x30740f183f310d6 0xabc39686830592 0x26c43c189bd1486) (w 0xa741c587811372 0xa145b643f390ba 0x17ac5a586bf0506 0x3ec0fd8b430ae6)) (q (w 0x7144cf8d99158a 0x225c4c085450dbe 0x19fc1f9897512ce 0xabc39686170d06) (w 0x1e044dc89b113b6 0xce442e829d0716 0x137c2f58b86850b 0x3ec0fd8d5b0ae6))) (q (q (w 0x1b7c4cf8d99158a 0x26044ab85450356 0x19fc4ba887712ce 0x1e044dc89d30d06) (w 0x2a321f9c85d0716 0x364c08180fd09fa 0x10ee15786891b32 0x10c41ef82730e99)) (q (w 0x1bd40f28a8d0e36 0x62415782c903d2 0x3f420881030316 0xabc16481e503d2) (w 0x134c06c41899372 0x62e1cd86f50f42 0x24c0c2871b0ea1 0x21ac36f88788127)))) (q (q (q (w 0x24c0b28190830b 0x1aa42e281890316 0x3f437d841119c6 0x1ccc3c3839b0206) (w 0xb2c4de87811372 0xabc16481e903ca 0xa741c587831486 0x51c3a440938356)) (q (w 0x354172841107be 0x7a421d81850126 0xb241658c1d03ca 0x26f44d8828507e6) (w 0x1e0c4dc89db1486 0xa741c5872d0f02 0xce4157885d0736 0x21ac37488728127))) (q (q (w 0x1bc408182e4828f 0x173438d87e507be 0x338c354841702ca 0x26e406a80d70822) (w 0x7940f580990f02 0x307415781ab15a2 0x26f40d582af15a6 0x265a04cc0990f06)) (q (w 0xf7a0c4c9670dd2 0x2b44547871b03ca 0x5940b581670f02 0x59606b80d5055e) (w 0x1dc43b282fb11cd 0x2a0441281610402 0x3540b28acb161a 0x28b20b0c689055e))))) (q (q (q (q (w 0x10c420b81630e36 0x1aec5658ce3097a 0xa4c4ed88251b26 0x3a8c3ad87650516) (w 0x1a240b08ad30596 0x1ba44c2899902c3 0x25a20b2c2af0dbe 0x257c4b186dd02c2)) (q (w 0x24c0a3818902ca 0xce4157885d0736 0x1aec30c8ce28127 0x1d6c3b289db104a) (w 0x1a2415782cb1d46 0x256c0698baa828f 0x107c25b41619a46 0x197c21f85590ab6))) (q (q (w 0x276413a84ab0346 0xc4a4851b022e 0xabc1cd81e303ca 0x34d2001c95b12be) (w 0x276432d865f0f6a 0x1aaa0b2c51b022e 0x302c2e3824f02d2 0xd141cd80030df6)) (q (w 0x222c4af8347069a 0x26e43b08d23069e 0x69c3b288250eb6 0xb2c52187830722) (w 0xe14e82af02c2 0x1fe2e3807f049d 0x68c28a83b30ef9 0x109c1218113012e)))) (q (q (q (w 0xe6c26d84d3145a 0xe5c4ae416992be 0x5cc00f821d0406 0x1aa4355814d0b7a) (w 0x1fc605872902d2 0xd14001801d03d2 0x222c4af8347069a 0x1d14691895b069e)) (q (w 0x20943b1870b0ec2 0x6d442481a70eca 0xb2c52187830722 0x365c14e82af02c2) (w 0x317408981a08007 0x342467085590d86 0x1aac4ae85bd0a8a 0x2f3c0a181630406))) (q (q (w 0x304400180b7131e 0xe440d381651292 0x1d944dc8783104a 0xb2c3ad87631486) (w 0xa74691895b02c2 0x365c4b3888b12c6 0x2174177867f0dba 0xd3c1a28339055e)) (q (w 0xbb40498351030a 0x140c29b40038d06 0x1fe32f848e803f 0x219205bc50d1d8d) (w 0x348c4bb814d875a 0x25a44cf86e91332 0x1a0c04983510006 0x23ea001c33905de)))))))) (q (q (q (q (q (q (w 0x241c4818d23029a 0x1a0c00188f90dd2 0xe19c82ef05da 0x192416481e31acd) (w 0x26f435586a90b7a 0xccc47d87831486 0x242436e89030f1e 0x22040dc84d9008e)) (q (w 0x217447f8861120e 0x78c2de8d668127 0x290c4de82c90d56 0x21740dc83910f06) (w 0x35444374161855e 0x26e44de89b10d56 0x2b443c0878303c6 0x21641a781b30666))) (q (q (w 0x586157885d02c2 0x26e451c893110d1 0xccc569878101a6 0x136442c834f0366) (w 0xa740b04163855e 0x2620b0c85d02c6 0x224c4398099869e 0x21741cd816102c7)) (q (w 0x26c4310898082c3 0xd3c4d087811372 0x58443b8897065e 0xbb419c809310ba) (w 0x1bb435b839b0d06 0x8320b0c0030a4e 0x21dc5788165853a 0xe0c446416992ea)))) (q (q (q (w 0x21b40dc82d91a46 0x5840b481631a46 0xbb404982af10ba 0x1adc19c839b0d06) (w 0x58600185270dda 0x136458680991131 0x11c43c40998372 0x1b74180809910b2)) (q (w 0xe6c04981610c2e 0xce442e82ed0d06 0x47417440938006 0x259c45689748133) (w 0x16fc2c6861e82c3 0xd841038e4c82c7 0x15c4031821082d3 0x1b6c45941738ae6))) (q (q (w 0x11c46898e96830b 0x64629a84830d2e 0x243a0d0c31b1771 0x6d402842078056) (w 0x77c0f0866480a3 0x90e27f8190843b 0x2ac2127c5051e85 0x252a139c55904b6)) (q (w 0x15ea142c9550b1e 0xb6633a84a90cbe 0x12ac25784c30a45 0x4ac091839c85f7) (w 0x11d415380b48257 0xcbe6058bec8603 0x20545e4885d11d9 0x19c428383fa8667))))) (q (q (q (q (w 0x15142cb85708707 0x16d42a643978cd2 0x20ac41687cf0fb6 0x150c70185ed144a) (w 0x39b447543f38b7e 0x104603d883c87f7 0x12b221dc3271ca1 0x194432d868719e6)) (q (w 0x10341248a2c887f 0xcb2124c625043e 0xa5c51684db053a 0x133c1fa42498492) (w 0xb0409180d0865b 0xe8425441238912 0x1aec3d44457873e 0x2d72244c5eb0c02))) (q (q (w 0x1e0224ac3510d12 0xc6c02344ed990e 0x14f62cb855a8a1b 0x337a2dac31d008d) (w 0x308c35485d18d16 0x1a342e845e189b2 0x197c34082d08ba3 0x16f45d58d1301a6)) (q (w 0x15da2fdc3ad0d4e 0x19d41e481dd03c2 0x144466346239162 0xac46e46278a2e) (w 0x18de3748da08c63 0x87a1c9c5a10725 0x1d1c0f38d17048e 0x18e640487cf1026)))) (q (q (q (w 0x19fe0f081dd16e9 0x233c6918e351171 0x7840ed822f13fa 0x1a062d28cd3118e) (w 0x348c45c85971c69 0x7840ed822f0d3e 0x85c5574693918e 0x20cc3c587650716)) (q (w 0x5c1a881b70912 0xc743448013001a 0x2aba10bc8b5117a 0x1efa244c35115ca) (w 0x3400b86ad85da 0x1f7452c46f18026 0x12243b68293061a 0xd440f589b11aaa))) (q (q (w 0x1f8c3d188d30de2 0x5c006801305de 0x18dc10b44899b06 0x3ccc4698c97119e) (w 0x232c334859b0ae6 0x1bc445e81dd03c2 0xbbc3f187a30912 0x5c00680131196)) (q (w 0x15cc3148d84842f 0x16842ac81dd0cd2 0x22d2244c1e103b6 0x234c1578203150e) (w 0x1a1466987bf0dd2 0x4c006801705da 0x15642e988cf063a 0x1bce0f081db0b42)))))) (q (q (q (q (q (w 0x1a243538d191049 0x199c46986f106a2 0xc7424487c30de6 0x15642de85d3119e) (w 0x76c10b88b90b42 0xbbc3f187a303c2 0x5c00680131196 0x1f744198eae842f)) (q (w 0x26c42c3876d0ee2 0x17b437883510406 0x4c17787e30f46 0x85c4638017001a) (w 0xc741c544899196 0x1a0634088b88ba7 0x26c43b6874515ea 0xbbc3f184890f52))) (q (q (w 0x5c3d182031196 0x85c4638013001a 0x199c36b86128de3 0x233c69186808c27) (w 0x8d437883450c26 0x1ea42b08217118e 0x232c17787e30912 0x4c00680170f46)) (q (w 0x3400988cb0d5a 0x1b5c7114489802e 0x7840ee8d850b3e 0x1a4c4678669046a) (w 0x1f8c10b8489117a 0x5c3d188cb05de 0x87210bc013001a 0x122634a821d8902)))) (q (q (q (w 0x1a063448bfd0d75 0xc8c44e8a1705b5 0x76c0ef830b063a 0x1ab620b84dc8d27) (w 0xd141a880990f7d 0x4c00681df002e 0x1c240b146f183ba 0x16743ce88c7053a)) (q (w 0x4c00680170b32 0x16fc14e861e8de7 0x1a9c20b8e3e8e13 0x2b2c664834b06aa) (w 0x1ee45bd86810d12 0x26f44ed87f70e12 0x1e744048807101e 0x188c3498ed90cfa))) (q (q (w 0x4c00680170de6 0x1bce46088ab03b6 0x5c76c858f0f39 0x76c384c013001a) (w 0x19dc32946f38de6 0xd441ab87bf10fa 0x340ef8017068a 0x22f2329c1dd0026)) (q (w 0x1bcc3d147198de6 0x22f4009800d002e 0x21f44438a268de7 0x1ea43df834f0e37) (w 0x77c1a286f10132 0x5c00687bd03ba 0x1c6c3de47298026 0x1c6e0098017001a))))) (q (q (q (w 0x6cc1bb83831169 0x19f4409878b071e 0x1e8c11d823505ba 0x5c006802b0f7a) (w 0x12aa1bbc1830026 0x1efc04c811d0d92 0x7740ef871b06ee 0x1e8c01587290f7a)) (q (w 0xdde009800d002e 0x1dc44ed8e3b0f7d 0x204c40380fb023a 0x1854220867d0956) (w 0xa74394837711a6 0xf242be859d118e 0xac3de86230cea 0x8d42f586f3119e))) (q (q (w 0x4c00680170f46 0xf2433f4377917a 0x1edc2e4879e8707 0x1e741c586a71636) (w 0x202476c878b137a 0x1a4c27b84f11026 0x22ac0ed8e050cfa 0x22f432987191182)) (w 0x4c01588cf0d12 0x76c384800d002e 0x188e45e83831162 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,9482761497892474323009),(2,122607224676495),(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(15,1013430326641557663),(21,16979533911),(25,12080947341),(35,4685909879624235917343),(36,981897982156251301),(39,1468220762757849127),(40,4464580475936642932753),(41,9408956502805039865976),(43,127557309071495),(47,74357498236005667501695111),(50,6247244631740855145399419461148678),(59,13208422760010325221414),(63,1859780),(64,33852911673054519103692804),(67,5132068672287477046336167588561041),(73,9482761497892609032257),(74,1026938368556441637),(76,9076766462650871070886),(77,72845455265533977341075592),(78,7637744768021773295752),(80,74357461157846294518292615),(81,1491011),(82,36574175475913290428948497),(83,138554573168781),(84,2150185509078721687468452836917285),(88,72845418376549429549342860),(91,1013423726350557329),(93,1724914395572043808),(96,74355948493304302285168775),(98,1876149),(100,87970997756040),(102,100067639189659),(103,15369650313),(108,126112335646474244),(112,968373436358566035),(116,945894393560867997995703713830),(124,945865335302799494),(127,36573843258876828470976529),(128,14647106643980540108804),(143,100615985537171),(145,968374535534575763),(149,7932987261437885997188),(150,7896021713497137275014),(156,76775276074692850508816437),(162,9482765963555997745204),(163,2576175538828136249009048058765332),(164,144296839149681463164869650319338067173403),(165,29318849481636657039179805),(166,15571132596),(168,626473226191561373581543989405),(169,67103463518288104782012566),(170,8080475631340185878675),(172,16644489269),(173,1876183),(174,20771337609745775615891122542405337132),(176,9298244455434923311200),(177,13577366650333441073200),(178,34155881083301065054896157),(180,314473646274736963223181254703),(181,11806335077677747380245),(185,74357719601440902302056622),(186,1866130252360779871084523250941964),(194,631425893449107672498691563726),(196,9482761497890326970464),(197,2535563671855190644012429787316228),(199,38387564200851427920691238),(200,1153060607929073883),(202,1761461),(204,1148557009375518910),(207,68010157747890537482051728),(208,314473343821745462803484106781),(214,711654512695975969),(216,626470203840244957347201654932),(219,38388006895667805359087654),(232,140203907621071),(233,13208413748962578186278),(234,15237582609869884022815),(235,13208413748962577801223),(236,1148554810352263390),(249,314470925970277392872976605222),(250,98967590576260),(251,125355869642884),(252,125356406513796),(259,139102583201856),(260,11437445226701466550279),(261,702640713217089569),(262,30528955906382802507399197),(264,100067236438150),(265,4058747622506614882342),(266,126455515504774),(267,1335416),(269,132505782591621),(270,137455464013987),(276,140204444623079),(277,1148557009308385505),(280,105015575683230),(281,13577312602189103489072),(284,1072164276793173001993076531253),(286,1657456611449176144),(287,102266259734690),(289,1153060607929049303),(290,1441205211435089937),(292,18481602077245201230016834337777718414318681773814201830457382),(294,13134550210374361653293),(295,140752589611215),(296,8707908163813707776177),(297,77078356138428975969394850),(304,1139542662422372509),(306,4259926916113631044250770283098939186424872991),(312,14610298723676822274079),(313,8707908163813707776141),(314,1108007568822427798),(317,77380661380295180246335647),(320,999887088878067859),(322,1117018066275606614),(323,11843381700307326525471),(326,596755107654527193536763691024),(330,89071113371793),(332,1000352269977598010409147957277),(337,277330607695589446404865884176),(338,8892168410377017901201),(341,72543223797119520225722504),(344,257522056057354327554863267872),(348,130868618329269356340879410),(351,9408979012556504391863),(353,837769598330101906),(355,1720444882952609847),(359,3514721),(361,1153054010859307153),(364,8781690632659889864870),(371,1711437685778645052),(376,544996034964373574),(377,1032535083889495148391741956102),(378,25569468520),(379,14020336212679850819691),(380,127008023134358),(381,628947897159989211547749826710),(382,1657456619904917569),(383,74357830281905344760897734),(384,8892109854234201129096),(385,14899929271),(386,27649843304),(387,11363487112521276694548),(388,9335174033410109513908),(402,262463237855265752723526688774),(406,1010196854899879905402200621122),(407,8194355942810861777645007886712854),(409,623976187217643460593279434784),(410,139104932913377),(411,77075699505508196780597405),(412,1157563659410702388),(414,106389051208812818512216095),(416,13208337187768711503919),(430,1720444882952609823),(435,140202430685341),(436,860288145685758111),(437,1148522920622260386),(438,1148522919883980959),(442,77380661420846272550281435),(443,131402579255398),(444,1148557008301383839),(445,8458527407222818155194184406114310),(446,402913099930017104502027388348659302285316),(447,314474553079809160784839688240),(448,108505778346419773397311553),(449,130857387614371),(457,75264524633102766765932676),(458,8560320690527531335812),(459,1121527164602982598),(460,15369650309),(461,67),(462,887298196832829572),(463,896305396087570564),(464,950348591616016516),(465,5132058759699407531524040141357188),(467,178125984538628),(473,125908712800453),(477,9482747918919911505949),(479,1468220762757849094),(480,1468229558850871302),(490,1035945575865442438),(494,6247316433774291003500496737894420),(495,262463237744594294381683556356),(503,1513271053555212304),(504,17114521807),(505,38388006967746843095375966),(506,15053020595190753755202),(509,98964100087860),(510,932334193106534532),(512,14020088513049668362285),(513,986377388634980484),(514,1711436585125773371),(515,119860593524899),(520,98965240840208),(533,1044962121035686024),(537,14093884489946423287870),(541,1387177408264028205),(543,14094442994028134785086),(546,609136323133350497794323972231),(552,136905774579814),(555,74357129229031411410845828),(575,886454532439467932373360197636),(580,1148557009710932131),(581,631424986754742959874925396127),(586,314474553079768606944965091376),(594,10920981455572914454536),(597,122060220711062),(600,123709488226454),(601,15503909011),(603,1008926177124515936),(607,1108009217821393055),(608,130568489947322884614144026),(612,24093073512),(613,1212563),(622,262472305979671133941301526556),(625,122408425186410819356295234),(629,14093884496543895789647),(630,1445725307562344510),(633,122407650373614628820762655),(646,4685909879623765975069),(656,819740898182479925),(670,9187519006130528878756),(675,15436906723),(681,9445872513349582594236),(682,1441187617906622493),(687,15237452002731508555814),(694,72845344589573134576918664),(695,11363649248705133125652),(698,1071984270166769830),(700,1612349146651205687),(713,262474421489161483201370275844),(725,139104395993248),(728,227056332455986),(730,4686035998006323879967),(731,1085494518890414276),(732,14905446623357811671084),(733,1134987379641188476),(742,13429734148748914294828),(743,122113314174702019078783005),(744,37783470270965980770877486),(745,11806479192865823432752),(749,1153045214363123871),(752,63140865380791356107833936900438474781),(754,88517128732700),(755,1135039063399170220),(756,1135037413527748780),(765,114859317089132219013234741),(766,13503584177088541343790),(767,311994441502579288907440308268),(770,38387896273748508990152742),(774,140752589545632),(776,9408965512752537133215),(777,77078356174462170967818414),(778,1144046262788145326),(784,1121523316177952950),(785,8781384335652117332033),(787,9408843898519966613556),(792,1139528365549494324),(795,136905372786913),(796,13909313462569875644454),(797,136349240860792),(807,32039854985043497856811012),(811,1108003719927357575),(814,1130507972356915350),(822,136905774383158),(832,4686036011203483729982),(841,89618586804285),(844,1720477),(846,1148555905367113890),(848,881451091441421184915596673085),(850,113945870734198511432958029),(854,269902968640626434001976442908),(855,123708950970527),(860,277331515939669825596911108140),(869,127558718456006),(870,9445881522749001294014),(872,1153061708313116862),(873,14093884498192089202719),(888,9076766447803705073727),(890,1787965337157812228),(891,1860020734655873062),(892,1751958533056086060),(893,1823994134176776196),(894,3318039),(895,1842008532686258180),(896,7748447747163028619411),(897,1769972931565568044),(898,15385147558008749203476),(899,1121527164670107874),(901,3514653),(902,11843318661460032880688),(903,1396198901304148006),(904,13208364209916566986790),(905,3318025),(906,3350793),(907,9408979023553701355727),(910,7748194942241286616875219410231340),(911,3252503),(913,139647976980532),(914,3350807),(915,1387164214124494868),(917,3416349),(918,30527775301255134706024496),(920,3547421),(923,3514655),(924,15369691284),(925,9445872508401713111244),(929,3449129),(930,3481897),(931,3547433),(933,113945944521174806136946767),(934,1783483730447679532),(935,14942340130748496445506),(936,1819512527466643500),(937,1842030525603495980),(938,74357498236005667501957255),(939,11363649242107861958661),(940,15503966423),(942,6567757048903082606739),(943,37783433305389451108974621),(946,3547445),(947,4169419059958542409775),(949,3137847),(952,3547447),(953,1067448230181314708),(954,1148557008704381135),(955,3318085),(956,208915598762076),(957,108313439338637),(958,1044961020786147460),(959,1333122666856620037),(965,3547457),(966,3318087),(968,3318097),(969,3318105),(972,118210789040263),(974,1026900988382969956),(975,13540387581146570522690),(976,14610298737421724516418),(977,80273342496832),(978,1134987379439861884),(980,1143994578694602878),(982,3383639),(984,3449175),(985,3514711),(986,1121523315976626358),(988,1080944183911415920),(989,19647258425752038611853334),(990,963850593599782998),(991,819735405523927094),(992,38386973832963681350451231),(995,36574175475930882816516125),(996,1008886589873487968),(999,3416421),(1000,3449189),(1001,3481957),(1003,1400681610881777724),(1005,3449191),(1006,3481959),(1008,15503908887),(1009,810728206269186100),(1013,21104030009139818081447655068085469228),(1014,657604719426961424),(1015,1333122667527708677),(1019,3481969),(1020,126039962567258717861355540),(1024,9408979020803848028308),(1025,38387859353240412604334111),(1029,140202833797270),(1030,140752588628001),(1034,4464580475937112850464),(1035,26296534901074886576562205),(1037,13208413748962578325511),(1038,13134568226422339960885),(1043,4685954937063738163236),(1044,15385052987364913676341),(1048,13134568226422339477509),(1052,13208440776058035019831),(1053,132506655137927),(1057,15503909014),(1058,10872848518),(1063,138550612820022),(1069,13208440776058035019846),(1070,1134992872366907445),(1074,127558718357684),(1075,51177427936563469212387987540404125700),(1080,1148550411634393254),(1085,1148554810352263394),(1090,1441256888481579056),(1096,123705862897680),(1101,77078319244940828349309135),(1105,99516675047556),(1107,36574175475913290294747165),(1108,6247244621162532862840330510303238),(1110,132506520920200),(1111,4612235510912603635741),(1115,4685968444011913281567),(1117,114861087508177387602190381),(1119,4612194975767178092576),(1121,1387144422915153940),(1122,140204713124028),(1124,114861087508177387602452557),(1126,126459139006569),(1128,14093884491595489198127),(1133,1117012568181407864),(1145,1876115),(1146,132506520920197),(1152,8523220008206863573127),(1157,130869725246509817381969958),(1158,887309742778802308),(1164,139104395993245),(1170,1116993323036344440),(1173,8707894651363544957069),(1174,563012082606768181),(1175,140204713058533),(1176,11437373174605322534943),(1177,1603338098971279413),(1178,77075773310498890396647488),(1179,8560329705973257527462),(1180,77078356138405333248000157),(1181,4686035992508094652447),(1183,1116972980930379896),(1184,631422264494694302494345109649),(1185,1148541615004549255),(1186,140204713017569),(1187,140754603188397),(1192,114362498449553),(1200,88512699531280),(1221,1387137825308385300),(1225,9297839136966555172918),(1232,11806208974138932191261),(1234,123159664599104),(1235,1008923976489967670),(1236,139105000063037),(1237,1720444885033271358),(1238,14093884498192089145375),(1239,6383316631413488566420),(1240,1396172513494884405),(1241,3023205),(1242,1148536116574019782),(1243,886458763716739087168616841238),(1244,3383607),(1246,3416445),(1248,138546787041332),(1249,131401304367238),(1251,1153061708313116883),(1252,539801403477270813582543700101),(1253,1396183508611162134),(1254,8302039248048467902494),(1255,2056340),(1257,11437373172956055117855),(1258,1040457421964214408),(1259,1148539965200285846),(1261,3383679),(1262,314474552489432276284576596023),(1264,14429888645),(1265,13614260143428863828028),(1266,37388391492415612455351320516559511687),(1267,140204713124076),(1268,1157562001754161216),(1269,1605789),(1270,3137913),(1271,1720501),(1272,3121473),(1273,1157565308677881920),(1274,1157562001888608320),(1275,140753663434974),(1276,1144034166146474110),(1277,1148557008301367469),(1278,140204713124072),(1279,140204713124071),(1280,1157494381789249600),(1281,2548021),(1282,8523395679379461947524),(1283,11806353092076257116189),(1284,1720525),(1285,1148557009912430780),(1286,1134994527406293116),(1287,14093884496543291547703),(1288,3137857),(1289,140204712927420),(1290,2629943),(1291,9999646748),(1292,1679508),(1293,767606847874518221259964399634),(1294,14020088513049064480837),(1295,140753663434912),(1296,1387138925356941332),(1297,136905774579798),(1300,136349442048052),(1301,127557309071505),(1302,262470492037476332793191841836),(1303,34155880939183128199823380),(1304,968383332164452484),(1305,140754468945981),(1306,87971467542664),(1307,4464580473187998277652),(1308,1761428),(1309,9445872513900076630220),(1310,140754468380829),(1311,716158662482231432),(1312,127557107761288),(1313,3416373),(1314,1108003719927218311),(1315,38388006850631808615448607),(1316,72544293960492768682025108),(1317,88521222914112),(1318,88521222914078),(1319,132506654990502),(1320,3449209),(1321,3088705),(1322,21542936680),(1323,36574175475913290428973073),(1324,108202661339683947196882988),(1325,140752589668511),(1326,1013396237888684168),(1327,3383655),(1328,4612194981816908046389),(1330,13171443699621292458022),(1332,1153061707440586911),(1334,1126021967331434643),(1335,19647332235249081842450464),(1337,37783433282875301464145940),(1338,75264709141079201391853767),(1339,87970997764241),(1341,106389051217826614903808017),(1342,3456759802610970310560007358970267057571020804),(1343,135254830145686),(1344,314474552304843223513463930918),(1345,9408947493956518133919),(1346,14020088513049399885857),(1348,16710549556),(1349,11437553318590417354790),(1350,34714098371530974360876913147404806476809793323014),(1351,38385793119740276106379296),(1352,633901773896041289189545140277),(1353,178128199131140),(1354,34155880939183128199970854),(1355,1085497268072390852),(1356,15385071003414905135124),(1357,127558718603428),(1358,2271904730338006202848682145497134),(1359,11806488217657465503775),(1360,9445881522749001547998),(1361,38387896201690914952200230),(1362,77380587593332631719485585),(1363,76171182117838041390874820),(1364,1139514621721690274),(1365,1724948484660625468),(1366,76171182117838041390874757),(1367,1387141674270367780),(1368,8707908163813707776172),(1369,257522057164172478927826354196),(1370,9224371956382669463709),(1371,1139538264443338957),(1372,1396149973036736550),(1373,1876125),(1374,9224480046622017282231),(1375,1396163717401862163),(1376,10920940903933002678277),(1377,1387164214594297909),(1378,11437553318590417379366),(1379,127008694263967),(1380,15237582613718174720022),(1381,1711437685778513980),(1382,38388006895662307465281567),(1383,8855464076159572877366),(1384,19647332235247982129479712),(1385,19647332235247982129446932),(1386,9445818464106941382829),(1387,5192928284126082183797983338430668),(1388,100067437764742),(1389,37783433354935644885319712),(1391,14020088513050473668653),(1392,1135039063399170237),(1393,122060220711071),(1395,886458763938104537795170590758),(1396,940942028867007175288410374204),(1397,1445724207111176252),(1398,9482747975546707083364),(1399,1157565308677881968),(1400,1157562001888608368),(1402,10920981453923647135782),(1403,10957834409676634619940),(1405,69822771817639228533178503),(1406,1720444882952634419),(1407,11437373174605322436639),(1408,9445881522749001547966),(1409,127557308047429),(1410,1396146124611698710),(1411,1720341),(1412,127552476291141),(1413,1044961022799282309),(1414,38388006873149807557795872),(1415,140754468503740),(1416,846764701547470995),(1417,1711436584052031539),(1418,15790975927630359339028),(1419,824246153520529555),(1420,1387176309222187028),(1421,14020088513050473963580),(1422,1134986279256596529),(1423,11437274089915827929119),(1424,14020088513050473963612),(1425,1135011022027194523),(1426,1441187618913255441),(1427,19647332212727234408218646),(1428,140754200355045),(1429,1013428127618302111),(1430,1212485),(1432,32644834507279760959520804),(1433,14430011540),(1434,3137895),(1435,8043748802220791185540),(1436,14093884496542821785631),(1437,1153060608935755924),(1439,9445818464106941358256),(1440,14093884496544566927454),(1441,1121523316177813670),(1442,1607853794636169276),(1443,38387859353256356462649382),(1444,135254360244374),(1445,1144046262788087982),(1446,6936754985170774499476),(1448,279807698323500495343442067494),(1449,21104030014092485154287791127778484272),(1450,38388006967746293204910118),(1451,12617996332615759978518),(1452,7748766872050630666602952947974206),(1453,140752589529248),(1455,1153060609605869629),(1456,9445818456959444705440),(1457,9372081014208897974367),(1458,9933234309),(1459,4686036011203080978492),(1460,9445872513896787853474),(1461,9076843046387410083975),(1463,14094467253),(1464,309521886228293921513503588400),(1465,9445881518900173889726),(1467,14430011573),(1468,1067447680156934276),(1470,1013430327111630998),(1471,131956697145449),(1472,8855256897381701705751),(1473,1153045214563803169),(1474,13577312605488242360385),(1475,38387453479834795660148768),(1477,1044962121102721159),(1478,963870386419851397),(1479,1071984270166769703),(1481,131951059542065),(1482,6936718953624775065733),(1484,8781650092015765151889),(1485,1135039057157390385),(1487,6494006103054195196039),(1489,1153060608466002139),(1490,4464580475937247166496),(1491,14093884498192089227295),(1492,9297978754048064987190),(1493,1876116),(1494,1026940575633997924),(1495,9297978755151536250903),(1497,15302172813),(1498,140754200363223),(1499,36573843258872980180303901),(1500,38387859353240413409640479),(1501,8855473082259450224692),(1502,1144014365272825887),(1503,11437373174605322559519),(1504,767595366621231942009599991839),(1505,36573843258876828940754973),(1506,8855464075059792781364),(1507,8855464076159304409142),(1508,810733703222796349),(1509,77078356174435229577347228),(1510,1144032512986611838),(1511,1396163716931960851),(1512,824257697989820468),(1513,13909353997715502661680),(1514,126035128867289459990429732),(1515,10872938653),(1516,124826276857169123925016631),(1517,123709689569415),(1519,123151745204276),(1521,1333157305902301220),(1522,1144031963700273247),(1523,1720444883154198590),(1524,123314603042287727034376258),(1525,139104060145843),(1527,131948911771676),(1528,1441214007528095776),(1529,9408852910117267865652),(1530,38385793119740276307787798),(1531,13577312604388730732609),(1532,136354743591017),(1533,25233924209),(1534,25703686248),(1535,1441221704109383712),(1536,9408947481311798935711),(1537,13208337187768711561271),(1538,13208337187768912887863),(1539,711647912471830561),(1540,14094344349),(1541,14905446628856175190060),(1542,119860593524800),(1543,1396183508611162150),(1544,1396163716932059143),(1545,1144034165945630846),(1546,7674638256169058181253),(1548,11437553330685045162015),(1549,25234841721),(1550,208924121587772),(1551,968373987589931036),(1552,1711436584052072507),(1553,1711436584052023325),(1554,945897415875457571913424764975),(1555,307042983687519092713074475052),(1556,1720444884026613847),(1557,342311506240749574),(1558,9408979023553701462238),(1559,3763487110841554223108),(1560,122060220588191),(1561,1603340298196131876),(1562,9408979020803647135934),(1563,113945944440104512735682615),(1564,11437229051170506792998),(1565,2576128491667288936085707345477676),(1566,114859759342597481028755488),(1567,1715907196317302832),(1568,13208337187768711176199),(1569,13208337187768912715823),(1570,4464598511778850947140),(1571,178126320082948),(1572,77380661380308928101482672),(1573,13134568226422474448964),(1574,1720444882952659003),(1575,2023629),(1576,8560320698774741164228),(1577,815240053776629790),(1578,981897982156128310),(1579,131951395651696),(1580,14020088513049668231213),(1581,11806488233050628382752),(1583,1135026966690889852),(1584,1135030815786934396),(1585,113945944440104513876533303),(1587,1148557009375109293),(1588,140204713058492),(1590,1035947774888738918),(1591,2271899778577775274351287710793772),(1592,277332120402588641210264829996),(1593,13134550210374361710597),(1594,1819512527936503857),(1595,981902380337037398),(1596,118211594346631),(1597,14093884498193834369086),(1598,519972560299795235629690440237428496515116),(1600,74357498236005667501949062),(1601,3800484181233130405896),(1604,1612345298226110519),(1605,14094540948),(1606,945861454206631246657548664926),(1607,122060219670551),(1608,1085494518219407496),(1609,1117025213370474616),(1610,8486529193585601749044),(1612,1139547611097530583),(1613,2941239),(1614,762648444787428043440544735285),(1615,1116979029250982008),(1616,1004420928095117376),(1617,70126220933327874010955926),(1618,9076838533990616055943),(1620,127556637491333),(1621,1711436585126035547),(1622,37782916774043986845630496),(1623,544992732737994760),(1624,127008492937366),(1625,1044949476047986823),(1626,1085495066833854599),(1627,72544109475047531231707272),(1628,72544109475056877080543368),(1629,15237582613717973393446),(1630,31132238211059700178616342),(1631,115461875736723),(1632,10920940922625841299492),(1633,13245334237813953413158),(1634,14056927951404959326309),(1635,981897982156111924),(1636,1720444885033402462),(1637,52292129844532700460974216),(1638,140202431144134),(1639,1153061709319905485),(1640,1876187),(1641,140204444623080),(1642,1144046262788169902),(1643,11437445232199360462895),(1645,716158662347915399),(1646,9408947495606859612358),(1647,309519165997544756919495245870),(1649,14020088513050138124341),(1650,206716307038309),(1651,77078356138423475055640735),(1652,4219246330294658346999938901147780),(1653,140752589545631),(1654,122060220711095),(1655,13245334269700461748262),(1656,14130768977492731273276),(1659,147),(1660,1044961022799061125),(1661,1108007568553951415),(1662,111225344855152483302383633),(1663,950348591616041092),(1664,65894242622850079749456006),(1665,115457101755155197662339103),(1666,62870636653085369849487496),(1667,1035953269560516713),(1668,1121526065091354820),(1669,11544076436),(1670,136905171460325),(1671,1761476),(1672,1148557009912316094),(1673,1876178),(1674,1616862093402554430),(1675,1603340847884836900),(1677,10921017483819506597896),(1678,20871848040),(1679,9224480049372071608498),(1680,1720453),(1681,563012082606809141),(1682,38387859353261305942777911),(1683,140752589668501),(1684,1044962120431427623),(1685,133),(1686,1286277),(1687,1387164214594281492),(1688,15101313169),(1692,1468229559052197894),(1693,1108018014988288207),(1694,1148545463832297679),(1695,10957937993567776989237),(1696,9445881521099398504670),(1697,17114521759),(1698,11806488200064943972400),(1699,87970997764229),(1700,9445881516150522241214),(1702,15369650324),(1703,1040449725517054102),(1705,27918278760),(1706,4685936921012873895984),(1707,4464580495730872451108),(1708,14020088505352482988085),(1709,136904097587350),(1710,1013431975908991133),(1711,77078097838972647616594086),(1712,38388006967746290789048373),(1713,89071180570772),(1714,114859316620739711664037924),(1716,37783396443433098956496925),(1717,140752589553813),(1718,14905446628856040955950),(1721,13134550211474074664996),(1722,1607818055877165076),(1724,1108003719927685270),(1725,87421241950353),(1726,1387164214594281522),(1728,11437553318590417354774),(1729,17114800369),(1730,17181909223),(1731,1607818055877279780),(1733,19647332235249081641074710),(1734,1441187619047473169),(1735,8892344050210917433480),(1736,1121523315238346888),(1737,14093884498192558989367),(1738,1711437685778645084),(1739,140204444549345),(1740,11437553318590417379350),(1741,9408979024647776305248),(1742,140754200477925),(1743,140753663434911),(1745,115457101809195093984813111),(1746,14093884498193632993367),(1747,135254830145734),(1748,1108007568553951367),(1749,1080994217999245484),(1750,11806353092075787255839),(1751,136904097587335),(1752,16711868551),(1753,1761485),(1754,87970997764231),(1755,279807395833728110513388732462),(1756,1121531563320606945),(1757,1121528813937500375),(1759,4464580496830585421862),(1760,1153045214564442269),(1761,279807698323500494243930701892),(1762,1153058410315178213),(1763,13909417040410885677094),(1764,8744788127965018103940),(1765,586853704768434610782174871684),(1767,1153060609539743892),(1768,1387141674270367764),(1769,1400686560898859058),(1770,2023572),(1771,1761437),(1772,140754468626620),(1773,1008892638194090080),(1774,314465182133603519358027694100),(1775,140754468610253),(1776,140753663434897),(1777,38387859353240412604325917),(1778,126041880357604387157614628),(1779,311994743918519647700338982956),(1780,123705863176220),(1781,1441255788969967664),(1782,981897982155915292),(1784,1396149973305188390),(1785,127557309087889),(1786,262474420603564631530274086916),(1787,314474553079777614144354091056),(1788,1720444884026400827),(1790,1441214007528112188),(1791,140752589135967),(1792,1711436585126060123),(1793,14093884498193834369118),(1794,4686036011203080994878),(1795,8744801638765108428936),(1796,11806479219254303899693),(1797,1153060609606852813),(1798,14905541226988472623148),(1799,1157565307067269232),(1800,11363649248705133297709),(1803,14093884496544566591535),(1804,1026944420903944222),(1805,8302039248048468779060),(1806,520012275326686678888104799910442517905468),(1807,115464222261428487545389103),(1808,111225861386506744799559727),(1810,77380661434362016550019234),(1811,1139548161390158012),(1813,9150598490336890331256),(1814,9150598493085333971064),(1815,12618469214426065682454),(1816,8412395414831426732062),(1817,623994323909329235073576566948),(1819,1052373858783932617113202999300),(1820,9076843046387410321519),(1822,108203030288100962167349295),(1824,13577312604388730724400),(1826,9408956494009484279928),(1828,8560325195776425787526),(1829,1144001726661034110),(1831,1153054010859167904),(1833,8080394567646874599564),(1835,11806425167262682431505),(1836,279807093712908628154984661040),(1837,15680241428791619616816),(1838,720658413684662405),(1839,9408979012004332454045),(1840,115457101755155197461012511),(1841,136904633532470),(1842,486445391383289909),(1843,140754200477937),(1844,6247244621162532862840329503670278),(1845,103915929772164),(1846,16710631476),(1848,1029997548557217048855180664870),(1849,1026943868463816800),(1850,1144039658134380649),(1851,1144046255204147305),(1852,8855464099249048592480),(1853,1026919679208005684),(1854,1080962874736451636),(1856,124826276857169123925016614),(1857,1071984270166843558),(1859,1148554809681158351),(1860,38386863053418398359117856),(1861,38386863053417298511839264),(1862,79792683055667943508590596),(1864,100615985463441),(1866,38387564200847577482453045),(1867,9445872513900076630225),(1868,140752589553821),(1869,1139547610023592095),(1872,89071180497044),(1873,38385793119740276307787796),(1874,1657391190910001217),(1875,127557309087879),(1876,9408879922918536241297),(1877,10920981455022017789988),(1878,11474383779985841848385),(1880,139104932995303),(1881,1026907584580100126),(1883,1080987063992262752),(1884,140754468757692),(1885,8855473082259047522356),(1886,1139547611433074913),(1887,1139538264443338932),(1888,1139538264577581236),(1889,13154689157),(1892,119860593467456),(1893,1286291),(1894,127558718603397),(1895,9445849982152675156088),(1898,14093884496544566616111),(1900,15504023716),(1901,67405252188283597323616392),(1903,1794196),(1905,981897981686366262),(1906,139104395993293),(1907,1387141674538803220),(1908,1044961022732017800),(1909,6641535013599545688116),(1910,633901772974222058842762772532),(1911,507587455961990950708201242668),(1912,1071984270166507655),(1914,631419546256495280272453304372),(1915,51509734987502575441508606129532452868),(1916,136904701509780),(1917,122113314269300151913250848),(1918,125908243038405),(1919,9224371949235441213587),(1920,1396185707164639279),(1921,17614238568165740544017971682778382365),(1923,123155302629472),(1924,6247432815252508386790799877513236),(1925,62870046294216368882516103),(1926,1076480171736342663),(1927,8264843959344669630517),(1929,89070240841860),(1930,119860593524870),(1931,14631420108),(1937,1720467),(1938,124825391359385098349092908),(1940,1794244),(1942,11474338740137988890653),(1943,1126035160598937763),(1944,77380587629366378151846068),(1946,9445881522748598812820),(1947,13134969048988400787509),(1954,26296534901074885435695121),(1957,65894242622850078675615876)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2742718 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x348c44e80f1092d 0x16741ec879d118e 0x19bc2b9857b0b32 0xac46786230f52) (w 0x22f41bb83831162 0x5c3d181e103ba 0x1e721bbc013001a 0xb4432485fb03d6)) (q (w 0x34c07887e30596 0xe0e009800d002e 0x7442c984cf1169 0x80c7978569179e) (w 0x27bc3df86550cb6 0x7b40f5889d05d6 0x150c58d854f0f72 0x125c3ce83a50752))) (q (q (w 0x1a9c35484171756 0x2304009800d002e 0x19c68d45fb8afa 0x6f43f681410536) (w 0xb8c43e80fb1af6 0xd0c3df82031262 0x77c11782db05d6 0xddc3d1823b03b6)) (q (w 0x3400b80130056 0x2eac6be879c8477 0x17ec324823b0fc6 0x1f3c4de8a5f0706) (w 0x201c3b887470eca 0x19f434988131012 0xac46783770afa 0x4c00680170f46)))) (q (q (q (w 0x8ec6be87e28687 0x1d943a387710d26 0x341c3d1867d1026 0xac46783770ac2) (w 0x7840ed8a9b0f3a 0x8ee009800d002e 0x74437f832d1169 0x206c0f68c89056e)) (q (w 0x195432d87bf1e5e 0x7ac44e89ef05d6 0x1ee411d86490d52 0x312c2a785bf0b92) (w 0x297c24b83a50752 0x202440387cf137a 0x1e7468385430cfa 0x7840ed8a9b0d26))) (q (q (w 0xddc2b088c11156 0x5c3d1802b119e 0x8ee1a18013001a 0x19f440987651a5d) (w 0x2a6c3f1879d1a0e 0x8ec069869301e2 0x15840f081db0686 0x1e8c01588cf06ee)) (q (w 0x8ee009800d002e 0x1efc196c2eb1139 0x1e741d28c631266 0x26f41c18bab092e) (w 0x204c40487650f9e 0x233c2be867d0d26 0x3400b80130056 0x1efc179832c8687))))) (q (q (q (q (w 0x1d943ce8c631036 0x105c4038a5f1026 0x20244de86a71596 0x1a242b08d070cfa) (w 0x4c01588cf0d26 0x76c54d800d002e 0x8ec469834303c2 0x5c00983770f46)) (q (w 0x8e211dc217001a 0x201c52f88131182 0x37d211cc5810cfa 0x35f445d81d30052) (w 0x12bc1c583b91266 0x19e404c811d068a 0x7740ef82390f7e 0x1a4c24088c11156))) (q (q (w 0x1f3c40987650f16 0x201c52f8809137a 0x343de85810cfa 0x1d946978013002e) (w 0x1604349867d1026 0x4c51c87bc8473 0x1efa196c00d002e 0x3400b8679146e)) (q (w 0xf0c1d143438026 0xe0e009800d002e 0x37740568c071169 0x146421b8131025e) (w 0x12bc26f80050a0a 0xe0c25484070de2 0x874244869711a6 0xc6c19680d30686)))) (q (q (q (w 0x36cc6eb808d0036 0x8bc2c08239119e 0x12043d18377046a 0x4c00b800d0f7a) (w 0x76c2be8a9a800b 0x2c1c784412f83c2 0x4c00680171bae 0x19f440987650902)) (q (w 0x2212098c8b9025e 0xa7433c80990636 0x3ac46381310036 0x1e2c54d87390b46) (w 0x22e4097867d1026 0x7740ed81df000a 0x5c3d187bd03c2 0x2272002c013001a))) (q (q (w 0x5c3de8005032a 0x85c11d8013001a 0x4e1d9848e800b 0x381200bc58307e5) (w 0x16fc72d409989f6 0x4c6194892c825f 0x15920eec5ed116d 0x27aa027c567009e)) (q (w 0x1e541d341df874a 0x85e2678caa83c3 0xabc3ad8e370ec1 0x8be1b18e94843b) (w 0x2d0c2b98d971695 0x187a11ac6690b2e 0x15fc2f6868913c6 0x142461842398b7e)))))) (q (q (q (q (q (w 0xcb62398b2a8477 0xd0e157831d1b15 0x18521bbc29d071d 0xe0e2bb857104fe) (w 0x3a21d1c58717b1 0x1db43b887dd1066 0xe9e2cf8c8081d3 0x1892203c0051e25)) (q (w 0xe9a244c453053e 0x9645a643a78cd2 0x15963b9855d0a0b 0xc5c1958c251459) (w 0x291a2bbc4db09a6 0x1b6c0c845fb835e 0xf8c6288aa68c3f 0x7d401783e68c47))) (q (q (w 0x2a9c2ab825d0836 0x8cc2f98cc8805f 0x383446887508467 0x194e605838e87cf) (w 0x36543a585771635 0x20244de85bf0d12 0x203c3fb880713b6 0x43c08c87bc8aef)) (q (w 0xd0462183888cff 0x297c409878b0a86 0x2f6c78a4693900e 0x14fc28086c988ca) (w 0x1b7c378c5390c1a 0x1c60388f0a8de7 0x1c2635589f117e1 0x290c4de8b131af9)))) (q (q (q (w 0x1c6e0dd8b248e33 0x1ca652189bd1ac9 0x1cbe14d81af0721 0x356a399c6450d51) (w 0x6544ac473d822e 0x1d8e6e78b3a8e93 0xbfa3c7c2ef11dd 0x150c59842ff879e)) (q (w 0x1e3c4ce47958406 0x2eac01d81f88f1f 0xeb43be47ab892e 0x1eac01b81f90b4a) (w 0x1eae1d68aa68efb 0x3b0a3dbc2031609 0xeb41ca47b98076 0xa7475547c39a9a))) (q (q (w 0x1ffe18e8ad08feb 0x2422402c2c50ef9 0xa742e9481b85da 0x2016402899c9083) (w 0x21f601d80370925 0x20143c748858902 0xf2c60d83e88f1f 0xeb447987a900e6)) (q (w 0x20163c78739006e 0x28843d48c791211 0x12040f1872311e6 0x1d9439c803701a6) (w 0x12a239cc8051026 0x110633a85710882 0x2f3202fc05f1901 0x355a2b8c48110fa))))) (q (q (q (q (w 0xe9417c89830a86 0x12040f181f916ee 0x1ce42b88e7512ee 0x2aca0fcc8850f1e) (w 0x151449b45718a86 0x30c065817a8e73 0x20162428cbe82f7 0x205243ec4830925)) (q (w 0x221e4cc8e77053a 0x22b444fc0730f51 0x2d2452c8f311ea 0xa6c42b81cf00f6) (w 0x39d45d988150512 0x221e4438471114a 0xc8c44384b512d1 0x1dea443c02b133e))) (q (q (w 0x221c4ac477b84b6 0xa02443c78f03f2 0x72c2824281837a 0x3ac25a89691a16) (w 0x256444388790a0b 0x2562443c78f03f2 0x7e63c781f90a0a 0xcc0fa80971995)) (q (w 0x50406f80f10f52 0x226403d87b91c96 0x21e40da81ab10ae 0x7e644381a703f2) (w 0x14160be8b230301 0x5020fcc1f91241 0x86603382190e1e 0x1c3e19181b50721)))) (q (q (q (w 0x14f22b8c1eb0ae1 0x1fc54d453d8a8a 0x1fe1d681f90b46 0x124c10680eb10f1) (w 0x304c42b84830536 0xfb422d847508ce 0xabc490807f12ee 0x23bc2d382ed1212)) (q (w 0x1e3e25a899d05de 0x834443c69910f1 0x304c42b84830536 0x1fc4bb845b08ea) (w 0xbb448482af1242 0x12d44ce82ef11de 0x24cc1018a64914b 0x3b7a455c5830a86))) (q (q (w 0xf3460987a901be 0xee44558983078a 0xebc1d488a507d6 0x1fc4bb878f074a) (w 0xbb448482ef11de 0x1e3e25a899d0b4e 0x4f409b813f1d41 0x25623c7c8d30f1e)) (q (w 0x32a2452c78f1472 0x167417c8bcd026e 0x2b02455c4810792 0x15c43b0821d0e8a) (w 0x22942c180d30e4e 0x256445589830406 0x1fc4bb81eb0f1e 0xdec4434571855e))))))) (q (q (q (q (q (q (w 0x1d9452f81d3040a 0x19f44098809100e 0x260c2578e750772 0x22ac08e8921133a) (w 0x15c4484867905da 0x25dc3c789590902 0x1d24477407f80fe 0x1a8203fc78f00fe)) (q (w 0x197c2ad437b8c8a 0x156e1d685a51a9a 0x15c62d086e31e61 0x39624280e50921) (w 0xe5a350c5a71931 0xe5e2a2845114ea 0x2403c89d507a9 0x1d264d781f488a3))) (q (q (w 0x31223c7c1af1b19 0x1b7c6c248878dc2 0x22ae5e48708914b 0x22ce23585a70c85) (w 0x15540b686930291 0x2f24178878b0e62 0x21fc2a1881310be 0x19f403e80d302ee)) (q (w 0x125c0d3850f11c2 0x287c4fb85a3084a 0x18c447688d70752 0x236424c88b311d6) (w 0x15f42f5840911ca 0x18fc30088e30c86 0xf0c007414988d6 0x3b04470416d966e)))) (q (q (q (w 0x12420bbc57d0b1a 0xf0e26c82f1942e 0x14e2204c67b07f5 0x3bb2321ce4f1c36) (w 0x7143728e9b0bb6 0x1ba40e286428d27 0x2f245558d928c87 0x331a459ce6d1512)) (q (w 0x306245cc46d08c2 0x23745d388bb8ed6 0x21fc6cb8dbb11de 0x235410186430b42) (w 0x22f659488e305da 0x7cc5a9890b1065 0x23a42c3829d18f6 0x80c47288d9117a))) (q (q (w 0x19ac46e8b2911c6 0x365c47783510d0a 0x169446b82ed11aa 0x21fc27d81f2917b) (w 0x15c447486930b0e 0x23741a888bd11da 0x365c33588ef11ae 0x235410185a50d0a)) (q (w 0x1a4e59482ed11c6 0x80c2c387111515 0x1dc441687db0bda 0x23b41a88c7b1066) (w 0x1b7c47788d70dca 0x1c4634986e911d2 0x1c4638882ed11a9 0x2241da85650a09))))) (q (q (q (q (w 0x22f62a28aac8acb 0x5ea2b2c5450aca 0x156420f80a715c2 0x1f8c06587490a7a) (w 0x17c09980610aca 0xbb42a286690dd2 0x238c19c81cb0b2e 0x32e34986e50e22)) (q (w 0x28d45b583db1901 0x151433486e9154e 0xce40e5859705da 0x1a4c372871111c6) (w 0x372c684417b8196 0x15142cb817b0756 0x5020bdc71111c6 0x32c0bd80e719f2))) (q (q (w 0x165c2a283390396 0x1a4c372871111c6 0x5ee0738d468197 0x2c846c984bd0491) (w 0x26f43a287f71066 0xb943b4876d0ee2 0x125418885bf0d12 0xa741bf85f30bea)) (q (w 0x15e2124c58d06a2 0x2bac38743399a2a 0x1a4e3358da68acb 0x362a388c5a71b2d) (w 0x230656d87498c92 0x23b2463c5bf1792 0x14fc09d88c71e6a 0xd3c08384651d32)))) (q (q (q (w 0x1b7c06588e11512 0x23bc46e871111d2 0x22e429f4711835e 0x1c4420448c7839e) (w 0x23bc36f88c7107a 0x141c285887f198e 0x1026477850f0a02 0x1a246c98bc919e1)) (q (w 0x32c470867b07f6 0xfee544840909be 0x16341f98ef911c5 0x121424187e317b6) (w 0x32c47080eb0922 0xfec20484df1a56 0xfee14d85fa87e7 0x235c6c98a110f1d))) (q (q (w 0x21fc20484df06c6 0x1ba46f0883d0c86 0xfce54483f311d2 0x4ec24886551ccd) (w 0x23b437284098b56 0x1a5c66345fb87e6 0x14fc3068e971bbe 0x1b9406587630276)) (q (w 0xfce2fd83f311da 0x39622fdcd270ec5 0x112443f8bc9069e 0x14e429a81c50396) (w 0xa742fd88ed0b7e 0x32c4708e6d0b1a 0xbb446a88e907e6 0x190e08887e28bf7)))))) (q (q (q (q (q (w 0x17ee2fd83f313ed 0x216a321c11b0c85 0x28141dc88e30702 0x1c4644e86430956) (w 0xe0441cc8391511 0x235c37288ed11c6 0x32c47086e911d2 0xe062fd86df11de)) (q (w 0x10441fd828110fd 0x23bc476871111ba 0xfcc37488e90dbe 0xc06588e11a56) (w 0x17ec46b86e50a4e 0x34ac3f180db0282 0x1b9429380030396 0x36d206dc5fb11ae))) (q (q (w 0xc0e580db01d6 0x17ec46b86e50a4e 0xa0632f849081b7 0x4cc12481fb0ae6) (w 0xdfc2f580db01f6 0x1a0c2c6829d06a2 0x23b41c086691512 0x1b9447488ef11ae)) (q (w 0x23842fd86e90dbe 0x32e47288d90196 0x121402f80610fc5 0x2f4433484910cbe) (w 0x63a06dcd2b0b3e 0x1b5c3b1418f86a2 0x23bc273818e8493 0x39b454482030492)))) (q (q (q (w 0x23b430b80cb11be 0xb1c6db8cfc831f 0x17cc4ed87f717ce 0x2e1c3c087870bea) (w 0x35ec41e820b1cae 0xd443e0887f17ae 0x23544fe88ef09ce 0x1634176859f053a)) (q (w 0x63c47180db11ae 0x32c46f88d9113a 0x33bc19c418f91da 0x39b42f6883906a2) (w 0x282a1bfca890406 0x1f7c2de878b1bd6 0x15fc2a1857916a2 0x2a0a1c0c203053a))) (q (q (w 0x11f46e943f38cce 0x2fda23ec2b7179e 0x1f3c3f88c4b188e 0xef42b487d914be) (w 0x1e540f6847d0df6 0x80c14e85430b7e 0x3ab21dec7770afe 0x192434582e317d2)) (q (w 0xfcc46e8101077a 0x17ac605874d0ea6 0x1e545a881e703da 0x15fc2a1839b0b7e) (w 0x23bc4728203053a 0xd1406588df06fe 0xd3c43f834d068e 0xef61778e6d1512))))) (q (q (q (q (w 0x8dc4628bd7067d 0xef44768613045a 0x185c1a2834f10fe 0x2a247368561000a) (w 0xef6177837f11de 0x17ac58089471795 0x23bc33386d70702 0x23b40c7837f01d6)) (q (w 0x28cc745437f9cda 0x139c34c885f0372 0x399c47786510caa 0xdfc47486e31b06) (w 0x23b406588df1cda 0x360c474437f8406 0xdfc1a883bd11de 0x8c45e5437f9cda))) (q (q (w 0x23b41768d431bae 0x14446d98cc68703 0x199c1c08d110d9a 0x238a1c0c8ed0dae) (w 0x2374544837f0b3e 0x23b44fe88e10702 0x23b436b86671b3a 0x80c60783388703)) (q (w 0xce62bc87df0ee2 0x29fc289816d095d 0x399a1dec4811b66 0x4a41de43f38dc6) (w 0x21fc39e88dc8253 0x7cc45b84df09ce 0x23a45dd829d0b0e 0x80c06588df06a2)))) (q (q (q (w 0xdfc47041f391c6 0x7cc350857111ba 0xe0447788ed11c6 0x2c220f9ca8911ae) (w 0x63c5fb854b027a 0xb1c47085411b6e 0x1fdc686870717ce 0x17d42f989db0f9e)) (q (w 0x1e043c187870bd6 0x217c0dc838f170e 0x1f040bb887f17ae 0xd4446c889d09ce) (w 0x23bc06588df1512 0x23a414e859f0702 0x36a0bbc8ed1d62 0x5dc46e88430266))) (q (q (w 0x115a099c8d703e6 0x48650281270242 0x49e3b887db15cd 0x5de22f846b198d) (w 0x14e429f84ff1171 0x93c663418f839a 0xf2442d88e283e7 0x2dcc383424f8772)) (q (w 0xad41ef437f8cce 0xef66c188ea8703 0x23aa22bc50b198d 0x11f646f845f8196) (w 0x20b22b4c5a10d09 0x49e35d8833024e 0x285a2b8c1af1005 0x131433245fb82be)))))))) (q (q (q (q (q (q (q (w 0x30c06384ad0c27 0x151433a84810922 0xbfe33a82fe818f 0xecc2eac5d5152d) (w 0x1c4669586428d43 0xb0a39ec15b1cf5 0x1e643328615046e 0xf4c26286270af6)) (q (w 0x19d424086571b52 0xe643f1423787f2 0x151424080c7046e 0x1102009c4810026) (w 0x120400983cf0b32 0xecc24940138a8a 0x8de24080df018e 0x190c11b8ca50805))) (q (q (w 0x120444e83b70766 0x165443242378cea 0x4c2ca82ff046e 0x8de31389d68027) (w 0x21fa161c4711d75 0x19e467d42ff95c6 0x131622c8cc68733 0x1aea2cacbc91785)) (q (w 0xd14122461586a2 0x175e2eb8a968caf 0x120c2df8d1311c1 0x1f3c3f98bf68ccb) (w 0x23841d2857f1896 0x11243328cd1091e 0x276c5ac457f8906 0xd4418285ed14be)))) (q (q (q (w 0xe6425588d50772 0x13fc0c288ef0c86 0x158430b848307fe 0x1bba0c2c6310b0a) (w 0x56c1eb8a3b199a 0xfe47948d21030a 0x18c434b86170906 0x15fc476813311d6)) (q (w 0x186c19e85e0830b 0xb3c6a186ab10fe 0x20444778291137a 0x19f45b388151012) (w 0x13640dc84b511ba 0xbfa148c32311b2 0x29ea17fc4df09de 0x80c5a3433d88a6))) (q (q (w 0xf5e43f839986c6 0xea439e8cc70a26 0x123c47788eb11aa 0x10dc338866b0cf2) (w 0x12ac25788e309be 0xffe240871105f2 0xbe2104cc410411 0x18a4358457f8c86)) (q (w 0xd5c35f45858d66 0x146466345e189de 0x51412145198a26 0x4cc475863111be) (w 0x1cf431842438d3e 0x186e34f813311d6 0x4cc475815b0c61 0x36cc313415b8d3e))))) (q (q (q (q (w 0x23ac67686308c4f 0x1852321c69f0266 0x23541a886659396 0x3ec4dc89db0c86) (w 0x4cc47586310956 0x23ac30d83050d3e 0xc1626f869f0266 0x18c418284c9049d)) (q (w 0x23ac0ad88e10c36 0x4a20adc69f0266 0xd5c43f8679113a 0x19f440389db0d7e) (w 0x23ac318815b0c36 0x1afa127c69f0266 0x23541a8867d13da 0x23ac30d815b049e))) (q (q (w 0x2b220adc69f0266 0x18c40ad8bbb0fc2 0x186c33e880711aa 0x1a7c09988eb0c2e) (w 0x56c6588bba849f 0x4cc47586170c62 0xc1612784df0d3e 0x3ec17281fb05b1)) (q (w 0x1dc412784df060a 0x23541a8867d1026 0x2eec1e485eb0c36 0x23ac318861702b6) (w 0x2eea127c69f0266 0x185c318815b1086 0x47434f813311d6 0x4cc4758631049e)))) (q (q (q (w 0x1b6c0c7415b8d3e 0x6bc46f885f107a 0x23ac31881b30356 0x29541bb869f0266) (w 0x45c46a887f069e 0x23ac30d8631023a 0x56c477869f0266 0x93e6d98236831f)) (q (w 0x4cc47586310902 0x56c477818f0d3e 0x63e03c8cfe82b7 0x4cc4758db30c61) (w 0x56c46b42d98d3e 0x45c28c84aa82b7 0x28e406f87e2860b 0xf2c264cd2b06ef))) (q (q (w 0x1e663388c2c8c87 0x4cc47584c90c61 0x190c31844c98d3e 0x190e34f813311d6) (w 0x51412182d903e5 0x23ac31888df02b6 0x2da20f9c69f0266 0x1e6461a8283113a)) (q (w 0x23a436c86950c62 0x4cc47588ef02b6 0x18c447786270d3e 0x56e34f813311d6) (w 0x238c63c839911a9 0xbfc2bf84c910fe 0x12046d98d21060a 0x56c321861b0c62)))))) (q (q (q (q (q (w 0x7cc34f813311d6 0x7ce0bb853482b7 0x23ac31885070c3e 0x90e36c869f0266) (w 0x23216cc6d9199d 0x1204522425f84be 0xc161e98d4e85ff 0x23bc475851907ad)) (q (w 0x19ac26f83a90afa 0x12ac1f28ea70ce2 0x46c1ff88e3095e 0xf2c46a80730afe) (w 0xe66240800918f2 0x38121ebc0ef16c9 0x1e41bb43ff86ae 0x165442f43778732))) (q (q (w 0x1204388824e8993 0x14660ad88ec849f 0xd8c40389db1356 0x15fe46a824f11de) (w 0x56c4768d9311ad 0x201c4ed88d509be 0x1cf412788ef0cfa 0x6d4144828c8b2b)) (q (w 0xc8c46f8ba50716 0x19f4409878b115e 0x217c50b8cda851b 0x1f8a02ec05d051a) (w 0x1a2402e8f231a42 0xddc46b851906a2 0x1cf412788ef11aa 0x1c4424085950956)))) (q (q (q (w 0xa360758a5c80bb 0x23b418581450d61 0xa3442f84c91786 0x15fc27788df11ae) (w 0x12b4328805d10fe 0x120446a867d0b2a 0x23bc39e871106ee 0xffa02ec617049e)) (q (w 0xe7a0a2c4df0e7a 0x51447743998732 0x217c50b8a3e828b 0xc8c26c8b6687ff) (w 0xddc0a2887f07fe 0x56c47688d70e7a 0x23bc02e83030e22 0x6ac5dc4145849e))) (q (q (w 0xa3443f885f1792 0x235c0a288df097e 0x17433c815b11da 0x1cf438883770902) (w 0x229a02ec24f11de 0xddc146885f1792 0x174474873d0e22 0x237c2778e04828b)) (q (w 0x23bc39e8357028a 0x142452d4145849e 0x21fc1ff829111be 0x1c441bb86eb028a) (w 0x23a4127873d0cf6 0x146446b869f00ba 0x3bc06f839880bb 0x227447782371916))))) (q (q (q (q (w 0x1204388866b095e 0x22ca0a2c05d11d6 0xf0c0a282f102be 0x356c06584df11be) (w 0x1c4402e88eb0266 0x3d4775405d8902 0x356c061839e81eb 0x1d42061c6931b5e)) (q (w 0xa0c550414584da 0x8de34a86cf16d2 0x120469080c31471 0x7360e685368187) (w 0x912127c6d9046d 0x724046428386a2 0x2ba2057c0af0166 0x210a148c7cf137a))) (q (q (w 0x36d2178c3af0256 0xf3457d43778236 0x105c3a7439980e6 0x1a9c35484f71c1a) (w 0x20946148cc90d76 0x1a243ad876513b6 0x10964958424897f 0x366450d80b90599)) (q (w 0xd44157876d0ec2 0x5860b089968a13 0xac4ba8abb10ed 0x1abc2818c5e8aff) (w 0x7ac49889c08b2b 0x2ce457e86450a9e 0x201c3b887cf13b6 0x14dc26f88131012)))) (q (q (q (w 0xac44b835708e2 0x383c4cf85950cfa 0x287c29b83a50752 0x21dc23881cb13d6) (w 0x15fc015899712ce 0xb141a789c08aff 0x265c14e8a55071e 0xd2437c45958056)) (q (w 0x205c4ab461b86a6 0x19dc1e687548c4f 0x28633b80a08c87 0x155a252c4a512a5) (w 0x1a4e2f185578766 0x108c210841d0849 0x19dc1e88d5e883b 0x372429e43d1841e))) (q (q (w 0x165c2a283b30aae 0xeac7038d088843 0x165c3348b6b079a 0x12f454e44238a8a) (w 0x1aec13486190862 0x204c3c5838b0d7a 0x1a7c60e880713b6 0x2b2c3448ce3082e)) (q (w 0x186640489bd063a 0xff606f80ef07f9 0x25ca35ec29b0e1d 0x1ca438c81e31db2) (w 0xa6c26c83910f06 0x71443a885312ca 0xc740d381bd0386 0x16dc25a87c88e23))))))) (q (q (q (q (q (q (w 0x3aca2dbc39f073a 0x32d239ec57d0e72 0xa7441b88930b3a 0xf3439e88150536) (w 0x19843214755841e 0x2e4c1a2859d05d2 0x83c33b8815174a 0x11c425a8e728f33)) (q (w 0x163c753873912e2 0x24043cc857d0b22 0x1d5610783cd0eaa 0x1ce44b8847112b5) (w 0x15f42c8858f1d4e 0x133239cc20f079a 0x3c3405081970336 0xfa432c86610cbe))) (q (q (w 0xf343218ea70aea 0x20f20cbc073041e 0xab41658a170e1e 0x2e4c1c5834505d2) (w 0x1e2c3b281970b3a 0x82c39c867d1026 0xe6410786771202 0x69c0a080eb01a6)) (q (w 0x1664446419b80e6 0x1d94239856f1d4e 0x6d4409888b106e 0x1cf442c867d0372) (w 0x34c075819b10fe 0xf343aa81a70282 0x21fa0cdc073041e 0x83e191831d07fe)))) (q (q (q (w 0x16744b98d231329 0x225447581970b32 0x1cc1cc820f0336 0x3bc49f419b85da) (w 0xea400c43ff81be 0x1e7473984970d5e 0x175e1d685d68033 0x34ac3ce80df0031)) (q (w 0x7d200cce73038a 0x34ec1f1864388a2 0x151476c83ad0bae 0x640e2801e8baf) (w 0x19f425a858f1ce6 0x1f8a00cc78514a2 0x2f241078b1700f2 0x1e4203401f863a))) (q (q (w 0x69c0758b170282 0x6c0da87ec841f 0x163c0f58cae8cb3 0xa6c0da886d10be) (w 0x1c640b5856e8cc3 0x20241c280190eca 0x19f465784711026 0x348c2c781eb10a2)) (q (w 0x21244258411106a 0x82c32c88f30cc2 0xbac033807900f6 0x37c07784068033) (w 0x83c00c814102d7 0x21f410d4019834e 0x3bc1d7859d07da 0x205425a8eb6841f))))) (q (q (q (q (w 0x7146bd820f1726 0x83e08a80ef0282 0x83c32cc71111d5 0x60c00f80ef0282) (w 0x2052330c11505da 0xfb2388cb9316fe 0x101a39cc3a908ce 0x1986330873d99ee)) (q (w 0xa14423829b01fd 0x4fc6b140ff90d2 0x35ec07f80190cc2 0x23cc06f8b17003e) (w 0xbac42181830022 0x46002811505da 0x1c442db8079041d 0x66c00f80190022))) (q (q (w 0x1408a818305d6 0x4fc03d8660827f 0x60c0cd801f0032 0x3fa00cc11505d6) (w 0x1e46bd8141037a 0x7e46e831d01de 0x7c3de81970731 0x252c69189530b3a)) (q (w 0xbac421801911ba 0x46008811505da 0x358a00cc5990299 0x255432c819b07fe) (w 0x210c0c180190022 0x1417582ed022a 0x99c2078a2c8023 0x30841c8838d0d56)))) (q (q (q (w 0xfe428f401f987a 0x347454540ff87ee 0x1ba4594413f8c92 0x387420b879e832f) (w 0x12f43448b670d4e 0x204c3c586890d52 0x201c4ed8809137a 0x1a0470284310cfa)) (q (w 0x83e2cb83968337 0x221c6a082770d39 0xe2c12386a684cf 0x9bc66442778642) (w 0x9f410843979356 0xffe08e867e8733 0x187a107c561041d 0x3dc07a45b78a02))) (q (q (w 0x3de372855281eb 0x1d8a196c1c70659 0xf3c22045538dca 0x48633a81208883) (w 0x11fa30fc5af18e1 0x151411a447f855e 0x18e62c18638846b 0x1e52092c12513c9)) (q (w 0xc8c2b246598b06 0xe601c89c88acb 0xbca2bbc58b0aed 0x30cc13242f39486) (w 0x7e3bc801e84cb 0x256447b8d45121d 0x19fe2c889968cc3 0xcc28282590301)))))) (q (q (q (q (q (w 0x29c3b985048067 0xbde2d682f68d3b 0x14da2eac3ab0ba9 0xdd2388c5270bca) (w 0x5521bac6e10d36 0x141b541558582 0x1de62c789748eab 0x3654173832b09b9)) (q (w 0x1e662c488148f2b 0x247a3cec6e114d1 0x337a2bfc99b0afe 0x13dc27882e71daa) (w 0x276c40489bd0d12 0x12f4354479f900e 0x33541f147bd8d16 0x167c38383c50c1e))) (q (q (w 0x60412c803c8c1f 0x2c8201ec4190a0a 0x30e410f42598d12 0x44408d87c88fb7) (w 0x940108ab28fc3 0x34fc5578221043a 0x7ac2a182af0406 0x1fb637386b48043)) (q (w 0x1a62408c1b51b19 0x183429c8c6d0986 0x2534015897f0dca 0x64422c8c6c906b) (w 0x1b946ef88350a66 0x6464a6802b12fe 0x2ce42be87f91055 0x1a1c4b589830d0a)))) (q (q (q (w 0x389c07b8a130ca2 0x28f447180d302f2 0x14fc0e0888f122a 0xac4bf86e50322) (w 0x19541f940f7929a 0x25fc07b84910aa6 0x3de6eb894d0056 0x201c3cf89db1c05)) (q (w 0x5e66fb867d0696 0x646135826f0ad5 0x54e28a81bd02a5 0x3182135c2ef0265) (w 0x189a2b5c1c50bb6 0x27ac24788770902 0x11ac23684191736 0x21dc42e87ba88d7))) (q (q (w 0x12444ab80eb175e 0x183462f848309fe 0x23b4157891f0a72 0x225c176890705de) (w 0x21547a2895689ff 0x73c29988771ab6 0x11ac27f81cb026a 0x247c1768907112e)) (q (w 0x36ea235c2ef11da 0x80c57a44ff8b4e 0x167c4ba89811a7e 0x233c06145db8b4a) (w 0x2c7440b40c38a0e 0x1082306c877039e 0x189e2cb85451d9a 0x14fa3cfc56b14d1))))) (q (q (q (q (w 0x1832235c79f08d6 0x225c48f846b0396 0x9ac176879f120e 0x14fa061c0c312ae) (w 0x582235c1c50ad6 0x1dfa067c975019e 0x33c393847f0b06 0x39844cb8e670caa)) (q (w 0x20cc6c289810406 0x1dc452187450fba 0x2d8c4e987690eda 0xd8c48f852712ae) (w 0x11ac44b80c3133e 0x23b41768907055e 0x176c4cb40cf85de 0x30c4cf8bb509fe))) (q (q (w 0x23b448f82ed120e 0x3be2061c0cf05de 0x25d46aa898118c2 0xcc32f84830ab2) (w 0x72c07584910d3a 0xc341890711da 0x267c14e82ed05de 0x1b7c4f481890dd2)) (q (w 0xce2061c5270186 0x17b409340cf8bda 0x297c4db41618406 0x62640988070ee2) (w 0xce633e8a530489 0xc02109c2030425 0x1e42dd4301810a 0x1b74300837e88d7)))) (q (q (q (w 0x1a6c28a86ce86ff 0x15ae087899289ff 0x241a2ddc4b512cd 0xdc6a6456b8ad6) (w 0xf3462f87a50906 0x11ac1f683e908b6 0x17541d68ed911e6 0x19fc3bc85891302)) (q (w 0xeb4017446b8afa 0x1e92017c5451db2 0xb6a2edc11b0222 0x1e9409688050ef6) (w 0x11dc6c780b500b2 0xe3c18588550512 0x16544b389a11022 0x266c23584b514aa))) (q (q (w 0x255c09a813705de 0x225c1a781ab0bb6 0x1660af856b141a 0x204442a81cf14ed) (w 0x213c235834f14aa 0x233c6b1412d923e 0x1baa09ac1c501e2 0x14dc29f88a31286)) (q (w 0xbbc46783f71a56 0x176e24189ee8ad7 0x4b2306c0f11431 0x266c48f80f100b2) (w 0x16609a88970186 0x11842b586170afd 0x72c52a878f10aa 0x183462f805910ee))))))))) (q (q (q (q (q (q (q (q (w 0x11ac0ca89570bb6 0x225c1a780c31336 0x259c48f884f026a 0x2ee40e8899e80b3) (w 0xb6c0d3830b0b2a 0xf5c5c6803b0282 0x247c235889700b2 0x198c4ab82eb026a)) (q (w 0x3c44f78195092e 0x183462f80c31336 0x266a01dc9670bb6 0xee01d82ef096a) (w 0xee01d819512ad 0x1e3a02cc7471a35 0x4b61a7867d14a6 0x311209ac3c707d5))) (q (q (w 0x32b21ebc5810a86 0x118614983210b96 0x1f8a235c4710f39 0x1e4039856b99ee) (w 0xe5e27383968aff 0x165625a805d11b9 0x1b847278bf30a71 0x1a0e14d87988cff)) (q (w 0xea41f6859d11c6 0x2f2406588eb0afe 0x142c3188cc711da 0x23ac28385330a02) (w 0x235c0e581a70196 0x14ce46f81cf107a 0x1b440bb8ad504cd 0x1b8444e860106ea)))) (q (q (q (w 0x32542bf88ac84cf 0x32c475857d04ce 0x1dee37089f68ef3 0x11cc41e82a10665) (w 0xcce29c8535034e 0x20f23bfc2a10e1d 0x204c3c5877f1a62 0x30fc20247998cfa)) (q (w 0x15ca3cfc3110696 0x23ac334859f17c6 0x58c2a085eb0cfa 0x1f443fb88e30a9a) (w 0x208411c874714a2 0x79c1908825103e 0x1a242df858d15be 0x15ce2ca88ea8473))) (q (q (w 0xdea3d2c59511bd 0x1aac0f6868b0c9e 0x16fc2c68bd51642 0x15321bdc9bd0f9e) (w 0x1914345826f0152 0x1e2c2028b1b0716 0xa740b1842d1026 0x203c3fb8bf71192)) (q (w 0x20243e789bd0b7e 0x115c29b464f8b1a 0x12ec50b81cb1432 0x10b4224837b09ba) (w 0x2fdc2ca88df1192 0xa7440787f702c6 0xc8c40487cf137a 0x16fc33e864f1792))))) (q (q (q (q (w 0x146447288d90b1a 0x21fc0e0853e86f7 0x380446f8e0506ae 0x11244648a2d099e) (w 0x217c12c8bf71c42 0x1d2c3e789bd0fee 0x2fec404880f0aee 0x1bac34482390f3e)) (q (w 0x239433d837b11de 0x1a7c2c6861711b2 0x8e614e85190b7e 0x117c1bdc6ed1b09) (w 0x238c28c869f0c2e 0x3bd222bc23911d6 0xf0c2cf8a190cbe 0x152a1e1c4d9142e))) (q (q (w 0xf0c28c44bb9366 0x23ac471845708fa 0x185c1bd43c38472 0x36c6bd437b8d3e) (w 0x22aa06dc15f142e 0x32ca22bc85f0372 0x3d477c447d879a 0x114c41e859f08fa)) (q (w 0x237207ac8eb0892 0x14c426f84e90eb2 0x285c50c44dd8366 0x137c36a860b198e) (w 0x9140dd83450a62 0x21fc1b380db107a 0x1e2c0af866909ba 0x18943fd82cf0ffa)))) (q (q (q (w 0x3d45b88687053a 0x117c46f837b08ae 0x14642df858d0786 0x238c11c88eb053a) (w 0x27ac5e440db91ae 0x2fec1eb864f074a 0x36c2df88d911ca 0x115a07ac51911ae)) (q (w 0x77c11cc85f09b2 0x237c46b85190b7e 0x91607a88eb0196 0x88c0f6804500d9) (w 0x150c10186591806 0x85c1fa87151512 0x1f4c3a38a5f1042 0x91462587d50f9a))) (q (q (w 0x2fdc67e844b089e 0x36c2c688d911ca 0x23ac06588df053a 0x14642df88d701ea) (w 0x1f3c0ef8c4a80db 0x237c11c806d0fe6 0x235c07a88eb0196 0x36c28c85bf0b1a)) (q (w 0x17c40ff856680db 0x3d62cd8db881b7 0x16940efc06d11c1 0xad46c541ed91d2) (w 0x2d5c17041ff8622 0x8e615382a4842f 0x342122c6ed0d09 0x1e2c14140d18286)))))) (q (q (q (q (q (w 0xb459942a59066 0x7b62d381ec805b 0x85a1bdc5a50299 0xfac0a083b901f6) (w 0xa0c41e84750392 0x1dc43d8885f142e 0x20cc41688af0f16 0x1a242738da306a2)) (q (w 0xbb41de88d511de 0x237c03681ed11d2 0x237433d88d70196 0x4cc1bd88e100ba) (w 0x97420d86428197 0x14f46848aa70c46 0x7b61528da28267 0x281a065c57f0195))) (q (q (w 0x1044774421786a2 0xfec702883d0afa 0x32c47584fb06ae 0xa94008887e854b) (w 0x235c0ad88ed11de 0xa9646f805d11ba 0x23744778ba711ad 0x4446b437b80ba)) (q (w 0x201c4ed837b10fe 0x23b41528e7b0cfa 0x165406588eb02b6 0x15ca152c0cb11d6) (w 0x14cc368437b8196 0x165446f86e10cfe 0x23a430080cb11d6 0x23821dec2a500da)))) (q (q (q (w 0x7ca00cc3bd0032 0x237c1ba85070dc2 0x238403688e906f6 0xb4c41e40138026) (w 0x19f4409878b0f1e 0x23ac37082670afa 0x285c0c041f38196 0xc8c5e481a7010a)) (q (w 0xe2c1c7883d0616 0x2fec409878b0f1e 0x21606588eb053a 0x1e2c153878f1079) (w 0x19f42ee88130292 0x2b54285857d198e 0xdd4370817703e6 0x237404288e90c02))) (q (q (w 0x32c475863111da 0x32c47580130f4a 0x1d541b988d710fe 0x4e1528019068a) (w 0xcca00cc0e71cb9 0x23ac02e86311b82 0x2ff45a040858196 0x1a24471808509be)) (q (w 0x1bac75d88e911da 0x32c475805d0c62 0xd5c04c40858d6e 0xdec46f808510fe) (w 0x18c447688dd1d76 0x21606588eb00ba 0x4c47185890cf9 0x14da04cc0cb11d6))))) (q (q (q (q (w 0x21fc4d584df038a 0x23ac31888ed174e 0x39e02e88dd0196 0x27340a4c4710a6d) (w 0x2e9c43f81c51412 0x237c04c880713b6 0x2374009808506f6 0x23ac02e863111da)) (q (w 0x1e9447540858196 0x2f2434140998196 0xb4c0d381cb107a 0x23ac47686e10cfe) (w 0x344c0ef41f38196 0x14cc0f9426791d2 0x17431882670cfe 0x4c47180cb11d6))) (q (q (w 0x264293808511de 0x325416186ca810b 0x7ce06588eb0afa 0x6ac43f850f0915) (w 0x5e440a88ef034e 0x238455d885f1792 0x238c46c806d053a 0x18c447688dd0cb6)) (q (w 0x3aec47480850902 0x1b606588eb0026 0x217c0e786bd1079 0x204c1468db50f16) (w 0x19f45e887e3091a 0x7cc0c78d2b07ca 0x1214009889d0772 0x23ac240863111da)))) (q (q (q (w 0x120c03681770196 0x39c4774179810a 0xba40e783450cfe 0x74c35e81fb107a) (w 0x22b414688e110be 0x198c32a889d031e 0x120c0368177090a 0x297c409878b02f2)) (q (w 0x162433e880713b6 0x18c4476801311c6 0x32c47580850902 0x4c6958bd08027) (w 0x235c06588eb0f4a 0xbe2cc802e8027 0x262036c26316f1 0x90c47640858cfe))) (q (q (w 0x72c43f87790992 0x23ac04281c50a66 0x149c00988d50196 0x20ec3f140858132) (w 0x39ec47188f311ea 0x23ac04c867d0b12 0x11c407341778196 0x4c46a83510132)) (q (w 0x23bc0bb880713b6 0xb92042c8d7010a 0x80c2c48c37191e 0x39e409877106a2) (w 0x13120bbcbf30131 0x26424b84191dbe 0x74e22c809882f3 0x19bc68f8bc50f31))))))) (q (q (q (q (q (q (w 0x120c26688e3019a 0x74c663869b030a 0x23a4009817711ae 0x285c31888ed010a) (w 0x26406588eb02f2 0x1322066c09908ca 0x23b400988d513d6 0x39f406588eb0c62)) (q (w 0x143c0bb887f0752 0x32c47588d7010a 0x39f447541778132 0x1e640bcc0850196) (w 0x235c0bb81cd10be 0x23a431888ed0132 0x33406588eb010a 0xd3c0d78a5682ef))) (q (q (w 0x21fc2878d5c830b 0x1e2c3bf885f030a 0x4c46a867d1026 0x23a431888ed0132) (w 0x33406588eb010a 0x5e446b8177107a 0x77a066c05d11de 0x1a7c04288e9005e)) (q (w 0x171c3ca402f8a32 0x237461d8c2909ee 0x149c46c88e500ba 0xd6c34486a50132) (w 0x20244de868106c2 0x19f440389db1992 0x2145dd88e91d76 0x23ac00988d5019a)))) (q (q (q (w 0x146401780138196 0xf34695856a805f 0x4c476402f805e 0x1d7a009c02f02b6) (w 0x1d1c3ed402f8d12 0x2d8202ec1fd0ee2 0xca46e840858a16 0x32e2098a1c8133)) (q (w 0x336280850b18ed 0xd44101813f024d 0x1fbc05c837c827f 0x26e454c874305c2) (w 0xa743c087830f0a 0x56e15783510b1a 0x89410088311d19 0x14243a287d3043e))) (q (q (w 0x248c0ad838f153e 0x1bf438981eb0b1a 0xa74157872d1ada 0x56e3b3894f06a2) (w 0x1cb46b687131d19 0x8943b38351055e 0x163414e821f0402 0x280c3ab417783d6)) (q (w 0x5dc00087ef1436 0x16340d985090e8a 0x1cb46b686fd03d6 0x253c1a8829d055e) (w 0x2f9c6db40018ece 0x2e1c3c085f313b6 0x17042718001071e 0x1cb41868d6d02b6))))) (q (q (q (q (w 0x248c4a782af0ece 0x36fa000c351053a 0x336c718415b8406 0x3ac0c18d2d1af6) (w 0x5e625a897282ef 0x6160c181131c61 0x35ea0d7c06f02ed 0x7360758083030a)) (q (w 0x7340df80e302f9 0x10dc5d640e3829e 0x6fe59a8c0282fb 0xc120e9c6a11819) (w 0xadc1c041df8236 0x125c2418ec883e7 0xbbc00942438922 0x2a6c01b839284c7))) (q (q (w 0xde2d383ad1a9a 0x2ad2133c601041d 0x29b451842a58a06 0x254a153c69b0a22) (w 0x3cdc24b42c3896a 0x1cc20343338d46 0x24ca1b9c17b0282 0x9d21bac8090f9e)) (q (w 0x4a21bdc6710a22 0xac4cb41298cf2 0x18c02a83e486fb 0xbd617a82e680c7) (w 0x8b42f443818652 0x92e12582d08727 0x124407287b90741 0xef6015894c81cb)))) (q (q (q (w 0x252a1e1c02b1291 0x13543f544118056 0x1514719853c8833 0x189a225c1f50b2e) (w 0x2ac42f383f707f2 0x117e3498c5488af 0x151422f83f90f55 0x2ca43768e8708ae)) (q (w 0x155a22bc5970a8a 0x1c6c43089611ca6 0x1ca43c580d309b2 0x20cc41584bf05a2) (w 0x369412081e31102 0x9cc55885590b6a 0x1b7431486031212 0x17ac478831d08ae))) (q (q (w 0x165c2a288f90e0e 0x23dc59488ff0146 0x156222bc9070026 0x72c075869d0066) (w 0x149c37488f10006 0x2ca42cb854508ae 0xeb416b84968067 0xc12019c0331db2)) (q (w 0x108216bc3d300be 0x31c62a83b3100a 0x120416b84410f7e 0x31e33485450b2e) (w 0x151406388851615 0x27c467140c78b2e 0x31c01942d78ba6 0x183c7948c548067)))))) (q (q (q (q (q (w 0x1b8c2a283ad156e 0x2ca4019859713fa 0x2ffc6b68efa8067 0x165c2a28ecc818f) (w 0x10862f38ab0860b 0x3a019c2ed0065 0x192467143b5876a 0x115e06189668883)) (q (w 0xcca22fc1c10a09 0x1f3c5ea8a9901a6 0x3b2c203433383d6 0x2f5c440448d9a5a) (w 0x23c41c88a9f0a42 0x28c5de8264897f 0x1e0c3e7878113b6 0x192c2e0854c84cb))) (q (q (w 0x2184290820d05e6 0x10c132888117ae 0x1f3c3a18af5044a 0x7ac2c687830f0a) (w 0x99648488f1053a 0x22040dc8bd710c1 0x139c1328a9f097e 0xcd44fe88f91212)) (q (w 0x241c14e80050b3e 0x23ec48188f11a46 0xebc20342658066 0x12cc08d813707d2) (w 0x12fe2cf88430792 0x996544826511ee 0x12a425781371971 0x19a43da83c90cbe)))) (q (q (q (w 0x9961768264898b 0xb2a264c3210ea5 0x348c43144418882 0x290c6f244cd90da) (w 0x16f450544dd83d6 0x348c4ab44e38616 0xbb447c4505921e 0x166c3348db90a13)) (q (w 0x119c62a451984ca 0x4dc648446788b6 0x23dc421826508ce 0x22bc60f80128a67) (w 0x144c4408bbd0b6a 0x23c428c87590a66 0x23dc11489090d12 0xf14771451384ca))) (q (q (w 0xe62299c3ed07d6 0x180c527844700aa 0x14cc1f183a918aa 0xe66132859b08ce) (w 0x22842498485031d 0x14cc1cc83db027a 0xe6613284670b36 0x14c229ec4830d31)) (q (w 0x15546d2871d085a 0x208c3c589db059e 0x136435488251032 0x14f44308ba90372) (w 0x242434484e70732 0x23c434f856103b2 0x144c28c82650c2e 0x2a243b2856e8733))))) (q (q (q (q (w 0x34c26c86a9104a 0x14f424888611752 0xcc47d869f0986 0x1a241cc851911e2) (w 0x19a473386dd1212 0xe4c31e442d84ca 0x154108cad90422 0x119c3018a4f0a66)) (q (w 0x1b7407f842d0a3e 0x166c01986691cce 0x99434f85190a4e 0xce1cc85130932) (w 0x9940198eb1120d 0x18ac66a403385da 0xe9c13f805507d6 0x151401982dd1686))) (q (q (w 0x9fe14e816284cb 0x1c8c15781eb1565 0xe4e2a0849101a6 0xe941c184830b1a) (w 0xfa422e89f91332 0xcc1e6847d196a 0x3b644bb86690b3e 0x3ca44fc439983f2)) (q (w 0xe6420383af07da 0x11e21ccccf70b3e 0x101a216c96900fe 0xfa41e684679a56) (w 0x1bb422d842c8987 0x5961578164885b 0x10e4383865f0725 0xfcc57884790b1a)))) (q (q (q (w 0x7e476c89770d3e 0xf341f583a9074a 0x19a426183af080e 0x167c67b80331b0a) (w 0xfac1d4842d0732 0x130c1d78407079a 0x167c67b8d850732 0x150425d8bf68727)) (q (w 0x26641c1858d0b7e 0xcd431b84590186 0xf341f584490726 0x130c1d283af080e) (w 0x3b644bb86690b3e 0xe4e4908cf703f2 0xe6632f8b6b0741 0x19a42cf848f1a56))) (q (q (w 0x33dc1c988d307c2 0xf3403c87a8885b 0x33dc1c9859f07c6 0xebc44f43e3885a) (w 0xe4e67b839307c6 0x50400c806f0741 0x10b618e8dd087c7 0x2b2a0ffc34703fd)) (q (w 0x1e2c4de838d0a5a 0x11e66d188331056 0x1bea090c51b0241 0x38446058109004e) (w 0xb8c5e782c90596 0x28c3b887651572 0x328a084c2af05ba 0x366456280fb03f6)))))))) (q (q (q (q (q (w 0x130e08d84068977 0x28c17081f305c9 0xcd448841f385ba 0x244c09888628a27) (w 0x1df46b18ed901d6 0x246c0e28e6d058a 0x144c22b8d850dd2 0xd441b189111106)) (q (w 0x3032098c0330726 0x115a289c6df16b6 0x22344498d23066a 0x644e145198a1e) (w 0x45c09081a30012 0x4860bd87c28033 0x22f4044803d08a1 0x4dc08684070762))) (q (q (w 0x165c1d38ddb0242 0xf601982dd0a8a 0x108c0898153096d 0x1b0c5268019007a) (w 0x256c743820f0006 0x1adc162831d125a 0x1b5c22b888b1222 0x98c00cc6dd12c6)) (q (w 0x2294488834f1b0a 0x1401983450262 0x348c4ff8456807b 0x4c114896312b6) (w 0x2522044c91105de 0x1e044dc8bbf0c42 0x1b1422b80190ba6 0x165c594820f13fa)))) (q (q (q (w 0xa7417780130112 0x244416e822912c6 0xf400286b70066 0x22618e82628033) (w 0x37144ad41219222 0xa743768121092a 0x1a7c01986690c2e 0x48600c83931222)) (q (w 0x1732098c2af0571 0x1f9c113828b0e5a 0x105c218874f153a 0x1a9c6c986bb097a) (w 0x20944198acb02a7 0xbbc00982af0262 0xf416e80a30ac2 0x2444344803312be))) (q (q (w 0x22409080190726 0xe640a040899222 0x3ac5888699003a 0x21ac1ef80fb1116) (w 0xc646cc8ac5177e 0xbbc009831b061a 0xb740518669157e 0x486185803312be)) (q (w 0x4c18d8dd710d5 0x4845df85e4841f 0xbbc009831b0066 0xf8c030805e8243) (w 0x1dcc01a808b0742 0x1e041c781a70302 0x1acc20f81211372 0x1a6424b865b0cbe))))) (q (q (q (q (w 0xc6c43580eb1d96 0x19a42cf82ef0026 0xd6185803305ba 0xd44a482ef041d) (w 0x3ac44b1829d0726 0x366413140359222 0x177c684405f81f6 0x9d450283b5096e)) (q (w 0x4c25d805f079e 0xcc488866905de 0x38e435f405f8b2e 0x2b1424f808b83f6) (w 0x19a4177801317ea 0x165c2a283930066 0x137c0458ac48243 0x2524177805f0026))) (q (q (w 0x19a42a285970242 0x1e044ed89b90726 0x3ac44b1829d0716 0x17e0198911006a) (w 0x17c4ad8ac304c5 0xd41c587831486 0x3ac44b1829d0066 0x6404484571222)) (q (w 0xe2200cc03d000a 0xd60d381cf1726 0x141c28c8bbf12a5 0x26e43c180350a72) (w 0x25c4561875b1486 0xd601986df0452 0x20cc5658c1d02a5 0x28c3448131104a)))) (q (q (q (w 0x17e18e82af05ba 0x17c1c9831d0069 0xcc01e833508ae 0x1b7c59480190ac2) (w 0xcc2b0805f0726 0xf400c833508ae 0x2262618a04806b 0x2a3201ac03504c5)) (q (w 0x185456285f30402 0x16b44dc8a431b26 0x1e0c41288330172 0x4c45fa82d70f02) (w 0xb74051829d1082 0xc740a382af0d12 0xd401982ef0026 0xf400c833508ae))) (q (q (w 0xb8405c83de806b 0xb74051868d1572 0x22941c9408b855e 0x14e201ac019006a) (w 0x140428941219bd2 0x1b7c6f481210a16 0x14e428788828243 0x125c487813b13a6)) (q (w 0x207407d83a51016 0x1d844dc87d305c2 0x4841948d7d0eb6 0xcc157803d0dbe) (w 0xd42c685bf0032 0x28f 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,4340750126107317040627146885095477),(1,9482761497892474323009),(2,163),(3,1805979735667294212),(7,119860593524869),(8,1040432129907859521),(9,1474612),(10,119860593524871),(11,4686036006804967432286),(12,136904701640800),(13,702641815212294172),(15,517282369375186869726752533728843304239136),(16,38387232159458098867003445),(21,16979533911),(22,118210654445701),(23,38388006895661207953637405),(25,16711999542),(26,136904700592193),(27,9187564042126802698420),(28,65893726010409034861133957),(29,16912916604),(30,136904700592191),(35,4685909879624235917343),(36,981897982156251301),(39,886463599641382996314285588558),(40,4464580475936642932753),(41,9408956502805039865976),(43,127557309071495),(44,15975425360015923740680),(46,15975348772433643823140),(47,5111481694673263826457104631652405),(49,114362363994247),(50,6247244631740855145399419461148678),(54,130302598029444),(56,7674566198024459092103),(59,13208422760010325221414),(63,139654150996065),(64,33852911673054519103692804),(66,9445881516150522241184),(67,5132068672287477046336167588561041),(68,8523395679379461914756),(69,51510120442431235019892844550089252868),(73,9482761497892609032257),(74,1026938368556441637),(76,11363757329598631878676),(77,72845455265533977341075592),(78,7637744768021773295752),(80,8523251546600273862791),(81,1491011),(82,36574175475913290428948497),(83,138554573168781),(84,2150185509078721687468452836917285),(87,515044718053547153251739172996),(88,72845418376549429549342860),(91,1013423726350557329),(93,1724914395572043808),(96,74355948493304302285168775),(97,138555177050236),(98,1876149),(99,122113314269300151913193504),(100,87970997756040),(101,1711436586065436741),(102,9408852910117939150934),(103,4685981958111746310199),(104,7748434234164989026331),(108,126112335646474244),(109,13208377720715449483311),(112,968373436358566035),(113,8412431456273836417124),(114,815242253136199814),(115,933473892936837314568285331511),(116,93998668456996079970009126),(122,1121531563320598753),(123,1139537164662710374),(124,945865335302799494),(127,1144037465621446861),(128,14647106643980540108804),(132,8782545832198088765692615363829798),(143,100615985537171),(144,1148554809277153308),(145,968374535534575763),(146,4564012633351515192303627992703111),(147,314473646274736963220564008998),(148,118209782235295),(149,7932987261437885997188),(150,4464580475936777166865),(151,128452980529036716476596272),(152,15975173135897138225205),(153,343046002946027555556170762942638255014068),(154,1044949476651892871),(156,76775276074692850508816437),(159,38387859380283454536556599),(162,14905469169393964777511),(163,631424684190773725001098723381),(164,132506252460192),(165,29318849481636657039179805),(166,15571132596),(168,626473226191561373581543989405),(170,8080498149338322731155),(172,16644489269),(173,4464580496830585421879),(174,20771337609745775615891122542405337132),(176,38387896287282400837746743),(177,13577366650333441073200),(178,34155881083301065189138461),(180,314473646274736963223181254703),(181,1220742),(182,981902929958592674),(185,74357719601440902302056622),(186,1866130252360779871084523250941964),(187,8412431456273702125668),(188,1117018058625130583),(189,87971467542661),(190,8412719720189254008932),(194,1026908136349401188),(196,113945095885355379520225302),(197,2535563671855190644012429787316228),(199,116009349562505),(200,13208337187766832455727),(202,1761461),(203,1121528813870424289),(204,1148557009375518910),(205,172884214037719771400932070998304895778876),(207,68010157747890537482051728),(208,314473343821745462803484106781),(214,711654512695975969),(215,8412431456273702117476),(216,626470203840244957347201654932),(219,38388006895667805359087654),(223,14130674391454189142071),(230,8412431456273702166628),(232,140203907621071),(233,8892371100950639263808),(234,15237582609869884022815),(235,13208413748962577801223),(236,1148554810352263390),(238,38387564200849226951163935),(239,127008023134343),(240,224305472905220),(246,38388006895679900658098193),(249,93695662009130803884376068),(250,98967590576260),(251,125355869642884),(252,17047003262),(255,4611978784842451255318),(259,139102583201856),(260,886458763716739102561779728391),(261,702640713217089569),(262,30528955906382802507399197),(264,41875570517268914859072911526956687494),(265,4058747622506749141040),(266,126455515504774),(267,96718751479049958212427805),(268,93697654644800332872589321),(269,132505782591621),(270,11400551763843150684164),(276,140204444623079),(277,1148557009308385505),(279,38387564200847577012674591),(280,105015575683230),(281,945897415875471082712038236208),(282,75264487748623469815120038),(283,9445881522749001416866),(284,1085469776657268881),(285,123709488029855),(286,1657456611449176144),(287,102266259734690),(289,13825638464),(290,76776087826073665461354720),(292,1148557009912463508),(293,11363685274753373151252),(294,13134550210374361653293),(295,9408979023553701331106),(296,8707908163813707776177),(297,77078356138428975969394850),(300,14020097521898996146268),(303,918838238302544004),(304,1139542662422372509),(305,2039860),(306,636377956169786026827894792390),(307,9408961006405741748350),(309,16711122996),(312,14610298723676822274079),(313,8707908163813707776141),(315,114859759342613973703311405),(317,77380661380295180246335647),(319,13577366650333441073217),(320,1859732),(321,11806488217657465561105),(322,1117018066275606614),(323,11843381700307326525471),(326,123705595445384),(328,126035128867289459990233148),(330,89071113371793),(332,1000352269977598010409147957277),(337,277330607695589446404865884176),(338,9224385467181551575197),(339,77077101642720226835669124),(341,72543223797119520225722504),(344,257522056057354327554863267872),(351,9408979012556504391863),(353,1080981566434181217),(355,1720444882952609847),(359,3514721),(361,1153054010859307153),(364,140204713058509),(371,1711437685778645052),(376,1040449724644516002),(377,126034354072497770883096582),(378,4686036011203349512252),(379,1711466822836895851),(380,127008023134358),(381,628947897159989211547749826710),(382,1657456619904917569),(383,135254359851143),(384,8892109854235006476424),(385,14899929271),(386,136904701681797),(387,11363487112521276694548),(388,9335174033410109513908),(402,262463237855265752723526688774),(406,123709487833233),(407,8194355942810861777645007886712854),(409,126035128867289459990175797),(410,139104932913377),(411,77075699505508196780597405),(412,4464580493529634553873),(414,106389641527148872808505361),(416,13208337187768711503919),(417,37781330218940160975044630),(430,1720444882952609823),(435,140202430685341),(436,860288145685758111),(437,1148522920622260386),(438,1148522919883980959),(441,720662262109601938),(442,1697913691146059829),(443,118208238616711),(444,1148557008301383839),(445,140202431144086),(446,1080932088410931287),(447,9408961006405808873662),(448,38388007003777839204311069),(449,628947897750361596845895565510),(457,139654688727166),(458,8560320690527531335812),(459,14093884498192760496175),(461,67),(462,887298196832829572),(463,896305396087570564),(464,950348591616016516),(465,15237582624166085640247),(473,125908712800453),(477,9482747918919911505949),(478,1139537163924217958),(479,1468220762757849094),(480,1468229558850871302),(481,1139533865389334624),(488,9408879933364500881543),(490,1035945575865442438),(491,544994935452770372),(494,6247316433774291003500496737894420),(497,522459663977790119690865098897),(499,8195039304452853096163089016373292),(503,1513271053555212304),(504,17114521807),(505,139104933036273),(506,15053020595190753755202),(509,4686035992508765560849),(510,113810326331526),(511,100615448461398),(512,14020088513049668362285),(513,986377388634980484),(514,1711436585125773371),(515,9798992004),(516,1153060609539842273),(520,1139536064412590180),(524,2576175538225075449395465035399212),(526,1031448573240574093),(528,623994323909329235074046394540),(530,71335072983976759036248244),(533,1044962121035686024),(534,11363757335096324431892),(537,14093884489946423287870),(541,1387177408264028205),(543,14094442994028134785086),(544,940927521757171778295085572116),(546,609136323133350497794323972231),(549,623997044287580282015953813636),(552,69218899316263053487014021),(555,138555176222816),(559,623989788518787554533293850764),(560,4612140932571649646624),(563,1196166),(565,140203907621023),(572,314474552489409746191610511415),(574,1044962121102794887),(575,108209781791927237838544900),(580,13577312604388730871825),(581,631424986754742959874925396127),(582,1286278),(586,314474553079768606944965091376),(594,732933046701796885683060916232),(597,122060220711062),(600,123709488226454),(601,15503909011),(603,1008926177124515936),(607,16711999703),(608,130568489947322884614144026),(610,616566683673625959525132976272),(612,123617277219031559224901678),(613,1212563),(614,8412417927880485806108),(622,1878058225996628021),(625,1148557009911390269),(629,14093884496543895789647),(630,1445725307562344510),(633,122407650373614628820762655),(639,9445881518898898518175),(642,9298122845599056969781),(644,136904230830134),(646,4685909879623765975069),(656,819740898182479925),(675,15436906723),(681,1139547611030364308),(682,1441187617906622493),(685,136904566931604),(687,15237452002731508555814),(690,37782916774043986040168465),(692,1153058410315260133),(694,72845344589573134576918664),(695,11363649248705133125652),(696,38387859353240412604325905),(698,1071984270166769830),(699,7646782895130054720405976321114141),(700,1612349146651205687),(706,1139548160853401788),(713,262474421489161483201370275844),(725,139104395993248),(728,227056332455986),(730,4686035998006323879967),(731,140204712927451),(732,14905446623357811671084),(733,1135030259722166359),(742,13429734148748914294828),(743,122113314174702019078783005),(744,37783470270965980770877486),(746,132506655170765),(747,609139345669368584281744081076),(749,1794229),(752,14093884489946423107615),(754,88517128732700),(756,1135037413527748780),(765,10537312308),(766,13503584177088541343790),(767,311994441502579288907440308268),(770,38387896273748508990152742),(774,1679541),(776,9408965512752537133215),(777,9076816020391130185906),(778,14093884496544365289527),(780,933445177628094913627862581301),(781,14352044306644888551455),(783,33854018585804027250196524),(784,1121523316177952950),(796,1697913691145871398),(797,136349240860792),(809,1000352269719158940294464241696),(811,1441256890629103633),(812,3984960646211910893604),(814,1130507972356915350),(816,96723437479030160015982640),(818,945879886451019090203496603670),(822,136905774383158),(832,4686036011203483729982),(844,1720477),(850,113945870734198511432958029),(854,269902968640626434001976442908),(855,123708950970527),(860,277331515939669825596911108140),(862,1441220604597608465),(868,123709689569486),(870,9445881522749001294014),(873,14093884498192089202719),(888,140754602959008),(889,140204444491936),(890,1787965337157812228),(891,1860020734655873062),(892,1751958533056086060),(893,1823994134176776196),(895,1842008532686258180),(896,7748447747163028619411),(897,1769972931565568044),(898,15385147558008749203476),(899,1121527164670107874),(900,37783101313557161721692192),(901,3514653),(902,11843318661460032880688),(903,11806479192864883712017),(904,1013431975907934236),(906,3350793),(907,9408979023553701355727),(908,15385147562958699069493),(909,1441205211435073553),(911,3252503),(913,139647976980532),(914,3350807),(915,1387164214124494868),(916,15385147558008749203492),(917,3416349),(918,30527775301255134706024496),(919,1441187618913247249),(920,3547421),(921,1711436584522055740),(923,3514655),(924,132506722082952),(925,9445872508401713111244),(926,1097860),(929,3449129),(930,3481897),(931,3547433),(932,37176867309135595300978710),(934,1783483730447679532),(935,14942340130748496445506),(936,1819512527466643500),(942,6567757048903082606739),(945,1153060609539834004),(946,3547445),(949,3137847),(952,3547447),(954,1148557008704381135),(955,3318085),(957,140203907621086),(959,11806479219254303629329),(965,3547457),(966,3318087),(967,1441187619047464977),(968,3318097),(969,3318105),(974,1148550411231821983),(976,14610298737421724516418),(977,80273342496832),(982,3383639),(985,3514711),(986,1121523315976626358),(987,1396172513025105942),(990,1711436584253612092),(992,38386973832963681350451231),(995,36574175475930882816516125),(996,1008886589873487968),(999,3416421),(1000,3449189),(1001,3481957),(1003,1400681610881777724),(1006,3481959),(1008,1008924524165496928),(1014,1139543212715417788),(1015,1333122667527708677),(1018,10920981455023158640676),(1019,3481969),(1023,37781330218939061262123040),(1024,9408979020803848028308),(1025,38387859353240412604334111),(1026,13154820243),(1030,140752588628001),(1032,1441187619047448593),(1034,4464580475937112850464),(1035,26296534901074886576562205),(1037,139654687866934),(1038,13134568226422339960885),(1043,4685954937063738163236),(1044,15385052987364913676341),(1053,132506655137927),(1056,11806479219254303899701),(1058,10872848518),(1070,1134992872366907445),(1074,127558718357684),(1075,51177427936563469212387987540404125700),(1080,1148550411634393254),(1085,1148554810352263394),(1096,123705862897680),(1101,77078319244940828349309135),(1108,6247244621162532862840330510303238),(1109,445705566861896854066581479456),(1111,4612235510912603635741),(1117,14130777965446639697951),(1119,4612194975767178092576),(1120,309517653216830649460676886550),(1121,1387144422915153940),(1124,114861087508177387602452557),(1126,126459139006569),(1133,1117012568181407864),(1145,1876115),(1158,887309742778802308),(1164,139104395993245),(1170,1116993323036344440),(1174,563012082606768181),(1175,140204713058533),(1176,11437373174605322534943),(1177,1603338098971279413),(1178,77075773310498890396647488),(1180,77078356138405333248000157),(1181,4686035992508094652447),(1183,1116972980930379896),(1184,631422264494694302494345109649),(1186,140204713017569),(1187,140754603188397),(1192,114362498449553),(1221,1387137825308385300),(1225,9297839136966555172918),(1234,123159664599104),(1235,1008923976489967670),(1236,139105000063037),(1237,1720444885033271358),(1238,14093884498192089145375),(1240,1396172513494884405),(1242,1148536116574019782),(1244,3383607),(1246,3416445),(1249,131401304367238),(1251,1153061708313116883),(1255,2056340),(1261,3383679),(1262,314474552489432276284576596023),(1264,14429888645),(1267,140204713124076),(1269,1605789),(1271,1720501),(1272,3121473),(1273,1157565308677881920),(1274,1157562001888608320),(1275,140753663434974),(1277,1148557008301367469),(1278,140204713124072),(1280,1157494381789249600),(1282,8523395679379461947524),(1283,11806353092076257116189),(1284,1720525),(1287,14093884496543291547703),(1290,2629943),(1292,1679508),(1295,140753663434912),(1296,1387138925356941332),(1297,136905774579798),(1300,136349442048052),(1301,127557309071505),(1302,262470492037476332793191841836),(1303,34155880939183128199823380),(1304,968383332164452484),(1305,140754468945981),(1307,4464580473187998277652),(1308,1761428),(1309,9445872513900076630220),(1310,140754468380829),(1312,127557107761288),(1313,3416373),(1316,72544293960492768682025108),(1317,88521222914112),(1319,132506654990502),(1321,3088705),(1324,108202661339683947196882988),(1327,3383655),(1328,4612194981816908046389),(1335,19647332235249081842450464),(1337,37783433282875301464145940),(1339,87970997764241),(1342,3456759802610970310560007358970267057571020804),(1344,314474552304843223513463930918),(1346,14020088513049399885857),(1348,16710549556),(1349,11437553318590417354790),(1351,38385793119740276106379296),(1352,633901773896041289189545140277),(1353,178128199131140),(1354,34155880939183128199970854),(1359,11806488217657465503775),(1360,9445881522749001547998),(1361,38387896201690914952200230),(1362,77380587593332631719485585),(1363,76171182117838041390874820),(1364,1139514621721690274),(1367,1387141674270367780),(1369,257522057164172478927826354196),(1371,1139538264443338957),(1372,1396149973036736550),(1374,9224480046622017282231),(1375,1396163717401862163),(1377,1387164214594297909),(1378,11437553318590417379366),(1379,127008694263967),(1380,15237582613718174720022),(1381,1711437685778513980),(1382,38388006895662307465281567),(1383,8855464076159572877366),(1384,19647332235247982129479712),(1385,19647332235247982129446932),(1387,5192928284126082183797983338430668),(1398,9482747975546707083364),(1399,1157565308677881968),(1400,1157562001888608368),(1402,10920981453923647135782),(1403,10957834409676634619940),(1406,1720444882952634419),(1407,11437373174605322436639),(1408,9445881522749001547966),(1409,127557308047429),(1411,1720341),(1414,38388006873149807557795872),(1415,140754468503740),(1416,846764701547470995),(1418,15790975927630359339028),(1420,1387176309222187028),(1421,14020088513050473963580),(1423,11437274089915827929119),(1427,19647332212727234408218646),(1428,140754200355045),(1430,1212485),(1436,14093884496542821785631),(1437,1153060608935755924),(1439,9445818464106941358256),(1441,1121523316177813670),(1442,1607853794636169276),(1443,38387859353256356462649382),(1444,135254360244374),(1448,279807698323500495343442067494),(1450,38388006967746293204910118),(1455,1153060609605869629),(1459,4686036011203080978492),(1461,9076843046387410083975),(1463,14094467253),(1470,1013430327111630998),(1471,131956697145449),(1472,8855256897381701705751),(1473,1153045214563803169),(1474,13577312605488242360385),(1475,38387453479834795660148768),(1477,1044962121102721159),(1478,963870386419851397),(1479,1071984270166769703),(1481,131951059542065),(1482,6936718953624775065733),(1484,8781650092015765151889),(1487,6494006103054195196039),(1489,1153060608466002139),(1490,4464580475937247166496),(1491,14093884498192089227295),(1492,9297978754048064987190),(1493,1876116),(1494,1026940575633997924),(1499,36573843258872980180303901),(1500,38387859353240413409640479),(1504,767595366621231942009599991839),(1505,36573843258876828940754973),(1507,8855464076159304409142),(1511,1396163716931960851),(1513,13909353997715502661680),(1515,10872938653),(1517,123709689569415),(1519,123151745204276),(1522,1144031963700273247),(1523,1720444883154198590),(1525,139104060145843),(1527,131948911771676),(1528,1441214007528095776),(1531,13577312604388730732609),(1532,136354743591017),(1533,25233924209),(1535,1441221704109383712),(1536,9408947481311798935711),(1537,13208337187768711561271),(1538,13208337187768912887863),(1540,14094344349),(1541,14905446628856175190060),(1542,119860593524800),(1544,1396163716932059143),(1546,7674638256169058181253),(1548,11437553330685045162015),(1550,208924121587772),(1553,1711436584052023325),(1555,307042983687519092713074475052),(1557,342311506240749574),(1559,3763487110841554223108),(1563,113945944440104512735682615),(1565,2576128491667288936085707345477676),(1568,13208337187768711176199),(1573,13134568226422474448964),(1574,1720444882952659003),(1575,2023629),(1577,815240053776629790),(1579,131951395651696),(1580,14020088513049668231213),(1581,11806488233050628382752),(1583,1135026966690889852),(1585,113945944440104513876533303),(1587,1148557009375109293),(1588,140204713058492),(1591,2271899778577775274351287710793772),(1593,13134550210374361710597),(1594,1819512527936503857),(1595,981902380337037398),(1596,118211594346631),(1598,519972560299795235629690440237428496515116),(1600,74357498236005667501949062),(1601,3800484181233130405896),(1604,1612345298226110519),(1606,945861454206631246657548664926),(1608,1085494518219407496),(1609,1117025213370474616),(1613,2941239),(1614,762648444787428043440544735285),(1615,1116979029250982008),(1616,1004420928095117376),(1623,544992732737994760),(1624,127008492937366),(1627,72544109475047531231707272),(1629,15237582613717973393446),(1630,31132238211059700178616342),(1632,10920940922625841299492),(1633,13245334237813953413158),(1634,14056927951404959326309),(1638,140202431144134),(1641,140204444623080),(1643,11437445232199360462895),(1646,9408947495606859612358),(1647,309519165997544756919495245870),(1649,14020088513050138124341),(1650,206716307038309),(1651,77078356138423475055640735),(1652,4219246330294658346999938901147780),(1653,140752589545631),(1662,111225344855152483302383633),(1664,65894242622850079749456006),(1665,115457101755155197662339103),(1666,62870636653085369849487496),(1668,1121526065091354820),(1670,136905171460325),(1671,1761476),(1673,1876178),(1675,1603340847884836900),(1677,10921017483819506597896),(1680,1720453),(1681,563012082606809141),(1682,38387859353261305942777911),(1684,1044962120431427623),(1685,133),(1686,1286277),(1692,1468229559052197894),(1693,1108018014988288207),(1694,1148545463832297679),(1695,10957937993567776989237),(1700,9445881516150522241214),(1705,27918278760),(1706,4685936921012873895984),(1708,14020088505352482988085),(1712,38388006967746290789048373),(1713,89071180570772),(1716,37783396443433098956496925),(1717,140752589553813),(1721,13134550211474074664996),(1722,1607818055877165076),(1724,1108003719927685270),(1725,87421241950353),(1726,1387164214594281522),(1728,11437553318590417354774),(1729,17114800369),(1730,17181909223),(1731,1607818055877279780),(1733,19647332235249081641074710),(1736,1121523315238346888),(1737,14093884498192558989367),(1739,140204444549345),(1741,9408979024647776305248),(1742,140754200477925),(1743,140753663434911),(1745,115457101809195093984813111),(1746,14093884498193632993367),(1748,1108007568553951367),(1749,1080994217999245484),(1750,11806353092075787255839),(1752,16711868551),(1753,1761485),(1755,279807395833728110513388732462),(1761,279807698323500494243930701892),(1763,13909417040410885677094),(1768,1387141674270367764),(1770,2023572),(1771,1761437),(1772,140754468626620),(1774,314465182133603519358027694100),(1776,140753663434897),(1777,38387859353240412604325917),(1779,311994743918519647700338982956),(1780,123705863176220),(1782,981897982155915292),(1784,1396149973305188390),(1785,127557309087889),(1787,314474553079777614144354091056),(1788,1720444884026400827),(1790,1441214007528112188),(1791,140752589135967),(1794,4686036011203080994878),(1796,11806479219254303899693),(1797,1153060609606852813),(1798,14905541226988472623148),(1799,1157565307067269232),(1800,11363649248705133297709),(1803,14093884496544566591535),(1804,1026944420903944222),(1807,115464222261428487545389103),(1810,77380661434362016550019234),(1813,9150598490336890331256),(1814,9150598493085333971064),(1815,12618469214426065682454),(1822,108203030288100962167349295),(1824,13577312604388730724400),(1826,9408956494009484279928),(1828,8560325195776425787526),(1829,1144001726661034110),(1831,1153054010859167904),(1835,11806425167262682431505),(1839,9408979012004332454045),(1841,136904633532470),(1842,486445391383289909),(1843,140754200477937),(1844,6247244621162532862840329503670278),(1845,103915929772164),(1846,16710631476),(1848,1029997548557217048855180664870),(1849,1026943868463816800),(1852,8855464099249048592480),(1856,124826276857169123925016614),(1857,1071984270166843558),(1859,1148554809681158351),(1860,38386863053418398359117856),(1861,38386863053417298511839264),(1862,79792683055667943508590596),(1864,100615985463441),(1866,38387564200847577482453045),(1867,9445872513900076630225),(1873,38385793119740276307787796),(1874,1657391190910001217),(1875,127557309087879),(1876,9408879922918536241297),(1880,139104932995303),(1884,140754468757692),(1886,1139547611433074913),(1887,1139538264443338932),(1888,1139538264577581236),(1893,1286291),(1895,9445849982152675156088),(1900,15504023716),(1901,67405252188283597323616392),(1903,1794196),(1906,139104395993293),(1907,1387141674538803220),(1911,507587455961990950708201242668),(1912,1071984270166507655),(1915,51509734987502575441508606129532452868),(1916,136904701509780),(1918,125908243038405),(1919,9224371949235441213587),(1920,1396185707164639279),(1921,17614238568165740544017971682778382365),(1923,123155302629472),(1927,8264843959344669630517),(1931,14631420108),(1938,124825391359385098349092908),(1940,1794244),(1942,11474338740137988890653),(1957,65894242622850078675615876)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2742718 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16342df83331055 0x11641214153925a 0x26ac26f80eb0a6e 0xca44318de902a6) (w 0xf40a38393125a 0x246a0a3c019006a 0xd4334814701ea 0x17ac30240f58032)) (q (w 0x8b411a817303f6 0x365c1c983050896 0x244c2a28597032e 0xcc16e866901ea) (w 0xd4162869f007a 0xca46c3403d8032 0x163409081eb0a9a 0x2ca448d89130b7e))) (q (q (w 0x1a241c986df0452 0xcc157803d0c8a 0xd473680350032 0xf419a891e807b) (w 0xe7200cc019006a 0x343c69080df03be 0x323201ac4811472 0x1d6c322854113b6)) (q (w 0xe9406987271566 0xcc157848f0922 0x10e4753403d83d6 0x1c1c3d183cd0706) (w 0x3d6334865f090a 0x34ac07a803d1cd9 0xd4487859f09ce 0x244c2c680050032)))) (q (q (q (w 0x280448f86d71236 0x19207ac67b1b0a 0x1dc43b2805d1822 0x7ac15782dd0146) (w 0xbbc2cb8ec080bb 0x912032c91f01ea 0x19a4293869f0d6e 0x3d62cf801900ca)) (q (w 0x15142cf82ef0265 0x3a1c099c3ad0243 0x120c69e8c0c828f 0x3ac50c84910cbe) (w 0x244c496832910c6 0x167c1778013028e 0xe4c48d80650d3e 0x444502406581ea))) (q (q (w 0x22636183050112 0x33346f984691819 0xf24262865f136a 0xe4c032859f0f6a) (w 0x149c01982dd01ea 0x3ac50c40658032 0x7ac017886301eb 0x244c48f8393055e)) (q (w 0x74c75882291cda 0x54e1fc83f70066 0x364432f8137095d 0xb7433487b50792) (w 0x54c00c41738066 0x34c77c415380ca 0x244c3b28727032f 0x18ac6d285d71066))))) (q (q (q (q (w 0x243c00c87070bd6 0x8a41c98eb1123e 0xcc1778013055e 0x1942cd86690d0a) (w 0x83e753821083a7 0x116c108c3c5149e 0x1a6443142278c06 0x151448981eb005e)) (q (w 0x3ac448f81d30cbe 0xabc11483930032 0xcc03282ef0026 0x2b343158b8e805f) (w 0x328409b88831922 0x197c2548d85095e 0xb7433487b50792 0x3ac448f81530032))) (q (q (w 0x4c15782290726 0x1942cd802f05de 0xf14754402f8066 0x16fc596829080cb) (w 0x54e1148392826f 0x2d2038c1c300e1 0x34346c2807b0c5a 0x38e071840683a7)) (q (w 0xaac116c25704a1 0x165c03d82ef016a 0x3241ce40b58a8a 0x28ac03d83af030a) (w 0x17a064c1c30b3e 0x14064418586a2 0x3240e980b48193 0x29a038c1c300e2)))) (q (q (q (w 0x361417782730c52 0x3434053c5970a8a 0x1cac0a18170816b 0xe441b68783033a) (w 0x1bc059828904aa 0x1f40e18113012e 0x136458683930192 0x73443681b90646)) (q (w 0x140198071016a 0x1c601780190d3e 0x69205acb6b1715 0xe4c0ab85150d8a) (w 0x276c1d58da30092 0xb2412e875b1a12 0xe7c0f181f5021a 0x32044e18ed9078a))) (q (q (w 0x4c157831d016a 0xb743348d8505de 0x151401780050066 0x12600c8d0d0b2e) (w 0x32041e283b108a1 0x15142cb80490012 0x12601982dd0cd2 0x138424f874f065d)) (q (w 0x1c2429885c509ca 0xc7415782dd0146 0x290c0cb82ca8193 0xabc18e871b0f06) (w 0xcc01782ef0026 0x1c4024884b0032 0xbc0f681528093 0x358a038c0190066)))))) (q (q (q (q (q (w 0x34c26c886d037a 0x290c21d82cb0192 0x1c6c3c587830f96 0xbbc00982af063a) (w 0xa6c0dd807112e2 0x25b42248019000a 0x38a038c033005e 0x21b40d7817700ea)) (q (w 0x361406483ba81c7 0xe4445f8789059e 0x64071832309b2 0x212c019896d0892) (w 0x326017829d00e2 0xbc06481b901c5 0x124038884b0032 0x38e28a81d88193))) (q (q (w 0xe4c1a8805f04c5 0x11bc5d680e30287 0x212c064897108c6 0xbc019856100e2) (w 0x3612038c0490d3e 0x10e40998d0d0c56 0x1a7c02480711a1a 0x32dc0e48b9e8093)) (q (w 0x19a45b583cd1686 0x101a038c5970a8a 0x108411680711dfe 0x1b0409083ab0762) (w 0x1bb40498e870d86 0x149c6c280a705de 0x165c2a2802f0d3e 0x50a038c0191a1a)))) (q (q (q (w 0x1514038861710f6 0x1a7c01780330ac2 0x41c1a1826280e3 0x1c4446834f0366) (w 0xbc00c80330092 0x36140a386ec8093 0x644a5869f0a4e 0x6141c940718092)) (q (w 0xcc2b0861710f6 0xbbc00980710d3e 0xbc024894b0a8a 0x1c669182628093) (w 0x4c15781eb0ffd 0xd3c0d9809385de 0xcc01780490032 0x190421b8c76814f))) (q (q (w 0x7640718601167e 0x1cb41c982890dba 0x12434f856100be 0x166c30b80a71112) (w 0xbc18e8033055e 0xd441bf8392814f 0x166c0178033068a 0x32405382628193)) (q (w 0x29c0388952814f 0x4a038c049005e 0x348c02440a781e2 0x38e01782ef0026) (w 0x1e0c38d829510a1 0x3c618e8ac31486 0x5d4144807d0155 0x25c0dc84d9041a))))) (q (q (q (q (w 0x4f40758c5710e6 0xabc00280f101a6 0x1c6c42881c303d6 0x1245618a430f06) (w 0x4c18e80190066 0x1f6071802f05de 0x2e041a781b30685 0x98c69182dd1126)) (q (w 0x64017807100fa 0x54a024c0490066 0xe343c089db1b46 0x3241778013063a) (w 0x1c401780190092 0x1a7c02f40498066 0xbc019856102a6 0x1c613180c901c6))) (q (q (w 0x6cc038807d1125 0xbc00c80e30092 0x348c310888c8093 0xb7444982ef0026) (w 0x1c601780490066 0x361432f8c010dd9 0xb7433487b50792 0x1a7c00c85270066)) (q (w 0x612038c0710092 0x22c354407d8d3e 0x2b4c3ff8027117e 0x30743c089b9055e) (w 0xc741c68783137a 0x136406c408b8d3e 0x9c05c81030116 0xc741a78ad30ffe)))) (q (q (q (w 0x4c1a181b3055e 0x1c40d98033069e 0x22e1778019005e 0x343459480890dd9) (w 0x6434f80050a4e 0x24c4b840498092 0xd3c0d9808b0092 0xbc00c803300e2)) (q (w 0xe4a038c2290093 0xbbc009807100be 0xbc34f80330ac2 0x12602480c90c2e) (w 0x12402fcaed1b09 0x22459440718d6e 0x1c600280711a1a 0x99c2cb89fd028d))) (q (q (w 0x124038805f0d6e 0x3afc62f405f8d6e 0x2adc2ea86ec80e3 0x2ca4132843d00e2) (w 0x6429385451a1a 0x2eb2038c59f0092 0x15d432f83c51412 0x3a2c2f581fb0e0e)) (q (w 0x21b40dc831b170e 0x139c3e0888d17ae 0xe4c0198351000a 0x25c414e80130032) (w 0xbc02489751d62 0x17c2cf82ef00e2 0x37cc0be84a88113 0xf240b984c50cbe))))))) (q (q (q (q (q (q (w 0x3ac4044894b0f6a 0x167c177807112ea 0x149c01982dd0cd2 0x1c602f80490032) (w 0x3bc201ac0050069 0x3a2c20185eb03f6 0x6e418d80df170e 0x4c1d7886d0922)) (q (w 0x22342418f2917ae 0x139c3e0859f05de 0x25c414e80351296 0x12400289751d62) (w 0x17c1c9803306a2 0xd60388019005e 0x120c75f8037154d 0x1c417783f9075a))) (q (q (w 0xd601a85970a8a 0x18942a6844f0151 0x283c1638db70c8a 0x276c3e787f717ce) (w 0x1e1c2d785f50be6 0xe3c5c387810f06 0xd4414e82dd0146 0x60008952806f)) (q (w 0xd46f684830079 0x4c6c286d70726 0xfb201ec59f05de 0x10ac01e83a908d2) (w 0xbc00c820b00f6 0x3ac0d8403d8b3e 0xc2c0d3803d0d32 0x16340b2872d006e)))) (q (q (q (w 0xd42a48019053a 0x1b5c1c9835107e6 0x4c157802f1b0a 0xf6019866905de) (w 0x276c37d82c707cd 0x7bc06a87810096 0xe345478d8b03e2 0x6e418d814b1bba)) (q (w 0x196c0e4808680bf 0x1a640758b930616 0x2fbc43987c1008e 0x139c01e81eb0296) (w 0xd441f985490032 0xbc6c286d70726 0xbbc0098033055e 0x201ec0350cd2))) (q (q (w 0xbbc009803d097e 0xcc1f986d70726 0x19a401a802f0032 0x89c62f40019b0a) (w 0x21dc0758edf1432 0x6416e80c90296 0xabc2cf8549005e 0xec00981eb0066)) (q (w 0xf60248001006a 0x7ec1d28af715e9 0x197c2a085750926 0x317c69e83c50c16) (w 0x21dc0758edf1432 0x265c376858d02ca 0xec00981eb007a 0x149c0198d850002))))) (q (q (q (q (w 0xd4024802f0032 0x2f6c68040018b3e 0x3d2a00cc46508b2 0xc8c434402f801e) (w 0x9540464033921e 0xba01ac0b3015a 0x177c066402f802a 0x1b9445889e7046e)) (q (w 0x20742058624807b 0x344c5048a3a8093 0xabc1a88ad280e3 0x3c5c5ed8134810f) (w 0x22e10187f48113 0x1cea046c3af1c91 0xecc687409387f2 0x26d421e8aa08153))) (q (q (w 0x4a056c6710a2e 0x276c33240b993de 0xd4440988070ee2 0x3660ca80128193) (w 0x2862071c2bd0025 0xb6c00940f18276 0x3ce07980128243 0x4a06ec0dd0025)) (q (w 0xb5400940ed81da 0x4d617580128267 0x4a09ec2c5067d 0xcc400941438576) (w 0x54e19d8012828f 0x4a0abc9fb0025 0x2aa4009417396de 0x5de604801282eb)))) (q (q (q (w 0x4a070c0e10025 0x314009417d98ce 0x6163808012818b 0x4a0cac2c50729) (w 0x2504009419793c2 0x3e607c8012834b 0x4a0d7ca3d0025 0xcdc00941b199ce)) (q (w 0x766629801283a7 0x21920fac2c50611 0x984009420b858a 0x8a61628e6a844f) (w 0x22aa116c8050025 0xb1417b4235858a 0x916162841c846f 0x4a128c2c50849))) (q (q (w 0xec00942558bb6 0x39607280128077 0x4a12bc2c508bd 0xb140a640138c1a) (w 0x9860f18120829b 0x9962c8829f195d 0x1fdc40389db0465 0xd7c3a84233901e)) (q (w 0x1bec390810b06b2 0xc8c3844007800e 0x9ce3bf885284cf 0x9d65f887050f05) (w 0x482148c4590d91 0x3a020a1c143028e 0xc44264414789ce 0x3bc114855c852b)))))) (q (q (q (q (q (w 0x8a624784970cbe 0xae652189bd0881 0xf2c2588b7d0029 0x14247839d0236) (w 0x36cc2408d2b01be 0x300a00ac4810922 0x168475e411b877e 0x192c60142bb83ea)) (q (w 0x201c3b88a5f05be 0x91c17342bd9026 0xb160f28327043e 0x241a163c02b123d) (w 0x259c44b89570476 0x220c11d820685ab 0x8ee00a88f6840f 0x22d40944207840e))) (q (q (w 0x81c4a4888b11f2 0xd941b082c705aa 0x80c15e420786aa 0xabc18d8d8a857b) (w 0xeb42d2820a85ab 0x33e1a880ce8417 0x1b94374850512a5 0xb6e17688f685af)) (q (w 0x1aa467184170b99 0x80c0db42eb863a 0x2524177c2db036f 0x1b8c374895912ae) (w 0x1a14000894d19a6 0xacc0c542f7921e 0x230c21d82050fde 0x26ac63e8385058a)))) (q (q (q (w 0x13ac3a780c70a52 0x1d944de89db1c3e 0x105c267878b0e8e 0x2d9c4098809100e) (w 0x25542c4867d05ea 0xc74491894f05de 0x4447b40c78d12 0x25342da888900fa)) (q (w 0x133c66f418b818e 0xbd45b383550696 0x2fec2c882330c32 0x25540c5831d053a) (w 0x248c063894d0002 0xc7435a8956818f 0x288c6ce418b8616 0x88401289328567))) (q (q (w 0x8743a287d3058b 0x16f40c58ac30ec2 0xb6c2c182031cca 0x44a6809505ae) (w 0x255413189551296 0x330c03b4095921e 0x62e1a881270c92 0x1db409387dd00ed)) (q (w 0x1de1a88ac50bda 0x1dc4ac8a230079 0x80c15d89530b0e 0x2a8a01ec001129a) (w 0xd443448a8f101a 0xf44ab831d0566 0x23dc1018263055e 0x243c000894d05da))))) (q (q (q (q (w 0x80c1a88126807b 0x161c2f682db024f 0x255c4ac89530d12 0xf437286df0dd2) (w 0x254000894d121e 0x32ec3c0403d92aa 0xf44a4890f0506 0x2554000894d0406)) (q (w 0x21a42868262812b 0x25442381c9121e 0x2524277895506c6 0x2564aa82db007a) (w 0x252c47b834f1521 0x243c6ce826b05da 0x1a545118001129a 0x255c04a89590dae))) (q (q (w 0x360c4aa409592aa 0xace18e8a6e84d7 0x2534101834f04c6 0x243c16d89550002) (w 0x25604a81a712aa 0x252a15dc2ed12a9 0x290c1318ac30416 0xaec47b870f0f06)) (q (w 0x6f443489550066 0x243c0e188470536 0x3672105c0951112 0x2564511894b0dae) (w 0xabc14d8a8f041a 0x44a682030636 0x2554176826311ee 0x21a40d3803d1292)))) (q (q (q (w 0x243c0e18847037a 0x82c4ab80951112 0x252c6ce8954812b 0x44a682130417) (w 0x1b5c51182bb11ee 0x254c14e895512b2 0xd14548820a8427 0x253410985eb1602)) (q (w 0x288c15d88f70002 0x25544ac86d70d2a 0x11fa105c95904d6 0xabc39389330052) (w 0x16840fa86848427 0x1f7437182131296 0x254c52187cf0e8a 0x2b1403b87690eda))) (q (q (w 0xaec47b82030416 0x82e4aa8001129a 0x2ae416bc34714b1 0x172c3ad89b914be) (w 0x23dc1018e651586 0x44a6894b0576 0x82c4ab831d12aa 0x256436e85688577)) (q (w 0x82c4ab80c71446 0x255415d803d1292 0x129410c808a8577 0x80c04a87690e82) (w 0x254c4aa8001129a 0x2e142f785d085df 0x14b42978d590d52 0x1e044208bf1069a)))))))) (q (q (q (q (q (q (q (w 0x1db44dc89bd0fee 0x2a12182c31d0ed2 0x1e1c1048bf10c8a 0x129439f874514be) (w 0x34c013821914fa 0x26f46e88aaf0876 0xc7404a894f1486 0x254c18282af0406)) (q (w 0x252410589570576 0x2554000894d007a 0x174426040279246 0x171405f80bd0e9e) (w 0x1c60587650bde 0x7946e88b850c4a 0x14ac29780230082 0x129404580d30a5a))) (q (q (w 0x1d043f982ef17e2 0x335c17180270f06 0x254c14e83051572 0x253c10182af0576) (w 0x2554000894d1246 0x255c18e803d1292 0x1e4aa82db0416 0x25640fa80c712ad)) (q (w 0x254c4a5826b05ee 0x1c2be85870b06 0x25244aa8001129a 0x243c4aa8263007a) (w 0x3ac04c8868800f 0x38c3ae402781a6 0x13415b810a807b 0x162415e8a8b05ca)))) (q (q (q (w 0x1d3430f871f0406 0x1061a888130ee2 0xf941e383fd1755 0xeb44798005031e) (w 0x202415c8966809b 0x21745d2867d035a 0x26745c98df6812b 0x2544bf89951336)) (q (w 0xaac29286eb0a72 0x4ec1a2836906d6 0x34c1ea806105d2 0x1a9a04ac15910ba) (w 0xb2c48380998c92 0xca448340bd946e 0x64477b40bf90c2 0xaf418980c7979e))) (q (q (w 0x255c4c088770406 0x201c52f88130ee2 0x31c15e419183d2 0xc54194886f0406) (w 0x7a42d88191004e 0x11ec05f82af1442 0x1d943b8848101a6 0x9e4038a5f1026)) (q (w 0x243c48f86d31105 0x24d41a283691242 0x9c05e40bf85d2 0x1d944de89db017e) (w 0x19f44098809100e 0x120406986630caa 0x178c2ef8095123a 0x2eac12889eb0b7a))))) (q (q (q (q (w 0x18c03080c5048a 0xee4026802f07aa 0x15f42d285a30b32 0x19541d683ed07ca) (w 0x1204241865f0cc6 0x9e4798005031e 0x136448e81b904e9 0x259443a89950652)) (q (w 0x6542d285a31336 0x641d680d301de 0x23cc2418005004e 0x1361d689eb1756) (w 0x255a007c435001d 0x192c06d40618b76 0x297c4c582cb1152 0xca440988070eca))) (q (q (w 0x258c435895f17f6 0x36c433406392ba 0xb2c0f281e90c96 0x12d4434409585a2) (w 0x204c3b280950652 0x25633e880714be 0x2f619484d90e09 0x2f4437809510e5)) (q (w 0x202440787f7047a 0x18e22480630cfa 0x18204ac4d11e05 0x168c2cc803f00c6) (w 0x27ac1d080d30afa 0xeb46958bab029a 0x9c00c84810736 0x1344798483000a)))) (q (q (q (w 0x65455b800e809b 0x1aca007c65f07d2 0xbc20d80618452 0x182031c4830cb6) (w 0xa7c5e940618cb6 0xac4a988470cfa 0x24746818894817b 0xd1448282e9022a)) (q (w 0x51c21981fb0406 0x276c33186550bda 0x1b5432b8a00817f 0x1e2c05f899d1542) (w 0xa7c31287fd0fe2 0x25944ca897f10a6 0x1842de80bd000e 0x18c21c845d086e))) (q (q (w 0x15f42d285a30b32 0xeb4026869f001e 0x63c240865b0caa 0x1401380190892) (w 0x2c9a007c8f30906 0x31200cc203020e 0xba007cd13001e 0x3892013c4850906)) (q (w 0x14da017c6950d8e 0x1b846a4404d838e 0x69404180b080c3 0x20e277835c80c7) (w 0xb52054c0ad0151 0x2ea056c34f020e 0x1a62058cba706ae 0x35aa05dc3f30caa)))))) (q (q (q (q (q (w 0x37e2049c0930522 0x2f663786b90862 0x2fe27a84fd07e9 0x1e5c3f485fd009d) (w 0x3160e285aa809f 0x97c03686970d65 0x2cc055846d1c56 0x2ae0d580ac80db)) (q (w 0x942e086ff03c1 0x95a012c54f0a9a 0x19ec00340ad8482 0x13fc7058f16818f) (w 0x1b5c33386950d9a 0xb64066877a81b7 0xc2c2c78ba4819b 0x51e4a5890f06a2))) (q (q (w 0x31dc1eb8d3b0779 0x16f43288697074a 0x1fb475c86b1161e 0x287c77281a7028e) (w 0x3344ac86e71296 0xef2066c00f11ee 0x17644a2414d99ca 0x4b20c8c5b718ee)) (q (w 0xef447b88470b02 0x142c3ba867305a6 0x1e7444481910e2e 0x1c007894b0dce) (w 0xc6c6ee419188e2 0x124405c84df01a6 0x22241ab81ab13ee 0x246443486e719d6)))) (q (q (q (w 0xef20d6c19112b2 0x2ee447b85810cee 0x7141858889028e 0x19442d586b1034e) (w 0x2564007894b0dce 0x2ee20a3c0070322 0x1c007867b050a 0x16ac0e28889034e)) (q (w 0x1a5c519819112b2 0x16ac29a81c50a4a 0x7860c884710dce 0x33409a85810341) (w 0x197c0d58d3b077a 0x78467581ad1112 0x21a40c88959028e 0x1b9c007894b1232))) (q (q (w 0x1f8417f4147800e 0x6b610d83e48323 0x74a0f0c46311b5 0x26e04d81a51a0a) (w 0x25ca0e9c00f12b5 0x2c1c6e841e5801e 0x3c47d41f59486 0x82e00789768413)) (q (w 0x9320fac1f50ed1 0x322408d42198c96 0x10c430f411b8a86 0x2bf4114c6150437) (w 0x81c70b423d8c92 0x6c48689ea840f 0x21a200dc10f0232 0x544b441198056))))) (q (q (q (q (w 0x9166d984b68483 0x2542126c02b11ed 0x4731425188ea 0x8de2d9823684af) (w 0x39205bc1c7016d 0x16bc2ff40e583b6 0x97e2d686b883b7 0x5a2092c1c70249)) (q (w 0x6ac0d041698bf2 0x71e18e82b88343 0x82005c00b0071 0x162409f40218b06) (w 0x4fe3448e1e8073 0x18a135c1c907c5 0x7a477b400d801a 0x1262e0804880c7))) (q (q (w 0x1372142c2af065d 0xad402042ab8666 0xae600789128083 0x245215dc66f19b9) (w 0x2404642bd8002 0x255c17a89588013 0xb46033828c811b 0xaaa169c4d319bd)) (q (w 0x8b43e442ab8b7e 0x184c0b64197832e 0x1f245a485470582 0xea409582f1095a) (w 0x31e433c88b5075e 0x3b7c25b412b8902 0xa9c666416d9432 0xfc425b422d9a56)))) (q (q (q (w 0x5fa116c8b5045a 0x5fe185831d1496 0x101a0b6c0eb02d9 0x354a153c113021a) (w 0xb6e2c7831d09ba 0x20245fd42ef9222 0x256a155c58f0556 0xf0c4b3800f05de)) (q (w 0x3ac50c822d05df 0x157c1a08de685e3 0x18e4250849b05ca 0x150c1018c030af2) (w 0x201c52f88130ee2 0x4340a7818485ef 0x197c57f84071116 0xaec69681fb1d4e))) (q (q (w 0x25741e288710b3a 0x19f4409877105ee 0x256c35b895f0b1e 0x8b42138949001e) (w 0x116c30b80eb1432 0x2f7c178891102da 0x9842a8414f85e2 0x27ac0bb83a50cc6)) (q (w 0x20243e781370616 0x258c73c85bf0cfa 0xf0c4b382f1029e 0x3ac4ad8a19045a) (w 0x62433e414f801e 0x257447c85890406 0xee41e480fb023a 0x21020b6cccd06f6))))))) (q (q (q (q (q (q (w 0x6161a78b1f142a 0x348c0c4cd8312c5 0xbc61318964845b 0x348c48842ff829e) (w 0x53c4b282ff0312 0xb8c2508c028313 0xbfe10189b914be 0x28ea0c4c18903a5)) (q (w 0xfcc2d280eb1432 0x115c4fe86950dae 0x53c4b286670312 0x1d3c0808284829f) (w 0x1aac34585c50f42 0x18a0c4c31d0d52 0x1f5c57f4285868e 0x2442182c203069e))) (q (q (w 0xe4fe86850006 0xabc56182ff0eb5 0xa17fc5830a86 0xbbc4b240038cce) (w 0x912184c14f0006 0x259418483f102da 0x3c1a001c14f0006 0x12042488d210322)) (q (w 0x25920b6c2ef0ce2 0xa1404541918a12 0x91616f8bcf19ae 0x1d6c3b089b90e8a) (w 0x256a142c203055e 0x2594488800f045a 0x1f5c4d8422d82da 0x205c44580db068a)))) (q (q (q (w 0x2a544ad829d1292 0x2574101831b12c6 0x36e15789110002 0x2e8c06d84810151) (w 0x360c4b18a9512b6 0x80c11684570dae 0x244418d8191055e 0x5b44b2800112ba)) (q (w 0xe0a7886b0006 0x4d447c8c8905ed 0x297c4b1859d12ba 0x19f44048807026e) (w 0x259c007832312b6 0x1adc4af89490786 0x98c4b280a710d6 0x15f40018911029e))) (q (q (w 0x23e2054c00301b2 0x257409a85431806 0x163c33e880714be 0x3e206dc26312ca) (w 0x36c215847d004e 0xfb41f583a90772 0x258c424807b08ea 0x20243c581370d7a)) (q (w 0x256c2c7867d1026 0xf0c4b3800f0646 0x98c4b280a901b2 0x22d400180a71222) (w 0x300a001c14f10d6 0x1d9452f88250e66 0x2c6405340a98eb6 0x26f409b8b1b01a6))))) (q (q (q (q (w 0x3e6095819681b7 0x436086811308cd 0x256c01582db12cd 0x1e3c42441139222) (w 0x21ac2f281c906ae 0x4ae488800312d2 0x202434c8f0f09b9 0x12040a7c9110cfa)) (q (w 0x256c08989491ce6 0x39ca089c00f026a 0x34a4172416d801e 0x204c3b883510192) (w 0x121c21b84b68193 0x32407d82f90956 0xc4b48a4107d6 0x3b2064c3c91222))) (q (q (w 0x7ca076c14102b2 0x3b407d8d810432 0xa746fe838f034e 0x257c064859d12c6) (w 0x1dc43c583510cf6 0x19f440487cf1026 0x256c08988f902da 0xc4b48911001e)) (q (w 0x137c6e340c9803a 0x3244ae820301ce 0x23e40b6867d06a2 0xc4b489110226) (w 0x7dc12e86b28193 0xc8c18589670242 0x5040d3812b174a 0x204c3c580dd01c6)))) (q (q (q (w 0xd4406487e1087e 0x5b433e880713b6 0x2444007811311f2 0xbea06ec00312d2) (w 0x2a2c32f81fb088a 0x8f433a81df07a6 0x21240e1811b12ba 0x1554187878d053a)) (q (w 0x173c5ff838f1022 0x257c0d3812b174a 0x1dc43c5849906a2 0x201c4ed8a5f1026) (w 0x44c47c816d0cfa 0x25a4488800f12b6 0xfc06487e10006 0x38c053814081c7))) (q (q (w 0x3243f080dd0f92 0x326089867b02b2 0x30ec2e480cb0a95 0x9dc32582b504da) (w 0x1f3c4de8d8105ca 0x202424f878b0ee2 0x19f470286811026 0x3762c7868906a2)) (q (w 0x3244a483c312ce 0x44c47c800f12b6 0xc4b4895f124e 0x160c4ae40c99222) (w 0x74c06489650002 0x256c067850881c7 0xc4b48963001e 0x2594000895d1222)))))) (q (q (q (q (q (w 0x2a444ad40cf8192 0x23e4007865106a2 0x1b8c176868504c6 0xc4b480cf0b4e) (w 0x259c000895d1222 0x2592067c0c912ca 0xbc2073c0c905da 0x105c05e40ed8192)) (q (w 0x1ef43c08ce304ee 0x2a044dc88251066 0x26c401081311546 0x17b4076831d055e) (w 0xd4410181270bf2 0x33c34480e711f2 0x24444af892701c6 0x3244b2800112ba))) (q (q (w 0x3e205ec00312d2 0x3262408c79001e 0x2d22016c0310059 0x343c3f0866b07b6) (w 0x2572016c0bd005a 0xa6c259881300b2 0x163c42487c90cfa 0x3c03d807912b6)) (q (w 0x259405e80671222 0x39cc0a74031805a 0x324240800f12b6 0xb44b2803111f2) (w 0xb403980bc805b 0x25a46aa8262805b 0x1ec424829b0006 0x44ae8911017a)))) (q (q (q (w 0xb44a4802b12ca 0xac4b2850903a6 0x4d2018c02d1292 0x2444176896505b6) (w 0x166018896703a6 0x12742508ac90e7d 0x80c2c18c830446 0xa6c03d884880e7)) (q (w 0x2594000895d00e6 0x259c02c88f901ba 0x257c49381d30062 0x19c488800312d2) (w 0xe0168949017a 0x1a92016c3151dcd 0x302c6f8403183b6 0x1da02cc29318ea))) (q (q (w 0x123a039c5870406 0x1de2d283ad032a 0x2d142e581ef0a99 0xaa203cc3270b96) (w 0x140429d40bd84f2 0x33e2858f168193 0x3c5a06ec5011e2d 0x8dc4c640e38ada)) (q (w 0xb412f81c681cf 0x3b60d58bb6805b 0x48207cc27d0429 0x2e12079c0f3172a) (w 0x16c07c4113885e 0x4540d1848b0cba 0x34e408983c080b7 0x44e464845481f3))))) (q (q (q (q (w 0x129c27c803109e5 0xa543a8879b01f2 0x19340fe82030402 0x41c4988aff0c92) (w 0x201c3d688130ee2 0xc6188880f0fee 0x194a07cc2af0875 0x1d4071405980b2)) (q (w 0x3484203400d801a 0x12046d484ad0222 0x7242b640758ce2 0x144407a8f1681c7) (w 0x3c5a088c0750a2e 0x36cc78b411b9432 0x1d603a85170a22 0x187a093c4631e2d))) (q (q (w 0x77c203412b84d2 0x21a098c48101be 0x35d449940878636 0x3ac437414f83d6) (w 0x646075886c82db 0xc6c1d2814f03c9 0x4c44bf8dd710ea 0x1244690848f01a6)) (q (w 0x1fcc67e41318902 0x20740e487cf10a6 0x16342a485bd1492 0x5ec203414f932a) (w 0x72453b417b86ee 0x65e4998970832b 0x28e406f8db1080d 0x4c40e3c4811a42)))) (q (q (q (w 0x74e00789748263 0xe3207bc0f712b9 0x80c0c241df89da 0x7ce2218eda830b) (w 0x247210ac4ef045d 0x1d32098c1c70262 0x14c20e3c315064e 0x1411f4219889a)) (q (w 0x5d60028174845b 0x2112117c0051001 0x140d24237800a 0x6c600281b0834b) (w 0x54211ec0051cbd 0x1449c4151800a 0x9760028bd6847f 0x63a134c0051ac5))) (q (q (w 0x14127418f800a 0x8e60028238849f 0x9aa094c0050251 0x14017426b800a) (w 0x9b60028a30805f 0x26a00dc0050035 0x1413d409b800a 0x16002825284f3)) (q (w 0x3f608180fd0de9 0x23c2081c31b042d 0x6cc01b421785da 0xc34792425389de) (w 0x2bd454a827b8e7e 0x4e410189770b86 0x260209cc2af00e6 0x1434437427d80fa))))))))) (q (q (q (q (q (q (q (q (w 0x10346e142a9911e 0x13215ac4170826 0x1c341c8404d9c5a 0x8fe11f8c6885df) (w 0x1a2456586ad0d4d 0x120c71781ac85e3 0x6b669083af08f6 0x2a656185830151)) (q (w 0x172c251855f14b1 0x150c054875b0fb2 0x80c56187191cca 0xe5c3b58f008153) (w 0x296464d87b685ef 0xd44157805e85f3 0x21d40758b3a80bf 0x1bbc007897300be))) (q (q (w 0x149c4c4893d132a 0x266c4ce84e7123a 0x2b4202fc13112aa 0x1afa17dc351055e) (w 0x1a444ed86fb028a 0x7c40f780d50096 0x3a2c16a81df0f02 0xc6c081814b010e)) (q (w 0x12e1a882af0372 0xc3417c8d3b12fd 0x41c07a80270632 0x225432a865f008e) (w 0x12c43a825d0d32 0x24f402f800f12e6 0x2674273891d1312 0x11e202fc13112aa)))) (q (q (q (w 0x24741a8805f063a 0x17e0988955133a 0xd20a2c09702d5 0x67407f84c703c2) (w 0x3bc49f80970346 0x50201ac1c301be 0x47c07580df8c76 0x3a9a077c1bd022a)) (q (w 0x28423340ff8c5e 0x105410282f28143 0x160c4998d17043e 0x28208fc7cf03d6) (w 0x34c08f897f0996 0x1d0c0ef856f068a 0x1e1415686491486 0xa6c38d820d0f06))) (q (q (w 0x225418d81b909ce 0x17c482899d0a1a 0x25540078973123a 0xd1401a40a18262) (w 0x34c5178ddd132a 0x284429807b1af6 0xc6c2868895022a 0x2474293815f0372)) (q (w 0x17c482899d09ce 0x4c44aa800f12e6 0xf1c64980fe806b 0x9c49f86ef1352) (w 0x34ac6ec8edf139e 0x266c18586991d96 0x3ac44a85b5008e 0xd443a80ef01ea))))) (q (q (q (q (w 0x149c4ce805f120a 0x2af41164035923a 0x182449789470a8e 0x6643668b01004e) (w 0xb6436c86950ce6 0x302c34688ae80bf 0x622050c74f145a 0x3fe18e839113e2)) (q (w 0x2bd4112804305e5 0x1f3c3a187f70092 0x2fc43c187850f0e 0x163414e81b90636) (w 0x53c4d4411f83d6 0x6cc1d282b10616 0x3ac12e889513d6 0x266c34a811f10ea))) (q (q (w 0x25cc14e8d230b1a 0x265448e8035001e 0x93c017805e8297 0x514059402f8ce6) (w 0x17e08a81c30282 0x7c0c38429094d 0x1c2c323882502de 0x15bc58a8a730eca)) (q (w 0x7ac39487af0f06 0x1cc40b840b38636 0x24400f8081104a 0x2494068401f831a) (w 0x101c24282c1003e 0x1bd401f81051a56 0x2cc06980d501ae 0x186c29887a707de)))) (q (q (q (w 0x17c44a84e904e2 0x214c144807b08ea 0x1f1435e8a070722 0x118439487830e6a) (w 0x21d40dc831b09b2 0x4c44aa8989127a 0x25cc0f5891d0c2e 0x52c017899b001e)) (q (w 0x101a00fc03502b2 0xf141e688db02aa 0x20414082ba8103 0x160c695897f124a) (w 0xc74007897309ba 0x5640a5802f1336 0x3d4075891d006a 0x24940a04081803e))) (q (q (w 0x72403d8475182a 0x1c6c1c888530512 0x22540d980810f06 0x7c18e80eb01de) (w 0x247401a802f1336 0x3b3a00fc14b02b2 0x25c036402f838a 0x3a8c14482a110a6)) (q (w 0x9a469580d302d6 0xc6c4ca802f0dd6 0x21d40558895038a 0x7c4b2813112aa) (w 0x182c741402f933a 0x1b60d580b0806b 0x247479483e1005d 0x25940e285370522)))))) (q (q (q (q (q (w 0x205c48e4081803e 0x4c44aa8081112a 0x28bc0f2408190ea 0x2474069831b036a) (w 0xa440cf863b0282 0x25940e281150a6e 0x2464ca8853003e 0x1924007872d12e5)) (q (w 0x247418d835703be 0x225427d80978352 0x267404089050122 0x265414f813112aa) (w 0x15ba040c87510a6 0x2864521897301a6 0x6d41c88783001e 0x38b448e831b0123))) (q (q (w 0x265414f801f12ca 0x25c44a40ab90a6 0x267404084df0156 0x21d44298995053e) (w 0x25e07a8e2c8103 0x3b2c075892506e5 0x72c055c1591a56 0x20600f89650102)) (q (w 0x38b448e829b0121 0x16ac4cd83290292 0x214c00f8965038a 0x1cb2048c8750102) (w 0xc6c14d83571d12 0x13ec007891d12e6 0x6a40988955133a 0x214c43a8091112a)))) (q (q (q (w 0x2c61fd891c8123 0x25940af84710e21 0x24404b8183003e 0x25e040801f12ca) (w 0x266c04b80b11129 0x214c04080911232 0x25544ce801f12ca 0x313c02640818262)) (q (w 0x5ac44a812505d2 0x5040d5834503f6 0x24945f8838b15ea 0x137448287830e82) (w 0x2fe414e831b005e 0x3c695891d12e6 0x2040e7807b08e6 0x21d44ca801f12ca))) (q (q (w 0x2460778158805f 0x2040e780ab005d 0x17a017c01f12ca 0x14fc02687390c6a) (w 0x56448e806d112a 0x11cc4aa88750652 0xbc2d5899b00f6 0x7c4b28081039e)) (q (w 0x244026c99d0262 0x16ac49d899a80bf 0x259404081cf005e 0x267402f8895003e) (w 0x327a048c13112aa 0x24940a080d307ba 0x9dc144828b182a 0x1e2c3b289bd0716))))) (q (q (q (q (w 0x2e9c1ab88331056 0x244482891d063a 0x1a24026805f112a 0x73c01785ab1336) (w 0x2674040847300f6 0x4c44aa8989127a 0x792017c01f12ca 0x2cea026c99b1a46)) (q (w 0x366c36d800f0276 0xbc4ca804d12ca 0xba026c91d003e 0x7c4b2804d0ef6) (w 0x17c0788e4480bf 0x1bc400f8965005e 0x2594017804d0dc2 0xc94166401f803e))) (q (q (w 0x4c4003402f8592 0x3c09c8920809b 0x139c4c189991212 0x1954038405f8002) (w 0x25aa038c6850ca2 0x260c15e800f0096 0x7c00080a312f2 0x24600781388103)) (q (w 0x30445e78063005d 0x3a43ad836106b6 0x2484017c3a31d2a 0x161c15780a3122e) (w 0x20400080910406 0x18e026801f00be 0x246104811f11e1 0x156c4b8406380c6)))) (q (q (q (w 0x21c02581e301a6 0x2664481831b05f6 0x17c03189851236 0x12e00f804d0146) (w 0x161c1578203005d 0x245c49084e711e2 0x12c0dc82bd1236 0xbe00f804d0146)) (q (w 0x1f543a280250441 0x1743b08bcf1822 0x150c64e81eb1e5a 0x27f42be82031226) (w 0x245c48f8d9d0d2a 0x199c15e891b13e6 0x80c1224025855e 0x27f46ce82fd12d6))) (q (q (w 0xabc33380010dae 0x26e43a187f703a6 0x2fc43c087850f0e 0x12e18d801f02ca) (w 0x1f7c1a3829314b1 0x25c402e8a91041a 0x1a544fe8d9d0afa 0x25f44c2899715de)) (q (w 0x415780250096 0x240a025c01f0cce 0x12e051804b0122 0x12c0dc802511e1) (w 0x13400f80a3005e 0xbe176801e804b 0x92025c00f12d5 0x24b44894025805e))))))) (q (q (q (q (q (q (w 0xca402ec91b001e 0x164c6018ace80bf 0x4025855b0b0e 0x191434585c50b5a) (w 0x26f439486a903c6 0x35c3c0878314be 0x348c5f880d301aa 0x18e1948275046a)) (q (w 0xd1c054846105f1 0x25c2043c2030566 0x240c0438091801e 0xca402f806312fa) (w 0x4026802509b2 0x6e402e404d803e 0xbc0128329009a 0x39942718a94804b))) (q (q (w 0x3c43682030272 0x218c000886f10ee 0x1332026c2af003e 0x136026805d801e) (w 0x7c02682ed10c1 0xc012804d90e6 0x1c42d28092804b 0x115c031c6e50aa6)) (q (w 0x1c6012801f0a4e 0x35844bb405f80be 0x3864378408791f6 0x23ec04381850dbe) (w 0x7c0008d230096 0x26c43ef82d68127 0x399479681090b96 0x254c48189710406)))) (q (q (q (w 0x3c049897d130a 0x9400f80010262 0xbc02f80710652 0x8544784025809a) (w 0x1d8c176888313ea 0x245448f80eb04ba 0x9400f80011222 0x34b403b404d9236)) (q (w 0x223c3e088fc80bf 0x260c000825d05da 0x40b687630dae 0xc14e815f003e) (w 0x9740124071804a 0x1dc176888080ef 0xc14e807303ba 0x7c063804d00e2))) (q (q (w 0x3ac12440738262 0x17c000813900ef 0x24c03b881a8127 0x134038802500e6) (w 0x1c6098801f018e 0x22c6be8e1104f5 0xbc48382af050a 0x26044c681d303d6)) (q (w 0x7c063800100e2 0x65a017c04d0262 0x139c56487cd001e 0x1c40838bee80e3) (w 0x2bc41d282ed1206 0x265c0758763092e 0x134017897d12c6 0x31c012815f0002))))) (q (q (q (q (w 0x154a017c131003e 0x7c01780c301d6 0x304453e402f804a 0x1360c488250ee2) (w 0xd1c1a684d502b9 0x132038c2b301fe 0x2abc0f480710a5a 0x80c14280f9085a)) (q (w 0x13614e831d055e 0x85c15e8a610571 0x822038c02f003e 0x109c026407385da) (w 0x3d476f896d1e2e 0xe6c01280eb001e 0x1c4691804b0006 0x1c00f8001005e))) (q (q (w 0x1c469180730262 0x240a026c02f003e 0x50407d82ed0f6e 0x1c6c428807b0392) (w 0x160c26e87830ed2 0xc74075800f12e2 0xc026897d1236 0xbc012801f0002)) (q (w 0xbb43798086809b 0x24b4025805f0396 0xbc0008071063a 0x12e012804d003e) (w 0xbb41348bc11125 0x13743b480eb0396 0xc7402f89710b06 0x12c4be89531236)))) (q (q (q (w 0x7c0008131009a 0x247a012c02f004a 0x1ba4733402f8dc6 0x3762025c00f12b6) (w 0x260418584910dc6 0xaa42da804701d6 0x9400f8001111e 0xc2c6ec8698809b)) (q (w 0x2204286804710c2 0x7c01286e305da 0x19445af8020808f 0xae42d386851cca) (w 0xaf4490802f123e 0x21ba017c01f004a 0x260c040804d04ba 0x13616e801f0002))) (q (q (w 0x44c0866d07e5 0xbe4035810080bf 0x88418a81c70546 0x7ac2c18e65048e) (w 0x355469f82f70042 0xaf449082b90406 0x4c4003839b122e 0x8600f80250c2e)) (q (w 0x7c000827d1305 0xb12035c0250c2e 0x137410e87d50e82 0x7ac2c18ac30212) (w 0x80c0db89910416 0x1c010831d00d6 0x367a038c69f0262 0x19540fa40778dd2)))))) (q (q (q (q (q (w 0x94105804b1516 0x80c18e82af003e 0x20aa040c69f00d6 0x21e18e8ba709ba) (w 0x7c10b8021005d 0x1f7410982b88043 0x1db452187cf0e8a 0x80c4418c190ed2)) (q (w 0xaf4003821700ee 0xc012801f1242 0x946c181310042 0xa45494021803e) (w 0x207c3e889331a2e 0x10643bb8acb14e6 0x36944d5834b1c1a 0xa626e80791056))) (q (q (w 0x3c0e980bb10d9 0x1f743c082130206 0x26e452187cf0e8a 0x1344d887690eda) (w 0x4c400384e7003e 0x9403f802106a2 0x1362c184dc805f 0x11d455281c319d1)) (q (w 0xe4441f828900f6 0x6e402687830e36 0x3484504852110c2 0xfcc023865504ba) (w 0x169c17689070dc6 0x1fc017805f00e6 0xbe00f8021004a 0x150c2c188270051)))) (q (q (q (w 0xc7412b807303d6 0x139c017868900e2 0xe6c012801f00fe 0xa60108131000e) (w 0xc374840908ad 0xbe00f80250052 0x1c03582ff0101 0xc7434f81310052)) (q (w 0x2202023c021005e 0x1cc03b8583010e 0xbc023890904ae 0x7c014800305da) (w 0x840988007004a 0x7e012801f1b06 0x21da010c3bd1301 0x192410340258232))) (q (q (w 0xa600f82cb1cd2 0xb2a017c02b133d 0x1d448440478132 0x1d44a6404d91ee) (w 0x1d444c405f9306 0x1d4487406b9112 0x1d44c840719242 0x9344834073929e)) (q (w 0xc9c125804680ef 0x260407b886e808f 0x25dc03a894a80f3 0x254c03a89988103) (w 0x162ce8004810f 0x21a2049c0750481 0x11a04bc87900ea 0x20244de88130eca))))) (q (q (q (q (w 0x9c1528f16808f 0x26650c86af139e 0x2a606585c91895 0x37204cc1c10131) (w 0x26444c877b03a2 0x11c01640ab9432 0xb640987651012 0x11e446809910d9)) (q (w 0xc4ab8147121d 0x2ce25a801e8163 0xafa05dc4b50005 0x24bc4a3813d0a8e) (w 0x2c043668585004e 0x21a418d8a07068a 0x19cc16c86d9047e 0x7a061c695121e))) (q (q (w 0x19ec0ac40c78342 0x48c13640cb803e 0xc0c29184c71a56 0x1d463c816b0252) (w 0x4742408d791692 0x34600a80cb0cf2 0x225a028c051003d 0x34400f88890056)) (q (w 0x376007841081af 0x252a074c0eb0131 0x3c606880ef801e 0x11a07bc00f1119) (w 0x254a023c00f0322 0x3e606880b18162 0xe9421389330255 0x20c2f08a9f0632)))) (q (q (q (w 0x35c26e89eb004e 0x1e2c12e869901ea 0x276c40487cf1026 0x20e00f867d100e) (w 0x34c4238e9101ad 0x21a42b78051018e 0x344065890f0106 0x7c33e88130eca)) (q (w 0x255c00f800f0822 0x532041c0d10006 0x1420880c314a6 0x256400f80d1001e) (w 0x255c06589530106 0x28ea002c0d10006 0x3ac07a89cf0dde 0x20e00f800f0cf6))) (q (q (w 0x20c43487c7121d 0x185c068800312ae 0x82041c01f0d6e 0x10441e8814d06ea) (w 0x3c32f8027074a 0x1a6407a848d092e 0x9407580d1003e 0x255c04189590196)) (q (w 0x1f1c002801f01a2 0x7c0018005121e 0x544208400581a2 0x32bc06b81eb06de) (w 0x32c068801f0ae2 0x25641b8823c8043 0x19c02a82e90042 0x101c135828d108e)))))))) (q (q (q (q (q (w 0x2c32a866307fe 0x3b2c34c8edf139e 0x32c0e580eb13d6 0x344487829d12ae) (w 0x2e002852701f2 0x8624b8efd0921 0x34c0b5803f0051 0x13744ed84110042)) (q (w 0x201c42380b70eca 0x14406b88131012 0x7c1cd80c70cfa 0x149c07c8957129e) (w 0x243c00588690636 0x35a010c0d1000a 0x844ac837901da 0x3e414e800b10d2))) (q (q (w 0x7c0028527121e 0x1606889570196 0x1407782db003d 0x264a002c0d1121e) (w 0x1ec0a0810f1a56 0x2e0e480eb05ba 0x8600f80bb0009 0x35c7078571005d)) (q (w 0x265c0758099143e 0x72c00f80050056 0x1401588550536 0x32c010800b003e) (w 0x34401280050056 0xb441324029803e 0x74c69681eb0036 0x94002802b0196)))) (q (q (q (w 0x215201fc01f01a2 0xa4010803f0016 0xac06580d1004a 0x3c5a005c01f000a) (w 0x1b840428e4f0192 0xfe39780468053 0x19f4409878b1096 0x7c16d800f063a)) (q (w 0x2b2023c0210016 0x223420b825f039a 0x2ce45b3813f189a 0x25dc26f868905ce) (w 0x11c23b80290a6e 0x21b40c889710396 0x26f4409878b001e 0x19f440389db1012))) (q (q (w 0x8416d831d0056 0x11e005801f000a 0x195433180c10519 0x3b2c248801b080e) (w 0x1564f580eb076e 0x1e2c16d831d007d 0x2c00f867d1026 0x6c146403f8042)) (q (w 0x212c00dcd2d00f6 0xb6c0658055007e 0x11c42083450042 0x7c33e88130f16) (w 0x2c023805d0016 0xa426385248017 0x11c40a486771a76 0x5fc48d89150a82))))) (q (q (q (q (w 0xaac49980990a9e 0x34415c81eb09ba 0x149c33e88090f9e 0x27ac1d280eb1bd2) (w 0x2c01080cb123e 0x218c00f80050056 0x31c06b400b8016 0xa40a0802f022a)) (q (w 0x215406981cf00f6 0x265c028856f08e2 0x204c3b2891f03a6 0x2c002802b0cfa) (w 0xfe01080cb003e 0x59c2aa8c5b04bd 0x2d9c09f84db005a 0x276c409878b0702))) (q (q (w 0xca400f867d100e 0x34c280811a805b 0x192434383070d9e 0x1be403087e505d6) (w 0xd241a283530526 0x11ac07b8d6901da 0x39c40987650dc2 0x82c339802b137a)) (q (w 0x8426e82b9005a 0x2024005803f0652 0x32c00f80050cfa 0xfc19484dd0122) (w 0x2c00f867d1012 0x10c06a8c2a805b 0x15bc4148049195e 0x1d1c18d829d15ea)))) (q (w 0x20243e788130eca 0x7c33e880f0fee 0xac0e9891f03d6 0xb4005801f000a) (w 0xb 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2040039),(1,1835104),(2,8322351157),(3,14362280022),(4,1044961571749560453),(5,6979756060),(6,42374030966153729269544127122904227892),(7,229),(8,1040432129907859521),(9,1679412),(10,1843415),(11,4686036006804967432286),(12,255041944627720937812699381791),(13,1013410532009582620),(15,983093),(16,15033237557),(18,963856090486743068),(19,14161658060),(20,1148550411231821984),(21,16979533911),(22,7517044789),(23,1143983582907146327),(24,34438037446716868395534870101340929127044792811551),(25,963856090553565245),(26,1148545463832141990),(27,2576145825548438628967521251156000),(28,4686017990757190213687),(29,16912449588),(30,5866771763054439981108),(32,282116494062754068381933173276088068899500069373706270),(37,1121531563319525472),(38,100064014549046),(39,65139433208093728730550049936216014894),(41,9408956502805039865976),(43,127557309071495),(44,8194885855196079517292227725672480),(45,631421964071222995438592589983),(47,126452293746774),(48,1148550411231813822),(49,139104932987105),(50,1148544912465322129),(53,86869875015710),(54,38388006850631809420746781),(56,8456421440),(57,8456593494),(58,2089175),(59,963870384137904182),(60,1035896090862026780),(62,38388006963242141405863989),(63,139654150996065),(64,125352782102614),(67,131949851967574),(68,8560302679977849061511),(69,10920981455023158779940),(70,628949710179360359769969442876),(73,14429438048),(74,2150175606465101724096830399414301),(75,85770363387932),(76,123705729720468),(77,5172611198900157805622016743637044),(78,7637744768021773295752),(80,1393940870750453483152542626525872306040176669),(81,1491011),(82,36574175475913290428948497),(83,1220660),(84,940942028867070225683328049229),(85,8892344039765758165022),(87,515044718053547153251739172996),(88,963838497495187542),(89,6510272565),(90,9076843046387410665607),(92,1720372),(94,97318322962575),(95,123315119551120690450546719),(98,139104395993247),(101,1490997),(102,76473450434696399421382742),(103,1148541615004664012),(104,1761333),(108,1761332),(109,126041880452186579355344956),(110,139102583201892),(111,9150305718973622272120),(112,968361341596360756),(113,8892253978219175354504),(114,90719642501172),(116,15100797085),(118,36573843258872980180295709),(120,6711590965),(121,6936777500419930759220),(122,1679517),(123,10604019742),(126,14647012062339440762884),(134,1302679),(136,17114521757),(137,63145551169535893126617946154640982032),(144,846774597487591476),(147,1085487370991141009),(149,33854018585804027250221100),(150,4464580475936777166865),(151,128452980529036716476596272),(153,12684795956),(154,1499188),(155,126035977494082992298827836),(159,115464222261430136812830767),(161,842263300809064500),(164,132506252460192),(166,13873091080593507033189),(169,139100905775156),(171,1148557008301301812),(173,4464580496830585421879),(176,38387896287282400837746743),(177,13577366650333441073200),(180,38387896246749454301323311),(181,1220742),(185,14094467124),(186,139100905914420),(187,14094147636),(188,1117018058625130583),(189,7932820613957216796818),(190,1148557009375043636),(197,38387453524891682856165414),(199,14161166473),(202,86321730322577),(205,172884214037719771400932070998304895778876),(210,77077913128300693647663156),(214,103372049520256995595837462),(215,140754468184116),(216,9408979020803646677044),(223,14130674391454189142071),(233,16912449636),(234,15237582609869884022815),(235,13208413748962577801223),(236,725165855293734942),(237,38085258954455229361668140),(246,38388006895679900658098193),(249,8228180198765087563912),(251,125355869642884),(252,17047003262),(255,4611978784842451255318),(260,12214632502),(261,17046683748),(263,41875570517268914859072911528030552231),(264,41875570517268914969843450162462687414),(268,106389051217826614836723729),(269,33854018585813373099032620),(275,1139542662422175796),(276,519972560624358358756936039308879915761708),(277,1148557009308385505),(278,12483674284),(279,1148557009375469716),(280,105015575683230),(281,113945944534685604750417968),(283,1212550),(284,132503634845841),(285,123707272642614),(289,13825638464),(296,132504440307857),(297,314470925970268387323190632479),(298,1794100),(300,14020097521898996146268),(302,1302685),(304,846774596413063205),(305,2039860),(307,37783101313557161721462813),(308,10738720916),(313,792356583856684792104324964381),(315,114859759342613973703311405),(316,9445881516149313994911),(319,13577366650333441073217),(321,11806488217657465561105),(323,11843381700307326525471),(328,15101280465),(330,15089999660526313381934),(332,1000352269977598010409147957277),(339,10671546500),(346,34156213156239383447969869),(348,819264),(350,16710942784),(353,1080981566434181217),(355,68177841807424),(359,3514721),(361,2535581007851997329148947311476765),(364,140204713058509),(375,279807093712908628154850344992),(376,63140905975320217622819762066220875804),(378,4686036011203349512252),(384,8892109854235006476424),(386,34155954825241364089200671),(406,123709487833233),(412,4464580493529634553873),(414,106389641527148872808505361),(435,140202430685341),(441,720662262109601938),(446,1080932088410931287),(448,38388007003777839204311069),(461,67),(479,1468220762757849094),(491,544994935452770372),(509,4686035992508765560849),(512,14020088513049668362285),(514,1711436585125773371),(515,9798992004),(520,1139536064412590180),(555,138555176222816),(560,4612140932571649646624),(565,140203907621023),(574,1044962121102794887),(580,13577312604388730871825),(586,314474553079768606944965091376),(597,122060220711062),(622,1878058225996628021),(682,1441187617906622493),(690,37782916774043986040168465),(699,7646782895130054720405976321114141),(732,14905446623357811671084),(756,1135037413527748780),(765,10537312308),(776,9408965512752537133215),(783,33854018585804027250196524),(796,1697913691145871398),(812,3984960646211910893604),(816,96723437479030160015982640),(832,4686036011203483729982),(844,1720477),(855,123708950970527),(862,1441220604597608465),(873,14093884498192089202719),(891,1860020734655873062),(893,1823994134176776196),(897,1769972931565568044),(904,1013431975907934236),(906,3350793),(913,139647976980532),(914,3350807),(923,3514655),(926,1097860),(931,3547433),(932,37176867309135595300978710),(934,1783483730447679532),(936,1819512527466643500),(946,3547445),(952,3547447),(959,11806479219254303629329),(965,3547457),(966,3318087),(967,1441187619047464977),(968,3318097),(969,3318105),(982,3383639),(985,3514711),(999,3416421),(1006,3481959),(1019,3481969),(1025,38387859353240412604334111),(1032,1441187619047448593),(1034,4464580475937112850464),(1053,132506655137927),(1056,11806479219254303899701),(1096,123705862897680),(1101,77078319244940828349309135),(1111,4612235510912603635741),(1117,14130777965446639697951),(1120,309517653216830649460676886550),(1126,126459139006569),(1176,11437373174605322534943),(1186,140204713017569),(1234,123159664599104),(1235,1008923976489967670),(1238,14093884498192089145375),(1244,3383607),(1246,3416445),(1251,1153061708313116883),(1255,2056340),(1261,3383679),(1262,314474552489432276284576596023),(1287,14093884496543291547703),(1292,1679508),(1300,136349442048052),(1302,262470492037476332793191841836),(1316,72544293960492768682025108),(1319,132506654990502),(1327,3383655),(1348,16710549556),(1349,11437553318590417354790),(1375,1396163717401862163),(1379,127008694263967),(1380,15237582613718174720022),(1383,8855464076159572877366),(1387,5192928284126082183797983338430668),(1406,1720444882952634419),(1407,11437373174605322436639),(1409,127557308047429),(1416,846764701547470995),(1427,19647332212727234408218646),(1443,38387859353256356462649382),(1448,279807698323500495343442067494),(1450,38388006967746293204910118),(1459,4686036011203080978492),(1471,131956697145449),(1473,1153045214563803169),(1478,963870386419851397),(1484,8781650092015765151889),(1490,4464580475937247166496),(1491,14093884498192089227295),(1492,9297978754048064987190),(1500,38387859353240413409640479),(1505,36573843258876828940754973),(1507,8855464076159304409142),(1511,1396163716931960851),(1522,1144031963700273247),(1523,1720444883154198590),(1525,139104060145843),(1528,1441214007528095776),(1531,13577312604388730732609),(1532,136354743591017),(1533,25233924209),(1535,1441221704109383712),(1537,13208337187768711561271),(1538,13208337187768912887863),(1553,1711436584052023325),(1555,307042983687519092713074475052),(1559,3763487110841554223108),(1563,113945944440104512735682615),(1565,2576128491667288936085707345477676),(1568,13208337187768711176199),(1573,13134568226422474448964),(1580,14020088513049668231213),(1581,11806488233050628382752),(1585,113945944440104513876533303),(1593,13134550210374361710597),(1604,1612345298226110519),(1609,1117025213370474616),(1616,1004420928095117376),(1624,127008492937366),(1630,31132238211059700178616342),(1632,10920940922625841299492),(1634,14056927951404959326309),(1647,309519165997544756919495245870),(1653,140752589545631),(1677,10921017483819506597896),(1682,38387859353261305942777911),(1693,1108018014988288207),(1716,37783396443433098956496925),(1721,13134550211474074664996),(1725,87421241950353),(1737,14093884498192558989367),(1749,1080994217999245484),(1750,11806353092075787255839),(1753,1761485),(1770,2023572),(1776,140753663434897),(1777,38387859353240412604325917),(1790,1441214007528112188),(1791,140752589135967),(1794,4686036011203080994878),(1796,11806479219254303899693),(1803,14093884496544566591535),(1822,108203030288100962167349295),(1824,13577312604388730724400),(1829,1144001726661034110),(1835,11806425167262682431505),(1848,1029997548557217048855180664870),(1862,79792683055667943508590596),(1867,9445872513900076630225),(1874,1657391190910001217),(1893,1286291),(1903,1794196),(1911,507587455961990950708201242668),(1931,14631420108)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2742718 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x4fc119834b05a5 0x276c1cd838116ce 0x1e2c4208329100e 0xa7400f867d1026) (w 0x143c008805a807f 0x69c07b803f0416 0xa745f8834501da 0x185c3c580cb1082)) (q (w 0xb4409802109ba 0x202400580050652 0x137415c801f0cfa 0x19f440480050652) (w 0xa2002c00b003e 0x372005c1cf08ee 0x7c002858f01a2 0x142c780f08043))) (q (q (w 0xb60598029803e 0xae201fc6e115ad 0x286401f820b00fa 0x233441d847102d6) (w 0x16442be800f16fe 0x163c01081d30b12 0xb4001801f000a 0x212c00d886c8087)) (q (w 0xfc10583fb00da 0x440b580f71432 0x2dfc466883b08e2 0x82415c831d001e) (w 0xa401680030086 0x163c2be802103a6 0x364002c01f000a 0x6e00282628023)))) (q (q (q (w 0x7e00281530d65 0x54c0bb86630241 0x7a010c0050bf6 0x7e00285fb139e) (w 0x982014c0050079 0x7f4545821f055a 0xc2c188812b0c3e 0x1d1c4de819b04ee)) (q (w 0x2024631878b0ee2 0x1a0433e85af1026 0xd4434482dd0146 0x38c093402d800a) (w 0xa4203806f0136 0x29c0d2800d054e 0x360028367037a 0xd3c70480311bf9))) (q (q (w 0x204c3c582dd0146 0xb840fe85b88063 0x544a9403d85ca 0x316c1148d92807f) (w 0x2e2021c68917fe 0x1409a4047800a 0x14666f8bf68093 0x5ea02ac5891981)) (q (w 0x45c2fd81d901c2 0x1c943cd405b800a 0xadc62083bf0216 0x2a2c17285f70ac6) (w 0x1dc41018039186e 0x201c1a88a5f1026 0x1e0432486f68073 0x6e419188af071a))))) (q (q (q (q (w 0x1b6002812080bb 0x4ca037c0050bf5 0x140a9407d800a 0x21600281568107) (w 0x2a22048c0051451 0x140b9409b800a 0x2ce0028174815b 0x6ba05bc00502f9)) (q (w 0x140d840b9800a 0x30600287228177 0x29a061c005044d 0x1401d40a7800a) (w 0x31e00280e48077 0x952009c0050025 0x140a140c9800a 0x1600280f28197))) (q (q (w 0x86a068c8bb0da5 0x381434083110642 0xab403640d38336 0x35e22b899a81ab) (w 0x7f470b86491515 0x3664ed89b906a2 0x37614b828f0ea1 0x3861a781ab071d)) (q (w 0x1c4a683d71295 0x18bc31983a5016a 0x195432f84810b7a 0x124400f8497018e) (w 0x3c03780b90042 0x2d669d8f16803f 0x3c4a5858f1c09 0x11f400e873c818f)))) (q (q (q (w 0x1d344a680fd0b3a 0xa2c10184751592 0x211c403831f061e 0x19f45dc8803168e) (w 0x6cc1a8858f025a 0x94007894f1296 0xd44063803b003e 0x1c4a9888917ca)) (q (w 0x1adc00888f7121e 0xa9a00ec0030146 0x11d46bd83ed075e 0x7e053807b0b3a) (w 0x1e2c4a68283108e 0x163c33e88130072 0x1c4a589530306 0xe600888f7001e))) (q (q (w 0xee42c7815b1229 0x45c65084ab1962 0x23c448e890f1b66 0x7400780391226) (w 0x9a200ec0490006 0x22240e18039814e 0x1e2c72b884704a6 0x252c2c5867d1026)) (q (w 0x23dc4aa800f06a2 0x76001801d0022 0x12400e8011121d 0x80c0c5401d8036) (w 0x38e0078178818f 0xea072c9a51239 0x6fc57e40e78056 0xd441728a8b0942)))))) (q (q (q (q (q (w 0x6e429840eb8406 0x309c43a84d7081e 0x312c0f181e70042 0x214c12883a51ae6) (w 0x300c1418be70772 0x1f7416787811066 0x1db43b789b90ee2 0x39c42fb87cf01d6)) (q (w 0x80c2a18583018e 0xac4ca897309ce 0x2d2010c00f06a2 0x125c32f84830752) (w 0x25fc05acdd5008e 0xac04889950042 0x1244824021803a 0xac48e802101d7))) (q (q (w 0x8600e839b0076 0x25fa076c2c71239 0xb940fd8203149e 0x1ec3b8814101f6) (w 0xd4442988330392 0x3ac27381ed1b26 0x24476f80f51e2e 0xc8c4ee80ea81df)) (q (w 0x2654077887509b2 0x1264072801d096a 0x8600d8021003a 0x2652072c0771209) (w 0x6e401b40ef86fa 0xac05c858d10ea 0x139c076803b01c6 0x8430b86ef003a)))) (q (q (q (w 0x10444ba40f18d6e 0x22079c00f12e6 0x12407240f78b52 0x3c600e849901e2) (w 0x4ba075c4b501d5 0xa7401b882f0a5e 0x139c25a891d1b26 0x74071800f17f2)) (q (w 0x74075802101e2 0x5400ec0030036 0xde007894b0043 0x1954358807d0921) (w 0x1264079804b0ca2 0x149c4ba86e7006e 0x12e0078971003a 0x3c5a03ec5891a49))) (q (q (w 0x3440fd8a4f0026 0x71401c40d18192 0x25ac068888d0073 0x244c4b8835100fa) (w 0x3c0258037003a 0xdc02488fa806f 0x6c4b94037801e 0x33201bc00f006e)) (q (w 0x444a9404b802a 0x1604054404b8096 0x2fc14a82f080fb 0x742938d6909ea) (w 0x26f434085af1c0a 0x21a2054c67d1012 0x2a402040bf802a 0x80c0b4807d1516))))) (q (q (q (q (w 0x1a0421885af0736 0x204c3b883511c0a 0x20244de84010f9e 0xdc344858f0cfa) (w 0x78c03780d48083 0x7f410f80bf1516 0x34c1c3830b0646 0x100402080430336)) (q (w 0x1dc43a389bd13b6 0x202440385af0f16 0x163c33e86811026 0xd44025803b0d12) (w 0xdc1cd801d05ba 0x10e00888f68083 0x1a020c0410092 0x243a020c0410042))) (q (q (w 0x8da020c0410042 0x2e9c03b404b82d6 0x10203bc4991102 0x13dc016407d81ce) (w 0x19f440389db1b26 0xb602080370b1e 0x1dc054c0390039 0x201c4ed80a7005a)) (q (w 0xdc020858f0cfa 0x220a05fc07d0092 0x7447889ad0072 0x163c33e880713b6) (w 0x2fc03e8041006e 0x96c0fb40378092 0x1bc0c0800500da 0xa1c482407d801e)))) (q (q (q (w 0x214c02483570f1e 0x1b9c0628de1112a 0x12e205fc91d003a 0x1dc413b803d0f26) (w 0x41c41987811032 0x742938ba703aa 0xf61a886890082 0x262401e80a91129)) (q (w 0x247402080bf0076 0x12401b8905006e 0xb407740378036 0xdc0208995014e) (w 0xb40248902805b 0x6c01b891b006e 0x162c14e8de2805b 0x30c4a5800710d2))) (q (q (w 0xb430b801d002a 0x8ec00e4037801e 0xb42f680c6807b 0xde01b803a8083) (w 0x2a601b80111111 0xdcc5f58005054d 0x20c0378b111492 0x10403c8ac710d2)) (q (w 0x7429381c517f2 0xec007802d0c2e 0x16c43040058152 0x2a401b800511ee) (w 0xcb4052884c800b 0xb400e8ac712fe 0x1a3c2f98eee806f 0x140c50786bf1e2e))))))) (q (q (q (q (q (q (w 0x7429b86af09be 0x211c2398351005a 0x1984408831f061e 0x201c3c589db01b2) (w 0x253c003867d1026 0x2fe414e8041006e 0xe6c01686b7038a 0x741a880050152)) (q (w 0xca002c043001e 0x162c0468e051bfe 0x844a580070b7e 0x1434f86eb06a2) (w 0x7435b802d0c2e 0x16024803d001e 0x3c47d804112d5 0x1600d80048043))) (q (q (w 0x740028015121d 0x1f43318698800b 0xf60738004806f 0xe3c1888b8300a1) (w 0x13c43c587f71bfa 0x203c11985f509be 0xa743408e051026 0x741a8859117f6)) (q (w 0xb430b86eb000a 0x1adc33d803d0d3e 0x1bc04c80768083 0xbd44038ba913b6) (w 0x1045e38acf0cfa 0x185c002801d0146 0x3c01e869f005a 0x3c48980418092)))) (q (q (q (w 0x218c07488828087 0x245c4788577135a 0x276c0518005003a 0x10c016803d100e) (w 0x124020802d17f6 0xb42c38020807b 0xf44b9800112d6 0x1e040704021801e)) (q (w 0xe443a889503aa 0x1430b89050186 0xb414e801d007a 0x72c01b4039801e) (w 0x1254185832310ea 0x149c482803901ae 0xa7400e8021007a 0x2472010c01b005a))) (q (q (w 0x7429380d700c6 0x8401e802d0c2e 0xf4010891c803b 0x316415a8c3a806f) (w 0x33145aa835b04b2 0x5c0b0854302d2 0x16342df85ed0406 0x144898917057a)) (q (w 0x7434480210146 0x23c40078037005a 0x9a002c0490042 0x24402384970752) (w 0x7604f80ae802f 0x9e478b85150175 0x8616c86d9016e 0x1242013c005009d))))) (q (q (q (q (w 0xc84460402d82d6 0x1c0c01340378b96 0xc8c3a488ae804f 0xf618b84048073) (w 0x144b4807f1331 0x6c03a80f28083 0x4407789528087 0xefa023c0b90db2)) (q (w 0x32243c682e503ae 0x297c02c834f180a 0x18e4444878b0ee2 0x840dc8813100e) (w 0x254c4a78097029a 0x160c2b0807112aa 0x2ba027c0050406 0xac00b845b035a))) (q (q (w 0x214c0c9808f00f6 0xa2414d87370f66 0x41c2748cbd0ede 0x6e444a834f15fe) (w 0x21d405b802105b2 0x13c01580ef01da 0xec03a80030406 0x13e05380b48043)) (q (w 0x25fa028c953129a 0x14401580ef009e 0xec02380750042 0x1d407280410086) (w 0x202010c0410036 0x140078973096a 0xd341a380268087 0x3ec0ca8846804f)))) (q (q (q (w 0x18e401382e50672 0x163c4a785430406 0x201c52f88130ee2 0x11e1e2820e804f) (w 0x9c02f859d0421 0x3c5c213845b0c0e 0x163c33e8edf01ea 0x1bc34f807112aa)) (q (w 0x9e002800f0222 0x9a2027c0690df5 0x2c9c1a78895037a 0x14614d820300de) (w 0x22540de802901bd 0xa603780fb020e 0x72028c1bb00a1 0x7dc065822d0472))) (q (q (w 0x341808141171a 0x14442981c900f6 0x3d46498f170052 0x1bc25a891d1dbe) (w 0x3c02180270222 0x3c5c0238034801b 0x3d4300859d1926 0x3425a897f1dbe)) (q (w 0x1bc021869f004e 0xb0c4ca400d801e 0x17a006c111001a 0x1a2c00f80a11912) (w 0x1aac35488470b92 0x15541a6829b1112 0x2f0c3c589bd14be 0x6e426c8ba5102a)))))) (q (q (q (q (q (w 0xcc4098809100e 0x21c039867d012e 0x7600280750b1e 0x255424080530059) (w 0x10c1cd801d132a 0x1403880410006 0x9e0868d7a803b 0xb61a681fd00b9)) (q (w 0x1a2c51684e50431 0xb3c2e48c230d52 0x1e0c3c48565137a 0x118419186bd0536) (w 0xe201ac4d90372 0xe60dc834f020e 0x214c01c80271129 0x247443a802d006a))) (q (q (w 0xe6c05384b51312 0x3400e80030086 0x3600180410042 0x344828075134d) (w 0xd3c00c400d8082 0x12400d800c8033 0x215c11c81f2801b 0x32c096818f0292)) (q (w 0x2ac76586990396 0x3240098f171242 0x26742c780491212 0x3c00289770036) (w 0x27431a8008803b 0x33ac03d801f1c96 0x226444888571af6 0x21e41918bc30d7a)))) (q (q (q (w 0x19f4409878b003a 0x24244ce802f0b1e 0x6c4908f1712b2 0x4c06480150092) (w 0x25dc0fc89990182 0x760078005001a 0x4c14880cf0a6d 0x222200fc1cb0192)) (q (w 0x21a4235858f1786 0xfc03880810066 0x3429388f70162 0x86002800f00ea) (w 0xf6431f80bd088d 0x271c11880ad0bd2 0x11ac03086071136 0x142c14886e10016))) (q (q (w 0x3c06480131e2e 0x19407b82a68017 0x1af4428807b1af6 0x2f0c40988930f16) (w 0x2dfc439867d0646 0xec005891b1206 0x4c78b80210056 0x3400f80c9014e)) (q (w 0x3c00e80750cf6 0x8bc00540218092 0x6c4ca8049014e 0x2e00e800d0042) (w 0x2562006c0051241 0x760028011096a 0x74010c01b1339 0x16200ec00512d2))))) (q (q (q (q (w 0x1e6c3c687151d1a 0x32240118045077e 0x15431c8d1b180a 0x1dc43c580730406) (w 0x201c52f88130e8e 0x3c00280810cfa 0x12242de86b2805b 0x211a01fc6950073)) (q (w 0x2054185803f004e 0xec12e80250372 0x1d40538591053a 0x211c0328f16804b) (w 0xcc244836701ea 0x17c01280db0b7e 0x1fdc6d6806b005a 0x2024407878b0eca))) (q (q (w 0x134040867d1026 0x1403a8591053a 0x241534025801e 0xc25a8024804f) (w 0x62012c01d0016 0x8c02740198366 0xa645e7808b0446 0xa743c587710e8e)) (q (w 0xd1c04a40238406 0x12842e1833d197a 0x301471e8489093a 0x8c3e587df0ffa) (w 0x8e0dc8543053a 0x29c03d80271af5 0x9c0118852804f 0x6444a825d10ea)))) (q (q (q (w 0xa7430b897f0b52 0x109c4b9898917f2 0x31ca011c00f002e 0x129c0568c2f074a) (w 0x15ec325864d0cbe 0x7ec1008931157e 0x2c9c4dc87ad0f9e 0x36b41a787810f06)) (q (w 0x15840d9810709d2 0x1e1c3fb8038805b 0x1b5405983451cae 0x19428e861110a6) (w 0xf14305802d112a 0x5c21380230cde 0x25cc5fc829d0d2a 0xab41714017801e))) (q (q (w 0xc2c014877100da 0x122417788750ffa 0x214c22981bb006a 0x22542f881e3004e) (w 0x80c00c8b510cb2 0x185c4bf85a90a86 0x26245fc80a7053a 0x6600789730b7e)) (q (w 0x7f413f8e4103b5 0x1e1c01b8b270fee 0x41c6d6834f03fe 0x142df829d0366) (w 0xa612e88948047 0x21d426c81b904cd 0x642b080230052 0x25cc00b803b0b7e)))))))) (q (q (q (q (q (w 0x3c003800317f2 0x26c48240038036 0x9400880a30006 0x25aa001c01d0016) (w 0x2fe42c685870002 0x1240014001801e 0x1bac67588988007 0xbc01580311e2e)) (q (w 0x256433e80c90026 0x185c4c880491212 0x24c33d800b0002 0x4600280030a4e) (w 0x21474b8dab00ad 0x1b6c4a2804b0d2a 0xcc09b4017801e 0x404080a7003e))) (q (q (w 0x1cf200cc005001e 0x346c03380090112 0x185c2b085a9053a 0x2fec40987470cf6) (w 0x2600780c90026 0x2447d8ba9026d 0x5c00080a7003e 0x185c33d85610b52)) (q (w 0xec0078bfb1012 0x185c2b085a9002e 0x44024800f0cf6 0xc29380930016) (w 0x3c1154009800a 0x22345cc884a802f 0xc41e2860b0efe 0x447d896b10da)))) (q (q (q (w 0x1400788130f16 0xc8c0188710803b 0x142c00e80db1752 0x4c00f82911e2e) (w 0x204c3b280010192 0x1fdc75280051012 0x2fec404880f0032 0x12430b80170076)) (q (w 0xc29380930016 0x2600280110012 0xea008c0050041 0x9ca00bc00f0456) (w 0x4dc44a8783004e 0x16a44828323060a 0x7c024897310ea 0x430b80a70036))) (q (q (w 0x5c0078561002a 0x2400a80070022 0x1e00586170006 0x6ac42980651129) (w 0x4dc3c18bf10efe 0x21d44bf8f170646 0x6c009801f12e6 0x3c00080a70192)) (q (w 0x240088017000e 0xe001800b0c2e 0x247400680751349 0x7c00640078006) (w 0x30142d48b028013 0x297c30b856107ae 0x3c000867d100e 0x1e44089861c8023))))) (q (q (q (w 0xa3c14f80dd03b6 0x4e00285bf0002 0x87c16f81e301a9 0x58c0ed81fd04de) (w 0xcac21380110026 0x36c12182910616 0x149c48b80a70192 0x204c3b287470ee2)) (q (w 0xf440787f70f9e 0x20244de800910c6 0x16fc00080070cfa 0xac01d89130016) (w 0x24740068075121e 0x600780050006 0x4001804911e1 0x36))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h20 h28 h44 h58 h59 h64 h76 h92 h96 h100 h106 h110 h122
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2742718 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3835,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u20 Z944 20),(R u101 Z1896 101),Z2837⟩,⟨⟨(R Z270 u5 5),Z3965,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1169 85),(R u121 (R u106 Z2093 106) 121),(R u92 Z3087 92)⟩,⟨⟨Z528,Z4060,Z528,Z528⟩,(R u85 Z1481 85),Z2411,Z3328⟩,⟨⟨(R Z723 u110 110),Z4152,(R Z723 u110 110),(R Z723 u110 110)⟩,Z1608,Z2649,Z3614⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3877,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R u20 Z1013 20) u28 28),(R u101 Z1938 101),(R Z2883 u64 64)⟩,⟨⟨Z343,Z3986,Z343,Z343⟩,Z1202,(R u44 Z2179 44),Z3167⟩,⟨⟨Z551,(R Z4078 u96 96),Z551,Z551⟩,Z1515,Z2430,Z3427⟩,⟨Z773,(R u101 (R u65 Z1703 65) 101),Z2684,Z3665⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3903 u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1076,(R u101 Z1998 101),Z2910⟩,⟨⟨Z429,Z4007,Z429,Z429⟩,(R u121 Z1277 121),Z2299,Z3239⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4099,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,(R Z1548 u96 96),Z2488,Z3509⟩,⟨Z807,(R Z1788 u36 36),Z2765,Z3742⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3945,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1111 85),Z2046,(R u121 Z2943 121)⟩,⟨⟨Z491,Z4042,Z491,Z491⟩,(R (R Z1364 u28 28) u59 59),Z2383,Z3298⟩,⟨⟨Z672,Z4136,Z672,Z672⟩,Z1571,Z2594,Z3568⟩,⟨(R u85 (R u65 Z875 65) 85),(R u100 Z1857 100),Z2797,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3859,(R u65 Z19 65),(R u65 Z19 65)⟩,Z956,Z1905,Z2841⟩,⟨⟨Z291,Z3971,Z291,Z291⟩,Z1182,(R u121 Z2106 121),(R u57 Z3106 57)⟩,⟨⟨Z532,Z4064,Z532,Z532⟩,Z1496,Z2415,Z3335⟩,⟨⟨Z737,Z4156,Z737,Z737⟩,(R Z1627 u28 28),(R u20 Z2656 20),Z3618⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1049 21),(R u37 Z1959 37),Z2887⟩,⟨⟨Z385,Z3990,Z385,Z385⟩,(R (R Z1229 u84 84) u96 96),(R Z2217 u108 108),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z557,Z4086,Z557,Z557⟩,Z1519,Z2439,Z3447⟩,⟨Z779,(R u106 (R u100 Z1749 100) 106),(R Z2695 u84 84),Z3694⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3909,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1081 21),Z2011,(R u57 Z2925 57)⟩,⟨⟨(R u65 Z441 65),Z4011,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1310 u28 28) u58 58),(R u101 Z2320 101),Z3257⟩,⟨⟨Z622,Z4124,Z622,Z622⟩,Z1556,Z2541,Z3517⟩,⟨(R u76 Z814 76),(R u100 Z1799 100),Z2770,Z3763⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3951,(R u20 Z147 20),(R u20 Z147 20)⟩,(R u21 Z1133 21),(R u100 Z2050 100),(R u121 Z3027 121)⟩,⟨⟨(R u76 Z497 76),Z4046,(R u76 Z497 76),(R u76 Z497 76)⟩,Z1393,Z2389,Z3307⟩,⟨⟨Z686,Z4140,Z686,Z686⟩,Z1591,(R Z2618 u59 59),Z3574⟩,⟨(R u20 Z897 20),(R (R u100 Z1868 100) u108 108),Z2804,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3863,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z983 u84 84),(R u37 Z1909 37),Z2852⟩,⟨⟨Z318,Z3976,Z318,Z318⟩,Z1191,(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),(R u57 Z3118 57)⟩,⟨⟨(R u76 Z542 76),(R Z4070 u96 96),(R u76 Z542 76),(R u76 Z542 76)⟩,Z1504,Z2420,Z3351⟩,⟨⟨Z748,Z4160,Z748,Z748⟩,(R (R Z1632 u28 28) u64 64),(R u20 Z2665 20),Z3635⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3885,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1062 85),(R u37 Z1972 37),Z2898⟩,⟨⟨Z403,Z3998,Z403,Z403⟩,(R u57 Z1242 57),(R Z2221 u108 108),(R (R Z3207 u110 110) u122 122)⟩,⟨⟨(R u76 Z593 76),Z4090,(R u76 Z593 76),(R u76 Z593 76)⟩,Z1532,(R Z2459 u64 64),Z3458⟩,⟨Z786,(R u100 Z1754 100),(R u37 (R u21 Z2719 21) 37),Z3719⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3914,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1103 85),Z2026,(R u121 Z2935 121)⟩,⟨⟨Z455,Z4015,Z455,Z455⟩,(R (R Z1314 u28 28) u58 58),Z2333,Z3261⟩,⟨⟨Z647,Z4128,Z647,Z647⟩,Z1560,(R Z2567 u58 58),Z3524⟩,⟨Z830,Z1810,Z2778,Z3778⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3956,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u21 Z1145 21),(R u100 Z2054 100),(R u121 Z3037 121)⟩,⟨⟨(R u106 (R u76 Z501 76) 106),(R Z4050 u96 96),(R u106 (R u76 Z501 76) 106),(R u106 (R u76 Z501 76) 106)⟩,(R (R u92 (R Z1442 u84 84) 92) u96 96),Z2394,Z3317⟩,⟨⟨Z695,Z4144,Z695,Z695⟩,Z1597,Z2641,Z3579⟩,⟨Z903,(R u37 Z1878 37),Z2813,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3873,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u20 Z992 20),(R u101 Z1932 101),Z2863⟩,⟨⟨Z333,Z3980,Z333,Z333⟩,Z1197,Z2170,(R u121 Z3138 121)⟩,⟨⟨(R u76 Z546 76),(R Z4074 u96 96),(R u76 Z546 76),(R u76 Z546 76)⟩,Z1511,Z2426,Z3385⟩,⟨⟨Z768,Z4164,Z768,Z768⟩,(R u37 (R u1 Z1677 1) 37),(R u100 Z2676 100),Z3649⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3898,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1068 85),(R u101 Z1987 101),Z2906⟩,⟨⟨(R u1 Z408 1),Z4002,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u121 Z1265 121),(R u44 (R (R (R Z2249 u12 12) u36 36) u42 42) 44),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u76 Z602 76),Z4095,(R u76 Z602 76),(R u76 Z602 76)⟩,Z1544,(R (R Z2484 u108 108) u110 110),Z3467⟩,⟨Z793,Z1765,(R u101 (R u85 Z2745 85) 101),Z3727⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3940,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1107 85),(R u100 Z2042 100),(R u121 Z2939 121)⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4036,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,Z1331,Z2345,Z3292⟩,⟨⟨(R Z666 u69 69),Z4132,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1565,(R Z2589 u122 122),Z3545⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1847 100),Z2793,Z3786⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3960,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,(R u85 Z1158 85),Z2061,(R u121 Z3041 121)⟩,⟨⟨(R u106 Z505 106),Z4056,(R u106 Z505 106),(R u106 Z505 106)⟩,(R u21 Z1467 21),Z2400,Z3323⟩,⟨⟨Z709,Z4148,Z709,Z709⟩,(R Z1601 u96 96),Z2645,Z3598⟩,⟨(R Z933 u84 84),(R u101 Z1891 101),Z2824,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3841,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u20 Z945 20),(R u101 Z1898 101),Z2838⟩,⟨⟨Z284,(R Z3966 u96 96),Z284,Z284⟩,(R u85 Z1170 85),(R u121 (R u106 Z2096 106) 121),(R u92 Z3096 92)⟩,⟨⟨Z529,Z4061,Z529,Z529⟩,(R u85 Z1487 85),Z2412,Z3330⟩,⟨⟨Z724,Z4153,Z724,Z724⟩,Z1609,(R u20 Z2651 20),Z3615⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3878,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R u20 Z1014 20) u28 28),(R u101 Z1941 101),(R Z2884 u64 64)⟩,⟨⟨Z344,(R Z3987 u96 96),Z344,Z344⟩,Z1206,Z2185,Z3178⟩,⟨⟨Z554,Z4083,Z554,Z554⟩,Z1516,Z2432,Z3428⟩,⟨Z775,(R u101 (R u65 Z1704 65) 101),(R u100 Z2685 100),Z3668⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3904,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1077 21),(R u101 Z1999 101),Z2911⟩,⟨⟨(R u65 Z434 65),Z4008,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1282,(R u101 Z2313 101),Z3245⟩,⟨⟨Z618,Z4100,Z618,Z618⟩,(R Z1550 u96 96),(R u57 Z2490 57),Z3510⟩,⟨(R u76 Z808 76),(R u100 Z1796 100),Z2766,Z3756⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3946 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1112 85),Z2047,(R u121 Z2944 121)⟩,⟨⟨(R u106 Z492 106),Z4043,(R u106 Z492 106),(R u106 Z492 106)⟩,(R (R Z1365 u28 28) u59 59),Z2385,Z3301⟩,⟨⟨Z675,Z4137,Z675,Z675⟩,Z1572,Z2606,Z3569⟩,⟨Z883,(R (R u100 Z1865 100) u108 108),Z2798,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3860,(R u65 Z21 65),(R u65 Z21 65)⟩,Z962,(R u37 Z1906 37),Z2849⟩,⟨⟨(R Z296 u69 69),Z3972,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u20 Z1187 20),(R u121 Z2109 121),(R u57 Z3111 57)⟩,⟨⟨(R Z534 u12 12),(R Z4065 u96 96),(R Z534 u12 12),(R Z534 u12 12)⟩,Z1500,Z2416,Z3337⟩,⟨⟨Z742,Z4157,Z742,Z742⟩,(R (R Z1628 u28 28) u64 64),Z2658,Z3619⟩⟩,⟨⟨⟨Z61,Z3882,Z61,Z61⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1960 37),Z2893⟩,⟨⟨Z400,Z3991,Z400,Z400⟩,(R (R Z1230 u84 84) u96 96),(R Z2218 u108 108),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z558,Z4087,Z558,Z558⟩,Z1520,(R u44 Z2442 44),Z3452⟩,⟨Z780,(R u100 Z1750 100),Z2700,Z3696⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3910,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1083 21),Z2019,(R u57 Z2927 57)⟩,⟨⟨(R u65 Z443 65),Z4012,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1311 u28 28) u58 58),(R u101 Z2322 101),Z3258⟩,⟨⟨(R Z643 u5 5),Z4125,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1557,(R Z2562 u58 58),Z3519⟩,⟨(R u76 Z816 76),(R u100 Z1800 100),Z2771,Z3764⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3952,(R u20 Z153 20),(R u20 Z153 20)⟩,(R u21 Z1140 21),Z2051,(R u121 Z3028 121)⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z4047,(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,(R u92 (R u76 Z1423 76) 92),Z2390,(R Z3312 u96 96)⟩,⟨⟨Z690,Z4141,Z690,Z690⟩,Z1592,(R Z2619 u59 59),Z3575⟩,⟨(R u20 Z898 20),(R (R u100 Z1869 100) u108 108),Z2806,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3864,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z984 u84 84),(R u37 Z1910 37),Z2855⟩,⟨⟨Z320,Z3977,Z320,Z320⟩,(R u20 Z1193 20),(R (R (R u106 Z2167 106) u108 108) u122 122),(R u57 Z3124 57)⟩,⟨⟨(R u76 Z543 76),(R Z4071 u96 96),(R u76 Z543 76),(R u76 Z543 76)⟩,Z1506,Z2421,Z3357⟩,⟨⟨Z749,Z4161,Z749,Z749⟩,Z1659,(R Z2668 u36 36),Z3639⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3886,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1064 85),(R u37 Z1974 37),Z2899⟩,⟨⟨Z404,Z3999,Z404,Z404⟩,(R u57 Z1245 57),Z2222,(R (R Z3209 u110 110) u122 122)⟩,⟨⟨(R u92 (R u76 Z594 76) 92),Z4091,(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,Z1533,Z2470,Z3460⟩,⟨Z787,(R u106 Z1755 106),(R u37 (R u21 Z2720 21) 37),Z3722⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3915,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1104 85),Z2031,(R u121 Z2936 121)⟩,⟨⟨Z459,Z4016,Z459,Z459⟩,(R u92 Z1325 92),Z2339,Z3262⟩,⟨⟨Z648,Z4129,Z648,Z648⟩,Z1561,Z2579,Z3525⟩,⟨(R u21 (R u1 Z836 1) 21),Z1811,Z2790,Z3780⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z3957,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,Z1154,(R u100 Z2055 100),(R u121 Z3038 121)⟩,⟨⟨Z502,Z4051,Z502,Z502⟩,Z1447,Z2395,Z3318⟩,⟨⟨Z696,Z4145,Z696,Z696⟩,Z1598,Z2642,Z3589⟩,⟨Z927,(R u37 Z1879 37),Z2814,Z3827⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3874,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u20 Z995 20),(R u101 Z1934 101),Z2875⟩,⟨⟨Z334,Z3983,Z334,Z334⟩,(R u20 Z1199 20),(R u44 Z2172 44),(R u121 Z3143 121)⟩,⟨⟨(R u76 Z547 76),(R Z4075 u96 96),(R u76 Z547 76),(R u76 Z547 76)⟩,Z1512,Z2427,Z3408⟩,⟨⟨Z770,Z4165,Z770,Z770⟩,(R u37 (R u1 Z1678 1) 37),Z2678,Z3651⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3899,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1069 85),(R u101 Z1995 101),Z2907⟩,⟨⟨(R u1 Z411 1),Z4003,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u121 Z1268 121),Z2276,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u92 (R u76 Z603 76) 92),Z4096,(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,Z1545,(R Z2485 u110 110),Z3500⟩,⟨Z797,Z1782,(R u101 (R u85 Z2746 85) 101),Z3729⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3941,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1108 85),(R u100 Z2043 100),(R u121 Z2940 121)⟩,⟨⟨(R u76 Z486 76),Z4037,(R u76 Z486 76),(R u76 Z486 76)⟩,(R Z1339 u122 122),Z2349,Z3293⟩,⟨⟨(R Z669 u69 69),Z4133,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1566,(R Z2591 u122 122),Z3563⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1848 100),Z2794,Z3787⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3961,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,(R u85 Z1166 85),Z2064,Z3052⟩,⟨⟨Z512,Z4057,Z512,Z512⟩,Z1470,Z2401,Z3325⟩,⟨⟨Z718,Z4149,Z718,Z718⟩,(R Z1602 u96 96),Z2646,Z3602⟩,⟨Z936,(R u101 Z1892 101),Z2829,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3854,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u20 Z946 20),(R u101 Z1901 101),Z2839⟩,⟨⟨Z287,Z3967,Z287,Z287⟩,(R u85 Z1171 85),(R u121 (R u106 Z2100 106) 121),(R (R Z3099 u108 108) u122 122)⟩,⟨⟨Z530,Z4062,Z530,Z530⟩,(R u85 Z1490 85),Z2413,Z3331⟩,⟨⟨Z735,Z4154,Z735,Z735⟩,Z1614,Z2652,Z3616⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3879,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R u20 Z1015 20) u28 28),(R Z1957 u110 110),(R Z2885 u64 64)⟩,⟨⟨(R Z349 u69 69),(R Z3988 u96 96),(R Z349 u69 69),(R Z349 u69 69)⟩,Z1218,Z2188,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z555,Z4084,Z555,Z555⟩,Z1517,Z2434,Z3430⟩,⟨Z776,Z1712,(R u100 Z2687 100),Z3670⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3905,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1078 21),(R u101 Z2000 101),(R u57 Z2923 57)⟩,⟨⟨(R u65 Z437 65),Z4009,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1288,(R u101 Z2316 101),Z3246⟩,⟨⟨Z619,Z4101,Z619,Z619⟩,Z1553,(R u121 Z2516 121),Z3512⟩,⟨(R u76 Z810 76),(R u100 Z1797 100),Z2767,Z3759⟩⟩,⟨⟨⟨Z139,Z3947,Z139,Z139⟩,(R u21 Z1130 21),(R u100 Z2048 100),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u106 Z495 106),Z4044,(R u106 Z495 106),(R u106 Z495 106)⟩,(R (R Z1366 u28 28) u59 59),Z2387,Z3302⟩,⟨⟨Z678,Z4138,Z678,Z678⟩,Z1573,(R Z2615 u59 59),Z3570⟩,⟨(R u20 Z894 20),(R (R u100 Z1866 100) u108 108),Z2802,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,(R u65 Z22 65),(R u65 Z22 65)⟩,Z981,(R u37 Z1907 37),Z2850⟩,⟨⟨(R Z298 u69 69),Z3973,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u20 Z1188 20),(R u106 Z2152 106),(R u57 Z3112 57)⟩,⟨⟨(R u76 Z539 76),(R Z4066 u96 96),(R u76 Z539 76),(R u76 Z539 76)⟩,Z1501,Z2417,Z3339⟩,⟨⟨Z746,Z4158,Z746,Z746⟩,(R (R Z1629 u28 28) u64 64),(R u20 Z2660 20),Z3620⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3883,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1060 85),(R u37 Z1961 37),Z2894⟩,⟨⟨Z401,Z3992,Z401,Z401⟩,Z1235,(R Z2219 u108 108),(R (R Z3205 u110 110) u122 122)⟩,⟨⟨Z564,Z4088,Z564,Z564⟩,Z1521,(R u44 Z2448 44),Z3454⟩,⟨Z781,(R u106 (R u100 Z1752 100) 106),(R u37 (R u21 Z2710 21) 37),Z3716⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3911,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1085 21),Z2020,(R u57 Z2928 57)⟩,⟨⟨(R u65 Z449 65),Z4013,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1312 u28 28) u58 58),(R Z2325 u110 110),Z3259⟩,⟨⟨(R Z644 u5 5),Z4126,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1558,(R Z2563 u58 58),Z3521⟩,⟨Z818,(R u100 Z1801 100),Z2776,Z3775⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3953,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R u21 Z1142 21),Z2052,(R u121 Z3029 121)⟩,⟨⟨(R u76 Z499 76),Z4048,(R u76 Z499 76),(R u76 Z499 76)⟩,(R u92 (R u76 Z1430 76) 92),Z2391,(R Z3314 u96 96)⟩,⟨⟨Z692,Z4142,Z692,Z692⟩,Z1595,(R Z2620 u59 59),Z3577⟩,⟨(R u20 Z899 20),(R (R u100 Z1870 100) u108 108),Z2811,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3866,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z985 u84 84),(R u37 Z1911 37),Z2856⟩,⟨⟨(R Z323 u5 5),Z3978,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u20 Z1194 20),(R (R (R u106 Z2168 106) u110 110) u122 122),(R u121 Z3132 121)⟩,⟨⟨(R u76 Z544 76),(R Z4072 u96 96),(R u76 Z544 76),(R u76 Z544 76)⟩,Z1507,Z2424,Z3359⟩,⟨⟨Z753,Z4162,Z753,Z753⟩,(R u37 (R u1 Z1666 1) 37),Z2674,Z3641⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3896,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1065 85),(R u101 Z1985 101),Z2903⟩,⟨⟨Z405,Z4000,Z405,Z405⟩,(R u57 Z1248 57),(R u44 Z2229 44),(R (R Z3210 u110 110) u122 122)⟩,⟨⟨(R u92 (R u76 Z597 76) 92),Z4092,(R u92 (R u76 Z597 76) 92),(R u92 (R u76 Z597 76) 92)⟩,Z1536,(R (R Z2482 u108 108) u110 110),Z3462⟩,⟨Z791,Z1757,(R u101 (R u85 Z2736 85) 101),Z3724⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3916,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1105 85),(R Z2033 u36 36),(R u121 Z2937 121)⟩,⟨⟨Z465,Z4034,Z465,Z465⟩,(R u92 Z1326 92),Z2343,Z3263⟩,⟨⟨Z651,Z4130,Z651,Z651⟩,Z1562,Z2586,Z3531⟩,⟨(R u21 (R u1 Z842 1) 21),Z1817,Z2791,Z3783⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3958,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1156 85),(R u100 Z2056 100),(R u121 Z3039 121)⟩,⟨⟨(R u106 Z503 106),Z4052,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u21 Z1449 21),Z2398,Z3321⟩,⟨⟨Z697,Z4146,Z697,Z697⟩,Z1599,Z2643,Z3591⟩,⟨(R Z930 u84 84),(R u37 (R Z1888 u5 5) 37),Z2815,Z3828⟩⟩⟩,⟨⟨⟨⟨Z35,Z3875,Z35,Z35⟩,(R (R u20 Z1010 20) u28 28),(R u101 Z1935 101),(R Z2880 u64 64)⟩,⟨⟨Z335,Z3984,Z335,Z335⟩,(R u20 Z1200 20),(R u44 Z2175 44),(R u121 Z3144 121)⟩,⟨⟨(R u76 Z548 76),(R Z4076 u96 96),(R u76 Z548 76),(R u76 Z548 76)⟩,Z1513,Z2428,Z3412⟩,⟨⟨Z771,Z4166,Z771,Z771⟩,(R u101 (R u65 Z1692 65) 101),(R u100 Z2679 100),Z3661⟩⟩,⟨⟨⟨Z87,Z3901,Z87,Z87⟩,(R u85 Z1073 85),(R u101 Z1996 101),Z2908⟩,⟨⟨(R u1 Z417 1),Z4004,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u121 Z1271 121),(R u37 Z2278 37),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u92 (R u76 Z605 76) 92),Z4097,(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,Z1546,(R Z2486 u108 108),Z3501⟩,⟨(R u76 Z804 76),Z1785,Z2753,Z3730⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3942,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1109 85),(R u100 Z2044 100),(R u121 Z2941 121)⟩,⟨⟨(R u76 Z488 76),Z4040,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1341,(R Z2351 u42 42),Z3295⟩,⟨⟨(R Z670 u69 69),Z4134,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1569,(R Z2592 u122 122),Z3564⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z1854 100),Z2795,Z3789⟩⟩,⟨⟨⟨Z247,Z3962,Z247,Z247⟩,(R u85 Z1167 85),(R u57 Z2080 57),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨Z524,Z4058,Z524,Z524⟩,(R u85 Z1475 85),Z2402,Z3326⟩,⟨⟨(R Z719 u110 110),Z4150,(R Z719 u110 110),(R Z719 u110 110)⟩,(R Z1603 u96 96),Z2647,Z3610⟩,⟨(R u20 Z941 20),(R u101 Z1894 101),Z2830,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3858,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z954,(R u101 (R Z1904 u69 69) 101),Z2840⟩,⟨⟨Z288,Z3968,Z288,Z288⟩,Z1180,(R u121 Z2102 121),Z3105⟩,⟨⟨Z531,Z4063,Z531,Z531⟩,(R u85 Z1493 85),Z2414,Z3333⟩,⟨⟨Z736,Z4155,Z736,Z736⟩,Z1620,(R u20 Z2654 20),Z3617⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3880,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1044 21),Z1958,Z2886⟩,⟨⟨(R Z352 u69 69),Z3989,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1224,(R Z2196 u59 59),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z556,Z4085,Z556,Z556⟩,Z1518,Z2435,Z3441⟩,⟨Z777,(R (R Z1734 u36 36) u42 42),(R u100 Z2690 100),Z3689⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3908,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1080 21),Z2009,(R u57 Z2924 57)⟩,⟨⟨(R u65 Z440 65),Z4010,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1293,(R u101 Z2317 101),Z3247⟩,⟨⟨Z621,Z4102,Z621,Z621⟩,Z1554,Z2537,Z3515⟩,⟨Z812,(R u100 Z1798 100),Z2768,Z3762⟩⟩,⟨⟨⟨Z141,Z3948,Z141,Z141⟩,(R u21 Z1131 21),(R u100 Z2049 100),(R u121 Z3026 121)⟩,⟨⟨(R u76 Z496 76),Z4045,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u92 Z1375 92),Z2388,Z3304⟩,⟨⟨Z684,Z4139,Z684,Z684⟩,Z1574,(R Z2616 u59 59),Z3572⟩,⟨(R u20 Z896 20),(R u100 Z1867 100),Z2803,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3862,(R u65 Z23 65),(R u65 Z23 65)⟩,Z982,(R u37 Z1908 37),Z2851⟩,⟨⟨Z300,Z3974,Z300,Z300⟩,(R u20 Z1189 20),(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),(R u57 Z3117 57)⟩,⟨⟨(R u76 Z541 76),(R Z4069 u96 96),(R u76 Z541 76),(R u76 Z541 76)⟩,Z1503,Z2418,Z3341⟩,⟨⟨Z747,Z4159,Z747,Z747⟩,(R (R Z1631 u28 28) u64 64),(R u20 Z2662 20),Z3632⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3884,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1061 85),(R u37 Z1970 37),Z2896⟩,⟨⟨Z402,Z3997,Z402,Z402⟩,(R u57 Z1239 57),(R Z2220 u108 108),(R Z3206 u122 122)⟩,⟨⟨(R u76 Z592 76),Z4089,(R u76 Z592 76),(R u76 Z592 76)⟩,Z1525,(R u44 Z2453 44),Z3456⟩,⟨Z785,(R u106 (R u100 Z1753 100) 106),(R u37 (R u21 Z2716 21) 37),Z3718⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3913,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1102,Z2025,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u65 Z450 65),Z4014,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1313 u58 58),Z2332,Z3260⟩,⟨⟨Z645,Z4127,Z645,Z645⟩,Z1559,(R Z2565 u58 58),Z3522⟩,⟨(R u76 Z821 76),Z1808,Z2777,Z3776⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3954,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u21 Z1144 21),Z2053,(R u121 Z3036 121)⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z4049,(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,(R u92 (R u76 Z1436 76) 92),Z2392,(R Z3315 u96 96)⟩,⟨⟨Z694,Z4143,Z694,Z694⟩,Z1596,Z2627,Z3578⟩,⟨Z901,(R u37 Z1875 37),Z2812,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3868,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u20 Z990 20),(R u37 Z1913 37),Z2859⟩,⟨⟨Z331,Z3979,Z331,Z331⟩,(R u20 Z1195 20),(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),(R u121 Z3137 121)⟩,⟨⟨(R u76 Z545 76),(R Z4073 u96 96),(R u76 Z545 76),(R u76 Z545 76)⟩,Z1510,Z2425,Z3380⟩,⟨⟨Z764,Z4163,Z764,Z764⟩,(R u37 (R u1 Z1672 1) 37),Z2675,Z3644⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3897,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1066 85),(R u101 Z1986 101),Z2904⟩,⟨⟨Z406,Z4001,Z406,Z406⟩,(R u57 Z1251 57),(R u44 (R (R (R Z2247 u12 12) u36 36) u42 42) 44),Z3211⟩,⟨⟨(R u92 (R u76 Z599 76) 92),Z4094,(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,Z1543,(R (R Z2483 u108 108) u110 110),Z3465⟩,⟨Z792,(R u106 Z1758 106),(R u101 (R u85 Z2742 85) 101),Z3725⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3917,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1106 85),(R Z2034 u36 36),(R u121 Z2938 121)⟩,⟨⟨Z476,(R Z4035 u96 96),Z476,Z476⟩,(R u92 Z1328 92),Z2344,Z3291⟩,⟨⟨Z657,Z4131,Z657,Z657⟩,Z1563,(R Z2588 u122 122),Z3540⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1845 100),Z2792,Z3784⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3959,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1157 85),Z2057,(R u121 Z3040 121)⟩,⟨⟨(R u106 Z504 106),Z4055,(R u106 Z504 106),(R u106 Z504 106)⟩,(R u21 Z1462 21),Z2399,Z3322⟩,⟨⟨Z708,Z4147,Z708,Z708⟩,(R Z1600 u96 96),Z2644,Z3596⟩,⟨(R Z932 u84 84),(R u101 Z1889 101),Z2823,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3876,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R u20 Z1011 20) u28 28),(R u101 Z1937 101),(R Z2881 u64 64)⟩,⟨⟨Z336,Z3985,Z336,Z336⟩,(R u20 Z1201 20),(R u44 Z2177 44),Z3158⟩,⟨⟨Z550,(R Z4077 u96 96),Z550,Z550⟩,Z1514,Z2429,Z3425⟩,⟨⟨Z772,Z4167,Z772,Z772⟩,(R u101 (R u65 Z1698 65) 101),(R u100 Z2681 100),Z3663⟩⟩,⟨⟨⟨Z88,Z3902,Z88,Z88⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1997 101),Z2909⟩,⟨⟨(R u1 Z421 1),Z4006,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u121 Z1274 121),(R u37 Z2296 37),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u92 (R u76 Z608 76) 92),Z4098,(R u92 (R u76 Z608 76) 92),(R u92 (R u76 Z608 76) 92)⟩,(R Z1547 u96 96),(R (R Z2487 u108 108) u110 110),Z3508⟩,⟨Z805,(R Z1787 u36 36),Z2764,Z3741⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3944,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1110 85),Z2045,(R u121 Z2942 121)⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z4041,(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,(R (R Z1363 u28 28) u59 59),Z2382,Z3296⟩,⟨⟨Z671,Z4135,Z671,Z671⟩,Z1570,(R Z2593 u122 122),Z3566⟩,⟨(R u85 (R u65 Z873 65) 85),(R u100 Z1856 100),Z2796,Z3792⟩⟩,⟨⟨⟨Z264,Z3964,Z264,Z264⟩,(R u85 Z1168 85),(R u57 Z2083 57),(R u92 Z3085 92)⟩,⟨⟨Z525,Z4059,Z525,Z525⟩,(R u85 Z1478 85),Z2409,Z3327⟩,⟨⟨(R Z720 u110 110),Z4151,(R Z720 u110 110),(R Z720 u110 110)⟩,(R Z1604 u96 96),Z2648,Z3613⟩,⟨(R u20 Z943 20),(R u101 Z1895 101),Z2832,Z3833⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
