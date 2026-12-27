import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s2692073 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457381) (lf 57349) (lf 57349)) (lf 88859811120685952352403462) (lf 141300197744801) (lf 68726792429645)) (node (node (lf 1155085) (lf 138548935098396) (lf 1155085) (lf 1155085)) (lf 8707709976289488437388) (lf 1794255) (lf 2023603)) (node (node (lf 954862087519248516) (lf 136350717116456) (lf 954862087519248516) (lf 954862087519248516)) (lf 1482805) (lf 8043744303020015894674) (lf 25636487230)) (node (node (lf 1288063580368977934) (lf 16107864176) (lf 1288063580368977934) (lf 1288063580368977934)) (lf 68723839311931) (lf 122609976598687) (lf 3178801))) (node (node (node (lf 1409359877) (lf 3449251) (lf 1409359877) (lf 1409359877)) (lf 2751782921) (lf 680003) (lf 7584211047)) (node (node (lf 96217938911367) (lf 131951999451166) (lf 96217938911367) (lf 96217938911367)) (lf 11745419407) (lf 8707854109071898083468) (lf 16443547829)) (node (node (lf 100615985488007) (lf 12214362166) (lf 100615985488007) (lf 100615985488007)) (lf 9002857884217955877012) (lf 2040023) (lf 3187075)) (node (node (lf 106113677910161) (lf 136354475212896) (lf 106113677910161) (lf 106113677910161)) (lf 106115557187741) (lf 1876069) (lf 3211583))) (node (node (node (lf 1543577607) (lf 3506559) (lf 1543577607) (lf 1543577607)) (lf 385069) (lf 1630279) (lf 62129856946225)) (node (node (lf 7674638256168252833928) (lf 1736867) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62126769446929) (lf 16040714383) (lf 8389615675)) (node (node (lf 102815008792731) (lf 123158187999296) (lf 102815008792731) (lf 102815008792731)) (lf 9076626847213796245654) (lf 14698569883) (lf 3457297)) (node (node (lf 1368227) (lf 16644923512) (lf 1368227) (lf 1368227)) (lf 9298023808194401632412) (lf 56631493189671) (lf 3342663))) (node (node (node (lf 13355901063) (lf 10469269532) (lf 13355901063) (lf 13355901063)) (lf 3288703013) (lf 1630405) (lf 9445818464107209818288)) (node (node (lf 1946329093) (lf 16644333688) (lf 1946329093) (lf 1946329093)) (lf 132503030800529) (lf 132506252353741) (lf 141304224768237)) (node (node (lf 10478164998020038557708) (lf 15435874371) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 1116998273120780456) (lf 139103053766813) (lf 3178789)) (node (lf 99517413499013) (lf 106115691372719) (lf 8121098341) (lf 3359067)))) (node (node (node (node (lf 1106053) (lf 3244399) (lf 1106053) (lf 1106053)) (lf 100616656707719) (lf 141300197728433) (lf 132507057823949)) (node (node (lf 112710479126669) (lf 98966650126366) (lf 112710479126669) (lf 112710479126669)) (lf 7449485359) (lf 1053962173398220994) (lf 1859795)) (node (node (lf 2080563207) (lf 12080144436) (lf 2080563207) (lf 2080563207)) (lf 11363464594523139899412) (lf 14832803989) (lf 141304224686305)) (node (node (lf 88521357582479) (lf 125358687682646) (lf 88521357582479) (lf 88521357582479)) (lf 35738221977629) (lf 1008928926440472734) (lf 3391797))) (node (node (node (lf 9463472261) (lf 3187075) (lf 9463472261) (lf 9463472261)) (lf 10920688686960707141640) (lf 1728707) (lf 7449927727)) (node (node (lf 927837190414786694) (lf 11275624488) (lf 927837190414786694) (lf 927837190414786694)) (lf 16040452239) (lf 5436465167) (lf 16577781975)) (node (node (lf 963870385950048390) (lf 123157516910646) (lf 963870385950048390) (lf 963870385950048390)) (lf 1396149973036711958) (lf 2040033) (lf 3260675)) (node (node (lf 123708011454621) (lf 15772450916) (lf 123708011454621) (lf 123708011454621)) (lf 139100906021021) (lf 130307497681061) (lf 3350935))) (node (node (node (lf 4764852231) (lf 92368640737296) (lf 4764852231) (lf 4764852231)) (lf 10994736881380318609442) (lf 12027736546106338197510) (lf 7583965233)) (node (node (lf 5570224147) (lf 15033720928) (lf 5570224147) (lf 5570224147)) (lf 132503030849705) (lf 53331750412305) (lf 16980598971)) (node (node (lf 102815008776339) (lf 15772155968) (lf 102815008776339) (lf 102815008776339)) (lf 101717107974313) (lf 53332555816989) (lf 3408153)) (node (node (lf 29140078370853) (lf 138554572243056) (lf 29140078370853) (lf 29140078370853)) (lf 35738356211759) (lf 1108016365720846534) (lf 3260747))) (node (node (node (lf 1140924423) (lf 100066027552796) (lf 1140924423) (lf 1140924423)) (lf 7315234853) (lf 1712325) (lf 1007667)) (node (node (lf 10182836931262867980292) (lf 100066832859176) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 8855301943827497320592) (lf 16174948497) (lf 141304224653501)) (node (node (lf 103914654638229) (lf 16107044931) (lf 103914654638229) (lf 103914654638229)) (lf 8254873627) (lf 123709890863261) (lf 3309863)) (node (lf 6641602578041397330052) (lf 105015642808479) (lf 893035) (lf 3293533)))) (node (node (node (node (lf 1204359) (lf 3457393) (lf 1204359) (lf 1204359)) (lf 127005875364007) (lf 9445602264933595545776) (lf 132507057627309)) (node (node (lf 918828892453732493) (lf 13087522846) (lf 918828892453732493) (lf 918828892453732493)) (lf 4228243471) (lf 7315496973) (lf 16980582645)) (node (node (lf 5838659591) (lf 123157382692916) (lf 5838659591) (lf 5838659591)) (lf 103916265447589) (lf 188022327492630) (lf 141303956250817)) (node (node (lf 7010483411371519295630) (lf 131955757547606) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 68723839311901) (lf 23623114844) (lf 3522869))) (node (node (node (lf 11074117765) (lf 3416479) (lf 11074117765) (lf 11074117765)) (lf 101716705222821) (lf 15369609413) (lf 132507192058031)) (node (node (lf 44533509398537) (lf 12215148598) (lf 44533509398537) (lf 44533509398537)) (lf 35737416622097) (lf 12322920481182758518798) (lf 3080313)) (node (node (lf 153933104447496) (lf 15772074038) (lf 153933104447496) (lf 153933104447496)) (lf 105015777091751) (lf 6241869851) (lf 3416479)) (node (node (lf 1008911880453079184) (lf 15435915366) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 106115557073053) (lf 1062975421309026468) (lf 3473729))) (node (node (node (lf 9597689991) (lf 14228258832) (lf 9597689991) (lf 9597689991)) (lf 1925293) (lf 15503909063) (lf 132507192107185)) (node (node (lf 10403111059) (lf 15436374118) (lf 10403111059) (lf 10403111059)) (lf 106114751766697) (lf 12396716465226540220432) (lf 68727732019293)) (node (node (lf 1286173) (lf 1736771) (lf 1286173) (lf 1286173)) (lf 136901614297257) (lf 68725987057693) (lf 3522841)) (node (lf 55528894275589) (lf 4228341815) (lf 1108016365720617126) (lf 3178833))) (node (node (node (lf 2751602697) (lf 14228357148) (lf 2751602697) (lf 2751602697)) (lf 11879686285) (lf 745549) (lf 2023669)) (node (node (lf 99516339626117) (lf 14228455464) (lf 99516339626117) (lf 99516339626117)) (lf 3557187603) (lf 6107619411) (lf 9445872513900345131196)) (node (node (lf 8117288054694580748428) (lf 16912449603) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12819325083) (lf 139103053717661) (lf 3522857)) (node (lf 1368103) (lf 1581121) (lf 1941739) (lf 3408225)))) (node (node (node (node (lf 1597587) (lf 3252619) (lf 1597587) (lf 1597587)) (lf 8486285992611741450374) (lf 9445602263833815416992) (lf 8855504637150434525356)) (node (node (lf 113809185431687) (lf 125354929586206) (lf 113809185431687) (lf 113809185431687)) (lf 11879702695) (lf 13758931085) (lf 16980549861)) (node (node (lf 47832446984199) (lf 131953475846196) (lf 47832446984199) (lf 47832446984199)) (lf 6936804533563976614036) (lf 9076798001593970114710) (lf 1157563659344150720)) (node (node (lf 8191210140077751713934) (lf 126458870415456) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 68723570745373) (lf 9445746397716005126304) (lf 3506487))) (node (node (node (lf 13221798021) (lf 3359103) (lf 13221798021) (lf 13221798021)) (lf 792726454291169416) (lf 15369543813) (lf 1080995317913600174)) (node (node (lf 7674566190327676371080) (lf 1597475) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 62126769446957) (lf 16040714439) (lf 1153058410315284664)) (node (node (lf 10404224882845128286226) (lf 12885450816) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 135801968320663) (lf 16846135515) (lf 3547567)) (node (node (lf 319523) (lf 138553901154406) (lf 319523) (lf 319523)) (lf 139100905971885) (lf 1892455) (lf 3178821))) (node (node (node (lf 10134610055) (lf 131951059927056) (lf 10134610055) (lf 10134610055)) (lf 1532067) (lf 127007486173319) (lf 132507057660081)) (node (node (lf 1220629) (lf 1925283) (lf 1220629) (lf 1220629)) (lf 132504104607917) (lf 132506252353743) (lf 1711436586065559612)) (node (node (lf 51131384569877) (lf 15033172035) (lf 51131384569877) (lf 51131384569877)) (lf 136902151184553) (lf 139103322218715) (lf 3490077)) (node (lf 125905692598437) (lf 4228243487) (lf 6913040425) (lf 3408215))) (node (node (node (lf 11342520455) (lf 126454307012636) (lf 11342520455) (lf 11342520455)) (lf 15906218149) (lf 1695949) (lf 2007219)) (node (node (lf 810733704834072708) (lf 126455112319016) (lf 810733704834072708) (lf 810733704834072708)) (lf 12550840499) (lf 14295916691) (lf 9445872510601273245884)) (node (node (lf 8117414157133615890572) (lf 15302557796) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 9224227824150620029082) (lf 9298167940976811278492) (lf 3260715)) (node (lf 30239724199943) (lf 175926223011888) (lf 1941613) (lf 3514795))))) (node (node (node (node (node (lf 155653) (lf 3178861) (lf 155653) (lf 155653)) (lf 100617059377319) (lf 106115557171377) (lf 68726792429613)) (node (node (lf 24740957888517) (lf 10603487262) (lf 24740957888517) (lf 24740957888517)) (lf 1433647) (lf 1925327) (lf 2056419)) (node (node (lf 1237015) (lf 138549740404776) (lf 1237015) (lf 1237015)) (lf 1387141674136125476) (lf 14832804051) (lf 141304224751857)) (node (node (lf 88521357615255) (lf 16644735096) (lf 88521357615255) (lf 88521357615255)) (lf 33539064504349) (lf 1008928926708973774) (lf 3211569))) (node (node (node (lf 2483101701) (lf 3473785) (lf 2483101701) (lf 2483101701)) (lf 26940786647049) (lf 811075) (lf 7584211023)) (node (node (lf 113810124955783) (lf 136350046027806) (lf 113810124955783) (lf 113810124955783)) (lf 16040452263) (lf 1695823) (lf 16443416757)) (node (node (lf 118209782210711) (lf 13087719478) (lf 118209782210711) (lf 118209782210711)) (lf 9002857885867424645268) (lf 1843413) (lf 3195139)) (node (node (lf 123708011454623) (lf 138553498501216) (lf 123708011454623) (lf 123708011454623)) (lf 139101174472891) (lf 59930162520101) (lf 3244351))) (node (node (node (lf 2617319431) (lf 3539327) (lf 2617319431) (lf 2617319431)) (lf 483373) (lf 56630687948871) (lf 7584211025)) (node (node (lf 1204243) (lf 14362001443) (lf 1204243) (lf 1204243)) (lf 91882494582086001678942224) (lf 8781650092566125265038) (lf 1007707)) (node (node (lf 120407194837147) (lf 125357211287616) (lf 120407194837147) (lf 120407194837147)) (lf 9076653869361651826838) (lf 9224371956933029675162) (lf 3522833)) (node (node (lf 1466531) (lf 16912449643) (lf 1466531) (lf 1466531)) (lf 1564735) (lf 61029808136231) (lf 3162443))) (node (node (node (lf 13356032135) (lf 10940022812) (lf 13356032135) (lf 13356032135)) (lf 4094042157) (lf 1712327) (lf 1153054011731607728)) (node (node (lf 3557007381) (lf 16912449571) (lf 3557007381) (lf 3557007381)) (lf 132504104607889) (lf 132505178579089) (lf 141304224768221)) (node (node (lf 88521223397525) (lf 15436636262) (lf 88521223397525) (lf 88521223397525)) (lf 1116998273120764072) (lf 139103322218709) (lf 3227941)) (node (lf 125906229502117) (lf 106115691372703) (lf 7584129065) (lf 3440987)))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (lf 127005875314855) (lf 141300197695665) (lf 132507057823917)) (node (node (lf 112710479093893) (lf 100066161770526) (lf 112710479093893) (lf 112710479093893)) (lf 4228243495) (lf 6241787981) (lf 1859763)) (node (node (lf 3691241495) (lf 13087703092) (lf 3691241495) (lf 3691241495)) (lf 1387141674136010772) (lf 9003002017000365523092) (lf 141304224686273)) (node (node (lf 122606352326799) (lf 126458199326806) (lf 122606352326799) (lf 122606352326799)) (lf 68723839311925) (lf 1004422578034032798) (lf 3424565))) (node (node (node (lf 10000343173) (lf 3219847) (lf 10000343173) (lf 10000343173)) (lf 97318121824421) (lf 1859779) (lf 7449731119)) (node (node (lf 927837191354310790) (lf 12080021539) (lf 927837191354310790) (lf 927837191354310790)) (lf 8781505959783715618958) (lf 7449731143) (lf 16577781943)) (node (node (lf 1543675913) (lf 125356540198966) (lf 1543675913) (lf 1543675913)) (lf 1396146124410372118) (lf 136354475983060) (lf 3293443)) (node (node (lf 123708011454609) (lf 131956697071716) (lf 123708011454609) (lf 123708011454609)) (lf 106115557138605) (lf 130307497435301) (lf 3375425))) (node (node (node (lf 2617434119) (lf 98965710602256) (lf 2617434119) (lf 2617434119)) (lf 1433773) (lf 14430101703) (lf 13577312605488510795824)) (node (node (lf 10134659219) (lf 15301640227) (lf 10134659219) (lf 10134659219)) (lf 106114751783057) (lf 62128917192781) (lf 16846119099)) (node (node (lf 120409073901723) (lf 131954281152576) (lf 120409073901723) (lf 120409073901723)) (lf 136901614297269) (lf 68725718605853) (lf 3424537)) (node (node (lf 29139809902597) (lf 138555109113976) (lf 29139809902597) (lf 29139809902597)) (lf 4362592311) (lf 1108016365720846502) (lf 3293515))) (node (node (node (lf 2751537159) (lf 105563585773596) (lf 2751537159) (lf 2751537159)) (lf 7315365933) (lf 1613961) (lf 811091)) (node (node (lf 99516339626131) (lf 105564391079976) (lf 99516339626131) (lf 99516339626131)) (lf 1466419) (lf 132506252353681) (lf 141304224522429)) (node (node (lf 121506840682645) (lf 16107724912) (lf 121506840682645) (lf 121506840682645)) (lf 12819341499) (lf 139103322218653) (lf 3326247)) (node (lf 8412490009117514285188) (lf 864796144299327662) (lf 909419) (lf 3342685)))) (node (node (node (node (lf 1335431) (lf 3482023) (lf 1335431) (lf 1335431)) (lf 127005338427527) (lf 9445602264933595545760) (lf 139104127590605)) (node (node (lf 918828892453707908) (lf 14228373534) (lf 918828892453707908) (lf 918828892453707908)) (lf 7449600047) (lf 15906513101) (lf 16712114405)) (node (node (lf 5838921751) (lf 125356405981236) (lf 5838921751) (lf 5838921751)) (lf 103916265447573) (lf 1540278906820018198) (lf 141303956119745)) (node (node (lf 8191210140627843104918) (lf 136353804124246) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33538661785629) (lf 23623114832) (lf 3359031))) (node (node (node (lf 13221601413) (lf 3441021) (lf 13221601413) (lf 13221601413)) (lf 101716168319113) (lf 13758931077) (lf 132507191861423)) (node (node (lf 10035389090457605750792) (lf 12885426211) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 62126769446959) (lf 14966989007) (lf 17249018101)) (node (node (lf 18790662152) (lf 131953610063926) (lf 18790662152) (lf 18790662152)) (lf 105015777091735) (lf 8255135771) (lf 3449251)) (node (node (lf 1008911880453062800) (lf 15772467302) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 139101174472877) (lf 1099004218327990436) (lf 3506497))) (node (node (node (lf 10134560903) (lf 117657408552976) (lf 10134560903) (lf 10134560903)) (lf 1433763) (lf 14430036103) (lf 141303419363537)) (node (node (lf 14161207443) (lf 876579) (lf 14161207443) (lf 14161207443)) (lf 97318390276241) (lf 15101206735) (lf 68726792364093)) (node (node (lf 51129237069845) (lf 1736899) (lf 51129237069845) (lf 51129237069845)) (lf 106115288703145) (lf 68725718491165) (lf 3277083)) (node (lf 88255274378863047984037892) (lf 4228341791) (lf 9076870067985174806694) (lf 3293521))) (node (node (node (lf 9740061023700435124228) (lf 117658213859356) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 15906250925) (lf 647235) (lf 2056437)) (node (node (lf 117108525670533) (lf 117659019165736) (lf 117108525670533) (lf 117108525670533)) (lf 3959873587) (lf 5839151123) (lf 9445872513900345000124)) (node (node (lf 8117414157133615939732) (lf 16913031292) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 16845889723) (lf 139103053652125) (lf 3162411)) (node (lf 30239724216359) (lf 1441187619047702576) (lf 1958123) (lf 3440993)))) (node (node (node (node (lf 873787397950718084) (lf 3375481) (lf 873787397950718084) (lf 873787397950718084)) (lf 8486322024707295297670) (lf 1597507) (lf 9298240007368015970476)) (node (node (lf 96217938927759) (lf 126454441230366) (lf 96217938927759) (lf 96217938927759)) (lf 12819243183) (lf 15906611405) (lf 16980549845)) (node (node (lf 100615985488019) (lf 136351522422836) (lf 100615985488019) (lf 100615985488019)) (lf 9002857885867424759972) (lf 1761493) (lf 1157563658807279808)) (node (node (lf 88521357631633) (lf 15033262176) (lf 88521357631633) (lf 88521357631633)) (lf 95507501207548606221221916) (lf 1859683) (lf 3522871))) (node (node (node (lf 7231862348606289805445) (lf 3383707) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 828755251310133384) (lf 125908377247941) (lf 1076488969238724782)) (node (node (lf 7674638247921714299016) (lf 1335363) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 35737416572945) (lf 13893165199) (lf 2056315)) (node (node (lf 10404369013426366930962) (lf 13087801408) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 7010591510958326464662) (lf 14832853147) (lf 3383707)) (node (node (lf 417827) (lf 16107044971) (lf 417827) (lf 417827)) (lf 139100905971869) (lf 7449927751) (lf 3342661))) (node (node (node (lf 11208351879) (lf 136349106503696) (lf 11208351879) (lf 11208351879)) (lf 1925307) (lf 127008023044231) (lf 1153054011731837136)) (node (node (lf 1946329107) (lf 16107044899) (lf 1946329107) (lf 1946329107)) (lf 132503030833297) (lf 132505178595473) (lf 14020088513050138345532)) (node (node (lf 51131384569869) (lf 15033983072) (lf 51131384569869) (lf 51131384569869)) (lf 864792845495992488) (lf 123709890977949) (lf 3522845)) (node (lf 99517145063557) (lf 96111964126363120197550110) (lf 8121098343) (lf 3424599))) (node (node (node (lf 9731907717) (lf 10469859356) (lf 9731907717) (lf 9731907717)) (lf 12684992653) (lf 1679555) (lf 2056439)) (node (node (lf 954848892909928580) (lf 11275165736) (lf 954848892909928580) (lf 954848892909928580)) (lf 12148170899) (lf 14698602707) (lf 25636585582)) (node (node (lf 1288046537603203086) (lf 15436775526) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 1548349) (lf 123710025195679) (lf 3309867)) (node (lf 56628540203047) (lf 106115691389105) (lf 68727060930661) (lf 3539297))))) (node (node (node (node (node (lf 155655) (lf 3309933) (lf 155655) (lf 155655)) (lf 96218610196615) (lf 106115557171361) (lf 110016382146554406048989228)) (node (node (lf 86321394720901) (lf 10940039198) (lf 86321394720901) (lf 86321394720901)) (lf 3288719399) (lf 1794243) (lf 2056403)) (node (node (lf 3691175955) (lf 100067638165556) (lf 3691175955) (lf 3691175955)) (lf 1387141674136125460) (lf 14295916693) (lf 141304224751841)) (node (node (lf 105014166282395) (lf 16913170556) (lf 105014166282395) (lf 105014166282395)) (lf 68723570860085) (lf 1008928926708973726) (lf 3326257))) (node (node (node (lf 2483200005) (lf 3506553) (lf 2483200005) (lf 2483200005)) (lf 2751766537) (lf 1614019) (lf 7584210991)) (node (node (lf 113811198828687) (lf 138549069316126) (lf 113811198828687) (lf 113811198828687)) (lf 12819226767) (lf 5436465223) (lf 16712130791)) (node (node (lf 118209782145159) (lf 14228570166) (lf 118209782145159) (lf 118209782145159)) (lf 1499191) (lf 16711950549) (lf 3227907)) (node (node (lf 106113677893777) (lf 126459138850916) (lf 106113677893777) (lf 106113677893777)) (lf 103916399665309) (lf 7315693605) (lf 3309887))) (node (node (node (lf 4764803079) (lf 85771570872336) (lf 4764803079) (lf 4764803079)) (lf 876589) (lf 47834057990151) (lf 62129856716849)) (node (node (lf 1543675923) (lf 14362632278) (lf 1543675923) (lf 1543675923)) (lf 106114751783081) (lf 1712209) (lf 1007675)) (node (node (lf 120407060603027) (lf 126456722931776) (lf 120407060603027) (lf 120407060603027)) (lf 9076653868811560468630) (lf 1810525) (lf 3277077)) (node (node (lf 1859747) (lf 16913358972) (lf 1859747) (lf 1859747)) (lf 35738356244535) (lf 127008828350631) (lf 3195211))) (node (node (node (lf 7305658333200028598407) (lf 92369446043676) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7315267629) (lf 14027382921) (lf 1153054011597390000)) (node (node (lf 3556941829) (lf 16912769148) (lf 3556941829) (lf 3556941829)) (lf 7084346957107568115856) (lf 16175079633) (lf 139105067180253)) (node (node (lf 121506840682651) (lf 876611) (lf 121506840682651) (lf 121506840682651)) (lf 4228358203) (lf 123709890928797) (lf 3309861)) (node (lf 125905692565637) (lf 106115691307167) (lf 8120999977) (lf 3178845)))) (node (node (node (node (lf 1335429) (lf 3309935) (lf 1335429) (lf 1335429)) (lf 127004935774343) (lf 141300197695649) (lf 139104396091597)) (node (node (lf 112711552966797) (lf 105563719991326) (lf 112711552966797) (lf 112711552966797)) (lf 3154436111) (lf 7315529805) (lf 1728691)) (node (node (lf 5838725143) (lf 14228553780) (lf 5838725143) (lf 5838725143)) (lf 101716973740197) (lf 1761367) (lf 141304224555201)) (node (node (lf 105014032031895) (lf 14362173526) (lf 105014032031895) (lf 105014032031895)) (lf 35738221912093) (lf 1843297) (lf 3473717))) (node (node (node (lf 11074084997) (lf 3375485) (lf 11074084997) (lf 11074084997)) (lf 101716168335525) (lf 1459208065340948484) (lf 110620845065368920025317422)) (node (node (lf 1187857) (lf 12080930868) (lf 1187857) (lf 1187857)) (lf 1450033) (lf 5302181903) (lf 16577650871)) (node (node (lf 153933104447496) (lf 126456051843126) (lf 153933104447496) (lf 153933104447496)) (lf 1396149973036613654) (lf 1794139) (lf 3326211)) (node (node (lf 1008894837821505680) (lf 136354743648356) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 106115557138589) (lf 1099008066820260036) (lf 3408193))) (node (node (node (lf 4764917767) (lf 100065222246416) (lf 4764917767) (lf 4764917767)) (lf 1417379) (lf 15503843527) (lf 141303419363565)) (node (node (lf 10403094675) (lf 15302156388) (lf 10403094675) (lf 10403094675)) (lf 132504104607919) (lf 53331750395921) (lf 1135045110511911098)) (node (node (lf 981886983818403986) (lf 136352327729216) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115288719529) (lf 68725987057741) (lf 3473689)) (node (lf 55528894308389) (lf 4362592303) (lf 1071983720075411622) (lf 3342667))) (node (node (node (lf 1140924421) (lf 10469531676) (lf 1140924421) (lf 1140924421)) (lf 11879686309) (lf 1712265) (lf 679987)) (node (node (lf 117108525670547) (lf 11274838056) (lf 117108525670547) (lf 117108525670547)) (lf 3691421747) (lf 8855446076609906966672) (lf 139104127525053)) (node (node (lf 121506840682637) (lf 16643981379) (lf 121506840682637) (lf 121506840682637)) (lf 12685107355) (lf 139103053717709) (lf 3424553)) (node (lf 8412526037914533249156) (lf 864796144299262110) (lf 876643) (lf 3318163)))) (node (node (node (node (lf 1597575) (lf 3359091) (lf 1597575) (lf 1597575)) (lf 127005875298439) (lf 9445602264933595480224) (lf 139104127590573)) (node (node (lf 1171471) (lf 117658348077086) (lf 1171471) (lf 1171471)) (lf 7449468943) (lf 14832738501) (lf 16712114389)) (node (node (lf 47832446984211) (lf 126455917625396) (lf 47832446984211) (lf 47832446984211)) (lf 101716973625493) (lf 188022327394326) (lf 141303419248833)) (node (node (lf 8191210140627843104910) (lf 138552827412566) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 68723570810925) (lf 193520556802128) (lf 3408183))) (node (node (node (lf 11074183301) (lf 3506557) (lf 11074183301) (lf 11074183301)) (lf 6789194545579406164104) (lf 15369674949) (lf 131407143362735)) (node (node (lf 10035389090457605734408) (lf 12886237248) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 35737416605737) (lf 16040730831) (lf 141303956283577)) (node (node (lf 18790645768) (lf 136351656640566) (lf 18790645768) (lf 18790645768)) (lf 101717107859607) (lf 12765696388745191374874) (lf 3482023)) (node (node (lf 1335331) (lf 131956831289446) (lf 1335331) (lf 1335331)) (lf 139101174472861) (lf 9003074083391570215076) (lf 3522881))) (node (node (node (lf 11208302727) (lf 123154966773776) (lf 11208302727) (lf 11208302727)) (lf 1532079) (lf 15503777927) (lf 141303419363505)) (node (node (lf 14161240211) (lf 1925155) (lf 14161240211) (lf 14161240211)) (lf 132503030833321) (lf 16174948559) (lf 1711436586065690716)) (node (node (lf 33537050976269) (lf 14362001475) (lf 33537050976269) (lf 33537050976269)) (lf 136902151184565) (lf 12839366271999406604316) (lf 3293467)) (node (lf 99517413531813) (lf 4228309039) (lf 7584145509) (lf 3293523))) (node (node (node (lf 92918464454791) (lf 123155772080156) (lf 92918464454791) (lf 92918464454791)) (lf 12684992677) (lf 745551) (lf 2007267)) (node (node (lf 117110136348821) (lf 123156577386536) (lf 117110136348821) (lf 117110136348821)) (lf 3691405331) (lf 12470404365078690807826) (lf 9445872513899808129212)) (node (node (lf 8117414157133615939724) (lf 14363033686) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 12550824091) (lf 9298167940976811344076) (lf 3195179)) (node (lf 30239321546759) (lf 175926223028284) (lf 1925347) (lf 3473761)))) (node (node (node (node (lf 1089541) (lf 3408249) (lf 1089541) (lf 1089541)) (lf 1384489) (lf 565315) (lf 9298226494919463764140)) (node (node (lf 113810124972175) (lf 10604077086) (lf 113810124972175) (lf 113810124972175)) (lf 16040468655) (lf 14832738445) (lf 16980549813)) (node (node (lf 118208171532435) (lf 138550545711156) (lf 118208171532435) (lf 118208171532435)) (lf 9002857885867424759956) (lf 16711868629) (lf 1157561459784024256)) (node (node (lf 106113677910173) (lf 15772418144) (lf 106113677910173) (lf 106113677910173)) (lf 95509714816837451367415836) (lf 106993846205060452603936802) (lf 3178813))) (node (node (node (lf 1105927) (lf 3408255) (lf 1105927) (lf 1105927)) (lf 828759099802173576) (lf 125908377182341) (lf 1974385)) (node (node (lf 7674638256168252850316) (lf 1597603) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 62126769446953) (lf 16040845519) (lf 1024123)) (node (node (lf 10404369013426501148690) (lf 14228652096) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 9076653869361651925158) (lf 14967070931) (lf 3178761)) (node (node (lf 811043) (lf 16108052592) (lf 811043) (lf 811043)) (lf 139100905906333) (lf 7449927719) (lf 3227975))) (node (node (node (lf 13355835527) (lf 138548129792016) (lf 13355835527) (lf 13355835527)) (lf 1053944579064430754) (lf 8486466157489704943750) (lf 1153054011731837104)) (node (node (lf 3556941843) (lf 16107462768) (lf 3556941843) (lf 3556941843)) (lf 106114751733905) (lf 16174948557) (lf 14020088513050138345532)) (node (node (lf 10478020865789331144716) (lf 15301640259) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 1116998273120780468) (lf 139103053766869) (lf 3359007)) (node (lf 125906229469349) (lf 106115691405495) (lf 7584145449) (lf 3490135))) (node (node (node (lf 11342520453) (lf 131951865233436) (lf 11342520453) (lf 11342520453)) (lf 15906349229) (lf 1794253) (lf 2023651)) (node (node (lf 954862087519248530) (lf 15771959336) (lf 954862087519248530) (lf 954862087519248530)) (lf 12550856883) (lf 14430134419) (lf 210014909087806)) (node (node (lf 1288063580369010710) (lf 1736811) (lf 1288063580369010710) (lf 1288063580369010710)) (lf 35738222026805) (lf 123710025097375) (lf 3326251)) (node (lf 56628540137479) (lf 141300197744825) (lf 68727060930637) (lf 3342691))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3211631) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005338443943) (lf 141300197728441) (lf 139104396091621)) (node (node (lf 95118293082253) (lf 92369580261406) (lf 95118293082253) (lf 95118293082253)) (lf 4228259887) (lf 1925339) (lf 2056371)) (node (node (lf 5838659603) (lf 105565196386356) (lf 5838659603) (lf 5838659603)) (lf 1387137825643986964) (lf 14832804037) (lf 141304224751809)) (node (node (lf 122606352326811) (lf 123159664394326) (lf 122606352326811) (lf 122606352326811)) (lf 35738221977645) (lf 1008928926708908190) (lf 3375413))) (node (node (node (lf 4630683653) (lf 3539321) (lf 4630683653) (lf 4630683653)) (lf 3288670217) (lf 1630403) (lf 7449927759)) (node (node (lf 927828394321764486) (lf 11274616867) (lf 927828394321764486) (lf 927828394321764486)) (lf 16040583343) (lf 7449747535) (lf 16712130743)) (node (node (lf 963857191810515078) (lf 117659958689846) (lf 963857191810515078) (lf 963857191810515078)) (lf 1396149973036711974) (lf 2040021) (lf 3252619)) (node (node (lf 123705863938193) (lf 15301697636) (lf 123705863938193) (lf 123705863938193)) (lf 139100906021045) (lf 13134568224772871192612) (lf 3326271))) (node (node (node (lf 1543626759) (lf 86871082516496) (lf 1543626759) (lf 1543626759)) (lf 876591) (lf 56630687883271) (lf 7584194641)) (node (node (lf 5570207763) (lf 15033172003) (lf 5570207763) (lf 5570207763)) (lf 97318524493969) (lf 62128917192783) (lf 16980599003)) (node (node (lf 120409073885339) (lf 12885778496) (lf 120409073885339) (lf 120409073885339)) (lf 106115288719541) (lf 68725987057755) (lf 3375385)) (node (node (lf 1351717) (lf 136355548954736) (lf 1351717) (lf 1351717)) (lf 4362592315) (lf 131407143297191) (lf 3244363))) (node (node (node (lf 1122313) (lf 98966515908636) (lf 1122313) (lf 1122313)) (lf 4094009381) (lf 1630345) (lf 1007699)) (node (node (lf 29139004465157) (lf 98967321215016) (lf 29139004465157) (lf 29139004465157)) (lf 8855301943827497320616) (lf 15101206673) (lf 141304224653533)) (node (node (lf 103914386186381) (lf 1597547) (lf 103914386186381) (lf 103914386186381)) (lf 4094124059) (lf 139103322218701) (lf 3211559)) (node (lf 125906229436549) (lf 105015911309471) (lf 8121098281) (lf 3277149)))) (node (node (node (node (lf 1597573) (lf 3342703) (lf 1597573) (lf 1597573)) (lf 100617059360903) (lf 7121298999747529801888) (lf 139104396091565)) (node (node (lf 918828891648401540) (lf 10603749406) (lf 918828891648401540) (lf 918828891648401540)) (lf 7449468967) (lf 7315628109) (lf 9224480056518695862450)) (node (node (lf 3691175943) (lf 117659824472116) (lf 3691175943) (lf 3691175943)) (lf 99517816152213) (lf 188022327492678) (lf 141303956250849)) (node (node (lf 122608365592731) (lf 15772336214) (lf 122608365592731) (lf 122608365592731)) (lf 68723839311917) (lf 193520556802128) (lf 3506485))) (node (node (node (lf 10000375941) (lf 3391869) (lf 10000375941) (lf 10000375941)) (lf 101716705222823) (lf 14295867589) (lf 132507192058063)) (node (node (lf 44531361898505) (lf 12214255651) (lf 44531361898505) (lf 44531361898505)) (lf 35737416622121) (lf 7449731087) (lf 2039929)) (node (node (lf 18790662164) (lf 12214689846) (lf 18790662164) (lf 18790662164)) (lf 101717107957927) (lf 6241869907) (lf 3350935)) (node (node (lf 1008911880453079196) (lf 138553766936676) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 139101174472885) (lf 1099008066820260004) (lf 3440961))) (node (node (node (lf 4765048839) (lf 105562780467216) (lf 4765048839) (lf 4765048839)) (lf 1532077) (lf 13893165191) (lf 132507192107217)) (node (node (lf 14161191059) (lf 15435874339) (lf 14161191059) (lf 14161191059)) (lf 132503030849681) (lf 62128917192721) (lf 2072701)) (node (node (lf 981886983952621714) (lf 138551351017536) (lf 981886983952621714) (lf 981886983952621714)) (lf 136902151184567) (lf 53332555702301) (lf 3490073)) (node (lf 55528894341157) (lf 4362592287) (lf 1108012517094375590) (lf 3359055))) (node (node (node (lf 2751537157) (lf 13087506460) (lf 2751537157) (lf 2751537157)) (lf 12685025453) (lf 114362498449544) (lf 1666398938913718322)) (node (node (lf 117110136283283) (lf 13087604776) (lf 117110136283283) (lf 117110136283283)) (lf 3959857203) (lf 1728595) (lf 9445872513900345131228)) (node (node (lf 6936696433977169445004) (lf 16644595832) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 16845873339) (lf 121510330736797) (lf 3457321)) (node (lf 8412526040113556504708) (lf 860289795624386718) (lf 1007723) (lf 3375457)))) (node (node (node (node (lf 1335443) (lf 3391859) (lf 1335443) (lf 1335443)) (lf 6715398561535624495238) (lf 9445602264933327044768) (lf 139104127393965)) (node (node (lf 87420906365063) (lf 123155906297886) (lf 87420906365063) (lf 87420906365063)) (lf 91277957943850287122137102) (lf 15906480325) (lf 16712114357)) (node (node (lf 47832447049751) (lf 12080472116) (lf 47832447049751) (lf 47832447049751)) (lf 103915996881045) (lf 14430036119) (lf 1157563659344281824)) (node (node (lf 8191210140627843072142) (lf 125359358771296) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 68723570810909) (lf 15101304993) (lf 3424567))) (node (node (node (lf 13221666949) (lf 3539325) (lf 13221666949) (lf 13221666949)) (lf 828759099802173604) (lf 14295801989) (lf 1080995317913796814)) (node (node (lf 6493974569610265067656) (lf 548899) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 35737416605713) (lf 14966972615) (lf 17249018041)) (node (node (lf 1269787) (lf 138550679928886) (lf 1269787) (lf 1269787)) (lf 105015642742935) (lf 14967087323) (lf 3514795)) (node (node (lf 303139) (lf 136354877866086) (lf 303139) (lf 303139)) (lf 103915996946589) (lf 1099008066820014244) (lf 3547567))) (node (node (node (lf 13355786375) (lf 125353990062096) (lf 13355786375) (lf 13355786375)) (lf 1925295) (lf 127008023109831) (lf 141303419347121)) (node (node (lf 7748434236364146507923) (lf 1335403) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751766673) (lf 14027448465) (lf 1711436586065690684)) (node (node (lf 51129237020685) (lf 14362894422) (lf 51129237020685) (lf 51129237020685)) (lf 136901614280873) (lf 12839492372788972978204) (lf 3326235)) (node (lf 95119098552453) (lf 4228309023) (lf 8121016421) (lf 3359063))) (node (node (node (lf 9731907719) (lf 125354795368476) (lf 9731907719) (lf 9731907719)) (lf 11611185293) (lf 12175328519692063703106) (lf 2007251)) (node (node (lf 117110136283269) (lf 125355600674856) (lf 117110136283269) (lf 117110136283269)) (lf 12282405043) (lf 14698586323) (lf 9335178535360133824700)) (node (node (lf 8117414155484147122316) (lf 15034122336) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 16845856923) (lf 8265136760400524181660) (lf 3244331)) (node (lf 56628540153895) (lf 175926223028272) (lf 2056427) (lf 3490145)))) (node (node (node (node (lf 872488965) (lf 3424633) (lf 872488965) (lf 872488965)) (lf 26940786663461) (lf 581699) (lf 1957999)) (node (node (lf 113811198713999) (lf 15771877406) (lf 113811198713999) (lf 113811198713999)) (lf 12819226791) (lf 15906480269) (lf 16443547861)) (node (node (lf 118209782145171) (lf 105565330604086) (lf 118209782145171) (lf 118209782145171)) (lf 9002839869819446395028) (lf 1843415) (lf 3162371)) (node (node (lf 123705863954589) (lf 131956428636256) (lf 123705863954589) (lf 123705863954589)) (lf 106115557187765) (lf 15504023779) (lf 3277117))) (node (node (node (lf 1006706695) (lf 3441023) (lf 1006706695) (lf 1006706695)) (lf 828759099802157192) (lf 8412670172895966150788) (lf 62129856946257)) (node (node (lf 7674638256168252850312) (lf 1736739) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62125695639569) (lf 14966972559) (lf 8389615707)) (node (node (lf 87421711769747) (lf 117660629778496) (lf 87421711769747) (lf 87421711769747)) (lf 9076653869361651925142) (lf 14967070875) (lf 3211529)) (node (node (lf 1351843) (lf 16643981419) (lf 1351843) (lf 1351843)) (lf 7084401006900703232156) (lf 6912794663) (lf 3293511))) (node (node (node (lf 11208417415) (lf 86871887822876) (lf 11208417415) (lf 11208417415)) (lf 1417261) (lf 14027382981) (lf 1085498367919390896)) (node (node (lf 29139004465171) (lf 16643981347) (lf 29139004465171) (lf 29139004465171)) (lf 132504104607913) (lf 14027432081) (lf 1711436585126035516)) (node (node (lf 10478164980977407000588) (lf 15302418532) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 1116994424628740264) (lf 121510733455517) (lf 3522847)) (node (lf 125905424130181) (lf 106115691405471) (lf 8121016361) (lf 3539287))) (node (node (node (lf 11342585993) (lf 136349911810076) (lf 11342585993) (lf 11342585993)) (lf 15906218125) (lf 1695939) (lf 2023635)) (node (node (lf 954862087049461892) (lf 131952670539816) (lf 954862087049461892) (lf 954862087049461892)) (lf 12282388627) (lf 14698569875) (lf 25636585534)) (node (node (lf 1288063580369010702) (lf 1925332) (lf 1288063580369010702) (lf 1288063580369010702)) (lf 35738222026781) (lf 122610245099679) (lf 3457327)) (node (lf 88859811084653856798556166) (lf 141300197744817) (lf 68727060930605) (lf 3391845))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24ca4e6c4430a1d 0x21fa4e7c92d0bb6 0xdec1c486f70ae2 0xcec340834293a3) (w 0x1d2c41087f28677 0x4bc4e9c5910687 0xc6433c832293ab 0x3c40f083b70633)) (q (w 0x276617b833e93af 0x276e07881db0631 0xf5c4eec6bd0dfd 0x9d413b816e93bf) (w 0x278e33386fe93c3 0x14523ffc8310ffd 0x27963a3873b0fae 0x19cc37a49e78266))) (q (q (w 0x20ec3eb46f58df2 0x27a641d87928df3 0xbb409783290e8e 0x27b6418882e93d7) (w 0x164436a89ef8fe2 0x27ce300854d13e3 0x27d6035806f000d 0x16c62d886750b6d)) (q (w 0x9241ea81f3064d 0x1c9c3b0877703a6 0x1c38f87250e42 0x27de15480a88b6f) (w 0x27e6340868b0b95 0x2ea4fdc113025d 0x27f624480930132 0x5c40bc836d029d)))) (q (q (q (w 0x144437c8746829f 0x1bfc334832886db 0x1cdc41f879913ff 0x28063ed87dd0e66) (w 0xca2501c66d0a21 0x20ec41c4a0585da 0xc72504c82d140f 0xc12505c3210466)) (q (w 0x19b41c48a0d81c6 0x28460868514941f 0x284e39d88390e01 0x246448e86071225) (w 0x26143038978942b 0xf9412e4a179302 0x149c4864a1987be 0x24f250ec91b1437))) (q (q (w 0x28864a68a1f8a4e 0x1ac441c883b1035 0x289641887ac9447 0x2502513c82b0f89) (w 0x20ec3f74a298a46 0x164c516c8391457 0x1cec40a866e945f 0x1cec41c86fe902b)) (q (w 0x1e2a519c7ab1463 0x27a43c3478b9042 0x1cec41c86fa946b 0x10d430385ac946f) (w 0x1ccc40f86b09473 0x28ae51587d69477 0x1fda509ca130fdd 0x28fe3d98a3d8ff2))))) (q (q (q (q (w 0x28943c44a418b26 0x14cc1b4813c9487 0x1cc43c48306827b 0x14ce35e86fa86d3) (w 0x143c522c6670df5 0x292651d87f2948f 0x1bf2525ca2f0dfd 0x29041fc4a4d8d7a)) (q (w 0x293e1e586fe9483 0x20ec3d54a518d7a 0x1cc440e86b094a7 0x28ee51d87ae94ab) (w 0x175c4cb4a5787ee 0x1cec3d583f694b3 0x27a43d54a5b9072 0x297e168825c94bb))) (q (q (w 0x29561838a550f11 0xa341934a6185da 0xf2c1fb428d8522 0x298e16f84188523) (w 0x1bea532c2ed060d 0x181c37a4a678cd2 0x19e434386f094d3 0x1d6639b875894d7)) (q (w 0x29b6348869b1305 0x29be34e869b1219 0x1f2a538ca490b25 0x92423b877b0fda) (w 0x29d6104834094e7 0x3bc53bc2fb0639 0x12b42578a4694f3 0x12be16f8410895b)))) (q (q (q (w 0x1bca53dc3c3067d 0x1df253ec69d075e 0x20723bec2490e5e 0x143a53fc7891062) (w 0x82419d4a8193c6 0x1a743794a8387c6 0x1b2412e4a858776 0x1cdc3fb8592950f)) (q (w 0x2a2e31087009513 0x1e22546c26d04b9 0x25bc00d4a8f9062 0x183437a496f91c2) (w 0x6a549c5731523 0x1aac2e84a9585fe 0xeec18e4a978416 0x2a6e101833a9533))) (q (q (w 0x1c0254eca531071 0x290c1fc4a9f94b6 0xb440ea823e9543 0xc84346850a9547) (w 0x2a9635181dd086a 0x8fa553c3570d71 0x70411d4aa985be 0x208440f4aab837e)) (q (w 0x2abe36186fe955b 0x2ac633f868d0681 0x25ea559c6690dfd 0x2ade4bc8ab58bae) (w 0x92255cc5610911 0x83411e477b8ef6 0x2af638a86629577 0x1aac22a8a950681)))))) (q (q (q (q (q (w 0x19e43774a958416 0x13fc0a28542957f 0x2b0630f8700828b 0x1e2437f8669060d) (w 0x1eb439d87311072 0xb543324ac38f56 0x278c2884ac58c1e 0x1cec3eb8839158f)) (q (w 0x224400d4ac98fde 0x1ab41a04891910a 0x7040e188b11597 0x8fc13c865c959b) (w 0xbdc34e8a98959f 0x2b4616f823c9533 0x20ca569ca5d07e9 0x1b64182878b8f16))) (q (q (w 0x2b560718551072e 0xc2a56bc8211065 0x2b660e682bd1542 0x1eb456dc3cb07e9) (w 0xbb418287890e62 0x2b7e2a886d895bb 0x1b5a570c6bd0db1 0x16bc4bc4ae38d7a)) (q (w 0x2b9e50486d695cb 0xbb41e58ad3064d 0x2896512882e95a7 0x125c30d4ae987ea) (w 0x2bb629f858295d7 0x2bbe0cb8191096e 0x1a3a578c4350b65 0x1f5c2874af38d96)))) (q (q (q (w 0x289c4034af58e76 0xf34513c62d08ee 0x20fc3ee8a8095ef 0x1e5c3cc87330e6e) (w 0x1f6a57cc3cb064e 0x2bee41f87db9042 0x19b45278afd8a1e 0xfe257ccaf90cd2)) (q (w 0xf3c1fb4aff8712 0x20fc41087969603 0x2c0e37f83270f2f 0x1c3bb88190e49) (w 0x16cc13c861a960b 0x9e411f4b078b5a 0x972584c61b04e6 0x20843b64b0b8772))) (q (q (w 0x2c362a2850a8edb 0x1b52585c3a71615 0x1b62587c73b105a 0xbb41814b1193de) (w 0x2c5641786d69627 0x2c5e0a185610a85 0xc9a58cc6130b59 0xef412e4b1b85da)) (q (w 0x15cc55c43a98752 0xde01b84a09573 0x122412e801b0c2e 0x5d40a18141019a) (w 0x2c7655c83a902f2 0x122400d86c70289 0x2ae458e8089010a 0x28b437f41458336))))) (q (q (q (q (w 0x292e1e78a4a963f 0x35a396c72f0e59 0x195c575472f85f6 0x16bc11f85b304e6) (w 0x972575c35703ba 0xc7c18e83e704ea 0x6a590c2f713b2 0xbf43474b2381d6)) (q (w 0x2c9e3fc87dc964b 0x3ac53b4b298f32 0x2cae4ed801b14ef 0x972596c0eb1531) (w 0x3c454c4b2f85fa 0x2cc63f785909533 0x143c599c7d70e76 0x2cde35e86d4966b))) (q (q (w 0x1a3a59cc3cb1635 0x14f62c1853d0d8e 0x1b24244861704b9 0xea437a86f30d8e) (w 0xf5c5814ab99572 0x71c1834b3b8d7a 0x27be4f78594967b 0xfd259fc3dd0825)) (q (w 0x1b6251fc591147e 0x290c1fa4ae995d2 0x16425a0c3051487 0x9cc32d4b119622) (w 0x198c4c04b438cc6 0x1b5a5a2c52708c6 0xe2c1fc8b47944a 0x2d2e29389749693)))) (q (q (q (w 0x1454594cb290655 0x24925a6c11305da 0x11045a68b4f8a4e 0xd3c1aa86af143a) (w 0x2be45a74b5183e2 0x1abc5aaca2116a7 0x164a5abc1f10882 0x1fdc37d86d70c7e)) (q (w 0x1cc439b8839105e 0x1eac3d687b30e76 0x149c4784b598d7a 0x2d641fc82bd16b7) (w 0x2d663578a1d0716 0x28825aec5ff0dad 0x279a5acc6af16b2 0xab41fc4b5f821a))) (q (q (w 0x1cc458a4b618cc6 0xfe432d87ad0bf2 0x2d1429382ad1302 0x1abc50e838b08c6) (w 0xd2c5ac8a1f0b8e 0x2d2c5a886bd16ae 0x247c5a68906962b 0x82c1ab835916a6)) (q (w 0x7c42208b4b162a 0x71c0e68ae4962b 0x1eb439887890606 0xe2c5a483f90bf2) (w 0x1d4639c875095cb 0x2d2258ac4511629 0x196a5a8c2bd0bf6 0xab45a24b5388c6))))))) (q (q (q (q (q (q (w 0x26045a985f91692 0x2b4c4924b5196a2 0xe2c5a888f10416 0x2b4e35e85c703e2) (w 0x106420b83b11431 0xe842094b51833a 0x2d44168825d1432 0x2b544498871033a)) (q (w 0x81c49282ed1676 0x25fc0f881c10416 0xb8c4284b3b8d7a 0x178c114898100e2) (w 0x4ca5a9c2ad039a 0x1c419f8b598206 0xb8c12e885107ba 0x26025b1c97f05b2))) (q (q (w 0x1d345b18b658bc6 0x85c5a9876f0e6a 0x18c0f881c10532 0x133c2c9473591e2) (w 0x2cec2f188f08edf 0x171c59d8735168a 0x25e4569893d0cf2 0x1a5434b890d0d26)) (q (w 0x1cd658a86a50d72 0x2a9a569c4c50b29 0x1c940034aa78d2e 0x1a4c2d64b158e4e) (w 0xa7c14c84109677 0x198c249861c96a7 0x5040c94b638cba 0x1cc43f8859096cf)))) (q (q (q (w 0x1c40994b69905e 0x2db627d8af296d7 0x197a5b7c77d101d 0x2dce2628b718bf2) (w 0x7041088b2f067d 0x2dd617b831a965f 0x2cbc17e83730d1d 0x2dde10881c104ba)) (q (w 0x1e6a3b8c7390ee1 0x81c12e479b8e72 0x2dee1e186fc96f3 0x1e425bec14102e9) (w 0x2c1412447398e72 0x2c162fc86d48f23 0x9225bfc1e316e9 0x199c36a4b818eee))) (q (q (w 0x1f1e3e384769707 0x9725c2c39f04b9 0x20425c3c3b7074a 0x1b2459248119026) (w 0xa64117825d042e 0x8be0e086631686 0x4d22a1c1430a85 0x20c43a44b4380ce)) (q (w 0xd418e4b898f12 0x2e3613a831c9717 0x2dd25c7c669149d 0xd0c2ca4b918696) (w 0xd2c4ec4b93826a 0x2e5e30a85ae972b 0x1a5ccc10b0659 0x2caa38fc7210e3e))))) (q (q (q (q (w 0xd4591472186ae 0xd2c5c38b91063a 0x1d1c0994b2385ee 0x143a595c7d70e76) (w 0x2ca42894b9b8882 0x2e7e1e186fe973b 0x40c28a4ba1867e 0x40c1e18b949747)) (q (w 0x7041088b22974b 0x1cc44178ae09647 0x274e4e98132974f 0x12225d4c1a1081d) (w 0x2c740ba84df0286 0x1d2a58ec3a90336 0x2eae3d788219042 0xbf41bc4bad825e))) (q (q (w 0x2cb454c801a975f 0x2ec606c812e965b 0x1eac0978ba507ed 0x4344454bb38e8e) (w 0x2ede2288b4a976b 0x2dba5abc21116ae 0x1bfc149862d078e 0x171c5a24b6f8df6)) (q (w 0xaf457f8870968b 0x149c4bf88f11572 0x1abc3d58a1d089a 0x70410b834b084e) (w 0x1a4435286b900c6 0x2cec56c897895ff 0x2874478838901c6 0x149c23088710c2e)))) (q (q (q (w 0x109c3578ab90912 0x1b2412e86c70d22 0x2e241834ad98bee 0x113456c4bb9826a) (w 0x1f5c28784ef0d1e 0x17142208aff0e76 0x70410b832f0696 0x1a4435286b900c6)) (q (w 0x28845ab8b4515b3 0x2b6450f4aff8d5e 0x294c3eb4ad996ae 0x13bc1c4850f07f2) (w 0x260455c822f10e2 0x149c2318a1d12fe 0x110421386af089a 0x2d5c10b834b0b8a))) (q (q (w 0x1a4435c80630382 0x2bfc15686a50b8e 0x8be3578a2115b2 0x1abc117820b16a9) (w 0x8be5db81f10882 0x2eda529c2ed0655 0x149c492890d169a 0x1ae41178355069e)) (q (w 0x1a440f886a50882 0x2ae62288974845f 0x110456cc92515f2 0x1c1c49e8aff83e2) (w 0x1b8459d4b45845e 0x178c27789790d1e 0x1fbc39d87d70a1e 0x1104262845f0b26)))))) (q (q (q (q (q (w 0x2d5638189810d22 0x1b8424484311675 0x13bc4bc868f0d8e 0x1cec3eb850f0bc6) (w 0x1a4422084270fde 0x1b86381898112fe 0x21c41c48aa1141d 0x28442878893028a)) (q (w 0x283e4bf8441084e 0xe24449814510e1 0x1eac1fb83f9079e 0x214450787d70e76) (w 0x2d543708593099e 0x114422689750a7a 0x84419788f1057a 0x109c4868b450416))) (q (q (w 0x18c0e0858d0d4a 0x26044bf86910b8a 0x8bc383893d0e06 0x5141a58ad8828b) (w 0x1c1c49e81f10882 0x2be45db4145845e 0x24f40f884410a7b 0x278a370c22f0e0e)) (q (w 0x20e42878515174a 0x5642c84a0f8fae 0x1fbc5d983f915b3 0x2edc507873b0f56) (w 0x2cb44788871057a 0x109c37089250416 0x260403181c10882 0x8bc383893d0e06)))) (q (q (q (w 0x2c72370c6a5028a 0x214430a81e90062 0x2cec2d9889310e2 0xf3c1c484cf0a8a) (w 0xfe42c9859112f2 0x1eac3f785e307ee 0xaf4486897f0d22 0x7458a4b1d91e2)) (q (w 0xbfc124801b0eee 0xf345bb833f04be 0x40c08883c3078e 0x14544f184ef09e6) (w 0x1cec3eb88390a1e 0x11342308bb7163a 0x1104213820b0422 0x22fc2e280630382))) (q (q (w 0x26044bf897d12a2 0x1a4435281450e06 0x8bc383893d0dc2 0x51429e8924828b) (w 0x1c1c0f88441127a 0x19142c94145845e 0x5162938144845f 0x14f63f7883b141d)) (q (w 0x1916289866d0655 0x1912370c43d0b65 0x4ca3c9c7930fae 0x1e4a58ec3f91756) (w 0x1fdc2c847938226 0xfe43d987f78e6e 0x249429e8590965b 0x2ba229ec55115f2))))) (q (q (q (q (w 0x1a9428b8b950786 0x2ba228bc9850d7a 0x1af428b89250796 0x1a94220853d12ea) (w 0x26141c8855103e2 0x1c8228bc1450a4e 0x1a5c0e08207170e 0x21c45918afe8a7b)) (q (w 0x18c34b897f0a2e 0xc7228bc527084e 0x154406c8871075a 0xbac3368b35025e) (w 0x1f7439b87990656 0x2edc22081130a2a 0x1a5c1aa81f10e8e 0x5144c28517127a))) (q (q (w 0x1c862938211124a 0x1c8439d8793176d 0x7c42208211124a 0x154459847218a4e) (w 0x283c438873b0e6f 0x1a9422084271646 0x26144bf869700c6 0x2c3a3c9c1450a4e)) (q (w 0x25e43eb85510bf6 0x14f4575851510e2 0x249410b84670226 0x26043908bb70f26) (w 0x145c49e87110d7a 0x149c4bf89850e6a 0x70422084270d2e 0x145e0a285c500c6)))) (q (q (q (w 0x17ec4bc84611675 0x17140a289850bf2 0x49c0ce81788a7b 0xf740058035165e) (w 0x127c13c825d03d2 0x118459d85b3160e 0x18c0e086a50d26 0x1c861a7820b0b8a)) (q (w 0x24f439085e312f1 0xdec2a888710716 0x14f436a85450dae 0x23c44bf850d0c7a) (w 0x24345a689250416 0x7c40a289850a2e 0x12ec05447218882 0x6742078aef05ae))) (q (q (w 0x2b5459788710762 0x143c28a866d0206 0x1634352834f07c6 0x2494286897f00c6) (w 0x7c40a28985169a 0x28444498517121a 0xaf45a444bb8882 0x1cec3eb84bb127a)) (q (w 0x82c4788721105a 0x5144c28b4d124a 0x145c486844103e2 0x5144c286bd0a7a) (w 0x19e435a833e8977 0x1ad607281348a7b 0x1ccc00389f50e96 0x164c39387f30e4a)))))))) (q (q (q (q (q (q (q (w 0x2dbc12484a70eee 0xf3429e8ae5056a 0x277437d83c3078e 0x254445f86a50b72) (w 0x1af4388893d12fa 0xab45b9453d9302 0x20b41fc85930dae 0x14f2390c7ab0fde)) (q (w 0x19b427981030222 0x1f5c41c850f0a2a 0xe2c35e87210e76 0x14f64c08711127a) (w 0x23c429e82110975 0x11045a689250416 0x24342e285c703e2 0x5144c287350a2e))) (q (q (w 0x4fc0b941459572 0x51629381448977 0x20bc18286690db1 0x164a28bc7310f12) (w 0xcfa29ec5151456 0xb6c05e45c585d6 0x1c8611383f88b8f 0x1a3a392c17710bd)) (q (w 0x35a393c4f905fe 0xbfc398c0ed027e 0x82c475473389f2 0x1af436d4735923e) (w 0x1cee0a181728db7 0x13423a5ca430605 0x20343bbc7ed0fa6 0x1e4e1cb8b108f13)))) (q (q (q (w 0x1a3a3e9c5fb0da9 0x1b5a1bac37706ea 0x2a23ebc5ff072a 0xaec1fc47dd8542) (w 0x20be333850e8fe7 0x215241cc3ab1709 0x28d418249f580e2 0xfdc52e832c941f)) (q (w 0x1a5c1a586b89457 0x16cc24b85ae946b 0x29765d683f89487 0x1bfa55cc39107f1) (w 0x4c0934ad5879e 0xb2c41c4ae5802e 0x3ea574c4170826 0x9b418d4af98196))) (q (q (w 0x2bfe13986f10d0e 0x1bea587c09b017d 0x93c1f64b238c42 0x167c2e74b358496) (w 0x240934b458d4a 0x2e2c5c84b558016 0x47c4b74b5785ee 0x2dde086889296e7)) (q (w 0x2e161d083b104b9 0x93c17c81eb0635 0x18403183409717 0x2eb625c8638974b) (w 0x29ca5d9c27702f1 0x172a5dbc6270c52 0xa7c10c4bbb8b3e 0x2ef63468ab1067e))))) (q (q (q (q (w 0x105c20c83e11709 0x9745c28b3e977f 0x2cfe5df82d9059a 0x104c20c82d91431) (w 0x2f0e2fd86d69783 0x187c5e2c4410ba5 0x20064098800978f 0x20e450c8299082d)) (q (w 0xb5c50c4bc98756 0xaaa5e5c4130832 0x28641658bcd8136 0x2f2c1d588391792) (w 0x2f3e343831c9793 0xf741f082d904b9 0x173a5e8c4130832 0x84419e4bd38882))) (q (q (w 0x2f5e277851297ab 0x1b6440fcad7103d 0x2f6637c881a95af 0xde25edc3dd04b9) (w 0xb418c4bdd8282 0x5040b94bdf8056 0x2f8e30386f097c3 0x2f964c0862112f5)) (q (w 0x173a546c29b1519 0xbe4546405780ae 0xc8e20c831d0646 0x2f9e33a868b0635) (w 0x2fa633a868b063d 0x24a5f5c4e50cc5 0x1cb40034bed893e 0x2fbe35485ce8e5b)))) (q (q (q (w 0xb3441c4bf18b3e 0x179c2f289aa97e7 0x2fde10a834097eb 0x106420b83e11071) (w 0x2fee04d819697f3 0xfb25fec097017d 0x79c18f43ed86d6 0xa8c19e4bff8d42)) (q (w 0x276414f83409803 0x1b2412e8c0385ee 0x1aac5ea4c058cf6 0x302635589d8980f) (w 0xfb64ec8c0307d9 0x1ed25c6cb8d063d 0xa840cb47b58f6e 0xcea605c3e90676))) (q (q (w 0x13ac0604c0d8532 0x30460188178981f 0x2bee56a8afb0a21 0x2c841f64c138d7a) (w 0xfb617b831d1806 0x305602a805b016d 0x305e0d18a19082d 0x3066008800901f5)) (q (w 0x16b260dc05f0679 0x97260ec6090862 0x26da60fc3b30746 0x167c2e44c218bba) (w 0xf8460684169847 0x1d7e3db875e981b 0x2b52573cae713b9 0xf3c52d4c258d7a)))))) (q (q (q (q (q (w 0x2fcc5e84a5b984a 0xb6420c4bf397f2 0x1a0c2da4bf98756 0x17c43784c278dde) (w 0x104c18e83230d0e 0x9dc0f54323875e 0x13044fb4c298062 0x1f7602d87dc93ef)) (q (w 0x1b32614c1bf1851 0x17cc31d46cd8bee 0x18de2f986368c77 0x140222ec42708b9) (w 0x109421f45018852 0x85e0e08216887f 0x86210dc1c10435 0x17cc31c42198382))) (q (q (w 0x18662f886188c73 0x187230dc5f10c35 0x6fc0f5461d8be2 0x7a60df81e883d7) (w 0x7ba0f6c1bf03d9 0x1a5c5c841ef837e 0x2e563538b949723 0x2a3251ac6a71469)) (q (w 0x17cc5d64a8d837e 0x18162f48604975b 0x7fa100c1b90401 0x108427a41ff8372) (w 0x112620f844889eb 0x18b2216c41d0859 0x17b42ce462d8bd6 0x74e0db81d28b3b)))) (q (q (q (w 0x2aea541c1211505 0xd4c5514abb80f2 0x2bc634f8af09547 0x2d5a5cbc699172d) (w 0x1a7c3704b578696 0x309e34c8c268dc3 0x2b3a57fc3b915fd 0x1aac5974acf85aa)) (q (w 0x2c262f88b08965f 0x2f2a5c5c2591715 0x19fc5de4bcb8342 0x274634d89d0977b) (w 0x1e4a54ac4271529 0x17ac5db47938aa2 0x2f260d08bc8976f 0x2baa590cc031641))) (q (q (w 0x544fe4aeb8d2e 0x16de0db85b693fb 0x1a395c72b000d 0x1ca400347238e46) (w 0x1ca63b98248800f 0x9223b9c7750491 0x1dfc14b42498ef2 0x1dd63e18476852f)) (q (w 0x11da3bcc7c508ed 0x1f2c23b477f8f92 0x11de3e684768f87 0x13d2258c7cf0961) (w 0x1f8429a44f58faa 0x14d63f185348f8b 0x19ba2cec7fd0b39 0x20ec3ae466f902e))))) (q (q (q (q (w 0x12c641d84b08ebb 0x19ba3e2c83b0f89 0x204c3a0466f9062 0xa5e40982968e83) (w 0x1d6a3a7c7f90e9d 0x1edc3a1475b8f6e 0x1ca641487288e87 0x1c8a3bac8290ee9)) (q (w 0x20ac3b947239056 0x1de641587788ee7 0x1ef23b1c8190ec5 0x202c00347b79032) (w 0x9264058248800f 0x1d523bfc80b0efd 0x1fb43df47558fda 0x1efe3f687e88f7b))) (q (q (w 0x1f0a395c7ed0e55 0x1fb427a47c38fda 0x1e9e3d487a689eb 0x1daa3abc7a90ead) (w 0x1ea43c2476b8f52 0x11fe23f801a8f0b 0x6a214c4290035 0x22e400d4425884a)) (q (w 0x1f264b3801a8f53 0x6a20dc41b0035 0x10ac00d4427884e 0x11ee23d801a8857) (w 0x6a242c4850035 0x257c00d47cb91de 0x1f3e4a9801a8f9b 0x6a3eac93b0035)))) (q (q (q (w 0x25ac00d47e192e6 0x1fa64ab801a8fc7 0x6a3f6c9230035 0x256c00d47f992c6) (w 0x202e485801a8ffb 0x122200dc86f0035 0x22f424440198032 0x3e00784889027)) (q (w 0x204a00ac0150911 0x6d43d4448991b2 0x1f2646b87c88f53 0x10aa20dc8bb0835) (w 0xd34541442b838a 0x205e34b8b569027 0x1f2a2cec1bd0b39 0x23343e647cb9152))) (q (q (w 0x1f3e46087ce8f9b 0x1f823eac8b50fa9 0x23743f147e191ca 0x1fa646287e88fc7) (w 0x1fe23f6c8b10fd9 0x23243fe47f991a2 0x202e456880a8ffb 0x2bfa00dc8630035)) (q (w 0x2cbc19d48198d3a 0x20ae00489fc9053 0x1e4617882ef0f21 0x20c618583050396) (w 0x3c00a801912dd 0x1aac2e7483b9382 0xca245cc20b10df 0x1bca45dc8430f36))))))) (q (q (q (q (q (q (w 0xc7a45ec61904fa 0xc7a46bc1dd05f6 0x1a7417b88d983b6 0x24ac2f0893291df) (w 0x26bc2f089c89217 0x25e42f089809247 0x175c2f089b49277 0x22f645e86ee92a7)) (q (w 0x2f6a4abc20b0b95 0x106420982cb05ae 0x257e1f0841692b7 0x1bf24b1c6790de5) (w 0xd418d49678c3e 0x25ce5c582f912d7 0x104c40c829b04ba 0x5e2191c3230832))) (q (q (w 0x9e430c49fd9852 0x1bc4379831b0936 0x2a1a541c67b0d02 0x2a1e37a86f304e6) (w 0xc8e1d7869d0645 0xc7401a827903d5 0x1bd437986870636 0xbe44b9831c95ff)) (q (w 0xb5c165825c92e7 0x2d5e0828b14965f 0x2e2e26384cb08ed 0x4d25edc0eb0f9d) (w 0xaf41fc4c2b81c2 0x15fc27d8b16985b 0x47406b44fb8d8e 0x3ac09f82fb09fa)))) (q (q (q (w 0x15fe03b896e823b 0x23844e08b2f10b5 0x22640d08856962f 0x30be516859090af) (w 0xbd608282f50651 0x48c618c3e3067d 0x30ce35682f7068e 0x30d62f385e31359)) (q (w 0x186261bc34716e9 0xca261cc6f10936 0x1b243794c3b8cda 0xe74124879e987b) (w 0xe7600387448493 0x21aa3cfc5490b21 0x1caa61fc84f0336 0x643ea4c4181b6))) (q (q (w 0xc9a621c00f002a 0x7d41954c458cd2 0x21403d80c0988f 0x2ff603b8bfc9893) (w 0x103a625c6c507b5 0x135c0604c4d868e 0x313e042807b001e 0x3132628c347067d)) (q (w 0x132c2ca4c4d87c6 0x31561e986fe98a7 0x2c325abc10f16ad 0x6744234b0d81b2) (w 0x42c1944c57834a 0x316e503874698b3 0x1fbc3cd8a0713fd 0x1af45e149ff8ff6))))) (q (q (q (q (w 0x317e4c2897918bb 0x1b521cdc79d0735 0x1b0436c479d8bde 0x31245fe896e98c3) (w 0x31964f68b3698c7 0x1bf25b9c12516e5 0x1c02633c2870512 0xd82634c2870512)) (q (w 0x31ae18c832105ee 0xa1c1428c4518cd 0x13443ba87d0988b 0x31be4dd896918db) (w 0x9c216872d0f75 0xd1c18e4027883a 0xfa45e6441d85ee 0x1e163c284768f77))) (q (q (w 0xa1614382850659 0x3a23cec5e90f39 0xebc20e439d873a 0x1d444134bcd8d3a) (w 0x2fbe2288bee98e3 0xd1c34e83af16e9 0x11d423884d098e7 0x247c385893288e3)) (q (w 0x36c2ab44d1926e 0x1f1c3bf8b150fce 0x31de3078a1898eb 0x31e619086870de5) (w 0x31ee2f785eb0df5 0xf1c63ec6c50dfd 0x31e634e8c7898ff 0x1722640c6a31309)))) (q (q (q (w 0xdec1fa4c8388a2 0x1bea642c6f30786 0xfd2643c593094e 0x168c40a4c89878e) (w 0xbdc62845a38da2 0x314601c84248da3 0x1f32645c0ef0f99 0x32360078019002a)) (q (w 0x3202647c3cd07ed 0x1d3c0974c818d3a 0x324e07b87e09923 0x31424fec9fd18d5) (w 0x48c1a24c51837e 0x310e4a48c42992b 0x109a5bdc61f16f5 0x20143024c978032))) (q (q (w 0x203c31648058f86 0x326e3fd85909933 0x32762f2851b12f1 0x1ac43fbc7f71049) (w 0x1992650c545193f 0x322263bc41518ee 0xad43bd4c898702 0x8442e54ca3855e)) (q (w 0x543f44ca58c62 0x329e4c78019001e 0x1042654c3e10821 0x2622655c34707c6) (w 0x327664e8cad8bca 0x318a657c7b51911 0x146c4c14c638336 0x3274659c9931963)))))) (q (q (q (q (q (w 0x32d63da83f4993b 0xdfc519ca3307e9 0x32e663f8a72996f 0x1bda5d5cbab0269) (w 0x2e3c1944cbb8d92 0x1eac5c7c9e9140e 0x3d420e4cbd87ee 0x18b265fc6a3075a)) (q (w 0x68420a4cc1901a 0x68463b4cc385c6 0x31de38582e309d2 0x972662c61f0df5) (w 0x1b242e785c90546 0x1bd4379860f0d06 0x332632886f0998f 0x332e26a84dd1075))) (q (q (w 0x277a666c5d9136d 0xdbc4b94ccf8f2e 0x334e36486f099a3 0x1742617cc2f13b9) (w 0x2eac1fb4cd58c62 0x335e35e8b109757 0xfd266cc01518a1 0x11342e84b47968e)) (q (w 0xa9c41c4cdb8c5e 0x6845e58bc915d2 0x2f26266859495d3 0x97266ec5510b21) (w 0xc6a66fc2d9059a 0x164a670c1c3037e 0x339609a8ce38686 0x339e28c86890b9d)))) (q (q (q (w 0x33a607a80f70035 0x2142675c3ad0631 0x23044bf889315d2 0x218c1d68ce099db) (w 0x26f4574885899df 0x33c61aa86b895d3 0x114e2258453192d 0x26f400c80150fc5)) (q (w 0x1eac4f48328992f 0x33d6077842699e7 0x33a267bca2507f1 0xf2c5c74ce981de) (w 0x32f61e58cbc971f 0x25e467cc5d912f5 0x33f61e78a9e99f7 0x31224b5c96b0639))) (q (q (w 0x148464e4cff8336 0x164451686fa9a03 0x340e35e8621145b 0xc725eac3e917a9) (w 0x3272682c0f5170e 0x18e264ecd011696 0xd244954d01896a 0x19c11c4d0791ee)) (q (w 0xf240fd83269a13 0x2d5c0fe832a9a17 0x34363bd8b810e56 0x30404b80850fa9) (w 0xa405e4d0f817e 0xadc1fc4d11817e 0x3456101833c9a27 0x1c6268bc1db047d))))) (q (q (q (q (w 0xe2c36b4d198b1a 0x347651e88249a37 0x7aa68fc8030c09 0x15444f84d21886a) (w 0x2fc01480929a47 0x12dc22e4029817a 0x349638486ee8127 0x257a693c6070ddd)) (q (w 0x2f441d18c1f19be 0x2fde3558bf697a3 0x16c236ec6010db9 0x15402b4d298bf2) (w 0x34ae304866480af 0x1fbc696c6f90a21 0x34c633385109a5f 0x164a697cd2f0b21))) (q (q (w 0x178447f4d1d9a3a 0x1af43c94d3391ee 0x34de031833a9a6b 0x2a2a5e8c70b17a1) (w 0x199c6974d39879e 0x348269ecb111a77 0x2fa42d94d21886e 0x27be4f786de9a7f)) (q (w 0x16ba6a0c4f70a15 0x1ae26a1c60b03c6 0x5142e54d458d4a 0x167c2d741458b92) (w 0x35262cf8b3a9a8f 0x1f2a600c2a71801 0x2d126a5c0f701de 0x306c5ca4d4d842a)))) (q (q (q (w 0x1ae260dc2f70d4e 0x199c6964d4f8e06 0x292e2c98a4b0fde 0x2d426a8c05f0431) (w 0x1f2a6a9c3a1165e 0xcfc19e80cb00be 0x2c7e58f85909aab 0x355e352859f0289)) (q (w 0x12c26acc6230df5 0x1a4435c44ad895a 0x354c5e544b18e0e 0x684597840e9aa7) (w 0x357614c82189ab7 0x19926afc5630de9 0xedc5bf4d6189ca 0x358e0788bfe96ff))) (q (q (w 0x151c6b2c4f11a5d 0x1af451186fc9acf 0x35ae08985129ad3 0x35ac5eccbd90d61) (w 0x298a6b6c421083e 0x27a440d4a6386a6 0xca46b8c6b11adf 0x1a3a6bac2ed1ae7)) (q (w 0xbb41824d778b3e 0x35ee1e583289af3 0xc146becc910f1d 0x360635e866e9aff) (w 0xc6418e82fb18a1 0x3616071812e9b07 0x28026c1cd830a15 0x149c4a84d878796))))))))) (q (q (q (q (q (q (q (q (w 0x1ac457a881a9b13 0x362e40d86b095eb 0x36364a8851b12a9 0x36244b689211ada) (w 0x209c3da8ada9243 0x172256dc37b0d62 0x107c57a4d89889a 0x1aa46414af58842)) (q (w 0x20726c7c59f1907 0x1a8446b4ba7974e 0x364641286b091af 0x1bd26c9c27903d1) (w 0xed43794d95876a 0x36662d5850a9b2f 0x25725d3cba70d61 0x15c437b4d9b8bae))) (q (q (w 0xecc3784d9d8d36 0x36863b181d29b3f 0x2bc26d1c1a5017d 0x10d42d84da58b3e) (w 0x36a629089549b4f 0x31626d5c3550639 0x33cc1fa4c5985da 0x36b6176866e99e7)) (q (w 0x166262cc3d718b1 0x1ce41834daf8352 0x36ce25e86389b63 0x36aa6dac6070b5d) (w 0x10d42d64dab8d2e 0x108420f850e9b6f 0x36ee08981329b73 0x1bfc6b9c6691ae5)))) (q (q (q (w 0x2bd44aa4dbd9446 0x349e34c8d269b7f 0x4cc6c8c74f1b21 0x370e16f86649b83) (w 0x371635e8a23149d 0x334a51dca3b07f1 0x9fc30d4cd38c0e 0x37262cf85b29b8f)) (q (w 0xfca5f1c69917c5 0x11442e84dcb8796 0xe3c5ae4dcd8d52 0x35ee1768d7a96bb) (w 0x9f430d4dcf8226 0x374e1c583029ba3 0x3026eaca2f0e01 0x37662718dd78112))) (q (q (w 0x198a678c69719e1 0x19726edc63309aa 0x377e3328ddd896a 0x10d46f0c59f0b59) (w 0x37960858b6a9bc7 0x8ea6f3c6330cb9 0xf0c1a24de9841a 0x16cc6c985ac9bd7)) (q (w 0x8ea6c9c6770d12 0x77c2d94ded8416 0x1c245344def8b3e 0x37ce35683449be3) (w 0xd026a7c6911a9d 0x1a8418f4df58416 0x9dc0f44df785ee 0x28e62cf8a389bf3))))) (q (q (q (q (w 0x36fa6fdc3490639 0x7746fb4dbf8a36 0x36fc4a84dfd8692 0x37fe03e823a9b7f) (w 0xcaa700c38b07e9 0x643e74e039406 0x38164bf8015001e 0xf04338836b0679)) (q (w 0xc7c1378b871072 0x18e2703c2f70632 0xbe418d4e09853a 0xb1452f4e0b83ba) (w 0x18c4164865c94bf 0x8f2706c6f50752 0xcf2707c2070592 0x1aac5924e118d56))) (q (q (w 0xf441ea8a72964b 0x385635e89f09c27 0x22e270bc03903d1 0x1af45164e198b3e) (w 0xed438586f49c37 0x9741d48cba9c3b 0x13e4077872e9977 0x44c50183289c3f)) (q (w 0x325a710c6f913d2 0x157c64bc9bd001e 0x1e441824e238ade 0x1af41cb8ade8f23) (w 0x38962528c6c95bf 0x19d434183b50de1 0x10545ee8a5e9c4f 0x38a63458683033a)))) (q (q (q (w 0x2b1a715c4a50891 0x6ec6e94e2d8796 0x288c4f14dd3836e 0x2f661e78bd90a22) (w 0x175c4538dfd1195 0x149c45f4e2f8bbe 0x38ce3838cf09c63 0x38d62a883911621)) (q (w 0x8d271bc4410a29 0xf8468a4e3984de 0x1c415d8baa9a2b 0x1a8c07b88d89757) (w 0x29d60928a7491b3 0x232a71dc2090f51 0x38fe0ee8e3d8bae 0x31c409a4e418476))) (q (q (w 0x390e0338c718d62 0x22fa722c0ef117d 0x82472287a911b2 0x39161a482f70682) (w 0x391e0ed802b0475 0x40c724cd91025d 0x38c446f8e451c97 0x14c7204e4581b2)) (q (w 0x32c19c8e470f52 0x391435588cf0692 0x237a19cce3111be 0x1aac4678e311c7e) (w 0xf8454d4e419c8a 0x6d4720831b1072 0x19c41a482f711aa 0x8fa19cc3391c8a)))))) (q (q (q (q (q (w 0xfe409a82ad00ce 0x1ac441387b50ea2 0x237c19c88b301b2 0x19c418d837b1c62) (w 0xce61a482f71c8a 0x2f62720c29b046d 0x38fc19c4bd9821a 0x237c72286ab119e)) (q (w 0x1a8c45f43399c62 0x231c29188be9c7f 0x21845708551118f 0x6d45858b8711c6) (w 0x39161bd89ed11aa 0xcec08d81210f51 0x76c722820307d2 0x207471f831d063e))) (q (q (w 0xce41a482f70d62 0x220a71fce3111be 0x38c446f8e3f17b2 0x1ea40ed82369107) (w 0x300c19e811f0536 0x1ab41a48a750406 0x381c11b4e3f85ee 0x47c3d481db11de)) (q (w 0xce446a81b50682 0xbdc356834914ea 0x38bc46748ef9c7e 0x220c46188ef0416) (w 0x220e19c8e3111be 0x276419e80d11c75 0x75412e83dd06f2 0xc64338867303b6)))) (q (q (q (w 0x23540da8839063a 0x22cc19c834905ee 0x38f446748ef9106 0x23bc1f082031c22) (w 0xce46fe88831166 0x38c446f82f70692 0x220e272865e8673 0x229a477c2111775)) (q (w 0x38c446f83390bbe 0x232c31888ee94eb 0x1aac2f385e511b6 0x38c446f8a75119e) (w 0x2fc253ac339114e 0x1edc4044bbb88a2 0x16b42a28b0497e3 0x381e30f8532960b))) (q (q (w 0x1ea412e86cb0031 0x16b40f381e30c12 0x6d445f843515e2 0x236c3508a7511aa) (w 0x11342e582150bce 0x1794465859f0b92 0x237c2ef88cf0d56 0x6d619c88a71c62)) (q (w 0x6d434784ef1b01 0x1aac0de81bb1c0e 0x1a842ef88cf0b3e 0xce445385e51196) (w 0x6d617b8e3111be 0x181c2d68435117d 0x206c50381b511c6 0x167c35086b1103a))))) (q (q (q (q (w 0x177c46785e51196 0xce445385e711b6 0x14420dace3111be 0x1e243164339948a) (w 0x164424586fb190e 0x1c409a47898b26 0x2916346831e91c7 0x3c00a80190f51)) (q (w 0x29d6089832a8f53 0x2e5a594cb290a21 0x1ac446f4d8183c6 0x232a71dce311c5f) (w 0x75411b4e3d8bc2 0x391614e8bac9c7f 0x2c8a3cbc7970df9 0x181436b4e478d7a))) (q (q (w 0x33561038cd49c9b 0x206a727c51b117d 0x28de35e86b1146e 0x6e4413879b14e9) (w 0x230c0da88af0376 0x382a0dace3b1c9e 0x29d61a986a1073e 0x374e0da8dd31155)) (q (w 0x23542b7855f0f51 0x22e42338ad08f53 0x179446788a70416 0x19d434f88cb0bae) (w 0x11ac56848d58a16 0x179446788a70416 0x235421a88cb0bae 0x229c1058cda91ab)))) (q (q (q (w 0x38ee2eb85e5119e 0x229c16f8e070cbd 0x16b42cf88cf0bbe 0x38ec465869f086a) (w 0x1b5440d85f9140e 0x15143d484d50d62 0x19bc27789ed11aa 0x3646e988b3037a)) (q (w 0x2a3c18380e310c2 0x6d445581b70376 0x1ea645f852711be 0x16b42cf85db119d) (w 0x17ec465869f086a 0x21862a286d50bf2 0x38ee34f84350a15 0x1ea446d88611c7a))) (q (q (w 0x6f433784ef13da 0x149c46f830701b2 0x6dc0dd8a8f117e 0x2c123d4c1b51156) (w 0x236c46588d5086a 0x1aac46785db0bae 0x3643d486710cfa 0x6dc29388df060e)) (q (w 0x19bc27789ed117e 0x6ec0de81b51156 0x1ea65478dd31166 0x10d471d859f1609) (w 0x179446788cb0d3e 0x229c46f80d90bbe 0x1ea41a6834f060e 0x13bc4f688bf036e))))))) (q (q (q (q (q (q (w 0x6f40da88ab0cde 0x2a3c6e988b30376 0x21862938e2e8f53 0x44c19589e91036) (w 0x6ec0dc87a9115e 0x75c11f41b9917e 0x6e635e81b88f53 0x229e1fc82270269)) (q (w 0x22fc0dc881d10c1 0x218617e833c8373 0x1ae2457c2dd0479 0x9fc30c48b38d26) (w 0x6ec52a48bf893e 0x6de0da88ab036e 0x232e35383510d71 0x1e52467c6850a15))) (q (q (w 0xb1c58748d586d2 0x29561e783f491b7 0x6ec27886c30cdd 0x122c2ab41bb837a) (w 0x28f42c888c6837b 0x38c446f86b1104a 0x321c252882e960b 0x122c3f28775105f)) (q (w 0x281c51e8593037a 0x206c41281bb0df2 0x6dc35880e3103a 0x22ac0dc88d3116e) (w 0x2c1471888df036a 0x6de35588ee836b 0x2f720dac1b5118d 0x13142c941b985fa)))) (q (q (q (w 0x14545e383388377 0xcf4081868b1157 0x18ea45bc6ab0676 0x231e32e8665096a) (w 0x234e30684e10cc9 0x230a46fc3b51525 0x16720dac1b51c9e 0x127c6e344238846)) (q (w 0x230e1a58c1a8b3b 0x51246fc70b11bd 0x1aac5ea41458d4a 0x2c163508b7e91df) (w 0x382a5bfc69919a5 0xd1c5f94bc78d42 0x2a0e3388a8297ab 0x2ba25f9c6a31a09))) (q (q (w 0x1a7457f4ae991ba 0x306e3518d8295ff 0x38a2669c19b1a1d 0x2c0804d05838a) (w 0x12042c440fd81fa 0x19f42e841018b0a 0x17d468245858b9a 0x177c2f289a48b13)) (q (w 0x240403f885a8b9b 0x240403c896e8ba3 0x343e0e68a609a0b 0x126624a849902e9) (w 0x31026c1c1d518e5 0x3662620c1b501c2 0x1bcc37a8c790d0a 0x3d41dd85711b33))))) (q (q (q (q (w 0x336600c8cd89b8f 0x8c423486630c66 0xe424b81eb0c32 0x9e4285831d04ba) (w 0x1a1c36486c7037e 0x31e437a85f70d0a 0x15c407a83bb150a 0x22fc0bc42318d36)) (q (w 0xc1a45fc6f50bef 0xb6c3324c7983a2 0x15845424dd38c1e 0x125c37a4a858d8e) (w 0x27a437c8e029c17 0x13cc08385129c53 0x38c627285989c5f 0x323271ec1130261))) (q (q (w 0xee437a4c8d9352 0x3140134e4f8c1e 0x9e0da81350266 0x33d2062c1070a21) (w 0x11842854cf581ee 0x242729ccf51ca3 0x246283803b093a 0x21fa24ec55119ad)) (q (w 0xf5c5634e558aa2 0x15a42cc4e57822e 0xd3419d44e189c2 0x199c6ac4e5987c6) (w 0x28be5178b229cb7 0x1ac26fdc2f71bf5 0x1b0c37d4ad795ae 0x397e08683389cbb)))) (q (q (q (w 0x1bf2730c10d0a21 0x1f042244e639ae6 0x19d4344850a9ccb 0x164c24585909ccf) (w 0x2dbe0da8b6e9cd3 0x20c25dbc1b5176d 0x6d438f4831836a 0x1e0da80068e3f)) (q (w 0x1cb2391c1b50e45 0x6d458a472d836a 0x1cae0da872a962b 0x1df23bdc1b50ef5) (w 0x6d45c0477d836a 0x1ca60da87289703 0x32e23b9c1b50ee5 0x6d45394cb9836a))) (q (q (w 0x328e0da8ca294e7 0x31d2124c1b50491 0x6d41ce4c75836a 0x2d5e0da8b56873b) (w 0x384a686c1b51a19 0x6d43c84e13836a 0x1e46104823c836b 0x39ae4c287031301)) (q (w 0x2d02736c7031195 0x11da737c3cf1566 0x1da40ff4e719cd2 0x175c4964e738e56) (w 0x1dfc3f34e759256 0x1cb273bc1bd0fcf 0x37c0be817f008e 0x1f940de80e702a6)))))) (q (q (q (q (q (w 0x39a425384770eea 0x1d742f585910b26 0x11e3d98a3d0f56 0x37e4c48da51315) (w 0x2ab4358896d008d 0x277438083f50f5e 0x54e73783cf155e 0x29ca0bfc72b0ef5)) (q (w 0x353a3aecc6d056e 0x36e46d44e798d4e 0xfd43d580470df2 0x27745578e6f02a6) (w 0xd02023c3cf0e02 0x167c4ab415393f2 0x39be31d865e9b53 0xf3c0238cb51085))) (q (q (w 0xd04101825c808f 0x32d633d86870d92 0x197a73dc6070e39 0x1cf273ec27904da) (w 0x1d9239ec0730e3e 0x39b23b2c1d30e56 0x543fe4e6d8d22 0x39fe4ce8019001e)) (q (w 0x2c6a740c72d08ed 0x7ec31483d50f2e 0x139430386648f2f 0x382e24a8e0a9d07) (w 0x8da742c1cd060d 0x2afa743c23d005a 0x38c4384abf8d0e 0x9fc13e81789d13)))) (q (q (q (w 0x2de60e08b789d17 0x3a363ba87e50aa9 0xc0c18280250ec9 0x1d961a48b74804b) (w 0x23626fac6ab1be9 0x3dc2854e8f8692 0x1a2c1bc4e918d46 0x44c1944e938d06)) (q (w 0x17cc0a24e9585da 0x14a44ce4e978bea 0xb7c47e4e979d2e 0x3a662f085e5137a) (w 0x36da74dc6ab1b51 0x36de2fa85f10d3e 0x26a274ec3c313b9 0x25fc74c8e9f9b6e))) (q (q (w 0x255e35589569d33 0x1722750c4410b09 0x1122751c5cb00c6 0x26f2752c7c70f6e) (w 0x177c47e82df0bb6 0x3a9e0fb8b1a91fb 0x2e6247ec8fd1381 0x17fc5394b9983ee)) (q (w 0x3aa60e6830a8bff 0x3aae19e8d51067d 0xbdc3688d510679 0x3ab6293897e9aa3) (w 0x3a5c4d948fd91fa 0x3a644e048fd91fa 0x44c71448fd91fa 0x3a6608985149d2f))))) (q (q (q (q (w 0x2e8a732c72d1cc9 0x174c5d1c3450882 0x385c2d64eaf8d56 0x13cc3374eb18b5e) (w 0x45608a85109d67 0x267438784eb0cb5 0x17d42f885f3028a 0x3ade291897e9d6b)) (q (w 0x199c4f183cd0f11 0x1be45038a3d0a1e 0x263c358881b104a 0x2b42dc84510882) (w 0x270475b899d0c7a 0x94417282e71d6a 0xb9e12b88fd1292 0x5323c4c1171979))) (q (q (w 0x227c0cb81990336 0x4402f805b0f12 0xfac10b898f0b06 0x161435586a91262) (w 0x120c12d85f30b92 0x3adc15685f5090e 0x252412b825105ca 0x44c65e405b91fa)) (q (w 0x85e6c38514829b 0x372a02dc2e700b5 0x17cc4ab4251855a 0xf2c52b42578bea) (w 0x5144e082571262 0x267415685f50be6 0x96e02d88fd1292 0x1e6c5038ab3064d)))) (q (q (q (w 0x7c41e588271036 0x35aa172c8fd1292 0x209c3cd81131876 0xf2c173c81b0df2) (w 0x16143548441131e 0x17d42f982e50b96 0xb9635888fd1292 0x96c17285291381)) (q (w 0x96c12b893084b7 0x281c540405b80b6 0x15142c842578df2 0xb9617b833c84b7) (w 0x29ca1f5c5d71d3d 0xe1c3be44838526 0x3ab44e0448786fa 0x5d401781728beb))) (q (q (w 0x1e2633c833c805f 0x227e1e181030689 0x295a47ec7631701 0x1a0418d4931855a) (w 0xfac4d949578ce2 0x16e2fa897f00b6 0x361c50188bb0e01 0x2c0a1f5c1130796)) (q (w 0x361c10b8a030b86 0x17d608983cb07d6 0xc2a4c7c547176d 0x280c45d49b3838e) (w 0x2944540ca011177 0xc0a528c3cb0226 0x3746864b03839a 0x17cc32e4c3b81ca)))))))) (q (q (q (q (q (q (q (w 0x32f64de805b0be2 0x13147568a711381 0x17c42f9805b0cbe 0x35461a38d509d3f) (w 0x252438a8e9f1339 0xbbc1814949937a 0x3ad631386fa9d3f 0x34624a4c9491979)) (q (w 0x200a65ec6cf07e2 0x1cac6514d198e52 0x32f67568cbc9d6f 0x13e417f811b0e61) (w 0x32f4441899c8e63 0x26f402d85f10be6 0x17c42f9865d1292 0x29c2441c9bd00b6))) (q (q (w 0x17cc32f8949898a 0x1c244ce805b0be2 0x27044de8883138a 0x17c42f9865d1d5a) (w 0x2c5202dc9bd00b6 0xc1a2f8cb8103ea 0x151c5c545f39406 0x1cb2441c5910b26)) (q (w 0x1b5a4cec1070222 0x164a4dec6c1070a 0xd3420b49c59716 0x114021864494e3) (w 0x166265ec1130c8b 0x1dcc3b34eb989ce 0x3af61e183f49d77 0x1dea75dcebb03fd)))) (q (q (q (w 0x29c275fc3cd078e 0x36dc4bf4a7187c6 0x270402d85e11352 0x23c0bc405b9d5a) (w 0x1c342b58d9492ff 0x27060f8832c9353 0x2f226cac4a714e5 0x87c1814bc98a9a)) (q (w 0x1e6c39c83f31636 0x7c458d421f8f6a 0x3ab60f782389b6f 0x2ca2760c1c714c1) (w 0x4440984ec385da 0x1cac75f4ec580d6 0x3b26133877a9d8f 0x143c765c4ab0a65))) (q (q (w 0x3b3e1548bac9d9b 0x1612768c6030dad 0x3ea769c2110c62 0x3b565e68c73006a) (w 0x1c342b58e31117d 0x1dc6694ed78352 0x1aec37d4cd38faa 0x1b0436b4ed98dee)) (q (w 0x6740d488968d83 0x24ac5e689ae9db7 0x3b7e0a081909dbb 0x17bc770cd1b128d) (w 0xe241854ee38bd2 0x3b9e14983da9dcb 0x23a76bc3b51dad 0x1b1c26984e7001e))))) (q (q (q (q (w 0x16640bc827f0c26 0x26a41da86990de6 0x16c0d4870d0ad6 0xe1c0e7830a89a7) (w 0x3bae1c78ed09dd3 0x1b02560cac10b09 0x1c2c53446c18702 0x301602d8c049ddb)) (q (w 0x2e82777c2150b9d 0x9725d0c67b0d76 0xd041ee83e10382 0x2052778c05b067e) (w 0xc2a779c5ef0bda 0x315277ac1c9070e 0x1b0c23b4c558d8a 0x31f61e88c7c9def))) (q (q (w 0x1bfa77cc09700c9 0x247a77dc6c506ca 0x16c277ec869076a 0xe1474f4eff8c0e) (w 0x1c2438589409d3f 0x37e60188df89e03 0x3c0e0e181c10679 0x3c160e483930615)) (q (w 0x3c1e48887091231 0x24ca784c6830b59 0x7a2785c9290e12 0x5641fa4f0d8c2a) (w 0x97602d825c9e1f 0x2862415c05b1055 0x16c4144a1980b6 0x2c8602d8b209053)))) (q (q (q (w 0x2baa5a8c05b16a1 0x16c5b14aeb80b6 0xea602d83a896c7 0x2c1a5c3c05b170d) (w 0x16c41c4b0780b6 0x2e1602d8b849073 0x2f025dfc05b177d 0x16c5ea4bc180b6)) (q (w 0x2a3602d8a8c97ab 0x305a5e5c05b1795 0x16c60f4c1780b6 0x2c2e02d8b0a983f) (w 0x3a1f6c05b07d9 0x16c191400f80b6 0x256e02d895a8647 0x2cba543c05b150d))) (q (q (w 0x16c00a4b2f80b6 0x6602d8018802b 0x331a63bc05b18ed 0x16c6274cc780b6) (w 0x2fce02d8bf2989f 0x2f4266fc05b19bd 0x16c59f4bd180b6 0x114e02d8452967f)) (q (w 0x354a6adc05b1ab5 0x16c52f4d5380b6 0x383602d8e0c94bf 0x336265dc05b1975) (w 0x16c5bc4cd980b6 0x16e02d8cb496f3 0x2f5265ac26b1c25 0x3c4054f118e2a)))))) (q (q (q (q (q (w 0x3c56090833a9e27 0xe6a78bc3c90ef5 0x18c43dd439b8e52 0x1c723ddc211059e) (w 0x643f04f198c1e 0x252c0ce887c9e37 0x6840ce88449e3b 0xb7c5384845987e)) (q (w 0x30fe30f866294e3 0x34fa289c4410a25 0x217a69fc1dd0d42 0x3b6e76d88750346) (w 0x3c4a78fc2031071 0x16ba789c019002a 0x16c2790c1d90c16 0x103a791c1d90c16))) (q (q (w 0x1f2a792ca1914be 0x297a793c00f0032 0x3ca620c841307ba 0xe8c60f8a5f12bd) (w 0xe2c36f495f9e52 0x3cae33483028dbf 0x3c6e00780151e35 0x3cb61be83870ef5)) (q (w 0x1f32797c39110c9 0x1b62798c1210236 0x6fc18f4f2b9e56 0x22430c4f338386) (w 0x3cd60bc86f7010e 0x3cde26b844d08dd 0x372279cc2e10479 0xd026e4c6a103ba)))) (q (q (q (w 0x2da572c1c115ca 0x1a409940b78136 0xb2416a825c9e77 0x3cfe0868d849e7b) (w 0x5cc043814104b9 0x22327a0c3a902f2 0x222a7a1c19f0352 0x7743b24f458346)) (q (w 0xf9c12e47658d42 0x2840324f4787d2 0x5400d4f49840a 0xea27a5c00f0032) (w 0x2240608179058e 0x43442f4f4d89be 0x3d46249846e9e9f 0x10427a9c2ff1015))) (q (q (w 0x73c1814f55983e 0x547934f57870e 0x3d661ee825c9e4f 0x9727adc2f71be9) (w 0x22e27aec3a917c2 0x7fa7afcdf50d16 0x82c7084f618516 0x5cc0a08f249ec7)) (q (w 0x24a2792c40f05a2 0x31cc4724f459e8a 0x82478a4f65837e 0xebc5e78a7c9ecf) (w 0x3cf411e4bcf8d3a 0x29d452f823e9ed3 0xb4450c4f6b83ba 0x3d661f08f589edb))))) (q (q (q (q (w 0x3dbe08d81210ff9 0x2a6a7b8c6250df9 0xa6c11a4f7387d2 0x2eb46d44f759616) (w 0x3da26d4c6ab1c32 0x3d7c6fa846705fa 0x9a41814f698416 0x1bf432083f29eef)) (q (w 0xe2c36b87d71d7e 0x13642cc46418d7a 0x1c5459f4f798e12 0x3d1c5b3825c967f) (w 0x3dee63383f296cf 0x3df60e18df511a1 0x349c30386991e11 0x3a1c0f782369eff))) (q (q (w 0x2a5654a8f5e9f03 0x3b5a7c1c4d50c75 0x337c20a44d389a6 0x2efc1628b849daf) (w 0x46c4b74f299e52 0x2eb42e54f858242 0xee2ce803a9f0f 0x2eb27c4c1110e55)) (q (w 0x27e419d8f8b854e 0x3d7e1058f5f1bea 0xbdc5c68ef107d9 0xe6e135839a9f1b) (w 0x304a7c7cd151071 0x38e44ab4c13821a 0xc5c7ba4e3983aa 0x3e3e17b8f8e9eeb)))) (q (q (q (w 0x22e41538f691759 0xd04345833b13f2 0x743954f698d4e 0x3e4e22e846e9f23) (w 0x3ce27cac1d9172d 0x18c42e54f3980fe 0xb24102823c9f2f 0x3e6e2be883a9f33)) (q (w 0x216a7bcc57d1ef1 0x185412e4f9d817e 0x2f9c5cb825c9f3f 0x8fc14c8b0b178e) (w 0x6942074bc78476 0x7745558bc69f43 0x37a603c8de8978f 0x340423c843f08dd))) (q (q (w 0x383c2338cd49a03 0xbe40ea825c9f47 0x14f27d2c31d0632 0x2baa7d3c4c70886) (w 0x17f42ff4aeb88d6 0x3ea614786fc8bff 0x3ca27d5c2b307ed 0x8244b74f298352)) (q (w 0x3d967b288b49f5b 0x3ebe30484310b61 0x3dea29bc5370aed 0x187c2c24f7b879a) (w 0x3ece4ce84769f63 0x3ed60ef84390b61 0xee0ef84390076 0x3ede338867d0b65))))))) (q (q (q (q (q (q (w 0xc2a7dcc1df0872 0x2e942134fbb9afa 0x3c940c681729f7b 0x181668c8604831b) (w 0x218268cc4cf0b29 0xd12430ca5f07fe 0x13743324f2587d2 0x3ca61a68f289f7f)) (q (w 0x5c27e0c6931195 0x70411b41718286 0x119c11e4fc3837e 0x3a027e2c20b1172) (w 0x174a740c4470886 0x11047d84fc78d16 0xb4c163825c9f63 0x23f647e81d29f93))) (q (q (w 0x24d27e5c06d1d8d 0x293c30f89b71d36 0x293e3618e5d1646 0x2e727e6c2b1153d) (w 0x22fa5cec1fd088e 0x15cc7a64fcf8752 0x3c5e1e28f169e9b 0x1a2c17e8f9704b9)) (q (w 0x3f463558f47068a 0x184c2188f090ddd 0x8c1854f098d32 0x183c7ac84109fa7) (w 0x8fa7eac34d05be 0xea46634fd780fe 0x1d1c0974fd999aa 0x3f76086812e9fb7)))) (q (q (q (w 0x23727efc3a90de5 0x104a7f0c1bf1b6a 0x3db60ce8b511eda 0x2e727f1ccc50289) (w 0xa6c5434b9d8232 0xc8c2cb8afe9fcb 0x30e45434323875e 0x2cbc16582d70d92)) (q (w 0x13a433242d7882a 0x1dbc1a188e28b2f 0xb8c2748c3e9873 0x104c1d988289fcf) (w 0xc2a7f4c3e30346 0xe8c5974feb86f6 0xf8c0d0895b082e 0x3fbe78288309fdb))) (q (q (w 0xc2a7f8c61f0289 0x18bc2c24ff38e72 0x2f7412e4ff5889a 0x3fe61088fd09fef) (w 0x28627fdcb890261 0x3ff637884110c1e 0x198a7ffc27503d1 0x332c66f90018c5e)) (q (w 0x238436386c91076 0x4016317865aa007 0x10c470b90031b3d 0x1a6430385ad0b5e) (w 0xa642c24d9f8b3e 0x16b478685b29c2f 0x79c2d94f0d8d32 0x377c66c50038872))))) (q (q (q (q (w 0x16b43638cdf0862 0x17944cb4cd98b5e 0x36d2803c8f51bbf 0x17944668db58d32) (w 0x40260df81c51152 0x21f25facbf51a65 0x3842699c8650bce 0x297c11e500b85fa)) (q (w 0x1a0c66c500d9556 0x181c34c8be316fe 0x267c2f0899699b3 0x244c2f288e6a01f) (w 0x24642f388e6a023 0x23e42f389b4a027 0x37be21c8deea02b 0x226280bc5e10f99))) (q (q (w 0x3d6449a501999b2 0x407614e81b6a037 0x23a80fcf870b9d 0x30d44e35021965e) (w 0x40960658828a047 0x3842813c10d1145 0xbdc1058d831eb2 0x2f4c287502986a6)) (q (w 0xd141088ff697a7 0x135c6314ff78d56 0x50c09f80891076 0x3d62815c17302f2) (w 0x17744e3502d9b06 0x87480488dca05f 0x286476b50318bce 0x44c0868f44a067)))) (q (q (q (w 0x36047ac8d549e8b 0xd1c5e682f72006 0x4054474859f0d56 0x245a6aac69d11ee) (w 0xf8c7814dad9b5a 0xd341018f809e07 0x40d65c4830a9f03 0x22a447f85db1aa9)) (q (w 0x26ac2ed89a49aab 0x40e61418feea06f 0x310a81dcb7f19bd 0x2f8c32e86c70c5e) (w 0x16b413a826d1c16 0x181c2cf85af1d62 0x250c4a589450d32 0x8742f285e70bbe))) (q (q (w 0x40fe101823ca07b 0x400258cc4311631 0x135432d500189aa 0x97462186312083) (w 0x22d45f18b7f0d8e 0x117c70b4b7f8c0e 0x2c2c318865b0cba 0x36042d6843116fe)) (q (w 0x22d42ef89450b3e 0x16a22fc6070d3a 0x331a02dc6831f2a 0x1b1c372883b089a) (w 0x158437946e591c2 0x1b9633d86e496ff 0x18c4317848904b9 0x1a0c36386c9028a)))))) (q (q (q (q (q (w 0x4012621c60d0c1e 0x1b943794e1789aa 0x3d1c7fb46e58dea 0x4016307825c9fef) (w 0x1a0c3648ca50dea 0xb3c58750438de6 0x54e3558152a08b 0x5e40a1808d1075)) (q (w 0x18bc6c4504782e6 0x412614c865c9b13 0x196a0dcc1b904b9 0xa8c824504b8c66) (w 0x413654e8ab2a093 0x1992666cccd1359 0x3ac42d7846904da 0x3ac413a85aea09f))) (q (q (w 0x1a6433d867d17c6 0x2cea828c7030c0e 0x158437b504fa09e 0x7c47d850538d8e) (w 0x1bec1e38bb69f63 0x329412e50558dfe 0x279a82bc6830d92 0x1a0c75850598882)) (q (w 0x417626b80b8a0b7 0x3f8e34186bb1fc5 0x20a282fc4c70b25 0x13242c950619e8e) (w 0x50c62780fea0c7 0x9cc13f8175019a 0x3cb2627c19b0c2e 0x1b247cf50658e56)))) (q (q (q (w 0x18547a381b89f3f 0x15cc37741b98dee 0x1f0c75f50678c26 0x416e82d86eea0d3) (w 0x2712835ca670605 0x1ac09949c58efa 0x41be1bd88bea0db 0xea43798f9f0de9)) (q (w 0x3c961088f249f3f 0x3e7a838c2b31e59 0x22425050738ad6 0x184c218857309be) (w 0x41de0e48302a0eb 0x3c925a0d04d1681 0x15042804f258d56 0x2acc182454181aa))) (q (q (w 0x1eac3d68a07151e 0x15041bc43f387e6 0x3a3a2a0c2fd164a 0xd247ad4e8f85ee) (w 0x371e3508dc69eb7 0x3cda469c70911a5 0x7147f04f3780fe 0x400e35090029fc3)) (q (w 0x3292741c7091d05 0x1a648334ca58d56 0x419e2788e60a09b 0x3992673c6a919cd) (w 0x70c5724e65883e 0x3e3e1a98f8e95cb 0x2cfa7b5c3531ed5 0x1f401d4b3f8352))))) (q (q (q (q (w 0x257e1a6895e8077 0x3e7a7d2cce11f49 0x1a648394f9f8d32 0x2c867998b20a0e7) (w 0x3a92729c6a31ca5 0x102c4304ea5883e 0x3fa63868fe890c3 0x3a022ffc5e90bfd)) (q (w 0x1c2c7ea4e81883e 0xfb679983ec9fab 0x2e82048c5090121 0xc4c7ba4ba18d0e) (w 0xc8e38683228627 0x40f27a6c07f1e99 0x6740c6445f88be 0x3dd60cd902a831b))) (q (q (w 0x6e2815c693209d 0x31ec5b741b98d32 0x1a741dd8a7696df 0x11ac7cc8618a09f) (w 0x338417c825d092e 0x306c004827903d6 0x1bdc346850b0b56 0x1a742b8831d0d0e)) (q (w 0x16ae1dd80f50632 0x3f82118cdc70461 0x4346974c1b8d32 0x6e61d481b89b8f) (w 0x35327f0c6a51a9d 0xf0c1fb4ba5974a 0x41ee58586f6a0f3 0x1bcc37a86c92009)))) (q (q (q (w 0x11ba83ec3a9200b 0x2e6c45c507f889e 0x19ec3438344a103 0x3e6e2bd8f9aa107) (w 0x3012842c6830ded 0x1a745f1831b03c6 0x1884732508785ee 0x2fec5b350898c46)) (q (w 0x2fc43164bfb9e8e 0x3b263958ec897e3 0x3be20a5c14b06f1 0x72c183508b88aa) (w 0x2d065a083f4a11b 0xabc15a8efb0491 0x11ba847c3f707ea 0x4172848c13300ce))) (q (q (w 0x67c2cc505d813a 0x42563128a9ea127 0x4ca57dc10d15f5 0x27a437c8821197a) (w 0x3f2284bc7ab0f5e 0x3f2619e823d05fa 0xe9c5858f3d207d 0x1df26fdc69d1bf6)) (q (w 0x3e9281fc2b90566 0x17943e650999616 0x221c2f28898a137 0x23dc2eb88f8a13b) (w 0x177c4cc45cd8b9a 0x21da850c8f5213f 0x21e2851c8650bca 0x23fa852c8650bbe)))))))))) (q (q (q (q (q (q (w 0x267a853c5db0bbe 0x22a2854c8f50bce 0x179c4dd5031a062 0x42b62f38932a157) (w 0x179449550af91d2 0xcfa859c8e92163 0x23a285ac67d0d16 0x3ac285bc92d0bbe)) (q (w 0x351e2cf8d4704ea 0x42e648985d71229 0x1c0285dca591331 0x1a2c30f83450786) (w 0x110408185cf0b0a 0x1be4503850f0a22 0xf2c71050bd8d56 0x43062dd850ea17f))) (q (q (w 0x21da84cc69d2131 0x30f412e50c38bae 0x2342862c69d1616 0x40da863c8cd0bae) (w 0x19d4379503792a6 0x178446650c98d06 0xa9c6d450cb91ba 0x24642ed89149b53)) (q (w 0x24c61e18930a19b 0x43141018e410679 0x3edc0e286e90dda 0x77434c85b30b62) (w 0x1d941dc834905ee 0x193c32986f09c83 0x1d4409a806708de 0x164451687fb0d76)))) (q (q (q (w 0x233c37b50cf8c3e 0x41f4381864d1306 0x433e1d490cf0a8a 0x2a4c2b085711c09) (w 0x20ea868c6ab2086 0x193482990d3885e 0xea46c485c9219e 0x2aca867c7031306)) (q (w 0x3bd4083806f1d8e 0x4bc09a8ec5060e 0x2c9c3a887391082 0x25b4220850f0fbe) (w 0x24044d681cd219e 0x434438189bf1236 0x1aac6528d890752 0x183c7fb88929d8f))) (q (q (w 0x1aac82186f10ae2 0x367430790609fef 0x1c0c1b189831146 0x3b4c1d450cf9fee) (w 0x40c0868441219e 0x37aa769c5110a1e 0xdec1d483f50422 0x3f740978103219e)) (q (w 0x3b4c3ef87b50ea2 0xfc476386830d16 0x149c4384deb8d56 0x25da86ac87f1d8f) (w 0x43664d090d78a4e 0x28f43de8e2b0b25 0xc2c12f878f1d7e 0xe240e690611682))))) (q (q (q (q (w 0x246c48089ad1146 0xfc42dc89bf06c6 0x24041c48720a1b7 0x3aa447847219236) (w 0x2874293837b12f2 0x151439087032086 0x1ce43f781350b22 0x1f7c37c87b50ea2)) (q (w 0x1eb445347218d56 0xc2c3c78a8f0e9e 0xe244bc88f1039a 0x44486d8a1d0a4e) (w 0x14442878103021a 0x229e6f590d50e42 0x23c43fd81cd1b61 0x15c42c88979121a))) (q (q (w 0x149c4494db18a8a 0x28440818f251146 0x239a6f5c4410a2a 0xfe409a8305044e) (w 0x1f7c3da87510e72 0xdec34585851bd6 0x410c65286310422 0x164a6f5c6ab20fa)) (q (w 0x321c4718e6918da 0x1e3c503874f147a 0x3aa60e683070f0e 0x26fc48d8901135a) (w 0x25f475488f0a1bb 0x437450e852712f2 0x19b4333842109e2 0x433a453c63d114e)))) (q (q (q (w 0x1a0c3458d2f0206 0x43448218d890a8a 0x227c0974ea98d56 0x42f43d5874707ea) (w 0xea465282110d16 0x1aac1f88ea906f6 0x20c1c68160913f 0x1d6c5038e6516de)) (q (w 0x28b43fd87ef0956 0x23ec75240838b22 0x4d42c98227094a 0x1ed43a88a3d07f2) (w 0x3a920b0c8431082 0x31ec37d8ea98956 0x153c821837b02c2 0x44404185450a92))) (q (q (w 0x1c84288850f020e 0x2bec2dc889f21aa 0x37aa041c63d0d56 0x436a0b0ca6d1b62) (w 0x40c08681110a4e 0x435439085110a1e 0x20c334816101fa 0x1bda041ca6d114e)) (q (w 0x18c432686830752 0x85422a85850b9e 0x15c407680f312de 0x436a44fc7030d56) (w 0x143c02381030222 0x435439083890a22 0x1c0c4c1891b113e 0x20e53688a70106)))))) (q (q (q (q (q (w 0x1c0c0b0852701f9 0x199c21084f121ba 0x29b445380830cda 0x148c4c140838c7a) (w 0x20c86c852901fb 0x58629387ce8107 0x5c006801311c2 0x164c3cf8e248e43)) (q (w 0x1c84041489f9cd2 0x1c86038885a8107 0x278c37d8c8715ed 0x1fec4218e6918f6) (w 0x41f2453c4210cce 0x215443a85710f76 0x7345dc47bb912e 0x24d41ad8fe095ef))) (q (q (w 0x23c2041c3f10106 0x24021adc97916ca 0xd6c2938b65a046 0xdb61b6812e86b7) (w 0x2e2c5444bb98206 0x2b0e56183f69b63 0x41c6becd7d060d 0x321c5b74deb85e2)) (q (w 0x3bd2811c6691c4b 0xf3475f8f2d1542 0x1ac6f58ac30e56 0x42543bd4aa180de) (w 0x41c1b64ac39d7e 0xdf41f9509589e6 0x7243958ebf1586 0xaf4035806f1542)))) (q (q (q (w 0xe1c56143f3a12a 0x2eb42e74aa186fa 0x27964f2812e9587 0x6d2867c111008a) (w 0x4346774830b03a2 0x1f0c715852f0a1d 0x41c455050d58f7a 0x436e08885109543)) (q (w 0x43763e190d50a5e 0x2a7c3d5908904ad 0x131c86e425787ee 0x20e041835aa1bf) (w 0x25da1adcebf07e9 0x438e4c190e18a52 0x4396090811b1015 0x167c38186072055))) (q (q (w 0x3bd472e89c4a1cf 0x1d445478a070ff6 0xf1c1e687490e8e 0xaf41f98a9f026a) (w 0x25444be898107e7 0x355c30f90e70a4e 0x439e29390e2938b 0x20ea4e2c083138a)) (q (w 0x11343648b2509ee 0x23840db85c904ba 0x2bc413c8b190d56 0x43a62cf84350b5a) (w 0x271c874861f07e5 0x29b421a85ad0c0e 0x260c4b689bf0b3e 0x351c6f843f3926a))))) (q (q (q (q (w 0x1a344774df18c0e 0x43b629189a0a1d7 0x20c4e2898307e6 0x20c5ad89008107) (w 0xd3c6a24083943a 0xfce492893d0e0e 0x1ce45038a67060d 0x3be24e2c7fb0fde)) (q (w 0x11540908a6780ee 0x149c1f950ef842a 0x4ba878c08314da 0x43ce08685930686) (w 0x216a87ac7071a89 0x164c03889c51fce 0x198a7f3c1cd19ca 0x43e660f90f78c62))) (q (q (w 0x410a87dcc7705c6 0xc2c2c8837b0a8a 0x1d243a88a8f0ff6 0x43ec45150fd8d56) (w 0x238c097885b021a 0x29b47f384c521fa 0x26b44e381cd11c2 0x240448d89c71b3e)) (q (w 0x6847f582d69b3f 0x1c43fd885b0e72 0x7344708ce50b26 0x1d3c5a14fe7935a) (w 0xc2c04d878f017e 0xb5c1bd8c1f0806 0x133c42d8fed0342 0x23841f18fe7098a)))) (q (w 0x2d0e4d681cd0c7a 0x1d1c54786f90be5 0x228c086812f0e92 0x29b44d681cd1686) (w 0xbe7 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(18,51177306242105847302383458256748167174),(19,1261049681736171526),(20,515044718053547161499015979150),(23,8117414157133615939717),(27,71334740861516985945653381),(29,9298240002965606924421),(35,436884902009806879),(43,1108012517093875847),(45,626473528423020785786737148054),(65,5132021612429882992092525644660756),(72,547233879010451197975512285317),(73,1035950524204638342),(91,53199193144132843315757192),(98,188022327492627),(111,7896165820435117408342),(126,16644841592),(128,123160269340830),(138,1540278906819895315),(142,968373436358566035),(158,1270082716897075218),(162,1121527164602957921),(165,75565944255605904046964895),(166,47833118335024),(167,544759509646406076895413289100),(169,8781690611767021191318),(176,136898996650116),(184,66499000473372251483439244),(191,262463237744553761983627837444),(198,36557684854659762871980939756489072788),(218,51177427936563469212387987540404125700),(219,1071983720276615343),(220,5132068668962635871980456785469597),(221,23624032353),(222,12839492372788973019164),(233,10773348923201055662084),(244,810742502202318980),(245,1026915284316102788),(246,1026919682362613892),(247,1026919682631049348),(255,10847144907794660253702),(256,10847144912193109417990),(267,391851654850732054),(268,1035923583082487942),(269,1035927981531652230),(271,1072075721353374567144484126761),(279,1585329198691262513),(280,1153060607123431581),(292,307041168527758110209454997532),(296,1441249191900184631),(299,279800745413428539460377690116),(301,23624130657),(302,102266259734690),(322,1396146124343336982),(326,1396146124410445839),(328,175926222970928),(331,128452426897000134244352014),(363,348491185511909907976733763917101919371409),(370,9076653869361651949734),(371,1697904892972613687),(378,170428463505427),(393,5131922579947303091869184766943368),(396,846777897163456660),(401,626466576952024582026513678498),(412,1720563081526566934),(413,855785096552431766),(417,2892057),(429,14906410421716555104300),(436,1878030185027371028),(438,47834258915348),(442,9076897086833086128283),(461,269902967459890680502558244892),(462,19949194611137382822494212),(468,1139514621251829917),(501,60478978531383),(502,609140250887782074883392061588),(505,76473745668179319555883062),(525,80273342496835),(526,9002880406064719110292),(529,224307217989731),(530,887298196832829572),(531,896305396087570564),(532,950348591616016516),(533,124804368744580),(534,178125984538628),(543,1026937276964839556),(548,1468229558850871302),(553,8043748802220791185540),(558,1035945575865442438),(559,633901773564567399447560454185),(568,1513271053555212304),(571,15053020595190753755202),(573,923326993851793540),(575,932334193106534532),(577,2251609936497372893390938420232236),(578,986377388634980484),(579,15089914069593136472110),(580,119860593524899),(588,7564052382712339865754),(590,68725986787357),(598,1022653937483565694363330273350),(599,77380144655278989490192553),(600,1139547611432755384),(605,66497856775239681491239059),(616,9482446177196128600118),(617,9335065933271935459476),(624,77380144799411770892746909),(634,1824007332880343058),(637,1139531116677685405),(640,981902380739747986),(649,1540340479806816278),(651,15385147558008749203476),(665,25636610158),(666,15495814511654205014042),(667,8265145769249046364316),(670,436896997980028950),(672,41543324348218522390642658449754120375),(673,75566055071195379098968221),(703,9150242665829321703544),(706,130857387475110),(708,633893913775676830700539207837),(715,1153054011597127825),(718,138554573168781),(721,1022576255403432186992226877477),(725,1139527816062607517),(728,129757741613220),(731,3456759802112509794809503356636015011421011972),(738,9076653869361651695667),(739,72845455256526777146785932),(742,126459139391609),(744,1116968032187777040),(760,17613609726801645310645872814238875652),(761,23386847579160055713495363280962217904719828164628),(762,549495785227034679),(763,594282856124500891624589729940),(767,309519165997544756919495245870),(770,277331515939669825596911108140),(780,1080994217999302828),(781,1135039063399170220),(782,1135037413527748780),(790,13503521126143398363182),(795,131957436235982),(796,131957436039342),(797,131407076245678),(800,8195039380925048224413741102932021),(802,103374594950219899986845703),(823,1878068121400131634),(858,153935184723973),(864,1711436585125814331),(870,138555311210682),(872,9076667383459068944534),(877,1711436585126035516),(878,114852565098902885036040252),(879,14020088505352482988085),(880,1031448573777313925),(882,42540427928839044658455289315066347640),(890,1153060608667254972),(892,3383639),(911,1751936540138848260),(912,1116971880478482441),(913,1769950938648330244),(914,544750442628953971534915158044),(915,75566940623001156706558099),(916,1751958533056086060),(917,1823994134176776196),(918,1842008532686258180),(919,7748447747163028619411),(920,959367336615452819),(921,7859137221553789517971),(922,8523260544995784310824),(923,226507784724509),(924,3547445),(925,66499000599473590939918484),(926,19948751844240868136501252),(928,3481873),(929,3547409),(933,2398355985748044693540),(935,3514649),(936,3547417),(938,3318043),(939,3350811),(940,3514653),(941,3547421),(942,152464114477142015958780054190553332850734),(943,3547423),(945,3252517),(946,1031427681043259561),(949,3350823),(950,3449129),(951,193521630584849),(952,3547433),(953,1769972931565568044),(954,14352044320389790793794),(955,14942367147398458343440),(956,14499618272979467206722),(957,1819512527466643500),(958,1842030525603495980),(959,14794766178158820032578),(962,11252991316006586122306),(964,9076901570639759335590),(965,3121461),(968,6789226074625289552007),(969,563017030140600349),(971,549495783079452719),(973,3547447),(974,208915598762076),(975,193520556793885),(979,3350847),(980,6789194547778630516869),(986,3547457),(987,3252551),(989,23386847573717698609086602485934713114191456337936),(990,3318087),(991,3318109),(993,14942340130748496445506),(994,15237560094622271291418),(995,14610298737421724516418),(996,80273342496875),(997,756685010740740136),(998,1026900988382969956),(999,116558031536260),(1001,14020088513050473963612),(1002,864771401797632064),(1003,14020088513050473570349),(1005,3449175),(1006,113260906021007),(1008,1134987379439861884),(1009,1080944183911415920),(1011,12876304794493026664514),(1012,963850593599782998),(1014,819735405523927094),(1017,1441187618913329169),(1019,25300836444),(1020,1035908187637710950),(1022,1008886589873487968),(1023,3416421),(1024,3481957),(1026,2271899778577775274351287710793772),(1029,810728206269186100),(1032,3481969),(1033,869295344739147911),(1034,1860053722890649650),(1035,1121499673590669445),(1036,9445872477612233072813),(1039,3121529),(1040,3449113),(1044,8523251547150365327510),(1045,4422080338314117699579800034803847),(1047,115465403821309382422569039),(1048,51177427936563469212387987541813526534),(1052,869298644079460514),(1053,1117012568181407864),(1058,725166955476254736),(1067,8412584580857035210768),(1072,636375536251859229494211821730),(1079,1040455772025577638),(1089,123323420671532150286983234),(1096,711649014467035166),(1103,871543641491003554973247315984),(1107,130568121048472956154044481),(1109,945889562248446120852344987670),(1111,7121271967703196901512),(1113,1153058410315161784),(1115,945889561694859127967733563479),(1116,1040455772025577641),(1117,14131746239366994255894),(1118,633901773896676373164203933900),(1119,5192923328738667914020240177209492),(1121,1121500773102297223),(1123,9445818463007295275182),(1125,1153058410180567209),(1127,9261364524271848161428),(1129,1139543211977056432),(1130,1400648624526098452),(1131,8449437547607555735699),(1132,7859141737249454235781),(1133,62870599741582824055120008),(1135,1139543210634780829),(1137,153934379515921),(1143,8523224525002509770911),(1150,262473513614020486333089488900),(1157,1080989267109290038),(1168,1491011),(1169,1135039062794535033),(1176,105015239712833),(1181,131956697890937),(1188,14026743905),(1193,131956831363173),(1195,1112492474403037348),(1197,633883637721715641268445642897),(1199,77380587377132908953485472),(1201,9445872513898734125235),(1203,210022760923198),(1205,9002857885867424759941),(1207,1116972980930379896),(1209,73752887558569537844977832),(1215,4462635249165255850931743397904516),(1223,2535576054278599099717986134999084),(1230,1842020080779714564),(1236,1139540463197888669),(1241,1387199398966370324),(1246,1711436585125765173),(1248,1396207697866973206),(1250,1589831145158377492),(1254,1540287703248683087),(1255,1080990366620917814),(1256,5132068674705623946038599567777845),(1257,53332488142856),(1258,53332488142868),(1259,828761848849604741),(1260,9076653869361651949718),(1261,6936804533563372576901),(1262,25636610110),(1263,210015109963807),(1264,6383316631413488566420),(1265,25636266046),(1266,47833453608980),(1267,47833453608968),(1268,3383607),(1269,279253417023684628),(1270,3416445),(1271,4612172460519632535612),(1272,563017030879158364),(1273,563017030409396301),(1274,1008885487810977801),(1275,131401304367238),(1276,130857387319462),(1277,153937466810388),(1278,337600654064376536975033733186398970945684),(1279,194067963502614),(1280,188570405363734),(1281,188022327238678),(1282,1396149973036736534),(1283,3383679),(1284,3137917),(1285,73751411787513494880026761),(1286,1387141674136125469),(1287,1400652473018236948),(1288,188022327394335),(1289,23690330174),(1290,8744567407048492089396),(1291,1067469668241768548),(1292,869299742987010207),(1293,16711581748),(1294,12080578612),(1295,16711680064),(1296,12885884992),(1297,3137657),(1298,3121473),(1299,2271904730338006202848682145497134),(1300,117110874046528),(1301,2398355982998929981462),(1302,67077592064092),(1303,549501283859177552),(1304,27716960318),(1305,67074571878460),(1306,140754199961781),(1307,8389599342),(1308,9335151512112766689493),(1309,66524816048176),(1310,3514721),(1311,436899745752399932),(1312,436893148682616880),(1313,1099004218328064164),(1314,9002961468658854166676),(1315,1720563081526566982),(1316,2891897),(1317,3579060207452061687830),(1318,210015110414398),(1319,945861151864216597106044657729),(1320,68725315739703),(1321,1396146124611698710),(1322,175926223011871),(1323,66524816064560),(1324,1026943868463800416),(1325,68723839205407),(1326,292766964349321236),(1327,869296994543542434),(1328,544965795038658580),(1329,77380144655277889508679840),(1330,1387138925356941332),(1331,7305658338148367868039),(1332,9445872508951536042172),(1333,1153060608666992819),(1334,16980549752),(1335,16980549684),(1336,77380144655275139924230303),(1337,262470492037476332793191841836),(1338,1031430430090764457),(1339,9002857885867424587923),(1340,9002970478057333629075),(1341,9076626847213796114495),(1342,9445872513898734166197),(1343,3088693),(1344,1724926490199908374),(1345,633901773785977887723682726069),(1346,1153060607526084765),(1347,633901773675207329297907171490),(1348,28790497360),(1349,210014305050686),(1350,105015844151461),(1351,3416373),(1352,9445872508950931939516),(1353,9445872508949925167261),(1354,69822255308815611368489092),(1355,1071983718196240553),(1356,9334881264245931221125),(1357,7010591510958125162646),(1358,3137857),(1359,60477502111792),(1360,14905478176593689419829),(1361,869294245496037512),(1362,69219120699700039325655188),(1363,1153058410314768553),(1364,8892199939422498881672),(1365,101166412488840),(1366,3449209),(1367,25636331582),(1368,950360688727212182),(1369,25636094003),(1370,126458065264741),(1371,126459139752057),(1372,1441220604597764125),(1373,1040432680804884615),(1374,8892402623948336406704),(1375,1153060608667254963),(1376,1720502064537452606),(1377,74357793419942394531791014),(1378,9445872508950126370985),(1379,1720563079982858262),(1380,194069641281558),(1381,7932928714643804045462),(1382,968375085894385718),(1383,77380144857937673180225672),(1384,8892199939422498898056),(1385,193528073035868),(1386,210014908719135),(1387,563017031751532604),(1388,1585320399242240021),(1389,103911969529911),(1390,292766964819337236),(1391,1711436584387518493),(1392,208915598639164),(1393,208915598770236),(1394,9076761955752708694174),(1395,563017030878871612),(1396,633897842784563552798630608912),(1397,636377351706831180216216756393),(1398,1008928926440472731),(1399,554661822473859659052858130574),(1400,125909249728676),(1401,74357940935341590908985522),(1402,8120885315),(1403,3726481021160122384392),(1404,954848893044170884),(1405,549486988798468127),(1406,210562315862086),(1407,633901773084911518939671339176),(1408,175926222913567),(1409,11363649245956354228265),(1410,8449437548707872874653),(1411,76171329727819428086251716),(1412,76171182140342292813521032),(1413,1139514621721690274),(1414,9002970490152766119957),(1415,62870636662092569238446216),(1416,563017030140919868),(1417,1387141674270367780),(1418,1787965337157812228),(1419,9150454357554480742416),(1420,1139544861513105613),(1421,1396149973036736550),(1422,292766964349321224),(1423,67076719607870),(1424,609140250592629665003423842452),(1425,210014909112423),(1426,75566866777478066511241399),(1427,3514711),(1428,3210102794234831880214),(1429,23018520584),(1430,436899745752383536),(1431,869296994543485073),(1432,27649646684),(1433,23019135068),(1434,105565935476894),(1435,208915598770268),(1436,1396151622304178214),(1437,1121526064957112516),(1438,1387199398496583700),(1439,72846082535910472508784797),(1440,292768064666509332),(1442,1121523316177813670),(1443,4612235516959917588540),(1444,4612235516959917514800),(1445,16711860310),(1446,391851654179627046),(1447,16711598134),(1448,77378373727307818400473245),(1449,9445602263833815408807),(1450,117658348609669),(1451,1787965339640979460),(1452,18791718920),(1453,16711483432),(1454,14020088513050473668653),(1455,47833453682696),(1456,96723511387634439306092604),(1457,77380550699847784177467564),(1458,1117024664285413496),(1459,4503148070659668846165739286274198),(1460,25569271900),(1461,153934379532305),(1462,74357940935341591244529842),(1463,115456917283210309908570156),(1464,1085498366040080493),(1465,9150553435095270719608),(1466,9002857885867559002276),(1467,116558836457495),(1468,1040433780048076967),(1469,210022761488506),(1470,66497856896837421320347788),(1471,77380587633871626173907101),(1472,1783483730447679532),(1473,1711436585126035539),(1474,869298643609600157),(1475,851279847053607069),(1476,2531609),(1477,123314603042287727034376258),(1478,9002839869819446468756),(1479,227053513662486),(1480,1121499673590669476),(1481,436899746758688776),(1482,1121500773102297238),(1483,1139536614974136484),(1484,11437445230550092947487),(1485,188029843726418),(1486,3800421137435417001991),(1487,25637150842),(1488,1720513058714345622),(1489,846825343151766333608108015703),(1490,616568497025452864129841119367),(1491,68727597662268),(1492,58337681405931764137058449),(1493,292768063391170577),(1494,131957435981998),(1495,9224227824150620070042),(1496,18791702550),(1497,66497856833789775383339156),(1498,819741999438938135),(1499,33551491928950896100589612),(1500,83018967040020),(1501,127008962699430),(1502,569516195697485668369336287366),(1503,633883637574137181230851162269),(1504,633898145016036472503902929055),(1505,14020088513050473963580),(1506,9076870067985174544455),(1507,9335083926778918805640),(1508,1585335794821341201),(1509,77378373745326614956466321),(1510,1139516820879220884),(1511,77380587498735597457416340),(1512,76473450290564718738555040),(1513,103372234415590829414080594),(1514,77380144655275140729553056),(1515,1540347076876484630),(1516,66526292484127),(1517,7822234725107067043972),(1518,75564874335441879278280861),(1519,846777897163235461),(1520,66497856896837421320347796),(1521,9445872513900143747260),(1522,131956832108655),(1523,1022420481855627428),(1524,1022418282630906004),(1525,1153054011731746992),(1526,1067447680156934276),(1527,127008761372838),(1528,12064675088394053337134),(1529,64382089111547529435299997),(1530,131956697530489),(1531,8523224525002509566087),(1532,77380144655275690485457056),(1533,4503148070054836992469201363058833),(1534,7674638256169192398983),(1535,8449437547608159715461),(1536,9076874545743393079471),(1537,9076626847213997645974),(1538,626473526762809314453939830934),(1539,8523251547150365376687),(1540,8523251547150365401238),(1541,67102172214685994126139542),(1542,77378373727311667563593878),(1543,72846082459336082153635976),(1544,66497856797758229383905413),(1545,562997787680579615),(1546,6494006103054195196039),(1547,633893309312739995191319216287),(1548,116558702747783),(1549,139103590178928),(1550,1099010815599329485),(1551,1139516821281816738),(1552,1117019159479066665),(1553,1108016365720871110),(1554,210015110045727),(1555,77380587570812985120686244),(1556,125355601207437),(1557,153933574111237),(1558,1441214007528095785),(1559,68725987049534),(1560,74356059178275094828146838),(1561,968380035039142047),(1562,136354743590953),(1563,9002880406064719110308),(1564,508960086958440465),(1565,421967749342159459622661977500297076244501),(1566,9445872510600199241915),(1567,1153054009718079599),(1568,1823994134915096582),(1569,76473819477679111768170593),(1570,1720545485649223727),(1571,11437229051169969717255),(1572,7674638256169058181253),(1573,96114140846670166331080734),(1574,58337607596435821894566047),(1575,344405138166019909363849501474326643384465),(1576,108312969494662),(1577,1585329197751697485),(1578,25636069407),(1579,869283249304879120),(1580,170427993727007),(1581,3137817),(1582,1711436585461653564),(1583,14020660528483910164540),(1584,1711436584052031547),(1585,614081130122138649675026276472),(1586,229256563884124),(1587,210014908588079),(1588,25635987503),(1589,614092011044941609281114112148),(1590,277330608654923736974124138512),(1591,72539681652918763341316112),(1592,8120336392),(1593,1139516820879220900),(1594,20605184100368234123130393486312914948),(1595,76473450290566916352499857),(1596,11363649242107861958661),(1597,3129451),(1598,25636069431),(1599,25636118587),(1600,16443154556),(1601,130857387704535),(1602,792359005730277247561680543809),(1603,1720568579890094159),(1604,175930249584699),(1605,68916630846242718391238756),(1606,1026940575633997924),(1607,175926222913583),(1608,28789882900),(1609,76170185763930494244798588),(1610,74356870862035935812698271),(1611,1080983771162443888),(1612,15053047628335000698926),(1613,28991823964),(1614,15301525545),(1615,8120967260),(1616,14832050273),(1617,14905446628855839596585),(1618,1085494518957400239),(1619,981902380337037398),(1620,77378373745326616365891759),(1621,77378373745326066475860127),(1622,1026938370905522217),(1623,238052656554043),(1624,16644759672),(1625,16643981398),(1626,2211045117290069552543043917684791),(1627,549474892828336157),(1628,7748142939086975578280643652861996),(1629,626471413061253001856599474333),(1630,12618969110134265028615),(1631,959372835784401053),(1632,14905473675745324285998),(1633,77380144655278989489987729),(1634,25637544058),(1635,42540427923887284501313768215067197602),(1636,633901773896676373714697683121),(1637,1117025213370474616),(1638,1117019166726881321),(1639,170982447177759),(1640,75869098218849482701185192),(1641,4219216619733235869011128433541184),(1642,9076883578782177681577),(1643,68725987049532),(1644,77380587593330981445533858),(1645,1108018014988132518),(1646,193522435891229),(1647,1085473625552068770),(1648,1098981675520925859),(1649,18858385488),(1650,53331682820104),(1651,8523395679381877997718),(1652,959366236432547868),(1653,7121271974300132548756),(1654,77379074744119415330291728),(1655,9002880403865561489436),(1656,1153058410314866869),(1657,2398355985748178911254),(1658,7859209291242790887558),(1659,209461327659056),(1660,126458065100841),(1661,126459139751977),(1662,60477501997087),(1663,7674638255619302367365),(1664,4868370109131773383393844093059204),(1665,563012082741289052),(1666,9150242661430939549736),(1667,8412548563055132721192),(1668,792726454291169289),(1669,11437445232199360462895),(1670,421967749342159459622661963987299036446724),(1671,4464566959640202780692),(1672,7674638256168252850309),(1673,1441187618913361937),(1674,74356059178275094828277929),(1675,6789217067426034811013),(1676,1585329197751697425),(1677,14020088513050138124341),(1678,25300836432),(1679,14315177864286972772396),(1680,959375034069352613),(1681,563017030879158301),(1682,76473782561672966145056988),(1683,9445872513900143747292),(1684,125907236061293),(1685,9445818459157528420528),(1686,227054990278678),(1687,436899747228958742),(1688,188024743452694),(1689,1080956280015626268),(1690,68725986730013),(1691,7342659926432953843847),(1692,1720437186975244319),(1693,553996086655246358),(1694,4612122918174616682518),(1695,8449491592453157101716),(1696,9003002020299101733012),(1697,9003096601389706944685),(1698,1153058410180960440),(1699,73753182900152591254454440),(1700,1121526065091354820),(1701,7859128219301800099880),(1702,9187519006128649724039),(1703,1139547611433148600),(1704,609136019684333933426464112808),(1705,77378373727300121617735825),(1706,5132043899280078874222411255300136),(1707,1121527164602982497),(1708,210014909112399),(1709,477902286077402023408285507729),(1710,1035925232349929606),(1711,9445872506202488479932),(1712,1153054011597529264),(1713,8449437547608159789189),(1714,436899747497435158),(1715,563003285842878486),(1716,68727597809726),(1717,1540278906820018231),(1718,66526292500535),(1719,3088695),(1720,2547833),(1721,554009278781251606),(1722,544969643463712790),(1723,75566940623003906559590578),(1724,1387141674270367764),(1725,1396151622304178198),(1726,238718270457430036),(1727,270245118055989268),(1728,1139536614974202029),(1729,9334921796642577686697),(1730,153935184896022),(1731,188570606690326),(1732,1108018014988288207),(1733,3375225),(1734,704579),(1735,130857387729111),(1736,2302073),(1737,8449559153044570308740),(1738,2251609936497483573855380341899308),(1739,77380587633871626241056925),(1740,5192923329947630627136762545610900),(1741,125352446582851),(1742,9335178530960543547549),(1743,23386847579160554173993800760331096496451382599700),(1744,14647165178680061501444),(1745,62871263855893024783581320),(1746,127008962683044),(1747,129757741752484),(1748,72544367761002404471300265),(1749,9187347846801680384148),(1750,126037158072189611890327607),(1751,77379554490089513994952861),(1752,129672347205798164500791362),(1753,131957436178606),(1754,1139543212245663908),(1755,1396207697866973237),(1756,22951944259),(1757,153937466810376),(1758,66524614680598),(1759,991299),(1760,8120352776),(1761,9445818463005819019433),(1762,68727597441079),(1763,436899747228958751),(1764,1040457421158785193),(1765,1441187618913443888),(1766,130857387614374),(1767,1396163717603188789),(1768,1135039063399170237),(1769,9445872508950126370961),(1770,60479649742910),(1771,62871706577752443885592712),(1772,72845344589573134576918664),(1773,1153054009650970799),(1774,9445818463005886242992),(1775,1026943868463743017),(1776,1099008066954502340),(1777,1099008066954502357),(1778,1261038134985220113),(1779,9445818463005751771311),(1780,1040432680335081607),(1781,391842307055452179),(1782,8523224525001905701000),(1783,1099005318040723589),(1784,5132053817309347941824291428270248),(1785,7932955736241568268438),(1786,8523224525002509721750),(1787,8449437548707872800916),(1788,98967322140813),(1789,5132046372440148196399527845068936),(1790,1031424932129874068),(1791,828755251310133381),(1792,1441220604597878837),(1793,12618969110134265266198),(1794,119860996194508),(1795,25637544061),(1796,131957436039345),(1797,1153060606586691772),(1798,5192923329041194566386265514852509),(1799,8892371076208741654664),(1800,8523251547150365376678),(1801,262470492037476332793527459884),(1802,68726725288028),(1803,1153054011597578447),(1804,1040457421293019305),(1805,68726859505756),(1806,9335137998564367016093),(1807,959366236768223379),(1808,227054990114871),(1809,8855432568010047725680),(1810,945892579987666630615304249388),(1811,9445872506202622533789),(1812,1860034478551121942),(1813,1468229559052197894),(1814,14094852751219776479254),(1815,188022327394323),(1816,9445818456959444811936),(1817,1139547611432755381),(1818,563017030140698653),(1819,188029843726358),(1820,74657958578269128305721480),(1821,1031445275242807444),(1822,1261055728110698504),(1823,6789217067426303516838),(1824,9335083933376122888361),(1825,9194905620),(1826,131957435982001),(1827,210015110439015),(1828,8120352788),(1829,10134429716),(1830,7708216907519667890909367838933036),(1831,9445872508950931742893),(1832,9003002017000365547668),(1833,66498779337645340180627590),(1834,9150287690829337993309),(1835,1720563079982800927),(1836,7121267464103569645718),(1837,210014304886863),(1838,25636487259),(1839,1720563081526566943),(1840,188022327492639),(1841,14093857468346309992470),(1842,3763487110841554223108),(1843,1022438075987951764),(1844,23623114829),(1845,1157562007659970672),(1846,1139547611097129129),(1847,72846488530926476014780590),(1848,123323420585954960200024130),(1849,252559716987521837668862312452),(1850,1035953270835585078),(1851,2515281262251981717995589676318748),(1852,1139547611097137335),(1853,77682819079764236593529024),(1854,1085498366040055973),(1855,1008926177124515936),(1856,262474421489161483201370275844),(1857,1139543212245655728),(1858,11363649242107862130708),(1859,828759099802173573),(1860,116558701961237),(1861,8744747577974843482260),(1862,262472305979671133941301526556),(1863,959367338091946117),(1864,8117526774614708363397),(1865,1022421581635739802),(1866,1396163717401862197),(1867,227054990057510),(1868,188022327394359),(1869,1071983720276615337),(1870,25637150845),(1871,1387177408666705956),(1872,130857387212871),(1873,1108016365720846471),(1874,32040297760945562395926534),(1875,11437445230550093045801),(1876,33551602663466231138934790),(1877,609136019573626447386241253544),(1878,564555066070044689668406050948),(1879,6937173413731375992851509940633687),(1880,73753182891143742128226472),(1881,15385134050510213890067),(1882,210014909030479),(1883,2150098845719447346883892655210500),(1884,9445746397716004733073),(1885,262474118076930293647676858374),(1886,175934678769724),(1887,1819512527936544812),(1888,743160462661034004),(1889,3210102794235033206806),(1890,1261055727171174407),(1891,16711385116),(1892,2150098844510521513756265575137284),(1893,210015110160455),(1894,14094852772111974023247),(1895,131957435981967),(1896,14020088513049668321325),(1897,17175701420599815015258497543820977411693972407828863435595858),(1898,76472380379407893694480530),(1899,633898145016045481903791554720),(1900,115461750924706449433526382),(1901,869283245211238428),(1902,68915892976479219582009398),(1903,57430876234641815261855886),(1904,114855036976131106944147509),(1905,1711473419906539573),(1906,11363487112520337170452),(1907,96113698124812397570342942),(1908,11363649248705133256724),(1909,14020088513049668362285),(1910,9335137994716076318908),(1911,9076838540037124972679),(1912,74356059178275094828253334),(1913,227056332455986),(1914,11363487112520941248532),(1915,15053097165180512075842),(1916,59847953106111429574983815),(1917,25636085819),(1918,9334903781686459678748),(1919,1139543212245418148),(1920,1157564208629153856),(1921,9076667380160533913759),(1922,11363433064927097757716),(1923,9482765963555997745204),(1924,1153060608197492941),(1925,9482765964655509372982),(1926,76473007717332334281031812),(1927,11806335077677747380245),(1928,72846082535909922618753184),(1929,981897982156111924),(1930,7010591510957521100935),(1931,14905446628856175190060),(1932,77682819079764236257722541),(1933,1135026966690889852),(1934,8855162322339282550812),(1935,58337644489923968843964578),(1936,9003096601389706879145),(1937,1085493417432424617),(1938,8523220018653901873302),(1939,981897982156013608),(1940,77379554359464781218594973),(1941,114859316620739711664037924),(1942,14905446628856040955950),(1943,6198808639032118452264),(1944,8412539543764673265764),(1945,1098979476296196244),(1946,344407298648360227072717044857660658319505),(1947,1040445326530781329),(1948,1085468676608802961),(1949,153933104422919),(1950,1085469776657326242),(1951,1261055727976570909),(1952,5131994375935408803559223275454609),(1953,1013398437381013534),(1954,7121262956101197553687),(1955,860288145685758111),(1956,59848285192545700758487175),(1957,981897982155915292),(1958,626459623562386836869090541713),(1959,711654508870205463),(1960,1067465824917815432),(1961,6752319077325906935860),(1962,633901771793504323591621427362),(1963,11363649248705133297709),(1964,869299743725289634),(1965,1040432131384615062),(1966,5131994375935777747448446611333268),(1967,8855477588061859422358),(1968,10847144917140509089798),(1969,8523251547150365376681),(1970,824258248550875200),(1971,7010591510957722427527),(1972,616563961819428192511400886422),(1973,8449478080004202184840),(1974,633883637721715633571864240285),(1975,8264965591174996852832),(1976,1720442135448633391),(1977,6789226074075533926550),(1978,5030582332148907324420053254938744),(1979,11363685274753373192237),(1980,76473450434699699634307231),(1981,14094753691269427855407),(1982,6789226070776596316262),(1983,9445872508951536042180),(1984,564558995337248886891071504553),(1985,1085498917272559790),(1986,9150409306713055330424),(1987,74357793383910846921818278),(1988,14942254549157745410052),(1989,131957435982015),(1990,609140250592629665003625169044),(1991,74356059200793093166407842),(1992,1824030971037630470),(1993,69521130771166710578872454),(1994,1139536614974136489),(1995,9076883578784056729766),(1996,8892159402078049992839),(1997,9150598493085333971064),(1998,614081130122143145027645145104),(1999,77380587539282836839481501),(2000,58337681405931764137042065),(2001,9076883578781238157481),(2002,73751411801025943365296276),(2003,4169428084752130891798),(2004,1720442132025958439),(2005,1441214007528112175),(2006,74960153085638142573183096),(2007,132506520756388),(2008,127001042673703),(2009,262470492369526738817313333252),(2010,129757741392005),(2011,135805055565988),(2012,135805055344773),(2013,270245117116465172),(2014,609126650177158998776142250116),(2015,1153054011597365424),(2016,1153058409173934249),(2017,101166882300067),(2018,8523413676736950698153),(2019,9076870067983295602854),(2020,4989943235330579340599012579483784),(2021,2150098845719631791793987163070470),(2022,495431697299791889),(2023,42540427909027167551590758236629999764),(2024,596756921153919078720158818454),(2025,11363464594521126412293),(2026,626470506403660189539518193826),(2027,828759099802157201),(2028,348491185552484634634762389217829207687325),(2029,27649032212),(2030,153937466613780),(2031,633901773896676362165463302301),(2032,1139547611097522360),(2033,1720513063076814945),(2034,633901773675207330947912835234),(2036,626467483646389292998528852118),(2037,1387212592636002324),(2038,633901771793477301443161743505),(2039,51177427936563469212387985891740778502),(2040,1121523315975774305),(2041,1950091627557322772),(2042,132506654990502),(2043,23386847581884974078528964593788441685976702697502),(2044,596756921153932592817575813270),(2045,169876023050248),(2046,348491185633614273047966974241132099420319),(2047,851279296895164548),(2048,1153054011261837488),(2049,125909249466501),(2050,633901773675301922483006193826),(2051,1026943871618064480),(2052,1139543208151507065),(2053,8523251548799699968166),(2054,7121280983148990349448),(2055,1080989269927862368),(2056,1026919682362253364),(2057,1080962877890699316),(2058,1080990365681393766),(2059,8412372896833290051697),(2060,5192923329039607952709255940571166),(2061,74960522119601558419079222),(2062,1040457420286337199),(2063,9076879075184429351078),(2064,505137873562217585139392815236),(2065,945892579618686710393912844332),(2066,69822476674255792762953875),(2067,1116979577060253719),(2068,76473081355682694657548450),(2069,633900564638779330363789836456),(2070,76471679394125893476884642),(2071,1117024657037123625),(2072,139099496538233),(2073,5192893603971370791764669741924511),(2074,1265544484197007380),(2075,131956832239737),(2076,51178827521863137967493024417096826886),(2077,633901773564567400001813487778),(2078,77380587372627656836644905),(2079,15089945617330784911409),(2080,1153054011731837135),(2081,42540427923887284501313768214396068002),(2082,72845455265533977341075592),(2083,41210530509533317509903960959219826808),(2084,1153054011597119655),(2085,9445818463005819134127),(2086,9445872513899338244253),(2087,1139511872942481555),(2088,76473745681695617137934504),(2089,9335151509363181977757),(2090,945823066051963421149261996076),(2091,626473529050466815860840693922),(2092,109407245615112),(2093,5192923329947888922090038879420584),(2094,7637672709877039988872),(2095,193521630584911),(2096,69822255308817260636004502),(2097,193520556695569),(2098,2150098845719558045365482201071620),(2099,188022595969055),(2100,262470492037476332793661743148),(2101,14094699641476494041124),(2102,153934379532295),(2103,5192923328738667914004846813020221),(2104,122105677222655503727239217),(2105,77380587539285585618550941),(2106,1139536613564719249),(2107,11363464594523139973161),(2108,175934678769712),(2109,626473226745202411863123804322),(2110,633901773675301922482066571421),(2111,936862535100989575),(2112,103371680990726980692009042),(2113,1130507972356915350),(2114,9335151509363719110844),(2115,42540427911503348681069849268865745046),(2116,4169464099250867585028),(2117,69821591117932120266309767),(2118,11363433067675876753413),(2119,7748672787700692155888980401135644),(2120,1261122258162188310),(2121,77379554490089513994674333),(2122,5838635027),(2123,1445703312832905223),(2124,76471347307691621823561876),(2125,8412372896833290051625),(2126,1026913084621398046),(2127,1035951067718484009),(2128,1035951070872805472),(2129,1026913084487180316),(2130,1035920283741921308),(2131,131952670613607),(2132,1080987067146510432),(2133,131949516382249),(2134,1080963974247661609),(2135,1080963977402327094),(2136,1026920778719215657),(2137,1026920781873881142),(2138,1022421581367271574),(2139,1035927981128622134),(2140,1035953270701367348),(2141,1035953273654157408),(2142,15238051037014466945106),(2143,227054990139447),(2144,1540292102368976978),(2145,1026906485068455964),(2146,77380587498728999716487330),(2147,126459139350649),(2148,1153060608063275196),(2149,131956697489529),(2150,1080990366486700084),(2151,47830098059271),(2152,51177428023221085793878941840464576518),(2153,9150566962390518767736),(2154,551314261058928101830060188649189190156294),(2155,16711942240),(2156,15033368672),(2157,188022327492615),(2158,67299104133169934305427269122215477314),(2159,551314261200914875296388247721552642670658),(2160,16711843936),(2161,14228062304),(2162,6752319066331931508788),(2163,16711090272),(2164,5132063721736614853003892244275320),(2165,8523346122742540132511),(2166,136353737015392),(2167,1040432129908023431),(2168,5132066193685544403917638551912468),(2169,436896997979709460),(2170,9335174031760170688696),(2171,9445818460257039810735),(2172,5192923329041009995347894925131938),(2173,5192923329041009995347893113053329)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2692073,get4 s2692073 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2692073 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13142378ecf0171 0xb401889c50b26 0x2bc4786861f038e 0x167c48d843521d2) (w 0x151446786f29687 0x3d644148591080a 0x68401a8b55138a 0x16b430f81c704f2)) (q (w 0x43a45788b431e1a 0x167c61c885b086a 0x2384536850d0be6 0x18f4480891b1306) (w 0x1b2458b45f39b3e 0x9e45aa8828938b 0x6842008f0d0b5a 0x2d0c21a8af1081a))) (q (q (w 0x29b42868c350b3e 0x240461c885b1306 0x24d42f9870b138e 0x20e8788083129a) (w 0x3e144b782152115 0x3dd2206c0f301da 0xed442d8f35138a 0x3b42bf840c8be7)) (q (w 0x15c442d85f301e6 0x3c3401a8c10881b 0x167c2b8843515e2 0x17ce87689828aff) (w 0x271620a82cb150d 0x20c2f94a8786f6 0x3afc52b4083a1e2 0x1cac63f8ca3162f)))) (q (q (q (w 0xc2a5a1c95112fa 0x209c39c8a3b0446 0x183424442238d62 0x432435590431b12) (w 0x304637986c70dea 0x88c1bd8ba10de5 0x41c12d8b430d36 0x4bc77a806f0206)) (q (w 0x281c51e8ec5026a 0x206c41287510e72 0x41826cfc6b1104e 0x212c08184e91ba6) (w 0x364445688e3025e 0x2f644448d9f1232 0x295a6cfc5e71b3e 0xdf46518f2d079a))) (q (q (w 0x88c083872b1d9f 0x3b1409a812f00de 0x24bc35888270ea2 0x367e6cf8921120a) (w 0x2e84379827d0ddd 0x40c83085910a8a 0x28f47ee812f110e 0x206c4128751140e)) (q (w 0x23a434d86b1104e 0xd8c6cf88a911e2 0x367e04186af07e2 0x3c36428900921f5) (w 0xc1433186691989 0x1a6c608837b0806 0x2c3c60f4f0d9e1a 0x1a6c0d089c50806))))) (q (q (q (q (w 0x3c344c088dd10b2 0xecc4b14b0f87c6 0x2c3c414833f1742 0x410a4b1c6ab07c6) (w 0x211c34d82e321f2 0x258c44288a11126 0x43ec42548478d56 0x211c45689191112)) (q (w 0x19c0818593098a 0x28f44718135025e 0x20943a88739140e 0x211e35888271036) (w 0x13c4425c72d1715 0x131c732850f0842 0x211a442cc7b0b26 0x43472448478bce))) (q (q (w 0x1514423903c92c7 0x20c4b18d9f193e 0xecc7fc8c1e908f 0x13c42874f0d9822) (w 0x684543830a9e6b 0x133c44288490046 0x40c2a28f0d11fe 0x4bc2c885930082)) (q (w 0x1be45038a3d026a 0x206c41287510e72 0xf8c3589095104e 0x239c47588870d36) (w 0x16e442388a911e2 0x211e04189631b3e 0xdec77e9039183d 0x3b144268bcb150f)))) (q (q (q (w 0x209c3a8873911c6 0x22c4497835f0d62 0x248448f88e9120a 0x367c4b188471116) (w 0x2c92423c0830d5e 0x2cbc2cf86c90a06 0xb5e34d841505ae 0xb5c1d984030051)) (q (w 0xb5e2b8856d09ae 0x243449e8ef51685 0x3b1440d8a070e72 0x4bc083813500de) (w 0x140e35888270ea2 0x41841d4860f0ded 0x70c0e08340964b 0x2e84592871c9797))) (q (q (w 0x16343578f189b3f 0x241c395835a9eeb 0x3f9e18289171212 0x1a1c7ba86f706f6) (w 0x1a6c355833f05d6 0x2acc7f34f7584be 0x1c7430786f706f6 0x97c7ba83c31742)) (q (w 0x211c2c68ca120c2 0x206c50387390f6a 0x41c09a806f1d8a 0x40c5e585030d36) (w 0x1ac44138751025e 0x1aac04186af06c6 0x3cb41578b168a07 0x227477a872b0446)))))) (q (q (q (q (q (w 0x140c446888f1112 0x4d4097806f020e 0x209c3a887391d8a 0x140e04189630d62) (w 0x2c92447ca3d04b5 0x1abc6cf489d9742 0x281c478869b0b1a 0x418412586b11036)) (q (w 0xf0c2e24b179152 0x21941c483f5060a 0x4bc0818ca1162e 0x209c3da87510e72) (w 0x239c47588870d62 0x258c42383630a06 0x140e35580830d5e 0x2fd22e2c8851301))) (q (q (w 0x28f42e28b178afe 0x206c37c8a07104a 0xed462b85b90d62 0x367e41785928b8b) (w 0x15242a7872d08ee 0x221443e89691376 0x1bc08385910b8a 0x238c7628135025e)) (q (w 0x1d4437c8a07147a 0x1ac4413881b104a 0x171638589630b72 0x2acc773cee70df5) (w 0xc2c1838efb0cd2 0x221486a80230f4a 0x39a42c98041098e 0x28f409a812f0b22)))) (q (q (q (w 0x1d4439c86f9140e 0x1ac4413881b104a 0x23ec47388ff212a 0xfc438585c511da) (w 0x258c42385b90a06 0x15fc85945038106 0xdec1c488690336 0x171648288e90446)) (q (w 0x41c2e2888509a1 0x4d4097884d00de 0x281c51e88e31d8a 0x206c41287510df2) (w 0x249444586b1104e 0x1b3c4b1850311d2 0x140e42380830b72 0x10dc1d490eb0a15))) (q (q (w 0x211e04280f302f2 0x299e10a845514cd 0x39927bac2eb0689 0x8c7644fe78956) (w 0x12ac2414ec986ca 0xce427889e30907 0x31fc73485110a2a 0x3d641088f749ff3)) (q (w 0xdec1d98c1f060a 0x3b3c11150098d56 0x25444be893d0e56 0x21d41c482229d9f) (w 0x40e62b185711282 0xcfc1e1822707ed 0xdec35586f30d0e 0x1a6c81c903d0446))))) (q (q (q (q (w 0x40c1b1806f1d9e 0x4d43da8111020e 0x1abc35888270ea2 0x183c30a8bf4844f) (w 0x2afc53d4d5f9abe 0x357c1bd827d07ea 0x221c47a90610ac6 0x43411388f111d6)) (q (w 0x1aac1b181031796 0x1abc35888270f6a 0x3afc65183f6844f 0x88c395837d14f7) (w 0x3c044cd89591dea 0x209c39c87b50e12 0x67c58b4d5f8d62 0xe242f3887d1142))) (q (q (w 0x179c4a54b178446 0x357c38e8b171deb 0x28a258bc6af1d9e 0x3b3c58b837b0446) (w 0x444083810d00de 0x1ac44138751026a 0x41c41fb4223844e 0x23d2113cebf07ea)) (q (w 0x88c4788a298a46 0x2442111c0830a06 0x88c58bc90d0a46 0x171442642238a06) (w 0x2494445891f00e2 0x4bc086822311d2 0x1ac44138751026a 0x17944bc42238106)))) (q (q (q (w 0x357e47783a88b8b 0x21d47b78571108d 0x1a6c464889710aa 0x3fc01b8e04908f) (w 0x50c09f8c4f013a 0x21c0ba81790172 0x2f2c8304037877a 0x3cc0bc40ff8d56)) (q (w 0x148c4944bcb810a 0x15f404e8196989f 0x15642b38e049d9f 0x15642f38b0e8ab3) (w 0x6ac7f483e31d9e 0x434428889309ce 0x4bc03380710206 0x25dc38688f1026a))) (q (q (w 0x209c39c8751121a 0x2c3e358881b140e 0x15b473f809d05ad 0x10544e282e30aba) (w 0xf8c464869b12b6 0x1ccc5e587fc85af 0xb5c38590a88e67 0x1d4409a807110aa)) (q (w 0x1ce4081900911ea 0x244446486b1104e 0x2fa16bc10d112e 0x256e04e81970966) (w 0x140c11182d7161d 0x36944cb42d78106 0x280c18381c7039a 0x6844fa81349d9f))))))) (q (q (q (q (q (q (w 0x3b3c08682d7112e 0x1ce43a888f51222 0x1ac440d86f9104e 0x20c2818223161e) (w 0x27d60228e6485af 0xb5a767ca030609 0x20c2818b0f0a46 0xfc454342d78446)) (q (w 0x2a1e49788b11242 0x2c3e2098fe50831 0x2a1c5878f45025d 0x3b1434d85630e1a) (w 0x22c4492835f1252 0x88c16b88e9120a 0x1ac441387510e72 0x20e28180830d5e))) (q (q (w 0x3cb2111cd3115a9 0x164c182862521ba 0xce472d85911cd2 0x281c85e87fb1406) (w 0x1d1c3a88a8f0df2 0x3d7c081812f0e92 0x24f473683511302 0x25444be898312ee)) (q (w 0x3dd216bc20b0b72 0x28fc18285038786 0x232c4a6887f0712 0x189610586ab14da) (w 0x82c1a88aab1ed1 0xc1428183f4950f 0x19c543894d13a2 0x1aac3da8751026a)))) (q (q (q (w 0x3df47b445038416 0x2a1e10585b906a2 0x1b8c37385031935 0x15c42a281030c4a) (w 0x164a281c54513aa 0x2a842c88e6921ba 0x271c3ed8a3d0946 0x183c41f88411076)) (q (w 0x3d1c37f8b410c2e 0x25b4470894d1146 0x37d41e18351137e 0x16e4081810d2106) (w 0x1b1c35d86870416 0x1be450388aa8c2f 0x1bcc30b812f0e8e 0x1aac53690c90dea))) (q (q (w 0x9e40f746178416 0x26b2312c2371d0e 0x3cb439581d11cf6 0xc1478c825d0506) (w 0xbac17e86f7060e 0x26fc35583452106 0x1b8e4a688e112da 0x4204140866d1679)) (q (w 0x20fc41d87db011a 0x22e42e586ff0972 0x21fc34186bb0d8e 0x183c79e83890dee) (w 0x3d1c1f3871d1682 0x44445186e30786 0x29b4081810d020e 0x238430b820b0d56))))) (q (q (q (q (w 0x14c45c546e3929a 0x229e27888a68a63 0x253438e85110c7a 0x1d1c3a886f91157) (w 0x185c29386e3025e 0x20c16b85b90a06 0x15742b6883a8a07 0xd141e18b408dc7)) (q (w 0xc14175866d1772 0x2b5614d825c93ab 0x253410586ab13a9 0xb5c281837b0a4e) (w 0x66c46d45038106 0x2afc13e825d077e 0xf0c42d834505fa 0xdec1fc83f50162))) (q (q (w 0x40c2a284c50c2e 0x16442c988a300ce 0x25347ee8135025e 0x1aac53688cb11c2) (w 0x229c85e43bf8416 0x82c2dc871d0c7a 0x1eb41df8527129a 0x2a3c39c874f147a)) (q (w 0xb5c28187870f1e 0x149c4d043bf8106 0x20c16b83bf0a07 0x187c19c42d7943a) (w 0x1fbc2c286f9140e 0xefe29e85930882 0xb5e16b8b4f1269 0x3f430bc7051195)))) (q (q (q (w 0xf3c5a0470594da 0x275654e83f8914f 0x1c1449a85251249 0x232a16bc08305ae) (w 0x297c74347058e0e 0x396419e8f8505fa 0x82c355834d07c6 0x3f543324a1d91c2)) (q (w 0x17444574b3d85be 0x2cf44e384cf10b6 0xd3410e83bf098a 0x29b438288e10416) (w 0x6b403f900c915f 0x257c45783b50746 0x2684470820b069a 0x22be5368705143a))) (q (q (w 0xefc11e84cf0ba1 0x22bc3858861138e 0x82c355834d043a 0x29b438289a111c2) (w 0x22be50e88a3021a 0x260c2918a6d0e0a 0x43d2382ca6d0e0a 0x1c1449a8a1d86b2)) (q (w 0xb5e0418a6d05ae 0x15c42ae856d1e95 0x15c42c888748e0b 0xab46844bb98a8a) (w 0x1eea64dc3f9026a 0xae475f47bb9192 0xfe41fa90dd1a13 0x209c40d87b50df2)))))) (q (q (q (q (q (w 0x164c73484c70d62 0x39ee2dc8a490b22 0x172a4d9c9b31935 0x1a0c35d908316f6) (w 0x1aac7e8860f0dee 0x326e0ef86e096f7 0x27e45d14f198b3e 0x1bec1e1861f0b0a)) (q (w 0x1aac85e866713c6 0x206c5d1ca070df2 0x82c16b8f458d62 0x15ac4384f4b8106) (w 0x15ec7184f5f8ac6 0x109c45c4e319c0a 0x75c6f64f698856 0x46c7b483331e8e))) (q (q (w 0x36a474d43338242 0x3dd613a825c9b53 0x250a7bec5231219 0x18347184fd58bc2) (w 0x156446087091c1a 0x3cb48684fe5833e 0xdfc1c6877a9fd3 0xfd468483f8a013)) (q (w 0x2b967818ae4a073 0x3d4a781c20b1e89 0x3d6419d8e1100c2 0x167c70c8f951e32) (w 0x249278cc34d0416 0x9047964f458a46 0x1cac113c2272072 0x89c26390d48483)))) (q (q (q (w 0x1cc15883f69ea7 0x1cac39f8fe91d7e 0x31e2039cee90e46 0x1ce77480732046) (w 0x24cc0398a391255 0x16442c98e691ea6 0x1a6c49789210b72 0x1be439c87b5124a)) (q (w 0x209451e881b140e 0x4bc0888107026a 0x24a435888270ea2 0x241410e891f1e8a) (w 0x1ce04182d71e96 0xc1418382931d91 0xce427989e3008a 0x4c428885151406))) (q (q (w 0x3b9a39fc92f1242 0x3bec3348ab30f4a 0x131c185830721aa 0x164c2c88e690046) (w 0x1be44138739110a 0x209451e881b140e 0x307c61e4a398d62 0x198c562863104ba)) (q (w 0x28e449984d105be 0x164c2c884c50a8a 0x4340838111026a 0xfc47a289290e7e) (w 0x1be45038a3d00e6 0x206c41287510e72 0x249434d86b1104e 0x248448288b1125e))))) (q (q (q (q (w 0x16e436782d71e96 0x82c5d140738106 0xb5e17783048107 0xf0c2e9868b1c21) (w 0xce44f184410c3e 0x1be450385110a2a 0x2f14287473f8d56 0x28e638089e30c3e)) (q (w 0x1ac430f8ea105cd 0x27040898a071cc6 0xf2c6c5811313d2 0x39ca4e0c90705cf) (w 0x3bcc3b94ac589e6 0x7fc739876709e6 0x8c65e826706ca 0xcac71e8d790516))) (q (q (w 0x1d4439c86f91d2a 0x1ac4413881b0f36 0xc9449082ed14c2 0x3ec419c4bc58226) (w 0x1be45038e991c52 0x1ac4089881b187b 0x12ee07684ba9cc7 0x38a428883d51589)) (q (w 0xc9449086f91c42 0x1745774ac58226 0xc2c13083f89d43 0x44c61e4ec9870e) (w 0x1cc0898fdb1dcf 0x3ba6773874680e7 0xcac779c04f0a29 0x15c47ef4f458232)))) (q (q (q (w 0x41f44344f4b8d36 0x3d4e0e0820b040e 0x1a0c3428e511171 0x13bc28988b89ca3) (w 0x32942308e668a27 0x1aac34d8fd920fa 0x33147574f958ae2 0x331634186870d76)) (q (w 0x3312757c2c11475 0x1aec37c8a07173e 0x110430f8a46998b 0x2f4a523ce191d36) (w 0x125c2858e6709de 0x1a6c2b886ef117a 0x281c6628f95148e 0x82c358881b0df2))) (q (q (w 0x268446488750d56 0x38c06c85231252 0x6421248bd80e6 0x10f421d8489002a) (w 0x291e108907c8877 0x374072806b0481 0x3a6e85489a097a7 0x92c0388b5901fd)) (q (w 0x1d4474d907d0f76 0x15c45ec8827112e 0x232443a89410d62 0x148c49489a111ea) (w 0x1cc07188bd06c6 0x41bc51d47bb8d36 0x214423182c11c32 0x67c4c18eb90b32)))))))) (q (q (q (q (q (q (q (w 0x3abc42844639302 0x413445f837b1e9a 0x15f42bd8cc51c0a 0x67c460898108c6) (w 0x82c4c18bd91126 0x118c7bc8fe488c7 0x260c5ec8893033e 0x22f62f3898288c7)) (q (w 0x18345498abf1abd 0x22f44c08f791c62 0x67c231836311e2 0x3d7c5ec881b1126) (w 0x24f446088710d62 0x1eec492898312ee 0x118e03980e301b2 0x39a43ddd0df044d))) (q (q (w 0x21b445ec5910b26 0x209c3da886b10fa 0x31ec4128a3d0df2 0x2a4e358881b140e) (w 0x248448f88bd1265 0x281c51e8c7b0106 0x206c41287b50df2 0x22f62dc86b1104e)) (q (w 0x293c0cd88db1f9d 0x2c9c57d88411146 0x43742e884f10d86 0x216c26284c70f86) (w 0x1dbc7348593044e 0x20c3d587ef0b22 0x21fc4a689c70ae2 0x24d44df896d11c2)))) (q (q (q (w 0x22f610e85b9117a 0x3d4c30382c90c49 0xd742b88e0d20fa 0xd7634d88b110d2) (w 0x1ac44708f9510fd 0x22f41ae80831036 0x118c03980e301b2 0x22f6549887e86bb)) (q (w 0x1be441387b50f75 0x39a440d8a0718f6 0x3d2a3ddc825147a 0x1be466288b707d2) (w 0x8447cf4a4f940e 0x2fd46d28ba3037e 0x2a4e358881b0ae2 0x142c08d84370849))) (q (q (w 0x8447a586851742 0x15c434d8a4f042a 0x2a4c45e4a4f940e 0x164a549c5b901c6) (w 0x24cc3ddc5910f76 0x28f45498921123e 0x2a4e2dc86b1104a 0x1eee4128a3d0f75)) (q (w 0x1bcc08183bd01fd 0x3e1255fccc50e7e 0x1a145d0850b086e 0x281c55f82111e96) (w 0x2bee47085710d36 0x2f4c1138f890265 0x37407287ab0e8e 0x228c086822296b3))))) (q (q (q (q (w 0x2d6437c8a0715f6 0x25b44a689c71202 0x22f45498935137e 0x22f607180d90b72) (w 0xad46518f891ff1 0x31fc608837b1476 0x2194435886d1772 0x1be434d858d10d2)) (q (w 0x281c63d8825147a 0x291a549c6b11036 0x2bee5d18a478382 0x131432d86072165) (w 0x22c483e85930c62 0x28f4549857115f6 0x1a6c358881b104a 0x1cfc55f90269527))) (q (q (w 0x384414d8662957f 0x1fbc2c984c513f2 0x291c83e8631157e 0x24d4470887f0ae2) (w 0xd741b188bd1526 0x37407280e30d36 0x2f721aec46300e6 0x1bd4307825d1e8e)) (q (w 0x19cc33c88ef0752 0x1514041836315f6 0x224c51e89810b22 0x2f6440d88250f76) (w 0x24f446088710d62 0xd7449289511306 0x1cc07185b908c6 0x394088824086bb)))) (q (q (q (w 0x46c7b4424181ba 0x1eee030833a88c7 0xd7445ec5230e39 0xdc46d8f5c9527) (w 0x1cac034885109ce 0x39406c8067044e 0x25f44a88f5f01ba 0x38c438819f1182)) (q (w 0x2f6444987510266 0x1ac441387b50482 0x26044be89511306 0x179c478403780e6) (w 0x24f44c0803709cf 0xd7438e8a931306 0x2dec1de8fd0806f 0x399c28948db8416))) (q (q (w 0x40c7b784370a16 0x15c434d88c911b6 0xef4399451392ee 0x66c42380ff14ce) (w 0x225c43a857110aa 0xf3408890648e67 0xaec52b8a3b0266 0xd8c47a873300e2)) (q (w 0x1d4437c8a070a26 0x2f64413881b112e 0x25dc4cd88750d62 0x1c2478589a112b2) (w 0x36401b863d1e02 0x1cc06e80e501c6 0x193437b403786ba 0x3e5c2e585138752)))))) (q (q (q (q (q (w 0x1612399c6850d12 0x39442308cd50a26 0x21fc2b887330a16 0x82c40d86b111c2) (w 0x144e34d86ab0106 0x145419c84ab13e9 0x1cce06e80e50256 0x1fac7158f350379)) (q (w 0x4cc088899d0f82 0x211e2c985910e66 0x1d4437c8a07147a 0x1ac4413881b104a) (w 0x144c46dc921126a 0x38c06c85b90d9e 0x144e2c6871d01ca 0x144c4928f031305))) (q (q (w 0x1cac12f8a7a8a27 0x217c081811101fe 0x21b45ec8c7f0266 0x21b663d886510d6) (w 0x2c9437b86072139 0x2f6409981031742 0x281c39988270ea2 0x16e4358881b0df2)) (q (w 0x9c466949f58752 0x5e425d8bcb1eba 0x15c4427884509d2 0x40c44e484f8752) (w 0x1a6c4278b6b113b 0x434099484f8ae2 0x27d4475884f111a 0x704108886d0ae2)))) (q (q (q (w 0x1be450387331746 0x209c40d87b50ea2 0x38c06c85b90d62 0x213e34d80dd01ca) (w 0x12ac099806b1cc9 0x22ac28a83390ea2 0x21b62c686f9140e 0x1f443f284710379)) (q (w 0x16442c9806b0e3e 0x1d1c3f7813316d6 0x1c7431e86cf10da 0x142a238c96d0b1a) (w 0x1a0c3428d8921a6 0x183c1de8b2520a6 0x1aac34d80ff0496 0x40c813857111c2))) (q (q (w 0x213c43f890108e2 0x39407180d90b72 0x236c2c6871d01ba 0x39407185b90d9e) (w 0x97c5a144718a26 0x4cc081811101fe 0x1d4437c8a070e66 0x2f64413881b1126)) (q (w 0x260c49e88f10d62 0x144c1b18471124a 0x3942dc835d006e 0x1cfa01bc07301ba) (w 0x257c76d835d821a 0x1aac105834d15ca 0x42a2238cc4f0a1a 0x6a458745138a46))))) (q (q (q (q (w 0x24a477e835f0ae2 0x144a3e8c8b110d2 0xdc03980e308e2 0x21d2289c6b11036) (w 0x15c460847e58a46 0x144c34d87e5076a 0x1f4403980e3006e 0xfc403980e308e2)) (q (w 0x1a6c358881b006e 0x1cfc1f18f4e88e3 0x11842e44513916e 0x1aec28586fb0c3e) (w 0x1bcc33d87d18d0a 0x3bf43f2c5712192 0xfc4041869b10d2 0x444442484f940e))) (q (q (w 0x281c37c80dd01ca 0x1ac44128a3d1036 0x22160718d3290db 0x15c486487d10de5) (w 0x3643558885076a 0x1a6c358881b140e 0x1ac440d884f215e 0x1cc06c80e3006e)) (q (w 0x2e8c1088c1e8fa3 0x96c431869b1822 0x206c4128a3d10d2 0xed43f2484f8d62) (w 0x1a6c23887d1109e 0xdc03980e301b2 0x11c6358881b140e 0x381425b84bd0b91)))) (q (q (q (w 0x5cc0bc853f093e 0x6a44d484d32192 0x134e43883b51ebe 0xd3439f8f6d16ed) (w 0x4ca3e8c8c10416 0x1d44399c73310da 0x206c50386f9104e 0x179450b47e58d62)) (q (w 0x96c70e484f8d9e 0x23c43f28981109e 0xed426989770fa2 0x11c449288710d56) (w 0x1ac440d8825147a 0x1cc07180d90b72 0x38ec5b24471806e 0x382c41d8e511b12))) (q (q (w 0x1bcc34286c70a16 0x1aac1da85712192 0x29b449a898310fe 0x1cc07180d908e2) (w 0x63472c4471806e 0xd7444b418d869a 0x2324105834d031a 0x21d41da85712152)) (q (w 0x38c06c89771252 0x11c4385870d00e6 0x636358881b006e 0x1be4105834d0a25) (w 0x38c4348d33140e 0x3a2a1aec6b11036 0x22dc6ce8f590802 0x82c1a68cc515ca))))))) (q (q (q (q (q (q (w 0xed450386f90a1a 0x23fa269c6ab0ae2 0x1be441387510e66 0x144e358881b140e) (w 0x144c2f38969108d 0x3642dc86cf09a6 0x1d4438580e501c6 0x206c50386f9104e)) (q (w 0x134e3588825147a 0xd7426987331265 0x209c3a8870b0b72 0x1ac440d8a070df2) (w 0x1cfc1f18b7686bb 0x1be4105834d116e 0x24944c084e7140e 0x1ac440d818d06ba))) (q (q (w 0xdc238870b00e6 0x13bc71d8c34831b 0x1be44c185710a22 0x2d43a187fa86bb) (w 0x1dbc15f84cf09a7 0x5e4040857f081a 0x43409588a3033a 0x15c4536807301b2)) (q (w 0x22bc48089a11306 0xaaa206c9c7076a 0x84431a82cb013e 0x17dc8298cbb1076) (w 0x2240438f590afe 0x2dac42d81a502f2 0x2404206835d0e8e 0x271c1da8571115e)))) (q (q (q (w 0x24d4470898310fe 0x1c34385818d14da 0x364071803708e2 0x27e7be803780e6) (w 0x145419c806b1fcd 0x37c4808418d8266 0x292456c8e7a881b 0x11c648489171232)) (q (w 0x3fc5d0860f0ddd 0x6342c881030a8a 0x1d4437c8a07147a 0x1ac4413881b104a) (w 0x11c4781836311ce 0x16e443380db01c2 0x22244828a6f00e6 0x27c488891b17b2))) (q (q (w 0x241204fc037120e 0x11c601b891b1e06 0xd8c3588a4f1035 0x243403980d908e2) (w 0x2f644448905115a 0x27c01b891b120e 0x11c6088906c813f 0x27c01b88bd1219)) (q (w 0x310412f8ebe89cf 0x40c0888f0f01fe 0x1d4451e818d0b22 0x1ac441388250f6a) (w 0x281c041836311ce 0x36c0708d8b0df2 0x242448b80730b72 0x246c5ec8889120a))))) (q (q (q (q (w 0x27c273863d1e0e 0x31b2289c037120e 0x144419c84ab09e2 0x22742bfc51516d6) (w 0x39a41e188b70422 0x281c51e908f0b26 0x20943da87510df2 0x239c35888271036)) (q (w 0x219c2b88f0306c6 0x139c31e8f070a26 0x241c5ec8889013e 0x242448b890d0d9e) (w 0x246c4828a6f115a 0x3c0c809409f806e 0x139e01b891b120a 0x20c33287ef0375))) (q (q (w 0x148c78c89110c4a 0x2434105834d05be 0x1032289c70b115a 0x144c537890d0ac6) (w 0x4347868888881b 0x16440c685450206 0x29bc45680db01c2 0x16e428988e70e16)) (q (w 0x1bcc5238cc48a27 0x144c43383b50ae2 0x281c51e840d1222 0x206c41287510df2) (w 0x139c38586b1104e 0x24345378905013e 0xde03980371236 0x150a04fc04f1d31)))) (q (q (q (w 0x10362b886c709ee 0x1e6c59388431c59 0x2534273cd7b0f32 0x246a289c1131cc6) (w 0x144e01b85131382 0x248410e8ef31ce5 0xcac40d86f9064a 0x3a541ea82ed0226)) (q (w 0x3f9a2a1c8270f36 0x281c74c83391e8a 0x209c40d879b0df2 0x39417681130d62) (w 0x27c562456381ba 0x27e08986f91c52 0x28043cd8843158d 0x4ca399c1131d2a))) (q (q (w 0x1f9673987d18086 0xcc4b7803d2111 0x13bc42186fb0a16 0x2d34594879b0cce) (w 0x12ec0bc87e50656 0xf541eb88a3033a 0x44c04f87470e66 0x87417683251242)) (q (w 0xed44e38a6d0b72 0x3d023f2c9830ae2 0x67442d840f0596 0xf0c1eb88a316d6) (w 0x15c41da81130e66 0xd743a388e11306 0x271c3f2835f1202 0x3642dc856310fe)))))) (q (q (q (q (q (w 0xdc2898113064a 0x1cc06e80e501c6 0x1cce731803686bb 0xed42b888df0dc9) (w 0x1ccc536898310fe 0x1cc071835d0e16 0x398c48d435d8a26 0x149c01bc03706ba)) (q (w 0x3f24156907886bb 0x1dbc0338851047a 0x1eac3a387ef0266 0x39ac4bb8ba30206) (w 0xd4430b820b150e 0x249449e88c11196 0x287435286cf06ba 0x439a289c0370d22))) (q (q (w 0x1b9601b86178d5e 0x63419c864319c5 0x281c37c80dd01ca 0x1db40e48228831b) (w 0x1cac12b87af1d7e 0x634088812b0482 0x43845ac8ba303e2 0x37407285b9057a)) (q (w 0x23c44be8951124a 0x1a441f9412b9302 0x3fdc1e789e2831b 0xcbc19a83a91da6) (w 0x281c5d18fe30422 0xfc434886af0df2 0x72601b87031fc2 0x410c318837b16c1)))) (q (q (q (w 0x1644262854520fa 0x7243d587ef0b26 0x634095870321c6 0xd7449288c110e2) (w 0xdc35286910d5e 0x4ae289807301c6 0x27140a282a71f3d 0x1c1c34890c9117e)) (q (w 0x214412d81a5076a 0x3b9c3a387ef16d6 0x139c49e8a1d11e2 0xdc34880d90dca) (w 0x21c4460812b0226 0x63603980e306ba 0x40046218b7f1c09 0x2dac42882e30b2e))) (q (q (w 0x287446f83b516b6 0x139c773893d0e8e 0x21c40c6870321c6 0xdc34886af06ba) (w 0x4ac089807301c6 0xfd41e38ca28257 0x286c01b418d87f2 0x32f473940378256)) (q (w 0x7262208bd68257 0x24844748cbd0e79 0x95e217850a8483 0x4ca1aec1131769) (w 0x13c428843f399c6 0x45627981148a27 0x1442321c19b1e81 0x7cc58d46e589e6))))) (q (q (q (q (w 0x17944a1473387aa 0x1f9677a88ea8edb 0x311a423c0970171 0x1df464c484f8232) (w 0x22167ac882890db 0x1bd4364860f2065 0xbb4581489d8de6 0x39e0738c789157)) (q (w 0x22be0978b891af1 0x35fa45bc5d7134d 0xbb408988bd81c6 0x2a3c37c8ece917f) (w 0x361446dc7490e8e 0x270608689a981c6 0x4ba4e2c5d91359 0x181c6a348db91b6))) (q (q (w 0x15c40ce889c93eb 0x1a3419e489d8d36 0x2bb40cb4a478cfe 0x256e04d895b0322) (w 0x1042234c4690cc5 0x2daa527c2df06a6 0x75418d4a678226 0x3ff450c868706a6)) (q (w 0xebc16f8353149e 0x206481d81ea8d0f 0x11a6234850a9033 0xfba03ac0751055) (w 0x20621f7c24b049e 0x31cc17b8cab12d6 0x20661d78687068e 0x4d2415c66d0a1d)))) (q (q (q (w 0x15c46cb4a7ba06a 0x38a47ed4a938d36 0xbb41c488bc957f 0x3dfc363843a917b) (w 0x3b147f7443b9a4e 0x307c43b828301c6 0x23344d3837b076a 0x38c43b4ac592ba)) (q (w 0x27d64fa90a095b3 0x31cc1a3896b03d5 0x4012576c3af05ee 0x10dc7564b0f983e) (w 0x142c234846b0546 0x81c85d44698496 0x225c50c80a50556 0x183473f86331382))) (q (q (w 0x1bcc377887506f6 0x11a434284f71526 0x2324587824b05be 0x11a64d089110d36) (w 0x18343638ddb1cfd 0x22bc1bd86f50de6 0x232458782df0226 0x1bbc7c089288ddf)) (q (w 0x2324587824b05be 0x1a6c23480d91222 0x136c03a87fc88d3 0x183407780f71cfe) (w 0x1bd45e786c7035a 0xd4c3438a7d14c6 0x92c2348231075e 0xb7c464869b161e))))))))) (q (q (q (q (q (q (q (q (w 0x11a680090ba80eb 0x1bbe2ae856d1cfd 0x379c60f4a938876 0xd4c18d4b2585be) (w 0x2d0e0df81c3075e 0x18d410984590ba5 0x174e06580f888b3 0x307a507ca0f1d29)) (q (w 0x12242144b4d8406 0x2d6672790c48913 0x156470286c71a49 0xb7c469866509b2) (w 0x307a26cc6990c0e 0xed444e4559859a 0x20944478e4e913b 0x23a447586b115da))) (q (q (w 0x1652447c69b11ce 0xabc1fb4aed8a9e 0x2d86070899c855f 0x11dc636806d0e59) (w 0x4d484a90cf16cb 0x164c734879f01c6 0x2dfe01b85cc96f7 0xf5407085c31ce5)) (q (w 0x4bc7018339009e 0x4540898e991c42 0xc04118888f10ca 0x1d4437c8a0716fe) (w 0x1ac4413881b0f36 0x44c2bf488f91da 0x17944474ba198f6 0x2d865b088e2911f)))) (q (q (q (w 0x2e825dac3af15fd 0x209c3a8895d0c7a 0x39a440d8a070df2 0x1ac44128a3d0b26) (w 0x67456c88e29743 0x43420a889910ae 0x24ac1f08ac50afe 0x151458782cd1742)) (q (w 0x1a6c73485930b22 0x257446689a70c7a 0x1be441387390ea2 0x209451e881b140e) (w 0x215e4a188f70d62 0x45c50088bb158d 0x227c74c411787ae 0x1d4437c8a3d16d6))) (q (q (w 0x44c413881b104a 0x25744d386b1113f 0x258c44c48bb91ee 0x24ac76e881901b2) (w 0x18f434d86cf1176 0x244c1188877119a 0x401c447894310ae 0x12ac5f884489033)) (q (w 0xc9c28785c3051e 0x4644f187011566 0x2dfa08cce2d0796 0x2bec2e6428f8602) (w 0x29cc1c68d12864f 0x223e417885798da 0x39a42a28b590506 0x21943cf85930b22))))) (q (q (q (q (w 0x18f445488e70462 0x179463f8c7b1b72 0x281c4128a3d051e 0x209c3da881b0df2) (w 0x31b2147c8190d62 0xe243cf8a3b0576 0x22ee3588825147a 0x20bc45d832710ed)) (q (w 0x164c734892b0a8a 0x281c51e81190b22 0x206c412879b0df2 0x18f434d86b1104e) (w 0xc9e47b895d134e 0x27a437c8a070231 0x1e7c44741199b16 0x1ed451e85931cd2))) (q (q (w 0x31fc37c8827104a 0x394c2c2488f940e 0x18c410886890242 0x22642e68ca51e4a) (w 0xbdc4668b5917b2 0x244c31e81191256 0x20641478ca1064e 0xc9e21b8e90851f)) (q (w 0x401a157c3cd055d 0xebc82d428f851e 0x1a6c40cca690766 0xa3c4758ca10c0e) (w 0x2f413d80289177 0x9ee30388188053 0x1a6c45d845f1942 0xab4330445f851e)))) (q (q (q (w 0x187c2c98a3b098a 0x20945038a3d0df6 0x1aec30386b11036 0x1986534837b1a4e) (w 0x1a6c61383170a15 0x32843304819886a 0x27d222fc28f08be 0xa3c22f869b0602)) (q (w 0x198440c89108cc3 0xa3c3038d270d0a 0x18cc820466188be 0x198437789f51616) (w 0x232414786070d36 0x385c850466188be 0x117c3308a690dde 0x2fd4147c28f0c0e))) (q (q (w 0x198606c8e3a88bf 0x344430981e9184d 0x221c04d81a10052 0x212421a82cb1382) (w 0xdec2c9876f098a 0x21941d988a9183e 0x209451e825b076a 0x23ac1d788e70d62)) (q (w 0x2dec43e402991fe 0x36e463d8751076a 0x28f42c9882f104e 0x206c37c8a07104a) (w 0x312c591409b8d62 0x179c04d48199516 0x117c1d780292026 0xa3c0148ef5051e)))))) (q (q (q (q (q (w 0x1cc47c402988be 0x1aec71d8b2301b2 0x16442a286f30d0a 0x206c4128a07147a) (w 0x1ce34d83010d62 0x4543b780210481 0x1be451e813313f6 0x206c412879b0ea2)) (q (w 0x1ac40898325104e 0x239c04dcd5511fe 0x9062d088ff00e6 0xc0401b85df1369) (w 0x31bc06c88e29177 0x39a43cf8bcd105e 0x281c51e89330b26 0x209444f87510df2))) (q (q (w 0x26ec4b488271036 0xcf410a87e2913f 0x258e3558f5901de 0x8c443e889f0d61) (w 0xa412088bb1232 0x9042f3828f08be 0xa6014845f051e 0x3842120c5f90b59)) (q (w 0x3384456489f842a 0xa3c01487e49177 0x3afc41787768053 0x28f41fa85931cd2) (w 0xaec3da86f9140e 0x209c40d8825056a 0x26ec1bd86b11476 0x1dde014828f11fe)))) (q (q (q (w 0x23ec8538e7b2029 0xa414785e711da 0x325a3bbc77706f6 0x431436381b70c6a) (w 0xdc65088dd0de6 0x9e458c81191266 0x1a6c2cf85ad1b4a 0xa3c8539015086a)) (q (w 0xa63bb802908be 0x3c9a3f2c69b1b31 0x19ec3638d4b08b2 0x1a6c37987e5218a) (w 0x239c650859f1152 0x369413c8b1900e6 0x10d434d859f0b5a 0xa42f390a7202a))) (q (q (w 0x42a4147845f0eee 0x1c2c5fa4029851e 0x1ce2c6802911d6 0xfe41fa82b91e2d) (w 0xf3463483f6851f 0x23ec476863d111e 0x206c50388270f6a 0x1dde2658aec88bf)) (q (w 0xa4357845f0e39 0x1cc1f886b10b1a 0x175c86a8cc08fcb 0x143c28883cd009a) (w 0x39dc2788aaf1cba 0x16447348593105e 0x23ec47686cf0c7a 0x28f440d8a070df2))))) (q (q (q (q (w 0x1cc47b86b1104a 0x1cc1f8871d0fca 0x1ce2c680290d5e 0x31b22abc7e70aad) (w 0x20bc23b857f16c2 0x15fe3cf8e690b26 0x1634014870b0ed9 0x36723b6cbf500e6)) (q (w 0x26722fbc5710bee 0x1bc61547e580de 0x20be03786b48fcf 0x223e50386f91b3d) (w 0x23de4128a3d1036 0x33024e0c5e500e5 0x23dc35849f5a1ba 0x3d41dd89fc9517))) (q (q (w 0x15fa4fec5710d36 0x1ebc37c8a071042 0xf1c1e688570f56 0x164c63682bb14ae) (w 0x2bf22bfca490f3e 0x215e2c98c87094a 0x1f322bfca8b0afd 0x3c9412e821503c2)) (q (w 0x60c0a0813f068a 0xbdc6148177030a 0x27f44958c6b0d56 0xdc08c80f50776) (w 0x15fc43b85710b9a 0x1abc34d8bd91132 0x269c3b683f100e6 0x270431e895d119a)))) (q (q (q (w 0xe3415a83f880e7 0x6165248e688233 0x1db41f8871d00e6 0x1ce2c680290d5e) (w 0x429c80a809b006d 0xa4475870b0b42 0x18b204dc0730b1a 0x278c0f0c6fb0526)) (q (w 0x134752476d8cce 0x2512026c50f0a22 0x1a6c38586071bc6 0xbdc1a3896292bb) (w 0x398c4994963883a 0xebc8018d8112c6 0x252c80a859f006e 0x179c81885df12ba))) (q (q (w 0x1634014869b0136 0x135c793409b80e6 0x199c591495d89be 0xb3e167895a92c7) (w 0x26c432845f0d61 0x26c40c2857e88bf 0x16b42cf896110f2 0x1a6c22f85df086a)) (q (w 0x1cc303863d0136 0x3d41de81e8830b 0x1a0c7338d9d01e6 0x15c421a8eff0b5a) (w 0x1cc34d8607030a 0x1a3c1878e3a80e7 0x1abc039871c830b 0x26c1f8858d0052))))))) (q (q (q (q (q (q (w 0x198c3188b0e8053 0x164c2c884c50a8a 0x15245c540738e16 0x1c0204dc5930b22) (w 0xf247d5430f87b2 0x117e3e1828f2012 0x117a2bfc70b1b85 0x44c6c2445f8eee)) (q (w 0x39406e872c8eef 0x12942a48c7492b7 0x164c2c88e690a2a 0x1c2c34349a78042) (w 0x39940728bc48d0f 0xce402784ab0b86 0x145408a8029043a 0x1ef43b449c18226))) (q (q (w 0x292621a846e93fb 0x1f8a559c3490b55 0xe72562c07900fa 0x8402289a709e6) (w 0x4cc09785110a2a 0x1ad439549a79b72 0x39741e6862c958f 0x1c2c527462d955e)) (q (w 0x2b4256cc3af205a 0x45c44d4aeda092 0x281c4e08e2895f7 0x44c358881b0df2) (w 0x10ec2ae8f129383 0x33642bf8b2509ba 0x1b3c45690b9142a 0x10ee38585d70bb6)))) (q (q (q (w 0x155c331861f1cb9 0x16447348b7b098a 0x1d4447b8c7b0b26 0x28f440d8a07104e) (w 0x10ec50ac6b1104a 0xa436782df0e16 0x273a21dc5db006e 0x248421d90cd1382)) (q (w 0x3742a1443b806e 0x24545e286b101ca 0xa410e843b125a 0x270448f443b806e) (w 0x206a21dc43b120e 0x39722a1c6b1217e 0x155c4e0c4f12182 0x16447348b7b15fb))) (q (q (w 0x28f42a1892f1516 0x20943a886f9140e 0x1b3c35888271036 0x2c9631e843b1242) (w 0x44c1e58d730be9 0x10ec592890516c3 0xcac0958132964b 0xf243cd87510df2)) (q (w 0x39406e88271036 0xbb45e286b11aea 0x248449689150226 0x38ec2778d6a8257) (w 0x4bc2b885bf01b2 0x1d4437c887d0656 0x209c40d88bd0f36 0x26ac358811305da))))) (q (q (q (q (w 0x175c59289191266 0x10ec01b812b0bb6 0x3bfa095c029043a 0x406221dc1dd086a) (w 0xebc343870b022e 0x1a6c21d8943119a 0xebc66c48bd8052 0x22c448f8e7509a2)) (q (w 0x16e431e86cf117a 0x22f60958b610bae 0x16e445e843b1ce9 0x2bea21dc12b0052) (w 0x398c4a288d10d0e 0x2b2245ec0290d36 0x293c1ae80730786 0x24b41d7868705be))) (q (q (w 0x22f4458891f09a2 0x4ac014869b0d9e 0x269a039c43b0c7a 0x2e3c4ff8a010e8e) (w 0xc0436789b10796 0x17ac4d3435d8226 0xfac4ff8a010e8e 0x134608983cb1dce)) (q (w 0xd7618086cf06ba 0x20343b6862d0099 0x164c734811121aa 0x281c51e8591134e) (w 0x206c41287510df2 0x18b654586b1104e 0x10ec039835d125e 0xc0449086cf0c7a)))) (q (q (q (w 0x2f9c57840738256 0xd760ee83af06a6 0x16e42ed90371296 0x25141ae90368877) (w 0xa4731835d8876 0x1db60ee8da48877 0x10ec485435d86ba 0x1cc095802906ba)) (q (w 0x1ac45c58d1c86bb 0x13c0ff84f10ed6 0x38a428a85110792 0x7fe08986f91c42) (w 0xc0436784d1206d 0x38a42df85148877 0x2c342c844d18df2 0x16fe3a387ef025e))) (q (q (w 0x10d434d811309a2 0xa40ee8af10d12 0x44c0ff85be8ed7 0x1a243b589b1136a) (w 0x87434d843515e2 0x3694014843b03ba 0x7fe014843b03ba 0x7fc4e7876d1215)) (q (w 0xa4095807306ba 0x175c4a140739242 0x21f20ffc9450257 0x206a1aec8790bb6) (w 0x2f1221dc6b109a2 0x2bd450a45638ac6 0x2b6416f870b2172 0xa436790c703fe)))))) (q (q (q (q (q (w 0x33620ffc63d00e6 0x1c2c7ac833d169a 0x16fe31e8c1b069a 0x16447348b7b0aad) (w 0x28f4413875111ee 0x27043b5c6b1104a 0x1ac440d86f9140e 0x24e44a38945120e)) (q (w 0x16b433e868b0b7e 0x181c21a8f231c82 0xa434d86cf03fe 0x43da0ffc63d00e6) (w 0x399a2dfcb590592 0x49c077872708d6 0x82c3558abb047a 0x41ea3b6cf5b0692))) (q (q (w 0x415c3b682c90cae 0xcf456c869b166a 0x1aac1a4820b05ee 0x1db409084628edb) (w 0x13142c885450b7e 0x40c04183bf0fde 0xdc7478f651eb6 0x7fc105850d0d9e)) (q (w 0x27d20ffc02900e6 0x2abc72e89c1079a 0x16442c98e690ed6 0x28f45458c7b1b72) (w 0x206c41286f9140e 0x18f436790b90d62 0x63c605446383fe 0x46c06b90991536)))) (q (q (q (w 0x35e17b834901de 0x3d9c03c8e391e8d 0x3ce40d980d70f9a 0x19fc5598e8f0692) (w 0x824645909881af 0x63e74783490406 0x63c06b8f310681 0xbdc74783491132)) (q (w 0x25844d8862c81af 0xc045ec80d70bae 0x163436790c708c6 0xfc431e80730052) (w 0x187c83540d783fe 0xab475f865f04c2 0x28ec1fa87c3098a 0x1e7c54585931cd2))) (q (q (w 0x209c39c87b50712 0x1be46dc8825147a 0x1ac440d8a0718f6 0x42d41168344831f) (w 0x43940d9c68b0cfa 0x63c5ec88891e8e 0x1bdc06c8fea831f 0x118e341869b1cce)) (q (w 0x209439c8a3d1772 0x16fe2c686b1104e 0x3b40d981210855 0x15c44448e671e8e) (w 0x63c2df886717b2 0x3c8c77f85ad038e 0x1cc34d84351f6a 0x35c60d860703fe))))) (q (q (q (q (w 0x8da0c7c0290c7a 0xe9c5858f3d0406 0x63c1a481dd0eca 0x1cc01480d71836) (w 0xa40398f030c7a 0x415c32a8cc881af 0x161411e8dfb0626 0x4840308053166a)) (q (w 0x38447ad86ab1ed2 0x63e105834905ee 0x63c0778fa32131 0x3a3c1a486ab0d36) (w 0x252c2ed8944831f 0xc4e6c2835c83ff 0x307c0818b5517ba 0xb1452f8f591de2))) (q (q (w 0x8fc30a86830d16 0x1f40ef8fb515e2 0x10d472090cd1f72 0x3e22dfc34d206e) (w 0x1b9c33f8e3b019a 0xbf42088ef106f2 0x2bc460f825d0456 0x42d454d833b00b6)) (q (w 0x544071812f0206 0x3d641a684351c82 0x58c71d40cd8c2a 0x103c77883790cfe) (w 0x2bc412e822b05fa 0x42d454d833b00b6 0xed42b88f59069a 0x38ec277851080b7)))) (q (q (q (w 0x58e0818bb10206 0x3341ae857100b6 0x16fc40d86f90c2a 0x433435888270ea2) (w 0x35c81b84351c82 0x16e286802900e6 0x118c08185710625 0x1a2c0e381d91de2)) (q (w 0x1a6c2d685b10cfa 0x40dc21a8e41219a 0x71457840cd869a 0x16c066422b837e) (w 0x1ac441387390ea2 0x35c81b822b00e6 0x2594394405b8052 0x4440e987610e3e))) (q (q (w 0xc2c14382ef05e2 0xfd4182812f1d92 0x1ed41c480e31476 0x1ac441387390ea2) (w 0x15c40798e66819b 0x77c57880cd06ba 0x43344a9821d003a 0x1cc81b84351c82)) (q (w 0xa406b805b03fe 0x3347e981348627 0x1ce43a8838901c6 0xc1a066c6b1104e) (w 0xde6175868d0cc2 0x19fc3428c850689 0x1bcc5cf90828b7f 0x26cc183837b0cd2)))))))) (q (q (q (q (w 0x1a6c2df8e3b01b2 0x24c411c437986f2 0x40c0338209068a 0x3b409781350856) (w 0x1a2c2d48e6701b2 0x1ac441387510cfa 0x3e7c10183788b7f 0x1ed42c686af0e3a)) (q (w 0x281c41387390ea2 0x71c11586b11036 0xd742b885bf15e2 0xc4c10e8953019a) (w 0x3904866805b03fe 0x35c81b8073086a 0x209c3a881630052 0x15c4358881b0df2))) (q (q (w 0x16c0ff80cd06ba 0x40dc21a8e41219a 0xa410e895300e6 0x71c231416381ae) (w 0x15c40b185ad0b62 0x16c0ff80cd06ba 0x433435888270e72 0x40dc4a984351c82)) (q (w 0x1cc014821d0d36 0xf74805405b81ae 0x3f544a540d7a01a 0x1cc781802882c7) (w 0x77401b402980b6 0xa4850405b9b4a 0x310480440738a46 0xc4e090834483ff)))) (q (q (q (w 0xd7629180292175 0x3a1bcc0dd2129 0x14522dfc4d509ba 0x312316c111088e) (w 0x377454940c589e6 0x181c78082df0afe 0x1ce423146619282 0x1ac443a88270ae2)) (q (w 0x71c0ee8911019a 0x198421a85ad1dfe 0x1a6c2ed899f0c0e 0x148c2d0821d0052) (w 0x2662039c07306ba 0x1ce01480730a46 0x2ea21aec3dd175d 0x11a4377466185ba))) (q (w 0x250478082df00ea 0xa480790070d5e 0x63c173892880eb 0x403c01b807507e2) (w 0x1cc01488c9200e 0x63e518881a80eb 0xb92173c2150625 0xb9610583490d56))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(18,51177306242105847302383458256748167174),(19,1261049681736171526),(20,1139527811834060887),(23,8117414157133615939717),(27,139103724535895),(29,9298240002965606924421),(35,436884902009806879),(38,846783027168961058541601931340),(43,1108012517093875847),(45,9335092958719332655191),(57,1139537163857109079),(58,9335079445171671081047),(65,1860113651979329623),(72,547233879010451197975512285317),(73,1035950524204638342),(77,123323420617485105863606301),(79,15237470019878528548868),(91,53199193144132843315757192),(98,22951944211),(102,36573695784006179711418397),(107,69822587354720234819076232),(111,7896165820435117408342),(115,11363649242107862032389),(126,16644841592),(127,8523224525002106986646),(128,123160269340830),(138,188022327271443),(139,5838921759),(140,1441187617906696221),(142,968373436358566035),(149,1026926276277755968),(158,1270082716897075218),(162,1121527164602957921),(165,75565944255605904046964895),(166,47833118335024),(167,544759509646406076895413289100),(169,8781690611767021191318),(176,136898996650116),(177,1080989267780378688),(184,66499000473372251483439244),(191,262463237744553761983627837444),(194,41543364945225077852526003675423219877),(198,14906410421716555104297),(199,25301041214),(217,8375677594009993519254),(218,51177427936563469212387987540404125700),(219,1071983720276615343),(220,5132068668962635871980456785469597),(221,23624032353),(222,12839492372788973019164),(228,1540347084392816662),(233,10773348923201055662084),(240,115465919339359775612321855),(244,810742502202318980),(245,1026915284316102788),(246,1026919682362613892),(247,1026919682631049348),(255,262463238002875734110222065670),(256,10847144912193109417990),(267,391851654850732054),(268,1035923583082487942),(269,1035927981531652230),(271,1072075721353374567144484126761),(273,14094852751219776282646),(275,14906410425567597305909),(277,15369674915),(279,1585329198691262513),(280,1153060607123431581),(288,1099004218327990381),(292,307041168527758110209454997532),(296,1441249191900184631),(299,9003002017000365596820),(301,23624130657),(302,102266259734690),(317,633901773675301927432956158120),(322,1396146124343336982),(326,1396146124410445839),(327,122113314206249757130063927),(328,175926222970928),(331,128452426897000134244352014),(343,175926222905385),(359,40047537162667575893057693577821429896),(363,1387141674538803220),(370,1040435979809628329),(371,74357461157846294518292615),(378,170428463505427),(391,210014103265311),(396,846777897163456660),(401,626466576952024582026513678498),(403,990909030104211589),(409,571986031110001813932322513032),(412,1720563081526566934),(413,855785096552431766),(417,2892057),(429,14906410421716555104300),(430,9224241334949502181530),(436,1878030185027371028),(438,47834258915348),(442,9076897086833086128283),(444,5838905363),(461,269902967459890680502558244892),(462,19949194611137382822494212),(468,1139514621251829917),(479,8523143412924109422614),(501,60478978531383),(502,609140250887782074883392061588),(503,105015575683230),(505,53331682836488),(518,9335052420825128099997),(525,80273342496835),(526,9002880406064719110292),(529,224307217989731),(530,887298196832829572),(531,896305396087570564),(532,950348591616016516),(533,124804368744580),(534,178125984538628),(541,544992185599582230),(543,1026937276964839556),(548,1468229558850871302),(553,8043748802220791185540),(556,9076838540037728886919),(558,1035945575865442438),(559,479170744036687511012086748975743252226077),(561,6247608626919592062976466960687140),(568,153937466695687),(571,15053020595190753755202),(573,923326993851793540),(575,932334193106534532),(577,2251609936497299083896645445173292),(578,986377388634980484),(579,15089914069593136472110),(580,65894242622850078675615876),(588,7564052382712339865754),(590,68725986787357),(598,1022653937483565694363330273350),(599,77380144655278989490192553),(600,1139547611432755384),(605,66498779238544706425299091),(616,1860043276791767062),(617,13023761630398553096200),(620,633901773564567417595610276009),(624,77380144799411770892746909),(627,391848905400557590),(634,1824007332880343058),(637,1139531116677685405),(640,981902380739747986),(641,123159597482080),(649,188022595969046),(651,15385147558008749203476),(664,1010193228122421061514877747227),(665,25636610158),(666,15495814511654205014042),(667,8265145769249046364316),(670,436896997980028950),(672,41543324348218522390642658449754120375),(673,66526292484151),(683,307041169708493860410606764060),(684,9335137974922786513058),(689,4464571480832150511656),(703,9335137998563561709737),(706,130857387475110),(708,633893913775676830700539207837),(715,1153054011597127825),(718,138554573168781),(721,1022576255403432186992226877477),(725,1139527816062607517),(728,129757741613220),(731,3456759802112509794809503356636015011421011972),(735,132505782591621),(738,125358553636905),(739,72845455256526777146785932),(742,126459139391609),(744,1116968032187777040),(745,810733704968315012),(760,17613609726801645310645872814238875652),(761,16643981408),(762,549495785227034679),(763,5132068672287477158941551637012628),(767,309519165997544756919495245870),(770,277331515939669825596911108140),(779,2039904),(780,1080994217999302828),(781,1135039063399170220),(782,1135037413527748780),(786,71637267356225689452093606),(790,188023401275399),(795,131957436235982),(796,131957436039342),(797,131407076245678),(800,8195039380925048224413741102932021),(801,626464157218677831915835392145),(802,103374594950219899986845703),(816,58337681405931763667296401),(823,1878068121400131634),(835,626471413245598849251845357727),(858,153935184723973),(864,1711436585125814331),(870,138555311210682),(872,9076667383459068944534),(877,1711436585126035516),(878,114852565098902885036040252),(879,14020088505352482988085),(880,1031448573777313925),(881,9335169515514951745656),(882,188022327001107),(890,1153060608667254972),(892,3383639),(898,1139532216055480348),(911,1751936540138848260),(912,1116971880478482441),(913,1769950938648330244),(914,544750442628953971534915158044),(915,75566940623001156706558099),(916,1751958533056086060),(917,1823994134176776196),(918,1842008532686258180),(919,7748447747163028619411),(920,959367336615452819),(921,1396146124611772457),(922,8523260544995784310824),(923,226507784724509),(924,3547445),(925,66499000599473590939918484),(926,19948751844240868136501252),(927,124830114099735463992156182),(928,3481873),(929,3547409),(933,2398355985748044693540),(935,3514649),(936,3547417),(938,3318043),(939,3350811),(940,3514653),(941,3547421),(942,152464114477142015958780054190553332850734),(943,3547423),(945,3252517),(946,1031427681043259561),(951,193521630584849),(952,3547433),(953,1769972931565568044),(954,14352044320389790793794),(955,1261055728110968861),(956,14499618272979467206722),(957,1819512527466643500),(958,1842030525603495980),(959,14794766178158820032578),(962,11252991316006586122306),(964,9076901570639759335590),(965,3121461),(968,6789226074625289552007),(969,563017030140600349),(971,549495783079452719),(973,3547447),(974,208915598762076),(975,193520556793885),(979,3350847),(980,6789194547778630516869),(986,3547457),(987,3252551),(989,7342659926432953974919),(990,3318087),(991,3318109),(993,14942340130748496445506),(994,15237560094622271291418),(995,14610298737421724516418),(996,80273342496875),(997,756685010740740136),(998,1026900988382969956),(999,116558031536260),(1000,153934245314567),(1001,14020088513050473963612),(1002,864771401797632064),(1003,14020088513050473570349),(1005,3449175),(1006,113260906021007),(1008,1134987379439861884),(1009,1080944183911415920),(1010,15089828501748629823497),(1011,153934379589637),(1012,963850593599782998),(1014,819735405523927094),(1017,1441187618913329169),(1019,25300836444),(1020,1035908187637710950),(1022,1008886589873487968),(1023,3416421),(1024,3481957),(1026,2271899778577775274351287710793772),(1029,810728206269186100),(1032,3481969),(1033,869295344739147911),(1034,1860053722890649650),(1035,1121499673590669445),(1036,945882303786117959650294218782),(1039,3121529),(1040,3449113),(1044,8523251547150365327510),(1045,188022327394355),(1047,153935184994309),(1048,51177427936563469212387987541813526534),(1052,869298644079460514),(1053,1117012568181407864),(1058,725166955476254736),(1059,62870046294216368882516103),(1061,2292174757820739162940198124306436),(1063,11437373169107428777991),(1067,12987057320378216628303),(1072,636375536251859229494211821730),(1078,277332120402588641210264829996),(1079,1040455772025577638),(1089,123323420671532150286983234),(1090,69822587354720235020370070),(1095,1860180166660776015),(1096,711649014467035166),(1102,633901773564495342406030581917),(1103,8523251547150365376647),(1107,292766964684939284),(1109,11363649245956488470569),(1111,270246217768943636),(1113,1153058410315161784),(1115,125352446615655),(1116,1040455772025577641),(1117,1098981675520778292),(1119,391846156621488157),(1121,1121500773102297223),(1123,9445818463007295275182),(1125,1153058410180567209),(1127,9261364524271848161428),(1129,1139543211977056432),(1130,1400648624526098452),(1131,8449437547607555735699),(1132,7859141737249454235781),(1133,391846156487016468),(1135,1139543210634780829),(1137,153934379515921),(1143,8523224525002509770911),(1150,262473513614020486333089488900),(1157,1080989267109290038),(1168,1491011),(1169,1135039062794535033),(1181,131956697890937),(1188,14026743905),(1195,1112492474403037348),(1197,1842008535035191302),(1198,981899629007347752),(1199,77380587377132908953485472),(1201,210014305050707),(1203,210022760923198),(1205,9002857885867424759941),(1207,1116972980930379896),(1209,73752887558569537844977832),(1215,4462635249165255850931743397904516),(1223,2535576054278599099717986134999084),(1230,1842020080779714564),(1236,391846156487073814),(1246,1711436585125765173),(1248,1720563081056837719),(1250,1117018059967356969),(1254,1540287703248683087),(1256,5132068674705623946038599567777845),(1257,53332488142856),(1258,210560839286832),(1259,828761848849604741),(1260,9076653869361651949718),(1261,6936804533563372576901),(1262,25636610110),(1263,210015109963807),(1264,6383316631413488566420),(1265,25636266046),(1266,47833453608980),(1267,47833453608968),(1268,3383607),(1269,279253417023684628),(1270,3416445),(1271,4612172460519632535612),(1272,563017030879158364),(1273,563017030409396301),(1275,131401304367238),(1276,130857387319462),(1277,153937466810388),(1278,2679079),(1279,194067963502614),(1280,188570405363734),(1281,188022327238678),(1282,1396149973036736534),(1283,3383679),(1284,3137917),(1285,73751411787513494880026761),(1286,1387141674136125469),(1287,26296424243129542303432724),(1288,188022327394335),(1289,23690330174),(1291,1067469668241768548),(1292,869299742987010207),(1293,16711581748),(1294,9335174031760170688681),(1295,16711680064),(1296,12885884992),(1297,3137657),(1298,3121473),(1299,2271904730338006202848682145497134),(1300,117109263433768),(1301,2398355982998929981462),(1302,67077592064092),(1303,549501283859177552),(1305,67074571878460),(1306,140754199961781),(1307,8389599342),(1308,945889562248446120852344987710),(1309,66524816048176),(1310,3514721),(1311,436899745752399932),(1312,436893148682616880),(1313,1099004218328064164),(1314,9002961468658854166676),(1315,950363987329343654),(1316,1031441426616467592),(1317,3579060207452061687830),(1318,210015110414398),(1320,68725315739703),(1321,1396146124611698710),(1322,175926223011871),(1323,66524816064560),(1324,1026943868463800416),(1325,68723839205407),(1326,292766964349321236),(1327,869296994543542434),(1328,544965795038658580),(1329,77380144655277889508679840),(1330,1387138925356941332),(1331,1261055728110870545),(1332,9445872508951536042172),(1333,1153060608666992819),(1334,16980549752),(1335,16980549684),(1336,77380144655275139924230303),(1337,262470492037476332793191841836),(1338,1031430430090764457),(1339,9002857885867424587923),(1340,9002970478057333629075),(1341,270245117116448776),(1342,9445872513898734166197),(1343,3088693),(1344,1724926490199908374),(1345,633901773785977887723682726069),(1346,1153060607526084765),(1347,1121523313090568342),(1348,28790497360),(1350,105015844151461),(1351,3416373),(1352,9445872508950931939516),(1354,69822255308815611368489092),(1355,1071983718196240553),(1356,9334881264245931221125),(1357,7010591510958125162646),(1358,3137857),(1359,60477502111792),(1360,14905478176593689419829),(1361,869294245496037512),(1362,69219120699700039325655188),(1363,1153058410314768553),(1364,8892199939422498881672),(1365,101166412488840),(1366,3449209),(1367,25636331582),(1368,950360688727212182),(1370,126458065264741),(1371,126459139752057),(1372,1441220604597764125),(1373,1040432680804884615),(1374,8892402623948336406704),(1375,391843406701314068),(1376,1720502064537452606),(1377,74357793419942394531791014),(1378,1080956829100482672),(1379,122414069709929194960519174),(1381,7932928714643804045462),(1382,968375085894385718),(1383,77380144857937673180225672),(1384,8892199939422498898056),(1385,193528073035868),(1386,860289795288826018),(1387,563017031751532604),(1388,76473450290564168848580770),(1389,103911969529911),(1390,292766964819337236),(1391,1711436584387518493),(1392,208915598639164),(1393,208915598770236),(1394,9076761960700578291875),(1395,563017030878871612),(1396,633897842784563552798630608912),(1397,636377351706831180216216756393),(1398,633898146602478980841933709448),(1399,554661822473859659052858130574),(1400,125909249728676),(1401,74357940935341590908985522),(1403,3726481021160122384392),(1404,954848893044170884),(1406,520008283667295042600010012425771446452252),(1407,633901773084911518939671339176),(1408,175926222913567),(1409,11363649245956354228265),(1410,8449437548707872874653),(1411,76171329727819428086251716),(1412,76171182140342292813521032),(1413,1139514621721690274),(1415,633901773675301922483341738146),(1416,563017030140919868),(1417,1387141674270367780),(1418,1787965337157812228),(1419,12080382004),(1420,1139544861513105613),(1421,1396149973036736550),(1422,292766964349321224),(1423,67076719607870),(1424,609140250592629665003423842452),(1425,210014909112423),(1427,3514711),(1428,3210102794234831880214),(1429,23018520584),(1430,436899745752383536),(1431,869296994543485073),(1432,27649646684),(1433,23019135068),(1434,105565935476894),(1435,208915598770268),(1436,1396151622304178214),(1437,1121526064957112516),(1438,5192923329040161377563760693420194),(1439,72846082535910472508784797),(1440,292768064666509332),(1441,9335151485721131688099),(1442,1121523316177813670),(1443,4612235516959917588540),(1444,4612235516959917514800),(1445,16711860310),(1447,16711598134),(1448,77378373727307818400473245),(1449,9445602263833815408807),(1450,117658348609669),(1451,1787965339640979460),(1452,77380587593326032837787810),(1453,16711483432),(1454,14020088513050473668653),(1455,47833453682696),(1457,77380550699847784177467564),(1458,18611342099260499994968268330653261830),(1459,4503148070659668846165739286274198),(1460,25569271900),(1461,153934379532305),(1462,74357940935341591244529842),(1463,115456917283210309908570156),(1464,1085498366040080493),(1465,9150553435095270719608),(1466,9002857885867559002276),(1467,116558836457495),(1468,1040433780048076967),(1470,66497856896837421320347788),(1472,1783483730447679532),(1473,1711436585126035539),(1474,869298643609600157),(1475,851279847053607069),(1476,2531609),(1477,123314603042287727034376258),(1478,9002839869819446468756),(1479,227053513662486),(1480,1121499673590669476),(1481,436899746758688776),(1482,1121500773102297238),(1483,1139536614974136484),(1484,11437445230550092947487),(1485,188029843726418),(1486,3800421137435417001991),(1489,1860113651979305047),(1490,616568497025452864129841119367),(1491,68727597662268),(1492,58337681405931764137058449),(1493,292768063391170577),(1494,131957435981998),(1497,66497856833789775383339156),(1498,633901773084911521688450408616),(1499,33551491928950896100589612),(1501,127008962699430),(1502,569516195697485668369336287366),(1503,633883637574137181230851162269),(1504,633898145016036472503902929055),(1505,14020088513050473963580),(1506,36573769570976976991485972),(1507,9335083926778918805640),(1508,1585335794821341201),(1509,66498779238544706290983045),(1510,1139516820879220884),(1512,76473450290564718738555040),(1514,77380144655275140729553056),(1516,66526292484127),(1517,7822234725107067043972),(1518,75564874335441879278280861),(1519,846777897163235461),(1520,66497856896837421320347796),(1521,9445872513900143747260),(1522,131956832108655),(1523,1022420481855627428),(1524,1022418282630906004),(1525,1153054011731746992),(1526,1067447680156934276),(1527,127008761372838),(1529,64382089111547529435299997),(1530,131956697530489),(1531,8523224525002509566087),(1532,77380144655275690485457056),(1533,4503148070054836992469201363058833),(1534,7674638256169192398983),(1535,8449437547608159715461),(1536,9076874545743393079471),(1537,9076626847213997645974),(1538,626473526762809314453939830934),(1539,8523251547150365376687),(1540,8523251547150365401238),(1542,77378373727311667563593878),(1543,72846082459336082153635976),(1545,562997787680579615),(1546,6494006103054195196039),(1547,633893309312739995191319216287),(1548,116558702747783),(1549,139103590178928),(1550,1099010815599329485),(1551,1139516821281816738),(1552,1117019159479066665),(1553,1108016365720871110),(1554,210015110045727),(1556,125355601207437),(1558,1441214007528095785),(1559,68725987049534),(1560,74356059178275094828146838),(1561,968380035039142047),(1562,136354743590953),(1563,9002880406064719110308),(1564,508960086958440465),(1565,421967749342159459622661977500297076244501),(1566,1860113645535944726),(1567,1153054009718079599),(1568,1823994134915096582),(1570,1720545485649223727),(1572,7674638256169058181253),(1574,58337607596435821894566047),(1576,108312969494662),(1577,1585329197751697485),(1578,25636069407),(1579,869283249304879120),(1580,170427993727007),(1581,3137817),(1582,1711436585461653564),(1583,14020660528483910164540),(1584,1711436584052031547),(1585,614081130122138649675026276472),(1586,229256563884124),(1587,210014908588079),(1588,25635987503),(1589,614092011044941609281114112148),(1590,277330608654923736974124138512),(1592,8120336392),(1593,1139516820879220900),(1595,76473450290566916352499857),(1596,11363649242107861958661),(1597,3129451),(1598,25636069431),(1599,25636118587),(1600,16443154556),(1601,130857387704535),(1603,1720568579890094159),(1604,175930249584699),(1606,1026940575633997924),(1607,175926222913583),(1608,28789882900),(1609,76170185763930494244798588),(1610,74356870862035935812698271),(1611,1080983771162443888),(1613,1031448573777354885),(1614,15301525545),(1615,8120967260),(1616,14832050273),(1617,14905446628855839596585),(1618,1085494518957400239),(1619,981902380337037398),(1620,77378373745326616365891759),(1621,77378373745326066475860127),(1622,1026938370905522217),(1623,238052656554043),(1624,16644759672),(1625,16643981398),(1626,2211045117290069552543043917684791),(1627,549474892828336157),(1628,7748142939086975578280643652861996),(1630,12618969110134265028615),(1631,959372835784401053),(1633,77380144655278989489987729),(1635,42540427923887284501313768215067197602),(1637,1117025213370474616),(1638,1117019166726881321),(1639,170982447177759),(1640,75869098218849482701185192),(1643,68725987049532),(1644,77380587593330981445533858),(1645,1108018014988132518),(1646,193522435891229),(1647,1085473625552068770),(1648,1098981675520925859),(1649,18858385488),(1650,53331682820104),(1651,8523395679381877997718),(1652,959366236432547868),(1653,7121271974300132548756),(1654,77379074744119415330291728),(1655,9002880403865561489436),(1656,1153058410314866869),(1657,2398355985748178911254),(1658,7859209291242790887558),(1659,209461327659056),(1660,126458065100841),(1661,126459139751977),(1662,60477501997087),(1663,7674638255619302367365),(1664,4868370109131773383393844093059204),(1665,563012082741289052),(1666,9150242661430939549736),(1667,8412548563055132721192),(1668,14905478176593689436209),(1669,11437445232199360462895),(1670,421967749342159459622661963987299036446724),(1671,4464566959640202780692),(1673,1441187618913361937),(1674,74356059178275094828277929),(1675,6789217067426034811013),(1676,1585329197751697425),(1677,14020088513050138124341),(1679,14315177864286972772396),(1680,959375034069352613),(1681,563017030879158301),(1683,9445872513900143747292),(1684,125907236061293),(1685,9445818459157528420528),(1686,227054990278678),(1687,436899747228958742),(1688,188024743452694),(1690,68725986730013),(1691,7342659926432953843847),(1692,1720437186975244319),(1693,553996086655246358),(1694,4612122918174616682518),(1695,8449491592453157101716),(1696,9003002020299101733012),(1697,9003096601389706944685),(1698,1153058410180960440),(1699,73753182900152591254454440),(1700,1121526065091354820),(1702,9187519006128649724039),(1703,1139547611433148600),(1704,609136019684333933426464112808),(1705,77378373727300121617735825),(1707,1121527164602982497),(1708,210014909112399),(1709,477902286077402023408285507729),(1710,1035925232349929606),(1712,1153054011597529264),(1713,8449437547608159789189),(1714,436899747497435158),(1715,563003285842878486),(1716,68727597809726),(1717,1540278906820018231),(1718,66526292500535),(1719,3088695),(1720,2547833),(1723,75566940623003906559590578),(1724,1387141674270367764),(1725,1396151622304178198),(1726,238718270457430036),(1728,1139536614974202029),(1729,9334921796642577686697),(1730,153935184896022),(1731,188570606690326),(1732,1108018014988288207),(1733,3375225),(1734,704579),(1735,130857387729111),(1736,2302073),(1737,8449559153044570308740),(1738,2251609936497483573855380341899308),(1741,125352446582851),(1742,9335178530960543547549),(1744,14647165178680061501444),(1745,62871263855893024783581320),(1746,127008962683044),(1747,129757741752484),(1748,8855477612801408032937),(1749,9187347846801680384148),(1750,126037158072189611890327607),(1751,77379554490089513994952861),(1752,129672347205798164500791362),(1753,131957436178606),(1754,1139543212245663908),(1755,1396207697866973237),(1756,22951944259),(1757,153937466810376),(1758,66524614680598),(1759,991299),(1760,8120352776),(1762,68727597441079),(1763,436899747228958751),(1764,1040457421158785193),(1765,1441187618913443888),(1766,130857387614374),(1767,1396163717603188789),(1768,1135039063399170237),(1769,9445872508950126370961),(1770,60479649742910),(1771,62871706577752443885592712),(1772,72845344589573134576918664),(1773,1153054009650970799),(1775,1026943868463743017),(1776,1099008066954502340),(1778,1261038134985220113),(1780,1040432680335081607),(1781,391842307055452179),(1782,8523224525001905701000),(1783,1099005318040723589),(1785,7932955736241568268438),(1786,8523224525002509721750),(1787,8449437548707872800916),(1788,98967322140813),(1790,1031424932129874068),(1791,828755251310133381),(1792,1441220604597878837),(1794,119860996194508),(1795,25637544061),(1796,131957436039345),(1799,8892371076208741654664),(1800,8523251547150365376678),(1801,262470492037476332793527459884),(1802,68726725288028),(1805,68726859505756),(1807,959366236768223379),(1808,227054990114871),(1809,8855432568010047725680),(1810,945892579987666630615304249388),(1811,9445872506202622533789),(1812,1860034478551121942),(1813,1468229559052197894),(1815,188022327394323),(1817,1139547611432755381),(1818,563017030140698653),(1819,188029843726358),(1821,1031445275242807444),(1822,1261055728110698504),(1823,6789217067426303516838),(1825,9194905620),(1826,131957435982001),(1827,210015110439015),(1828,8120352788),(1829,10134429716),(1830,7708216907519667890909367838933036),(1833,66498779337645340180627590),(1834,9150287690829337993309),(1835,1720563079982800927),(1837,210014304886863),(1838,25636487259),(1839,1720563081526566943),(1840,188022327492639),(1841,127001713893431),(1842,3763487110841554223108),(1843,1022438075987951764),(1844,23623114829),(1845,1157562007659970672),(1846,1139547611097129129),(1847,72846488530926476014780590),(1848,123323420585954960200024130),(1850,1035953270835585078),(1851,2515281262251981717995589676318748),(1852,1139547611097137335),(1854,1085498366040055973),(1855,1008926177124515936),(1856,262474421489161483201370275844),(1857,1139543212245655728),(1858,11363649242107862130708),(1859,828759099802173573),(1860,116558701961237),(1861,8744747577974843482260),(1862,262472305979671133941301526556),(1863,959367338091946117),(1864,8117526774614708363397),(1865,1022421581635739802),(1866,1396163717401862197),(1867,227054990057510),(1868,188022327394359),(1870,25637150845),(1871,1387177408666705956),(1872,554661822473859659052858130567),(1873,1108016365720846471),(1874,32040297760945562395926534),(1875,11437445230550093045801),(1876,33551602663466231138934790),(1877,609136019573626447386241253544),(1880,73753182891143742128226472),(1881,15385134050510213890067),(1882,210014909030479),(1883,2150098845719447346883892655210500),(1885,262474118076930293647676858374),(1886,175934678769724),(1887,1819512527936544812),(1888,743160462661034004),(1889,3210102794235033206806),(1890,1261055727171174407),(1891,16711385116),(1892,11807303351597028188180),(1893,210015110160455),(1894,14094852772111974023247),(1896,14020088513049668321325),(1898,76472380379407893694480530),(1899,633898145016045481903791554720),(1900,115461750924706449433526382),(1903,57430876234641815261855886),(1904,114855036976131106944147509),(1905,1711473419906539573),(1906,11363487112520337170452),(1907,227064653996087),(1908,154496886562871),(1909,14020088513049668362285),(1910,9335137994716076318908),(1911,9076838540037124972679),(1912,74356059178275094828253334),(1915,15053097165180512075842),(1916,59847953106111429574983815),(1917,25636085819),(1919,1139543212245418148),(1922,11363433064927097757716),(1924,1153060608197492941),(1927,11806335077677747380245),(1928,72846082535909922618753184),(1930,7010591510957521100935),(1931,14905446628856175190060),(1933,1135026966690889852),(1934,8855162322339282550812),(1935,58337644489923968843964578),(1936,9003096601389706879145),(1937,1085493417432424617),(1938,8523220018653901873302),(1939,981897982156013608),(1940,77379554359464781218594973),(1941,114859316620739711664037924),(1942,14905446628856040955950),(1943,6198808639032118452264),(1945,1098979476296196244),(1947,1040445326530781329),(1949,153933104422919),(1950,1085469776657326242),(1951,1261055727976570909),(1953,1013398437381013534),(1954,12618969110134265364487),(1955,860288145685758111),(1956,59848285192545700758487175),(1960,1067465824917815432),(1962,633901771793504323591621427362),(1963,11363649248705133297709),(1964,869299743725289634),(1966,5131994375935777747448446611333268),(1968,10847144917140509089798),(1969,8523251547150365376681),(1972,69822218352273219801628804),(1973,8449478080004202184840),(1975,8264965591174996852832),(1976,1720442135448633391),(1977,6789226074075533926550),(1978,851282595832701090),(1979,11363685274753373192237),(1980,76473450434699699634307231),(1981,14094753691269427855407),(1983,9445872508951536042180),(1984,564558995337248886891071504553),(1985,1085498917272559790),(1986,9150409306713055330424),(1987,74357793383910846921818278),(1989,131957435982015),(1990,609140250592629665003625169044),(1991,74356059200793093166407842),(1992,1824030971037630470),(1993,69521130771166710578872454),(1995,9076883578784056729766),(1996,8892159402078049992839),(1997,9150598493085333971064),(1998,614081130122143145027645145104),(1999,77380587539282836839481501),(2000,58337681405931764137042065),(2002,73751411801025943365296276),(2003,4169428084752130891798),(2004,1720442132025958439),(2006,74960153085638142573183096),(2007,132506520756388),(2009,262470492369526738817313333252),(2010,129757741392005),(2011,135805055565988),(2013,270245117116465172),(2014,609126650177158998776142250116),(2015,1153054011597365424),(2016,1153058409173934249),(2017,101166882300067),(2018,8523413676736950698153),(2019,9076870067983295602854),(2021,2150098845719631791793987163070470),(2022,495431697299791889),(2024,596756921153919078720158818454),(2027,828759099802157201),(2030,153937466613780),(2037,1387212592636002324),(2038,633901771793477301443161743505),(2040,1121523315975774305),(2041,1950091627557322772),(2042,132506654990502),(2045,169876023050248),(2047,851279296895164548),(2048,1153054011261837488),(2049,125909249466501),(2051,1026943871618064480),(2058,1080990365681393766),(2059,8412372896833290051697),(2061,74960522119601558419079222),(2062,1040457420286337199),(2063,9076879075184429351078),(2064,505137873562217585139392815236),(2066,69822476674255792762953875),(2067,1116979577060253719),(2068,76473081355682694657548450),(2069,633900564638779330363789836456),(2071,1117024657037123625),(2072,139099496538233),(2075,131956832239737),(2077,633901773564567400001813487778),(2079,15089945617330784911409),(2082,72845455265533977341075592),(2083,41210530509533317509903960959219826808),(2084,1153054011597119655),(2085,9445818463005819134127),(2087,1139511872942481555),(2088,76473745681695617137934504),(2089,9335151509363181977757),(2090,945823066051963421149261996076),(2091,626473529050466815860840693922),(2092,109407245615112),(2094,7637672709877039988872),(2095,193521630584911),(2097,193520556695569),(2098,2150098845719558045365482201071620),(2099,188022595969055),(2100,262470492037476332793661743148),(2105,77380587539285585618550941),(2106,1139536613564719249),(2107,11363464594523139973161),(2110,633901773675301922482066571421),(2111,936862535100989575),(2113,1130507972356915350),(2114,9335151509363719110844),(2115,42540427911503348681069849268865745046),(2118,11363433067675876753413),(2120,1261122258162188310),(2121,77379554490089513994674333),(2122,5838635027),(2123,1445703312832905223),(2124,76471347307691621823561876),(2125,8412372896833290051625),(2127,1035951067718484009),(2128,1035951070872805472),(2129,1026913084487180316),(2130,1035920283741921308),(2131,131952670613607),(2132,1080987067146510432),(2133,131949516382249),(2134,1080963974247661609),(2136,1026920778719215657),(2138,1022421581367271574),(2139,1035927981128622134),(2141,1035953273654157408),(2145,1026906485068455964),(2146,77380587498728999716487330),(2147,126459139350649),(2148,1153060608063275196),(2149,131956697489529),(2152,51177428023221085793878941840464576518),(2155,16711942240),(2156,15033368672),(2157,188022327492615),(2160,16711843936),(2166,136353737015392),(2167,1040432129908023431),(2169,436896997979709460)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2692073 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x42a203ac52300e9 0x16b4303805b0052 0x1cc2cf869b086a 0x2532014c52300ea) (w 0x139a02dc7030e16 0x111c4f340738226 0x34c203ac11100d6 0xc4e08985f51b0e)) (q (w 0x415a234c3c31c21 0x2e1420844e78cf6 0x1b9e07b8bfe8beb 0x1bf2377cee1122d) (w 0x18bc61146fd953a 0x1dae38a8dae8ec3 0x1ac440d8a0718f5 0x22f6290898c8edb))) (q (q (w 0x1db645e876d137d 0x17d245ec34f1861 0x17c22fac20305be 0x17e468d41f383e6) (w 0x268c29189848be3 0x244638a8a7091ef 0x3940f98b570655 0x2f7248cc2ed01ba)) (q (w 0x337a498c67b0d02 0x176c4bd439f873e 0x251e2f089909273 0x24fa4a9c5e11311) (w 0x25d24b2c93d0052 0xd3454d49a78a3e 0x26ce2f389909357 0x1e224e7c0630689)))) (q (q (q (w 0x177c4c547898ce2 0x25ec2ef88f093eb 0x28c601b8029142b 0x1ae24fac9f511e5) (w 0xdb2527c6910d4e 0xa43e7436d821a 0x3400988c514e3 0x32b44794a8b802e)) (q (w 0x2a6e29489929527 0x1794559c5291305 0x257c29188f112f2 0x177c5594ac98e1a) (w 0x25ec386895f11e2 0x3d642094af5806e 0x31cc1a383af03c6 0x2bec2918af495f7))) (q (q (w 0x2382564c70d1592 0x149646080290a4a 0x2b646c18a831de1 0xc8c17b83af068e) (w 0x2f3476a83470196 0x149456481a90e1a 0x176447843238a46 0xc8c01b897b12f2)) (q (w 0x1c345274a838a46 0x175c4c14a4f869a 0xdc4bd8a83149e 0xc8e29189790646) (w 0x260449c9029006d 0x1c347e084d91306 0x136619185250a46 0x148c26c8a311565))))) (q (q (q (q (w 0x28c62ee897a9273 0x78c84388851302 0x31cc1a383af0196 0x23c449c8bcd1daa) (w 0x6a4291832309b2 0xc8e38685251592 0x23c226cc5e51325 0x17944c145258b8a)) (q (w 0x23cc26c89888e1b 0x221629189a689b3 0x9dc75843238646 0xf647b849398b5e) (w 0x4cc010812e949f 0x208417a872d1507 0x2b263d587af13d2 0xb6e27482db0181))) (q (q (w 0x286257ac1ab017d 0x11343b04afb8766 0xe5483b47618d52 0x79c5f486e0961b) (w 0x2d362a38476964b 0x1af464385911cd2 0xacc6364b618efa 0x35bc1424b7b8562)) (q (w 0x5fa142ca570d62 0x2a0c09982f30086 0x1d441428329065a 0x1ac4413879b05ea) (w 0xcb65118c4485eb 0x2f52511c7190cc9 0xe240234b7f8e22 0x20a41538152973f)))) (q (q (q (w 0x11a0a9c24b0422 0x2e142094ba18716 0x32c0934baf8352 0x2ee62ea897a9763) (w 0x2f3e090811b0f9d 0x24425e9c3511bd9 0x17c42d849118346 0xc2c18281c70cd2)) (q (w 0xbb450745f18716 0x2f5e0148976941f 0x2fc61a988391f49 0x302e0e081c50b9d) (w 0x231646286a908a2 0x304648780291219 0x3f0a611c3ad01f5 0x17643e64c2785be))) (q (q (w 0x123c7464c2b8f96 0x310e2a286da9863 0x6fc34c86070b69 0x1e2c56f4c47838a) (w 0xebc34e88ba9897 0x6fc5214c4f915a 0x9342d7861b038a 0x1b32521c1c5037e)) (q (w 0x17844b74c6f8902 0x3196632881c98eb 0x2334642c22b1181 0x3400b896f0bc2) (w 0xc4c3f648cd8026 0x1a9456181449917 0x32143e685d511a2 0x3400b863d119a)))))) (q (q (q (q (q (w 0x94c0e281c10026 0x233429488c8919b 0xc7c07a83c0919b 0x6fc0e1824d1176) (w 0x432a0dfc8ad04b2 0xb041fc41c39486 0x176c5f788d0849b 0x23344b781c50382)) (q (w 0xf060098017001a 0x155439584f121b5 0x1efc07280e301ba 0x19c47c38c0a915b) (w 0x18f42ed81c311a2 0x25bc12981c50382 0x4c00b800d119a 0x34466896f14e2))) (q (q (w 0x1fa20e1c013002e 0x3400981c30782 0xe2c67941c3802e 0x151456b41c585da) (w 0xf0628d87ce84a7 0x173c2e482a30c71 0x22ee3498b068ce3 0x31d2466c1070e79)) (q (w 0x405c4b74a438a4e 0x2c1a561c6950d3e 0x290c4b78c8d14e2 0x10ac31e8ac30a4e) (w 0x12141e08ca7084a 0x1f3c0e1847b08fe 0x1544674850a9487 0x2eca538c6a30a8a)))) (q (q (q (w 0x16d674585b504ea 0x228a561c66915ad 0xab452d4bb39826 0x31d63518d4094b7) (w 0x32661a482090469 0x211a391c0dd0e45 0x28946164ca780ee 0x3caa512c3910db6)) (q (w 0x37aa65dca8f13da 0x1c6a660c0dd039a 0x9e44634cc5a132 0x22ca664c24b04da) (w 0x2e240994cd38e22 0x334a5c4c1131626 0x1d2a669c6a7069e 0xbf412e474b8716))) (q (q (w 0x157c0074cd59de2 0x99451d4d118ade 0x21ba692c26b1a3b 0x1b2c0a54d318b3e) (w 0x32c068816e8297 0x38c1cb830a9a67 0x7ce1c281f29a83 0x13a422a807708dd)) (q (w 0x38ec1bd8c429a97 0x44479d82c29887 0x1dec3b9872b0f06 0x1e0e1fc83f5050e) (w 0x207439c89ed0be1 0xebc6e84d55904e 0x35be2ee89b89abf 0x26ba6b9c5df1371))))) (q (q (q (q (w 0x1ac448d4d758bca 0x360e3088fbe9aff 0x15e623c84810af1 0x3a69dcd3b1459) (w 0x2a7a225c4530896 0x2aa229cdd50c92 0xa9c12e40ab8552 0x365e00480f8953f)) (q (w 0x2a7a6ccc5df11cd 0xdac332866304fa 0x2dac2678ce2953f 0x367e1bd8cd699c7) (w 0xec46d7c63116c5 0x2a044ee43b1970a 0x2f041668b849503 0x2a026e1cb51033a))) (q (q (w 0x1a4c6a24ddd8226 0x34ae26e8d2a9bc7 0x379e1668c1f2075 0x37826f6c14102dd) (w 0x1ab428c4df18c12 0x13040554dfb8246 0x380e3058de08157 0x36f2705c9cd14e5)) (q (w 0x33626dec3d70216 0x2432706c70b183e 0x246c6088e178a36 0x19343794e199436) (w 0xf3c3804e1d8dee 0x379e3858de69c5b 0x11442cf82a30b9d 0x18de31b86390d52)))) (q (q (q (w 0x38c603d808520b9 0x1bfa71cc08b0941 0x47c1a041e183c2 0x2922720c6ad05fe) (w 0x142a727c079089e 0x1a7c21a84f901da 0x90c77d8e4c9ca3 0xe3c1ed4e4d8d7a)) (q (w 0x14cc1498efb14e6 0x1f0c3d286bd0dfe 0x365e0088d969cb3 0x103a0b8c55f02e1) (w 0x2e140b94e73970a 0x2cbc5c28b7c9cf7 0xdc456a42cb8596 0x2df6153863886e3))) (q (q (w 0x1c8a745ca070a65 0x14c3e7472381ca 0x25e2746c0cb0056 0x9bc56a4e9b8bae) (w 0x8c5304ad586d6 0x329a35ac6b501ca 0xf7c76f44df89be 0x642597c19b165e)) (q (w 0xbf40a083450fba 0x3ab60718872994f 0x3abe35584551ddd 0x186c29c8d891e35) (w 0x16b40f1850b0936 0x369427c80ef0e4e 0x1f8435086ab086a 0x1c9e2cf8eaf2006))))))) (q (q (q (q (q (q (w 0x272448185e71395 0x9f430587651722 0x1a842cf81e30b5e 0x2bce27f8af29723) (w 0x36246528f1b04ba 0x3ae635588e50c36 0xc741988b7d0b95 0x3b3e17b86ab0a82)) (q (w 0x3b3c188836b1051 0x1a3c27e80cf01a6 0x1cba769c2f70d56 0x1cbe17b831d066a) (w 0x172c39783152049 0xdbc1b983770c72 0x1aac12e8ed30d0a 0x1a3c069834486ef))) (q (q (w 0x8440db86cd054e 0x18242d9837704aa 0x3ae423c847d0862 0x1a8417b86ab11ca) (w 0x3abc80187e10e4e 0xd121bbcb910b3e 0x1aac10881b7054e 0x6460e8ece836f)) (q (w 0x21bc1a284b906d6 0x1a8417b859f0d56 0x33c27e84f90d0a 0xc72393c4ff01a6) (w 0xcc617b836b0662 0x125c30d8d890031 0xc4424bc5b30b5e 0x1aac2a08c09074e)))) (q (q (q (w 0x1a1412786a10b3e 0x13fc06984fd09f2 0xcc439385ca874f 0x167c35580cf074e) (w 0x307400c43318d42 0x21bc2e584b9175a 0xbdc198868f0d96 0x95435086ab0b3e)) (q (w 0x302418a8496874f 0xdcc1d3872f0196 0xdd4364836f0d96 0x1aac12783310d1e) (w 0xcc635082f70b3e 0x1a3c63784610ce1 0x9f43058321019e 0x78c6c085b30b5e))) (q (q (w 0x167c355821104ba 0xcc400b86a105ee 0x16bc3058b7c86df 0xd141a0825d062a) (w 0x1a8417b80cb036e 0x21bc25c8331002e 0x1aac2cf836f0b96 0x16bc13e832086e7)) (q (w 0x621bac6a103c6 0x2c1a1d3cb190d8e 0x1b3423e849788c2 0x6dc069868f074e) (w 0xdcc1ba825d1f2e 0xdbc43785cb0972 0x167c35580170662 0x3aba198c6a105ee))))) (q (q (q (q (w 0x400c19887cf0b3e 0x2f64452436f8b3e 0xdd651b896e86e7 0x70410a9003084d) (w 0x167c35585cb0b92 0x1a846a141c18662 0x16cc3708424874f 0x13f652187e28973)) (q (w 0x12e635084b903ce 0x21bc03081b71759 0xbdc2cf84b9042a 0x7041b7822b0662) (w 0xddc51a8374836f 0x10d42d686070c9a 0x187c0db8eaf2006 0x1a842cf836f0382))) (q (q (w 0x116c77741b78662 0x319435841c18d56 0xdbe0e188dc8663 0xdd636684810c71) (w 0x30da173c6ab05cd 0x1a847ac883903c6 0x116e0928bf686ef 0x13fe07580f109f9)) (q (w 0x1b32250cdf90941 0xd8a2a0cbad04aa 0x1c9e1a2833b05ee 0x2a320c7c6bd031d) (w 0xaec55c472f85fa 0x1a7c21a8e028fc7 0xe6e1b2839a91bb 0x1be4413879b0c89)))) (q (q (q (w 0x27f47b046459036 0x45c44949fd8892 0x2df60718134951b 0x160e23c847d0b05) (w 0x1f9c5c8c4711629 0xc7417d8a42986f 0x319618c86a103ce 0x35da0e1c1c31835)) (q (w 0x3d841954c1b8d3e 0xd3468a4c6f8652 0x277414985329a2b 0x6560a081949a87) (w 0xdba6bbc2cb0181 0x429c80a4c47988e 0x2d0e34e8b429b03 0xdba50ec6911439))) (q (q (w 0x1a8c53c4c27984e 0x26ae1f089aa94f3 0x2b6258cc6991631 0x3dc5924ad99686) (w 0x2aa61ac8aa8964b 0x334245ec6a71179 0x1ab464a4b438ce6 0xdde1f08376992b)) (q (w 0x2c3a668c70b19b1 0x1c2c44e4b0f8e16 0x2a7e56a8a9e913b 0x27f21cdc5e90735) (w 0x17ac43649fd809e 0x33667998f8c90db 0x3e025fdc19b17f5 0x1c2c13d4e038496)))))) (q (q (q (q (q (w 0xb2e0d282ca84f7 0x2cf26f5c0dd1bd5 0x44c55f4b3d8e16 0x122e2458e76957f) (w 0x17d2142c3c90509 0x91c5bd45f5869a 0x2dee6058cc6848f 0x1d720c2c6a10309)) (q (w 0x31ec72c4247848e 0x302e2eb88988ebb 0x331e4dc85d7135d 0xf747ac8a5f1c7d) (w 0xb96613820b05ca 0x38fe48185e71391 0x24ba72cc5db1371 0x17b62f785ed1b5a))) (q (q (w 0x3d8a2f7ce591391 0x8da6d6cf59069a 0x3eba72cc2df069a 0xd72250c6090942) (w 0x51e3658b85028e 0x37c2377c5e90ddd 0x15ec8494df18862 0xe3c689455b8ab6)) (q (w 0x26bc2f289029cef 0x105450c858a9d73 0x11f40d483b10ed6 0x1846332849b0c22) (w 0x782767c00f09f9 0x2c4a407cef7101e 0x1ce41ca8ae304d2 0x3b4e40e89ed104e)))) (q (q (q (w 0x295276ac71119e1 0xcf2612cc25153a 0x283276dc3471eb2 0x22426f4a0d872e) (w 0x259e4b3865e89bf 0x25ea76ec1130a21 0x129c2994edf8052 0x3b4e76986b09dc3)) (q (w 0x77c21e8e670b65 0x3c8412e443d8d3e 0x37ce0928df29ddf 0x3bba779c38b1475) (w 0x3672777c68b05fa 0xb747eb4ef58752 0x4bc08a839c9def 0x1d4437c86451506))) (q (q (w 0x1ac46e088271036 0xa447841158aa2 0xd447b146459206 0x2c5aa81290666) (w 0x2c23e85008253 0x2e3448d931176 0x77453a8a5f046d 0x170c19c433386a6)) (q (w 0x8f45518b788a03 0xb9466348bb86a6 0x1f43d44b79869a 0xbf452f8fc48f53) (w 0x7ba77ec3510d16 0xb7c72c8e871992 0x1d443fd888e9cb3 0x77c11f4f018e8e))))) (q (q (q (q (w 0x3c1e0308aee9e07 0x120431a85751cf5 0x160c0cb4e7b88f2 0x24dc73189949e17) (w 0x1ec0f481b70a36 0x38fc75c88dd1b4a 0x3c3648185df1372 0x24dc2a28b331d31)) (q (w 0x23940db8cf518ea 0x306a789c441086a 0x3f4441486ab065e 0x43449b88a51e8e) (w 0x38c4f281030226 0x38ec2af85391102 0x3c4c48e81e9006a 0x11344ca8f1b09ee))) (q (q (w 0x23dc237851b0882 0x23746f88d4b1e1a 0x239434f8da5086a 0x13a42ef89b91d72) (w 0xcbe4c289031c7e 0x306a29ccee914cd 0x3c6c17e86cb09ee 0x1aac6528d8904ba)) (q (w 0x37c446e859f11ca 0x14e442e48f78d3e 0x261447b8937065e 0x3ae448185df1372) (w 0x146c4c2432f9c7e 0xcbe19789950a73 0x16b260dc55f1c75 0x26a6a5c4311ea2)))) (q (q (q (w 0x291271fc39d0e5a 0xbdc5654a458cee 0x35e10580d69597 0x1f9609787e50269) (w 0x3ae613f849f0c39 0xbce1c082f319e5 0x7e451e8ac91105 0xacc1fb8a2b0f66)) (q (w 0x44c84b4a2b8226 0x3ba6107825c9593 0x2c7a786cc011d55 0x32e2789c6bd079e) (w 0x281c1578eeb1d9a 0x1fbc3da89ed0df2 0x3c6635e87fb0fe2 0x32e45398caf1085))) (q (q (w 0xad467b8eea995f 0x2a746a14cf7871e 0x28f44474f1b855e 0x30b2790c7ab0f66) (w 0x75c6ff4f2b8f6a 0x34966928ae29bff 0x39a45b085470eba 0x32246a18c870b22)) (q (w 0x1ed44f68a07147a 0x209c40e881b104a 0x2d8635e8bd90d62 0x1d740f0863f15c5) (w 0x15342a386bd0a66 0x35fe50d8d7e8c7f 0x1f0c40688330c7d 0x281c51e8593190e)))))))) (q (q (q (q (q (q (q (w 0x35fc40d8825155a 0x16e41928909122e 0x24742a685470d7a 0x124715463f806e) (w 0x1d5c3db813b02f6 0x321c2c984770f8e 0x281c51e80c51422 0x206c412875f0df2)) (q (w 0xf4c358810d104e 0x246c35e85b90c7e 0x151c48b89091436 0xdc48e85510a9a) (w 0x12a40248ea48277 0x18fc08681811422 0x1d7c3ed8a3d0b26 0x1bfc421883f1082))) (q (q (w 0x16e42a3854d0276 0x245c01b891d0d7a 0x12650d891b193e 0x4ee59b839b0db1) (w 0x2c5a0bdc0870b8d 0x114454b40498092 0x3864299891c8737 0x187c358881b140e)) (q (w 0xe6e50d891b0736 0x243a254c6791ddd 0x246a1cdc0490736 0x386448e8a1b146e) (w 0x243c4898d8f0c3e 0xe6c47385e50092 0x1652024ca1b1236 0x126c583439b8aa2)))) (q (q (q (w 0xc945b045c78b5a 0x247448789171212 0x246c486851b1822 0x3a0231fcb171436) (w 0x123436a480d9506 0x2032419c54d0b1e 0x2036508810d018a 0x1be42c8854d0a8e)) (q (w 0x1ac4413881b0ea2 0x24740248915122e 0x286c48d850d1822 0x28442dd853291cf) (w 0x239c3f786f9140e 0x24542868c11123a 0x239e50d891b0092 0x239c489ce17121d))) (q (q (w 0x2d863858ed691cf 0x2ff617184e917f9 0x7440588131b31 0x18fc4838049122a) (w 0x219c3988a1b1236 0x386448e8551121a 0x143c3338eb48c7f 0x18fc3968e8108ee)) (q (w 0x242448b862d018a 0x281c37c8049122a 0x22242a3854d1036 0x18fe70c891d11ce) (w 0x20cc36c89c10eb9 0xc944848ee10d7a 0x27b44738049122a 0x206c50386f9103a))))) (q (q (q (q (w 0x28f42c78e19123a 0x126489863f104a 0x12a64d584a9067d 0x1ac22c7c07d1e05) (w 0x2c5c50d891b0092 0x18fe7038d8e8093 0x243c0248ee71209 0x286c48d8d8b0a36)) (q (w 0x2454089843a8db3 0x241428d890f0db2 0x243450d891b0092 0x1b662a38a268093) (w 0x86a13fc27f17d9 0xbe40a5480b80aa 0x5046ad414b9ab6 0xe7c20b416f82de))) (q (q (w 0x337a1cfc7110826 0xebc34e8de712e6 0x29a457f486785be 0x164c1318d949113) (w 0x31a45578c551cd2 0x281c51e8a551c5a 0x209c40d88250f6a 0x122473c3cf14ae)) (q (w 0x148c4ba49059072 0x24261d78048920f 0x1543f080ef11ad 0x297c5928333047e) (w 0xa447281dd14ea 0x29e464948d786a6 0x2394351883917e2 0x119c2c2490d86a6)))) (q (q (q (w 0x243470782070c62 0x331c49182df1576 0x235e01488d706a6 0x3432486c0ef1925) (w 0x167c1d3490f820a 0x21c42a889849227 0x245e0148978922b 0x246e5c282cb016d)) (q (w 0x24766c38a0319e5 0x201239dc55f0e75 0x25b2491ca730566 0x36a47084a1b9b7e) (w 0x3b340264a5f8416 0x2b945bf8980809b 0x1a9c1aa85210a4e 0xeb453188f094d3))) (q (q (w 0x1e6c438897b1732 0x277c58f88430aa2 0x25dc4c288930d7a 0xebc433841894c7) (w 0x1a5c6a28a6294eb 0x2fe41cf8a190786 0x24941aa871114ea 0x308a1cfc5290a4e)) (q (w 0x346708f330a4e 0x1a5c1aa839f002e 0x298e2938980873f 0xe7e0248a69073e) (w 0x2b44554829f1ee9 0x10641b58a9f08da 0xd6416f8c27082e 0x1af45734a698e22)))))) (q (q (q (q (q (w 0x249445f887095cb 0x25d45728985076a 0x974153865d0bf2 0xdec1b583c31eb2) (w 0x187c1e18dd486d7 0x13141b5827d0cba 0x149c20b8419153e 0x23c21b5c5210e22)) (q (w 0x1d1c44988511bca 0xf7c4ba89251c42 0x21c21efc3c307ba 0xe844c284199a6a) (w 0xb8c1ef84130746 0x149c534836b19be 0x149c46085210e22 0x3b9c0fb897a86d7))) (q (q (w 0x18121d0c1131c52 0x1b5c4198b0d1606 0xe8441687870fde 0xa0c35e8a8107a2) (w 0x21c41da8b85130a 0x23044be837b117e 0xe8e4ba811305da 0x330c1efcb6b10a1)) (q (w 0xe841e188930e8e 0xe860898a81022e 0x261401b8cd119f5 0x230418083a30742) (w 0x23c41d0c92512ea 0xdac1a78a690e22 0xe8e2fc859686d7 0xe7c531852706d5)))) (q (q (q (w 0x19941538f8286d7 0xdaa1cfc3fb0cba 0x1d1c533436b8a42 0xec21fdc1131c52) (w 0xdac30b43b18806 0x165e6678c5886d7 0x25d44bc803719f1 0x1484293830111e2)) (q (w 0x33442028d4e8cbb 0xc0432e81c320a2 0xe5c1eb8a0e880b 0x68c438889301c6) (w 0xe844bb89250352 0xe864ba871106d6 0x149c290898511e2 0x19761b5840519a6))) (q (q (w 0xdac20283a11309 0x3a121d0c8f10a42 0x1d1c54786f91406 0x224a507c12f0e92) (w 0x22f6081810d117a 0x350c534cbb710d9 0x14cc83389f31e02 0x3a7c5018b0d0d7a)) (q (w 0x1d1c54786f9140e 0x224c4288b6b0e92 0x38c438819d034a 0x25dc0e688bd141e) (w 0x23c44a8897912ea 0x1ae42908679130a 0xe841a786a70a52 0x19741b584050e22))))) (q (q (q (q (w 0x12744bb43a18a4e 0x6745464405872e 0x10144ba892510e2 0x4b40728e80880b) (w 0x1f6c06180671422 0x20fc3e78aa90ea2 0x27743d48cc91086 0x27cc44983c31eb2)) (q (w 0x22f40ce85f51ace 0x25f44bb897b10e2 0x149c16f852912f2 0x396410486bd184e) (w 0xd6418088cb0cf2 0x149c4ba8cd30e22 0x2b3c30e45f58a42 0x193e26e846d0c9e))) (q (q (w 0x104477b83e30359 0x11e430e827d1992 0x231c32786630c76 0xd6429485f502a2) (w 0xb7c70186cf0e22 0x3f122faccd30602 0x101446585f50cea 0x148429382df0a52)) (q (w 0x2aa2202c71106b2 0x17d6004807903de 0x1e3c3a7877712e9 0x71c43880e30616) (w 0xed4331846d1552 0x86c5a982a306f6 0xc04312860f0bea 0x14844928a1d05be)))) (q (q (q (w 0xd6473687110a4e 0x231c2368aec8437 0x86a151c2df0cca 0x261450e82a30c0e) (w 0xd64293836b080a 0x335a10dc7110742 0x26141bd83ad122a 0x60405785928743)) (q (w 0x1d443af8a3d025a 0xf5c4ef88431082 0x6740d2889310a2 0x33b453388f0815f) (w 0x17e41eb87510546 0x33744f88b1f0ff6 0x36405788710aa2 0x25dc08983a1063a))) (q (q (w 0x28d429486bd124a 0x33c434086971a8a 0xd543888527130a 0x34bc3338b1e815f) (w 0x44c4bb83c30743 0x29f449284110a8a 0x2bc62783af10ce 0x14a451a8cf10cf6)) (q (w 0x1241aa87110a4e 0x10160fb8abe815f 0x2be1b5821b015d 0x2bc10dc5211695) (w 0x312c6a040af94c6 0x264408984d086d7 0x206c4da89810a36 0xa44c845f58d62))))))) (q (q (q (q (q (q (w 0xa5a312c9810a36 0xa3431481fb188a 0xa44c0428d87aa 0x2bc2fa89c6852f) (w 0x193e28d89808beb 0x260232ecd7118b1 0x193c4c846818a46 0x26424efc113117b)) (q (w 0xd7c2c48ee717de 0x206c18083250826 0x272456f8f1d10fa 0x36f4450881d13da) (w 0xca41e1832b03e2 0xbb41f8862513be 0x271c35888270f36 0x168c7a284f4941f))) (q (q (w 0x24640e985470e56 0x2b5c57180dd01ca 0x283c1bd8d791626 0xf443bd8b810ec6) (w 0x277c19583290516 0x272438b86bd1da6 0x1ce44f686f90c4a 0x209c40e881b0f36)) (q (w 0x17d4340899f0d62 0x2bc4e389691376 0xf5458d41d385da 0x3ad453941f983f2) (w 0x209c3cd8823051a 0x1642194c81b140e 0x1ac44128a3d022a 0x27240e989690226)))) (q (q (q (w 0x1a044cf8991052e 0x45632780af138e 0x74e3b28f1f0665 0x2b0a199c2e5206d) (w 0x13d650683970aa2 0x168e42c8d9111c5 0x39922fac2ff09f9 0x39a42528045101a)) (q (w 0x145406287638b26 0x1d4437c8a3d1506 0x3704413881b104a 0x4344e486b11ace) (w 0x271c3278991052e 0x193e4cf89bb015e 0x1be46b387631421 0x4cc4128a3d1036))) (q (q (w 0x1d8e41387511506 0x2fd248cc51b1321 0x21f2199c3470666 0x30342098cdd170a) (w 0xa5c4e4836f0e2e 0x28f44efc9c7133e 0x146c4c886b1104a 0x283e1f189c71302)) (q (w 0x3602546cd9116f9 0x1c454680491812 0x283c78e81a110b2 0x271c1f183f111fe) (w 0x20e43b28332941f 0x272254fc36f0092 0xfc478e8d350c4a 0x24cc4e38a9f1142))))) (q (q (q (q (w 0x1c5a312c9331356 0xb4420784170766 0x277c4c886ad19aa 0xdbc3588825147a) (w 0x283c31289c71356 0x24cc45083e3133e 0x2b147b583328c4b 0x30a405b49df86de)) (q (w 0x25ac18f88390812 0x260435180f70dce 0x2dac42c8ae900f6 0x23fc35888270ea2) (w 0x271c1b782f713be 0x2e1420480b6941f 0x354c03d808502de 0x1cb4831847682df))) (q (q (w 0x4bc6e080dd00d2 0x5bc42c8bc91ace 0x13d443e898101e6 0x20943a88739147a) (w 0x283c02486b1104e 0xf8c4b489bb06de 0x271c14b89c9003a 0x1ac453f84f482df)) (q (w 0x23fc0388dc08813 0x2164204804913be 0x27240b78f1d0342 0x46c4c884fd052e) (w 0x189408181230242 0x267c49989c707e2 0x38c2d1416f9142 0x271c1f88f1d0342)))) (q (q (q (w 0x168e2c08dfa89eb 0x3cc312ce3b17e9 0x6440a18c9693bf 0x1892507c09709be) (w 0x283c42c88e301b2 0x1ac4413875111fe 0x2724204887d1c46 0x13f2312c981052e)) (q (w 0x13d41f1862513be 0x2284398834d11fe 0x2724204887d1c46 0x26044e382970092) (w 0x193c0b78347117a 0x2bc4cf81151266 0x1ec042891a8c4b 0x2dac27e88591796))) (q (q (w 0x1cc41b781030242 0x2e141508f0a9237 0x13f450788588543 0x277e06c80f311c6) (w 0x22c0468ee909f9 0xa845ee89df02f2 0x1a3427b8345192e 0x246c312867f0d0a)) (q (w 0x13d41f1836f1c46 0x1d44286834d11fe 0x21f439886b1104e 0xa5c02489c90812) (w 0xd1c45e8981138e 0x267c08a893302de 0x23632788a1015e 0x1c5c20a82712041)))))) (q (q (q (q (q (w 0x14d2138c47906de 0x11dc2a386bf09e2 0x21645b58bc9133a 0x504138801d1796) (w 0x27244b489bb026e 0x209c3a88aad052e 0x267c3588825147a 0x64209bc4a3138e)) (q (w 0x30520c9c193097e 0x113c03b8ef90596 0x3cc47184fd10b2 0xdbc09b817901b2) (w 0x271c35888270ea2 0x747d941378326 0x2b5c27e8b6b0a8e 0x1af410788591066))) (q (q (w 0x12f425982ab017a 0x2e1420180a5032e 0x26ec1b7816706f6 0x1d441a688ff12d2) (w 0x28f440e89ed104e 0x102443e86b1104a 0xa5c1a380491392 0x2f61f181930946)) (q (w 0xf8c05e825b026d 0x28f41a688ff09ea 0x21f439886b1104a 0xa5c02489c90812) (w 0x267c1a38981138e 0x13f47188858817b 0x2f4081812116d6 0x1d4443e8731011a)))) (q (q (q (w 0x27244c088270812 0x13d445e82970d62 0xd1c1a6804911fe 0x267c32788a102de) (w 0x45449980af138e 0x1c7c2478d1e811b 0x2b847828ae3039a 0x38c1cb8d411d8a)) (q (w 0xd1c02440bd8092 0xbc40e580bc822b 0x3aca09bca0d1a82 0xd3406b416785e2) (w 0x236340808c82df 0x122138cd2b0b99 0x1c442842a19d12 0x1ce46a088708597))) (q (q (w 0xb646c14403904e 0x71c20186b0897f 0x100c7d785248807 0x162c0a08cde8807) (w 0x17341d8861102ea 0x15a404584e10942 0x1c541a684030352 0x11f423c800d09ca)) (q (w 0xc8c28f89850866 0x5bc7c9408b8602 0x10cc23c800900fa 0x22c59f84028867) (w 0x26142728433001a 0x23c2045c3230a3e 0x36441efcb7707be 0x68c201c1ab12ea))))) (q (q (q (q (w 0x3404580491e22 0x148c28f84e50866 0x2fc0558bea8117 0x1c540d582e300f6) (w 0x397a055c00909ca 0xb7c219cbeb0c3e 0x1d4438a83df1126 0x206c50386f9104e)) (q (w 0x1ea42c7861c8943 0xc8c1a682df1ac2 0x12844ba44f58e2a 0x2ae35880ab0943) (w 0x330c66f89f70329 0x17e41bd8d610cb6 0x1dac2a28b3715ae 0x1c542ad800f0afa))) (q (q (w 0x1af4004800d09ca 0x68c358881d13da 0x283417880bc8a4b 0x149443840bd8092) (w 0x2f544ba88f1017a 0x27b405583e30346 0x209c40e87510e72 0x261450d84f50d62)) (q (w 0x7428f808b0a46 0x1c5419180af001a 0x2f3c5b3408b811a 0xdec20a82cd05b2) (w 0x15f43b5854515ae 0x156c0d183e31c0a 0xc8c4c286bd0e2a 0x4dc43840ab89ca)))) (q (q (q (w 0x1ce44f6895111e2 0x25d4413881d0ea2 0xc8c4c280ab0d62 0x68c5ea80491222) (w 0x224a055c8c10e2a 0x2834336897506da 0x128205ec0490542 0x21c405e8f110356)) (q (w 0x1ac441387391182 0x10ca05ec323130a 0x25d41ef889305c6 0x1be450380bd1e52) (w 0x1ac4413881b0ea2 0x2ae46087150156 0x4de02a80530675 0x22c04685230155))) (q (q (w 0xd3461340ab8a3e 0x7a47d785cc8357 0x2f21b6c715097e 0x36b4219c40309c2) (w 0x148c4bd84bf0b16 0x11e438a82ff0236 0x100c2cc44a188fa 0x11bc2c58523092a)) (q (w 0x11e4272871502de 0x148c4bd416f88fa 0x484030805302de 0x214a0b7c4a108f6) (w 0xf7e1ef88f316d6 0xf7a201c2e315e9 0xd3456843df9b22 0x14c20183df092b))))))))) (q (q (q (q (q (q (q (q (w 0x1394090805f00b2 0x3ca405e44038206 0xb8c13840bd8e2a 0x2f42dc871507be) (w 0x5bc201847b0236 0x148c46085230206 0x26ac31d8bea817b 0x1c541a682df152a)) (q (w 0x162c219416f88f2 0x5bc23e84790e2a 0x30fa138c0bd1182 0x6443ee853305c6) (w 0x97423d8a070292 0x1ac410882151036 0x139438a84bf1fa2 0xf8c191898508f2))) (q (q (w 0x2f446082710346 0x9c40d18bd506da 0x2f438a88c102de 0x22c055851f0a46) (w 0x32fc024408b811a 0x2b641d788888157 0x12ba05ec70b068e 0x18ac2994149869a)) (q (w 0x646134830a82df 0x2f820d1c39515c6 0x6741668cdf170a 0xeb40ce8c4c84d3) (w 0x337c4988d5084e3 0xf8c1d68271059a 0x6dc3508cef214a 0x337c5a18bdc86db)))) (q (q (q (w 0xf8c17b834704e2 0x327c2a890a287bf 0xeb446083de8807 0x1240468403197e) (w 0x2fc408d89aa87bf 0x1a8c46c8ce90036 0x6ac409827110e2 0x9c617b834705be)) (q (w 0xf7a201ce4d07b5 0x1544138834706da 0x9c60468049193e 0xdb60db87651429) (w 0x179447882e5156d 0xeb41a3836d12f2 0x49c66c436d997e 0xf7e351867f09f2))) (q (q (w 0x11ac690820315a1 0xc7c41c83df14e2 0xd1c6748b8d063a 0x154428d86a305ee) (w 0x38ec56881ea87bf 0x83c19d8a4700a6 0xc7418f8f591072 0x1a8c17b8347171a)) (q (w 0x42543b144338012 0x10cc06c810d0d62 0x21c428d887307be 0xdb442f887b10c6) (w 0x327c2a2855104e2 0xcba138c049011a 0xdb64ca898511ae 0x239419781d316f1))))) (q (q (q (q (w 0x21c2138c04904e2 0xb9485d43df8aa2 0xd1c350900705cb 0x7ac1298e3a8867) (w 0x29e418f837b1f1e 0xd1c3fe80d30196 0xbdc4648edb00be 0x2364373900684a7)) (q (w 0x1434219852b04a6 0x94e17b86bd068e 0x3e3c41c8c072141 0x128646482f7068e) (w 0x1a8480382df1a2d 0x1ff4250896b17be 0x17c1298987023e 0xbdc1a38f591db6))) (q (q (w 0x32c3fe42539192 0x7543d480790632 0x12861d582d91546 0xd1c06584330639) (w 0xddc803443385ee 0xd1c3fe805f067a 0x401a02fc8c905ee 0x10cc02f896b0d42)) (q (w 0xd1c12983ab0942 0x151471d405f85ee 0x42840e990ba84a7 0x1aac02488c903a7) (w 0x74a02fc04900be 0xb920e9c8c90d56 0x23243688377068e 0x74c3688377200e)))) (q (q (q (w 0x9c44d1805f1192 0x124045808d015e 0x6b42748dd280bf 0x3344655816b03d6) (w 0x29d443380bd12d6 0x2b641d78c73179a 0x17c627870b0d3a 0x234024834705ee)) (q (w 0x327c803405f8116 0xf84706808b02d7 0x183c37a8545011a 0x74e046870b1eb2) (w 0x11944378e270359 0x231c27480d70416 0x74c1a6895f167a 0x22c7ac8cdf0c1e))) (q (q (w 0xf8c1ee808d0e16 0x6ac81840d787c2 0x6ac60f80d68357 0x39a42ab40d787c2) (w 0x9c676f898a83a7 0x1732172cbd7130d 0x334438580d70292 0x19442e44347811a)) (q (w 0x59422886f52192 0x227c0c181ad024e 0x20a417e835d01a2 0x104417182d919be) (w 0x49e355870b17a2 0xdc3288c8309b1 0x61c2c341658602 0x173c19a85190a7e)))))) (q (q (q (q (q (w 0x59420a84d908a2 0x1bd486486771b12 0x33443858149161e 0x49c18080370d56) (w 0x524668816a824f 0x21c20b2c5450e16 0x594093416b951a 0x48c4ba412786ba)) (q (w 0x14dc0d6853b0332 0x3c0f641658aee 0x5940b685610502 0x1a6c2748eaf0152) (w 0x1bd437886650cea 0x974800860f097e 0xdc0938cdf16c2 0x1c2c0a48cd10602))) (q (q (w 0x3c9c2f28c8c8153 0x1b1c2738d89097e 0xd1c35580a90d06 0x52402f808b015e) (w 0x234668870b01ae 0x16427480a68153 0xaac33183450312 0x18c410890010d16)) (q (w 0x173402cc6ab194a 0x2a412a82cd16c2 0x234385814919a2 0xdc54940a781ae) (w 0x18c4108858508a2 0x245c4c440a98602 0x307c05485cc824f 0x2a602f808d014e)))) (q (q (q (w 0xa40b582cb11e1 0x21cc0388a8c8293 0x5260a488f310a6 0x71c18082a11f75) (w 0x10e40078eff0aba 0x5246f9811f0856 0x1a2c27483450206 0x3ac482486650cfa)) (q (w 0x181c6958ddb04f6 0x17c18080a90d32 0xecc1bd80d70e16 0x29c60f82cd076a) (w 0x181c15140a9811a 0xd344af8e0300b2 0x29c60f82cd0152 0x234385805f0602))) (q (q (w 0x263a02cc1ab01ae 0x1e841ed40a78a9a 0x1c4431c40a98ee6 0x167c5758dc881af) (w 0x1f6c41583028293 0x14cc421883f0e72 0xabc796818c82cb 0x5b647b898482d7)) (q (w 0xd447e086551f89 0x1eec6a641838b3e 0x1d2c62883c3042a 0x6dc02482eb05fe) (w 0x1a945d24187838e 0x38d428387248313 0x32c08d80d11126 0xf0c37e8e00831b))))) (q (q (q (q (w 0x624212818d067e 0xe435e8ba1030e 0x2cec2d78d471272 0x1a4c352864d0d6e) (w 0x167c0a281830c3e 0x40aa0c3c1b70092 0x167c0a281b70306 0x63657980188313)) (q (w 0x9740c684390849 0x1a940c4860b0c12 0x5143178ca50d26 0x61c2cf8eaf0b3e) (w 0x346c745882c8313 0x6246a485f90d7a 0x1242cf81450c3e 0x182c8154189836e))) (q (q (w 0x61c0c482fd04ba 0x167c0a28183194a 0x5b60b68c85036e 0x9618280dd0049) (w 0x1b7a0c1c61b1d61 0x9f40bb83df16d2 0x1fc20c3c5f90b3a 0xf7c0c4c5911976)) (q (w 0x24e40e3827502ee 0x15d40c181870b5e 0x35400580cf0862 0x149c4c2838b0b3e) (w 0x16340b6871b1196 0x6dc024869307e2 0x19c423c81828017 0x1a3c3668541049e)))) (q (q (q (w 0x5140db86a50016 0x1c6c46582ff0b3e 0x1a4c1f8858d02da 0x11f424b86708017) (w 0x3abc27e800b0902 0x5b42cf86930d4a 0x1af45a4400b8a42 0x17e447882bd030f)) (q (w 0x10e44c089851a92 0x5b400585271bde 0x2e0db80490d26 0x2c01b852112e9) (w 0xdc4ba400b836e 0x149c0058b4e82db 0x2d3c6698a1e8017 0x2c50f418d8016))) (q (q (w 0x23c467188508017 0x167423380af0176 0x60c5a281030926 0x84415481531d62) (w 0x1c1c349824b203a 0x149c0db834f1bc6 0x386a0a9c59f028a 0xcfc2008e7b07be)) (q (w 0x1a3c06980d5019e 0x261421c847f05fe 0x187c2c686930d4a 0x5141a78de30e0e) (w 0x2c1c12783750b3e 0x2eb423c8d4d0306 0x1a4c293815301ae 0xdbc2cf8145036e))))))) (q (q (q (q (q (q (w 0xd3c6f18707031a 0x297a067c00b169e 0x33c1a7836f1dfa 0x2e5a7818d0016) (w 0x185a067c6691a35 0x1e2c68d400b8016 0x172c7228fc481a7 0x82c1a886a51172)) (q (w 0x37a408d842a81ab 0x82c6ff826d166a 0x3cda0a9c68b1ec6 0x3d1c1748b55087e) (w 0x82c1b7886102a6 0x30047b1863908f2 0x33140f741538d16 0x16420c1c36f1b5a))) (q (q (w 0x25dc1ef818d9426 0x28742008d33130a 0x60c59a827704ea 0x2aec215811b0196) (w 0x30040a98e87046e 0x1a94293820b0c3e 0x148454388cb0a52 0x3543458f630786)) (q (w 0xa6c0c1415386a2 0x2f4c11e80cb04da 0x115423381291ed2 0x1a2c7b18153152e) (w 0x14a42908a8701aa 0x82c1a8836f1196 0x22e47c585ca8197 0x1a9406586750f12)))) (q (q (q (w 0x32e005820b06a2 0x2d3a06acb330a29 0x31461b40cb8196 0x60e1c7877c82a7) (w 0x19b433380d30609 0x33c18240d38716 0x66641b8c5c819f 0x301a0d5cb870639)) (q (w 0x2344a541ed87c2 0x1cb451e888284eb 0xfe44de903e84f7 0x28f43d688371106) (w 0xe2c3c78a8f0e72 0xa86396888284fb 0x25e2151c3e31e29 0x298c2f182a98a4e))) (q (q (w 0x32e0658b5b0016 0x215a165c5511449 0x27cc36c42d99e32 0x14cc6a1888f0b22) (w 0x28f44168a070d7a 0x4a40f742e9906a 0x119c16a8aab17a6 0x3f146fa806108a2)) (q (w 0x232c33a86790b9e 0x2c35283510416 0x4a60658b4f146a 0x28841c589d50a65) (w 0x21441d18d1a866b 0x23c435e82bb05d2 0x25f44a88a2112ea 0x2bc19a82ad12f2))))) (q (q (q (q (w 0x18f400585b90d5e 0x4a45a78a350092 0x185c33a81450c3e 0x32c3488695130a) (w 0x15cc70243358a42 0x5b44c243478ac2 0x2d3c51a85270a42 0x1fc441e8e2482db)) (q (w 0x394222872a86bb 0xc2c377877b14e6 0xd7454789ed1d3e 0x33dc78d89f30a8e) (w 0x1af41c58cc11622 0xdd620f8049039a 0x21b4336847305b1 0xd745478e9f1606))) (q (q (w 0x59467b89f30bd6 0x151c78d81cd06ea 0x12435e838b1622 0x16e43578a210552) (w 0x5b410d863d0016 0x28d419a8d45069e 0x5960658617169e 0x4a60b2812916b5)) (q (w 0x59631784570b09 0x350a0b6c29310d9 0x1c4449e42a9940e 0xb6629380cb0252) (w 0x1af416c8e350c2d 0x4a43818527130a 0x3c45ed43358196 0xfb45fb837590e2)))) (q (q (q (w 0x1a9419a82f70e22 0xd2c29380cb0252 0xdd40d543a3969e 0xbdc1a588c3180e) (w 0x4b20d5c8711182 0x1d14000804501d2 0x1454252877f1d4a 0x20fc3a387db018a)) (q (w 0xcdc4ee8ba3077e 0x27cc6b381ab0786 0x25d44be895112f2 0x1af419a83a30206) (w 0xc042908527130a 0x2d3c30b800b0b72 0x3a606581290e06 0x6ae7008a9d13b9))) (q (q (w 0x37439584710f05 0x104868433581ca 0x3c0419a813511b6 0xf1c75f8caf1e42) (w 0xd7454781ab079a 0xba45888eeb0a8e 0x25f44a8897913e6 0x26141c586bd12ea)) (q (w 0x18f400585b90a42 0x32c09487030c2e 0x2e074804905b2 0x2a065c38b19ad) (w 0x2e09486b30a4e 0xc82074c6a51da9 0x33aa094c2fb01de 0xb1411b42d986aa)))))) (q (q (q (q (q (w 0xf2451542e9840e 0xc9449088830efa 0xbce1e282f2866b 0x2d121aec2c11481) (w 0x1ce40cc43a39c6e 0x87e176821e8333 0xc94490839503e5 0x1c1c678803683e7)) (q (w 0x166c7f843af8d4a 0x1c1c1aa8bb48767 0xf161e5800a877f 0x21ca1e4c59f1631) (w 0x27fc11743dd8ae2 0x107e528893c8803 0xe82218c00f0911 0x3cbc48144338796))) (q (q (w 0x115e7738b30888b 0x3b3a222c44511d5 0x44c2194465802a 0x119600c84648867) (w 0x1243528149154d 0x3bc10684fc8293 0xdbc5f8901f01ee 0xdbc174883917ce)) (q (w 0x1a2c02b88ba85d3 0x36ac27e8255058a 0xeb407a8a7717e2 0x3a417481db06de) (w 0x15e352869706aa 0x3592074c0150861 0x3c3c09742558a92 0x25d4528800a85d3)))) (q (q (q (w 0xdec5bd44318a42 0x85c48e85450882 0x261473583c508ae 0x14844ba81130862) (w 0x2c02486970d4a 0x2bc5108a630c2e 0x51210bc5270d5e 0x1a2c17c825d053a)) (q (w 0x185c16c8dab04da 0xeb410b863d06de 0x12f46ab41458092 0x137c4b98e05032a) (w 0x21446ad814b012e 0x103c0a284ff1126 0x185c34b83ad18ae 0x149c10b863d06de))) (q (q (w 0x4ea0a2c04906aa 0x149c20f814507be 0x20b43f78cdd0ede 0x37741e183d51dce) (w 0x85c52886bd022e 0x35a09dc00b0c2e 0x11542c282c51a02 0x290c1068abb00f2)) (q (w 0xeb453b805713b6 0xd5c10b863d0d2e 0x15e3528049154e 0xf441ea86230bfd) (w 0x15441d089f1145a 0x1c6c02b8ec704aa 0x4ec55381490d7a 0xc9449086a50226))))) (q (q (q (q (w 0x18f42c680490016 0x86c30b82170d9e 0x35e293898480af 0x35c21983af1441) (w 0x185c00586af0436 0x378c1df413b80ae 0x1241aa8a1d0e0e 0x288209dc13b0a8a)) (q (w 0x1fbc117414587d6 0x5145108b8f029a 0x1abc09d821b0226 0x35c10b86170016) (w 0xdc10d405780ae 0x3a1209dc0570602 0x178c05741459ff6 0x27a4110832a8293))) (q (q (w 0xbb474281450f0e 0x85e2a686dc8297 0x3c5c117c0af1441 0x10b42d386030bf6) (w 0x1c7c0f987b9042e 0x3a54427832b0e56 0x1ce44f48801106e 0x248435787870f1a)) (q (w 0x25dc0e682ed064a 0x199c293897d0a52 0x19ac279814b01ca 0x4ec06b821b0226) (w 0x28820a5c0570016 0x52c181838b0292 0x4ec06b82ed0d5e 0x5260058057039a)))) (q (q (q (w 0x86c0898ec300ad 0x1e1a0a5c1490016 0x7ce0f988ab1a5a 0x85e072806f0289) (w 0x7cc06e82210289 0x44c0a4814b042e 0x2c176821b12fa 0x15c09d80d70a4e)) (q (w 0x52676e800a828b 0x35e40e783851d75 0xa2c3b38723060e 0x1e6c39c8e9518de) (w 0x24842dc81490fbe 0x4ec06b82ed064a 0x2c089814500ae 0x14cc1d9866e8297))) (q (q (w 0x1f6459388410d7a 0x14a417689771ad6 0x15c09d80d70a4e 0x17b43ec41cf8016) (w 0x73c02781490296 0x15c180800b064a 0xbb410d81131652 0x21420a4c00b00ae)) (q (w 0x2f0c3b7837b0cc2 0xf0c44980af06b2 0x45c510882d0fde 0x23c45288ee71bba) (w 0x524333821b12ee 0x14a400586af028a 0x51609d80d70a4e 0x1f6c19581f10745)))))))) (q (q (q (q (q (q (q (w 0x14cc421883f0f36 0x25dc4bc8d570c3e 0x149c294805705da 0x44c0a2813b01ae) (w 0x148429389750016 0xcac64887988017 0x188c709405783e2 0x238c1a18d188277)) (q (w 0x1b5c3c58d78828b 0xcac1458eba8293 0x27ac097874713d2 0x16176800501ba) (w 0x52e07183970291 0x73e1ca8f770dad 0x31720f9c3570091 0x71210bce471412))) (q (q (w 0x17544cc41c58796 0x3754298818c8443 0x29540be83670efa 0xacc15c87b50ebe) (w 0xf3c69c8cfd1086 0xeb4024417d8c42 0xae61aa80488567 0xb660f183ab0635)) (q (w 0x375a1a1c1131a75 0x1221aac1a505c6 0x4343b1435794e2 0x206c37c80c50d62) (w 0x25ac02443678d62 0xe8e33988ce86df 0x23c21d5c52311e1 0x146c47943ad8a36)))) (q (q (q (w 0x19121d9c645075f 0x23ec1d688f306ce 0xeac47a8b5b1202 0x105c2ac8412875b) (w 0x2774709875c877f 0xeac3fb88f4878b 0x107e5ad89010d62 0x206c50386bd190d)) (q (w 0x24043588825147a 0x10b61d588f516b6 0x16f42eb8e970805 0x27742998d4303c2) (w 0x27b435e83f111e6 0x1ac440d8a07103a 0x200c28d8b5b1202 0x1de43ba87a1100e))) (q (q (w 0x107c2a3854d085a 0x23d431e88fb11da 0xeae47883ad0756 0x24041d583b311e1) (w 0x13c75443ab96b6 0x14cc72388330a26 0x23cc0898e971d32 0x1af41d588ff11f6)) (q (w 0x281c37c881d13da 0x1ac44128a3d1036 0x23a428d8b5b1202 0x2e404e8d10809f) (w 0x2140b8895d1aee 0x43bc3e5807b01e6 0x219447c88450e62 0x337472388871092))))) (q (q (q (q (w 0x146c47983670ede 0x20945038a3d009e 0x22a447d86b11036 0x24041d588ff07e2) (w 0x8547e3404f96b6 0x2e6355845505ce 0x24041d9804f1451 0x187c5b8404f96b6)) (q (w 0x8566928ebe82e3 0xe3c0db833511d1 0x1b047798a3b0092 0x23ec323864917ea) (w 0x28f440e89ed0c7a 0x2c48086b1104a 0x3d607a8048866b 0x23ac36784450716))) (q (q (w 0xeb651e8cdc8757 0x19b417782871c15 0x3b242a38e0107f2 0x145c37c87b3060a) (w 0x1d243a3874f151e 0x2e5402443b38716 0xecc2a685168807 0x17f44f7441f8e92)) (q (w 0xbec024442d8996 0xece1d9813485f7 0x10c635f85471621 0x111630084cd13dd) (w 0x12222bc31311d5 0x31740124473902e 0x1af43eb838505de 0x270c014897c804b)))) (q (q (q (w 0x44c21d897a88fb 0x38c764443b9cc6 0x8e418a823c8913 0xede1db8048892f) (w 0x1220eac1d50091 0xc7c024431b8636 0x12864eb8048863f 0x122257c9d90091)) (q (w 0xd2c024431d863a 0xc8619080488697 0x3e218cc3190091 0x3c402440f98602) (w 0x3ae075804881e3 0x122077c0ef0091 0xc5402440f781ee 0x12fe34b8048862b))) (q (q (w 0x122265c6a30091 0xd4c02444d98d42 0x76e0ed804886a7 0x12226fca0b0091) (w 0xbdc02443498692 0xc36186804885ef 0x12217cc2f90091 0x77402443a5874a)) (q (w 0x78e0f1804883bb 0xd8a0f3c1e70091 0xc041af43638602 0x7a618081e886bf) (w 0x1220f7c30103dd 0xc5c02443118622 0xeee1dd8048862f 0x1221dcc3b90091)))))) (q (q (q (q (q (w 0x2dd402444e1954a 0x141e590804889eb 0x122292ca990091 0x28d40244531970e) (w 0x14de5c680488a6b 0x12229fcb0b0091 0x300c02443ed87da 0x15665ff80488a83)) (q (w 0x1222adcbe70091 0x474024456197d2 0x15a66408048823b 0x1222b9c6d10091) (w 0x31ac0244575979a 0x107620e80488aef 0x1222c3cc330091 0x33a4024458b97e6))) (q (q (w 0x167667680488b33 0x1222e5c8c30091 0x2c1402445ed9a0e 0x184653e80488bff) (w 0x12230bcd630091 0xc046c9461d9c3e 0x18966fe80488c47 0x122315cdf70091)) (q (w 0x2a1402446399ca6 0x8c611880488c77 0x122323ccf50091 0x354402446499d1e) (w 0x193e74880488c9b 0x122328c9570091 0x3024024466f980a 0x19de7b580488ce7)))) (q (q (q (w 0x122340cd3f0091 0x29dc024468f8eca 0x1a5e5e380488d27 0x1222d5c5ab0091) (w 0x400c024469da09e 0xde18080368d43 0x122351d0c50091 0x1a1c0244185830a)) (q (w 0x1a965ac80488d0f 0x1222e9c3010ba5 0xc047ff46b39abe 0x1b1e64c80488d6f) (w 0x37e2366ca790091 0x31d402446d18602 0xdde1bb80488db3 0x12225cc4b90091))) (q (q (w 0x13fc02443a7874e 0xc061808d9689ff 0x12236ecc650091 0x6dc02446df8dce) (w 0x1b9e76d8048836f 0x122377cacb0091 0x29d402446f5948a 0xdb61b680488dfb)) (q (w 0x122199c3330091 0xc9c02441298252 0x1c464868048864f 0x1221bac3750091) (w 0x244c02440bd817a 0x1c7e71980488e2b 0x12216cc2d90091 0x2c4bd4049892e))))) (q (q (q (q (w 0x3432392c983092f 0x4c23a2c98b0f2e 0x46c3f4474b96ae 0x15bc232475d8242) (w 0x1a0c59d47638abe 0x34323b2cbe30c0e 0x394846476781ca 0x1dd61bd83208ed7)) (q (w 0x1de617c83a50641 0x3e722b0c5610b65 0x216a3bfc4c5099e 0x2384267877f165e) (w 0xe040c1477f833a 0x10b62a6842c8307 0xc1c0fd802311f9 0xbb43cd87390656))) (q (q (w 0xabc0ff88e283f7 0x2cb43fd87b50ea2 0x41a23c4c2bb0b22 0x5644718bab1e02) (w 0x1e2e2a78549071a 0x1ebc37c882102a5 0x46475f41538f56 0x1f0c3e3815307ea)) (q (w 0x42522a4c54f0a92 0x2e042388b151882 0xabc3f383c71d7e 0x3c8478083f50232) (w 0x39a465c45498a92 0x3c0450387fb0f3e 0xabc08c87470ea2 0x1ea606d90948f1b)))) (q (q (q (w 0x26fc0a9878d186d 0x38d20a9c7a912da 0x88c451478d8cce 0x281c37c81031f0a) (w 0x2a3c4f680ce8447 0x1ee645388a2819f 0x285221dc43b12e9 0x45c49247bb843a)) (q (w 0x1f762f089788f97 0x23043438dbd1125 0x33442e2468794de 0x1a1c47889091182) (w 0x1fde4848cd08d0f 0x200658a8e690f8d 0x147c493480381ca 0x205e28d8976900f))) (q (q (w 0xc40474829930e 0xe241ee89948063 0x321c53943dd8716 0x21160ee85b09073) (w 0x1c2c1df8afb1781 0x212647386b0877f 0x145a1eec3dd127d 0x2652427c3970aa2)) (q (w 0x12a242bc8730812 0xd347ac858f0ba6 0xb7c21a8f230456 0x10a426a8e4e8953) (w 0x8ac27c80e90c46 0x1c45c94859886a 0x21864d0885b1202 0x94a431c0f51835))))))) (q (q (q (w 0x17c4129ccbb01b2 0xc2a432c4350716 0x5a471d425384a6 0x13e427b80e890cf) (w 0x2984104892890fb 0x8fc2c781c70ffa 0x35544a082df15a2 0x38ec2af8874910f)) (q (w 0x7ea444c0d901c6 0x299471e8267070a 0x24a40898bc51af2 0x35544438941069a) (w 0x11b421a85a11112 0x1d4410e8e7f1336 0x268c35888270e72 0x21f44a4898705ca))) (q (w 0x148c28d84dd09aa 0x7c474b892883f7 0x196411f82390692 0x206c0fd81dd108a) (w 0x261c23684350d62 0x7ee29189490a36 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,2150187975286545047489691332558867),(3,1805979735667294212),(5,2040039),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(18,7708078258234935679737127974010886),(19,1261049681736171526),(20,139102516093015),(23,8117414157133615939717),(24,918828893057712269),(27,139103723774005),(29,9298240002965606924421),(35,436884902009806879),(36,6494015113552253222964),(38,7748727257364652334173314980921420),(39,117110941745192),(43,752131377696260116),(44,1139516820878729328),(45,1157564208629350464),(47,869295341517537332),(57,47833118335029),(58,56630687637511),(65,1860113651979329623),(69,1013416031312355440),(70,16107708528),(72,547233879010451197975512285317),(73,1035950524204638342),(77,123323420617485105863606301),(79,15237470019878528548868),(83,309518561313305554164122075180),(84,262462633466165444101101944862),(85,959372835784204340),(87,16711688304),(91,53199193144132843315757192),(92,8781690615065556017287),(94,9335137989766461972532),(98,22951944211),(101,563003285909807157),(102,36573695784006179711418397),(103,126035128867268016761905172),(105,4612172452821238980628),(106,436899747228860438),(107,16913473660),(111,7896165820435117408342),(115,11363649242107862032389),(116,981900731069595794),(117,86321663205428),(119,117107988783156),(120,86321663090740),(122,117108525670452),(123,117107988668468),(124,702643465285042229),(126,16644841592),(127,8523224525002106986646),(128,123160269340830),(138,106115288719412),(139,5838921759),(140,1441187617906696221),(142,968361341596360756),(147,1139536064412590180),(148,9002970478055991173172),(149,1026926276277755968),(155,855785096552194183),(157,2292187139941215088357867642085420),(158,1270082716897075218),(162,4169401060402500108305),(163,66195809909387146512580765),(164,37783433354932895636430868),(165,4612235516959246426141),(166,47833118335024),(167,544759509646406076895413289100),(169,982999349021063519966001963037),(176,136898996650116),(177,1080989267780378688),(178,1085494518219399334),(179,15385134050510213914643),(181,14906410421716555046953),(182,33854018585804027585839148),(183,210015110160431),(184,1085481871217647725),(189,72845455256526777952116878),(190,279806489213181894436600406038),(191,262463237744553761983627837444),(193,15089999660526313381934),(194,5071211536631588105249930263961652),(195,563009331411722288),(196,4612122918172804685860),(198,60479649841214),(199,25301065790),(200,11363685274753373151252),(201,7637807818416556556438),(202,67102393593621030745907342),(204,1391681011918348348),(209,14020912673427523215380),(213,68723839320117),(217,8375677594009993519254),(218,51177427936563469212387987540404125700),(219,127008962437172),(220,5132068668962635871980456785469597),(221,23624032353),(222,12839492372788973019164),(223,76171329606201894363226164),(224,1040455773166428295),(225,16980418723),(226,562985691240636438),(228,1540347084392816662),(231,114859316620756203868667949),(233,7139715221655244070559828821950492),(234,95119098552372),(237,92919806599220),(238,125905424130100),(240,14094960856855441358926),(241,125905692565556),(243,125905155432500),(244,774711505958502453),(245,1026915284316102788),(246,8523265057949247488175),(247,1026915284114505781),(249,136901614182452),(252,1396146124611772423),(253,72846230199948797688299641),(255,262463238002875734110222065670),(256,10847144912193109417990),(266,1000370404307681664150868058172),(267,563012082741321788),(268,1035923583082487942),(269,2039894),(271,130868618329269356340879401),(272,1035951067181654112),(273,1022613432602728661172758437953),(275,14906410425567597305909),(277,15369674915),(279,136897251639360),(280,1153060607123234868),(288,1099004218327990381),(291,18611342099260499994968268333807779889),(292,307041168527758110209454997532),(294,1441214007528095761),(296,1441249191900184631),(297,8458527445005808792772907419213860),(298,436899197472710678),(299,9003002017000365596820),(301,23624130657),(302,102266259734690),(308,596753596976872535763031662740),(312,1139537163924217958),(314,16107044928),(317,8701463239132453507684445139812356),(318,6267574086694326884336512121970741),(319,130302598029444),(322,544971292731105302),(326,128462463042699176935047215),(327,122113314206249757130063927),(328,175926222970928),(331,1139542655241158743),(336,7139717699651274885040506790789124),(337,7121271975399778410631),(340,27716984879),(343,175926222905385),(345,106115556941876),(348,136902151184436),(357,37783101313559910500605981),(359,40047537162667575893057693577821429896),(363,1387141674538803220),(364,73752924474574033730773044),(365,8892109854234201129096),(370,1139533865389334624),(371,8523251546600273862791),(372,96724396164722114959745046),(377,562985691509088278),(378,299613528476544799992709480470),(379,12282388532),(380,12550823988),(381,12013690932),(384,85771907293237),(390,101716839407668),(391,210014103265311),(392,103916265316404),(393,56630687834167),(394,101715899752500),(395,103914923008052),(396,846777896022474804),(397,9002857885867223318580),(398,9002857885867223187508),(399,9002839868169239298100),(400,9002857882567748780084),(401,139103321989303),(403,990909030103818292),(404,513166082193901383708635688037638811828268),(406,1396182408629723183),(407,138549740404857),(408,68727597793372),(409,8855464082210779242548),(410,4685652604079837019718999268139048),(412,1720563081526566934),(413,855785096552431766),(417,495449291499429943),(419,1139532215988371613),(420,101717107875892),(421,136901614297140),(425,106115288604724),(426,72845455400660107969831048),(427,527425932572828993108897931316),(429,14906410421716555104300),(430,4169401053807041282065),(431,1116994424628641845),(433,1116998273120665653),(435,4612231012262926278687),(436,1878030185027371028),(437,563003283292323869),(438,9298122889581065871412),(439,9002857885867223064628),(440,860284847150874779),(441,9297870650068580360257),(442,954845043611828252),(443,8449478085502699847732),(444,5838905363),(461,1585335794821365789),(462,19949194611137382822494212),(463,77380144848955764035281081),(464,436899747228794902),(465,1130524467044843668),(466,103916399468596),(467,1085493419445690420),(468,1139514621251829917),(469,64382384200889967424544808),(470,235853633560605),(471,117109263351848),(472,42540407629094350968089294228415594653),(473,170158797820741757707687475590031625846792),(475,103915459944500),(476,139100905906228),(477,139100905775156),(479,76473450290564717329252511),(480,118207298977924),(482,63473172362400681427436113328190357534),(484,139103724937421),(494,66801047699544089108652085),(495,954848891298914397),(501,60478978531383),(502,609140250887782074881311670324),(503,105015575683230),(505,53331682836488),(509,391843406902771729),(512,34156250018180890112696342),(513,1121500773102043188),(514,463918594066292756),(516,563016480384786461),(518,9335052420825128099997),(524,954848891298914357),(525,80273342496835),(526,9002880406064718839860),(527,382498151756759435198178190410558715895828),(529,224307217989731),(530,887298196832829572),(531,896305396087570564),(532,950348591616016516),(533,124804368744580),(534,563012082338471996),(536,68725987041340),(537,436899747228819511),(541,117661972242487),(542,8449599694786327117957),(543,1026937276964839556),(546,37782658542159797596684305),(548,1468229558850871302),(549,981902929958592674),(553,508967237542486078),(555,7084306385672553816104),(556,9076838540037728886919),(557,8523364137141049639047),(558,1035945575865442438),(559,479170744036687511012086748975743252226077),(561,6247608626919592062976466960687140),(562,131956026753228),(564,8523224525002509697087),(568,153937466695687),(569,1121499673590276148),(571,15053020595190753755202),(573,923326993851793540),(574,68177841971287),(575,932334193106534532),(577,2251609936497299083896645445173292),(578,986377388634980484),(579,15089914069593136472110),(580,11807303351597028188189),(581,307041169708493862060008423452),(586,8892199938872743084168),(587,16711843942),(588,7564052382712339865754),(590,68725986787357),(592,828757449729155124),(596,40878649498141563558230347401430999093),(598,1022653937483565694363330273350),(599,9076653869361651695668),(600,1139547611432755384),(604,594280438199043146579419643956),(605,66498779238544706425299091),(607,16712114228),(613,16443416628),(616,1860043276791767062),(617,13023761630398553096200),(620,16443547700),(623,73751411773997746786213940),(624,69219120699700038520176692),(627,76473819441644813566705826),(634,9002857885867558862900),(637,1139531116677685405),(638,131951194325124),(639,1080950232232017972),(640,115465033810062098657763350),(641,123159597482080),(643,609140250592629652908191940660),(649,188022595969046),(651,15385147558008749203476),(658,9334881264244320411700),(664,851275997957562420),(665,25636610158),(666,140754199961652),(667,9002839868169843277876),(668,16913195132),(670,436896997980028950),(671,1139514621251829812),(672,9076626847213594787892),(673,66526292484151),(676,2150175606465433765494006401540125),(683,307041169708493860410606764060),(684,8449437545956878884916),(685,1022420481855488052),(688,73752924488084831673155636),(689,4464571480832150511656),(692,16442687540),(697,9076667383459068690484),(698,1139516820878950452),(699,614092011044941602134019964980),(700,1135030266232430748),(703,9335137998563561709737),(705,123160269340877),(706,130857387475110),(707,968380035038961716),(708,633893913775676830700539207837),(709,64382089098034530724585524),(711,1031425481550143621),(715,68723168157727),(716,959348643239198748),(718,77379074744119406673248272),(721,7933045821429597528223),(725,1139527816062410804),(728,129757741613220),(730,4949474988141426546028659145416852),(731,3456759802112509794809503356636015011421011972),(735,132505782591621),(738,125358553636905),(739,76171329727819428086390980),(741,1121500773101920308),(742,126459139391609),(744,1116968032187777040),(745,702644564997996597),(758,8412548518521824772136),(759,1135039062928752761),(760,940927525594490895379565289492),(761,16643981408),(762,1080964527896445060),(763,5132068672287477158941551637012628),(767,8449437548707335872564),(770,277331515939669825596911108140),(776,9445872513898734166068),(779,8449437545957482864692),(780,1080994217999302828),(781,1135039063399170220),(782,959351393092788276),(785,8449559153043764707381),(786,1031424931324395572),(789,8449437548706731819060),(790,188023401275399),(795,1080995317578129614),(796,66498779337645338905329716),(797,1153060607525888052),(799,1720502066618228861),(800,8195039380925048224413741102932021),(801,626464157218677831915835392145),(802,756672915240050728),(803,7859209280796557885492),(804,959367337286344756),(806,609136019684333933425994301492),(807,8117526774614707970100),(808,1112492474402897972),(814,66524144902175),(816,58337681405931763667296401),(823,626473526762809309505466318900),(824,9076879075184429613254),(825,8523251547150365147188),(827,8449478073406662443060),(832,8449491592452351623220),(835,76473450376138055299293236),(839,1031427681043161140),(841,9002857885865813893172),(843,9335083926778113228852),(846,1139511871331786804),(848,125909249073204),(849,77380587498725151291490356),(850,77380587593326032367927348),(857,8855504620655411175476),(858,1261074419808641029),(859,851272699623800885),(864,1711436585125814331),(867,55314850262481736611979316),(870,959370087072161844),(872,92370050850869),(876,8117553797861739757620),(877,1711436585126035516),(878,69217939977452939333476404),(879,8449568153646620778548),(880,1031448573777313925),(881,9335169515514951745656),(882,188022327001107),(883,609124836751513567388557918260),(887,7932928714642998607924),(890,950360687451996212),(892,3383639),(894,633901773564405265465680855092),(898,1139532216055480348),(902,136353669750825),(904,9298118361792853803060),(906,1085494519158644788),(911,1139547611432755252),(912,1116971880478482441),(913,1769950940997263366),(914,14228062310),(915,614092615507860424894467850390),(916,1751958533056086060),(917,1823994134176776196),(918,1842008532686258180),(919,860288146155643045),(920,959367336615452819),(921,1396146124611772457),(922,8523260544995784310824),(923,226507784724509),(924,3547445),(925,66196547783641049131622548),(926,19948751844240868136501252),(927,124830114099735463992156182),(928,3481873),(929,3547409),(930,231990551349543354558587523534356718497076352366297092),(933,119996218070701036256952324),(935,3514649),(936,3547417),(938,3318043),(939,3350811),(940,3514653),(941,3547421),(942,7896030709700805820502),(943,3547423),(944,1085494519158989007),(945,1080985420899664029),(946,77380587629366377950249148),(947,3456759802610970293228846919682433648594952210),(949,1387137825644027909),(950,876630),(951,193521630584849),(952,3547433),(953,1769972931565568044),(954,9002812838873819226164),(955,1261055728110968861),(956,9002853371271070253108),(957,1819512527466643500),(958,1842030525603495980),(959,337592178836261152344010345152629776851025),(961,29233155003409967067571156671931067075947470667780),(962,11252991316006586122306),(964,2150175606162427542822457459220486),(965,17614238568164833406926900991172517905),(966,563003285305827357),(968,6789226074625289552007),(969,563017030140600349),(971,549495783079452719),(973,3547447),(974,208915598762076),(975,193520556793885),(979,3350847),(980,5838708755),(986,3547457),(987,3252551),(988,74959230527701994489421844),(989,126458065264681),(990,3318087),(991,3318109),(993,14942340130748496445506),(994,15237560094622271291418),(995,14610298737421724516418),(996,80273342496875),(997,116560447070239),(998,1026900988382969956),(999,116558031536260),(1000,153934245314567),(1001,14020088513050473963612),(1002,864771401797632064),(1003,14020088513050473570349),(1005,3449175),(1006,125358553636977),(1008,1134987379439861884),(1009,11806479192864413949969),(1010,15090697708023262289940),(1011,153934379589637),(1012,963850593599782998),(1014,819735405523927094),(1017,1441187618913329169),(1019,9335137994714264125492),(1020,1035908187637710950),(1022,1008886589873487968),(1023,3416421),(1024,7139670653093488380752792299552772),(1025,58488181990141856815126893760396541958),(1026,2271899778577775274351287710793772),(1027,123707272642614),(1029,1035927981531652233),(1030,846835615589746795945136848927),(1031,1010274528605191611555638771778),(1032,3481969),(1033,869295344739147911),(1034,1860053722890649650),(1035,15034146912),(1036,945882303786117959650294218782),(1039,3121529),(1040,3449113),(1044,15033172054),(1045,188022327394355),(1047,153935184994309),(1048,51177427936563469212387987541813526534),(1049,14021110831815758454861),(1052,520009945161724952724048341904122095976492),(1053,1117012568181407864),(1058,1062975419295539252),(1059,62870046294216368882516103),(1060,4464589500728956428319),(1061,2292174757820739162940198124306436),(1063,15385147560757058314260),(1067,76170222544813254528122933),(1068,596756317982466028891792244789),(1072,614085965530201628673372192788),(1073,8449595191189451284532),(1074,69293717358578410572098029876570136612),(1075,69219120699712134490366109),(1078,33854018585804027250196524),(1079,1040455772025577638),(1086,117112150016204),(1089,123323420671532150286983234),(1090,1843286),(1091,282126908466312752410889293287498410918697228613099540),(1092,567044245919235871598159765525),(1095,1860180166660776015),(1096,711649014467035166),(1102,76473450380641657678979229),(1110,8215222669483448878810431394062357),(1111,270246217768943636),(1113,1153058410315161784),(1115,125352446615655),(1118,16107044950),(1119,391846156621488157),(1122,15503482966),(1123,9445818463007295275182),(1126,215421515587522926698720968708),(1129,1139543211977056432),(1130,1400648624526098452),(1133,391846156487016468),(1134,1085494519158972589),(1135,1139543210634780829),(1137,153934379515921),(1139,113945723088179528672485407),(1143,8523224525002509770911),(1154,869298643609600052),(1155,15101247574),(1156,139101174472756),(1157,1080989267109290038),(1159,421967749342159459622661963987299036487684),(1162,1135023664799686749),(1164,131955690438742),(1166,3210026236890128506902),(1168,1491011),(1169,148380726276937133354443399985792811409452),(1181,131956697890937),(1187,1080981566434091094),(1188,14026743905),(1193,1026938370905743446),(1197,1842008535035191302),(1201,210014305050707),(1202,1139528366354800704),(1203,115461308166804487269204030),(1207,1116972980930379896),(1215,4462635249165255850931743397904516),(1230,1842020080779714564),(1235,15101231190),(1236,391846156487073814),(1241,1080981566433968169),(1246,1711436585125765173),(1248,1720563081056837719),(1250,1117018059967356969),(1254,1540287703248683087),(1255,74356280566225577106915463),(1256,5132068674705623946038599567777845),(1257,53332488142856),(1262,25636610110),(1264,6383316631413488566420),(1265,25636266046),(1266,47833453608980),(1267,47833453608968),(1268,3383607),(1269,279253417023684628),(1270,3416445),(1272,563017030879158364),(1273,563017030409396301),(1274,1035945573314666582),(1276,130857387319462),(1277,153937466810388),(1278,3763487110844574400551),(1279,194067963502614),(1280,188570405363734),(1281,188022327238678),(1282,1396149973036736534),(1283,3383679),(1286,1387177408264028189),(1288,188022327394335),(1291,1067469668241768548),(1292,869299742987010207),(1293,2031683),(1296,12885884992),(1297,623996742093041381757316235440),(1299,2271904730338006202848682145497134),(1302,67077592064092),(1303,549501283859177552),(1304,126458065199145),(1305,67074571878460),(1307,8389599342),(1308,945889562248446120852344987710),(1309,66524816048176),(1310,3514721),(1311,436899745752399932),(1313,80273342496881),(1316,1031441426616467592),(1317,3579060207452061687830),(1318,210015110414398),(1319,1720442135448510495),(1320,68725315739703),(1321,1396146124611698710),(1322,175926223011871),(1323,66524816064560),(1324,1026943868463800416),(1325,97315168198687),(1326,292766964349321236),(1328,544965795038658580),(1329,16712073328),(1331,1261055728110870545),(1332,2271904725501417417617634327117868),(1333,1153060608666992819),(1334,16980549752),(1335,16980549684),(1337,262470492037476332793191841836),(1341,270245117116448776),(1343,3088693),(1344,562997786338320406),(1345,18790662149),(1348,28790497360),(1349,139102583545977),(1351,3416373),(1352,9445872508950931939516),(1357,123709420404822),(1360,14905478176593689419829),(1367,25636331582),(1368,950360688727212182),(1369,15101231224),(1370,126458065264741),(1372,1441220604597764125),(1374,8892402623948336406704),(1375,47832447107092),(1376,1720502064537452606),(1379,122414069709929194960519174),(1380,176477455179783),(1382,968375085894385718),(1384,8892199939422498898056),(1385,193528073035868),(1386,105016045478050),(1387,563017031751532604),(1389,103911969529911),(1390,292766964819337236),(1392,208915598639164),(1393,208915598770236),(1394,68726725001276),(1399,554661822473859659052858130574),(1400,125909249728676),(1403,3726481021160122384392),(1404,954848893044170884),(1406,520008283667295042600010012425771446452252),(1408,175926222913567),(1409,11363649245956354228265),(1411,76171329727819428086251716),(1412,76171182140342292813521032),(1415,76473561187221734990135458),(1417,1387141674270367780),(1418,1787965337157812228),(1421,1396149973036736550),(1422,292766964349321224),(1423,67076719607870),(1425,210014909112423),(1427,3514711),(1429,23018520584),(1430,436899745752383536),(1436,1396151622304178214),(1437,1121526064957112516),(1439,72846082535910472508784797),(1440,292768064666509332),(1443,4612235516959917588540),(1444,4612235516959917514800),(1445,16711860310),(1446,1010196854899879905402200621122),(1447,16711598134),(1448,77378373727307818400473245),(1450,117658348609669),(1451,1787965339640979460),(1454,14020088513050473668653),(1455,47833453682696),(1457,77380550699847784177467564),(1458,18611342099260499994968268330653261830),(1460,25569271900),(1461,153934379532305),(1462,74357940935341591244529842),(1463,115456917283210309908570156),(1464,1085498366040080493),(1465,9150553435095270719608),(1472,1783483730447679532),(1473,1711436585126035539),(1474,869298643609600157),(1476,3210003715043231039496),(1477,123314603042287727034376258),(1479,227053513662486),(1480,119996218165282677155053572),(1483,1139536614974136484),(1485,188029843726418),(1486,3800421137435417001991),(1487,436884901539864605),(1488,563003284097769503),(1489,1860113651979305047),(1491,68727597662268),(1492,58337681405931764137058449),(1495,633893309312767021187264168093),(1496,963857191810539654),(1497,74959230550250231008215105),(1499,33551491928950896100589612),(1500,126458065199205),(1501,127008962699430),(1502,569516195697485668369336287366),(1503,633883637574137181230851162269),(1506,36573769570976976991485972),(1508,1585335794821341201),(1509,66498779238544706290983045),(1512,76473450290564718738555040),(1515,1139533859148005463),(1516,66526292484127),(1518,75564874335441879278280861),(1521,9445872513900143747260),(1522,131956832108655),(1533,549700692145365843257385468049),(1534,8892199926227688104071),(1536,9076874545743393079471),(1539,8523251547150365376687),(1541,1026907584580083742),(1543,72846082459336082153635976),(1545,562997787680579615),(1547,633893309312739995191319216287),(1548,116558702747783),(1550,1099010815599329485),(1551,1139516821281816738),(1552,1117019159479066665),(1554,68723839303711),(1555,106115221495971),(1557,8412471982622296277095),(1558,1441214007528095785),(1559,68725987049534),(1560,269902968640626434001976442908),(1562,136354743590953),(1563,119996218165282677155143698),(1564,508960086958440465),(1565,421967749342159459622661977500297076244501),(1566,1860113645535944726),(1568,1823994134915096582),(1569,940903648719320781679385092204),(1570,1720545485649223727),(1571,139103590449315),(1572,7674638256169058181253),(1577,1585329197751697485),(1578,25636069407),(1580,170427993727007),(1581,3137817),(1582,1711436585461653564),(1583,14020660528483910164540),(1584,1711436584052031547),(1585,614081130122138649675026276472),(1587,210014908588079),(1588,25635987503),(1590,277330608654923736974124138512),(1592,8120336392),(1595,76473450290566916352499857),(1596,11363649242107861958661),(1597,3129451),(1598,25636069431),(1599,25636118587),(1603,1720568579890094159),(1604,175930249584699),(1605,55011511845290075386208321),(1607,175926222913583),(1610,7932955736241568268447),(1613,1031448573777354885),(1614,15301525545),(1615,8120967260),(1616,14832050273),(1617,14905446628855839596585),(1619,40877939517238254298639882952757133456),(1620,77378373745326616365891759),(1622,1026938370905522217),(1623,2535563670948496279326200072355884),(1624,16644759672),(1625,16643981398),(1626,2211045117290069552543043917684791),(1627,549474892828336157),(1628,7748142939086975578280643652861996),(1630,12618969110134265028615),(1635,1135033565236396153),(1636,1153054011194450085),(1637,1117025213370474616),(1638,1117019166726881321),(1640,9335137994714264338594),(1641,1121528813735911607),(1643,68725987049532),(1645,1108018014988132518),(1646,193522435891229),(1647,1085473625552068770),(1650,53331682820104),(1651,8523395679381877997718),(1659,4612235513111626752041),(1663,7674638255619302367365),(1665,563012082741289052),(1666,9150242661430939549736),(1668,14905478176593689436209),(1669,11437445232199360462895),(1670,421967749342159459622661963987299036446724),(1671,4464566959640202780692),(1672,995412629462950021),(1673,1441187618913361937),(1674,9076667379610442653865),(1676,1585329197751697425),(1677,14020088513050138124341),(1678,544995482658111533),(1681,563017030879158301),(1683,9445872513900143747292),(1684,125907236061293),(1685,1153054011127603376),(1687,436899747228958742),(1688,1040457421293019302),(1690,68725986730013),(1691,7342659926432953843847),(1692,1720437186975244319),(1694,4612122918174616682518),(1696,1387177408263913501),(1697,25636610095),(1701,9003042556543501910152),(1703,1139547611433148600),(1706,113949707990238809494560788),(1708,210014909112399),(1709,477902286077402023408285507729),(1710,1035925232349929606),(1715,563003285842878486),(1716,68727597809726),(1717,1540278906820018231),(1718,66526292500535),(1719,1135033558256984105),(1721,1135033558257049641),(1722,1135032458745421865),(1724,1387141674270367764),(1725,1396151622304178198),(1726,238718270457430036),(1730,153935184896022),(1732,1108018014988288207),(1733,3375225),(1734,704579),(1735,130857387729111),(1741,125352446582851),(1742,9335178530960543547549),(1743,103912238227548),(1744,14647165178680061501444),(1745,62871263855893024783581320),(1746,127008962683044),(1747,129757741752484),(1751,633901471333121522784422715564),(1752,129672347205798164500791362),(1753,131957436178606),(1754,1139543212245663908),(1755,1396207697866973237),(1756,22951944259),(1757,153937466810376),(1758,8120623135),(1759,991299),(1760,8120352776),(1761,77380144655275689210273949),(1762,68727597441079),(1763,436899747228958751),(1765,1441187618913443888),(1766,130857387614374),(1767,1396163717603188789),(1768,1135039063399170237),(1769,9445872508950126370961),(1770,60479649742910),(1772,72845344589573134576918664),(1773,1153054009650970799),(1774,68725315715127),(1775,1026943868463743017),(1776,1099008066954502340),(1781,47832312872979),(1782,56826413324834500674486412),(1784,1099010815733571789),(1794,119860996194508),(1796,131957436039345),(1800,8523251547150365376678),(1801,262470492037476332793527459884),(1802,68726725288028),(1806,76473782561672966346342588),(1810,945892579987666630615304249388),(1812,1860034478551121942),(1815,188022327394323),(1818,563017030140698653),(1820,71334740861516989099909253),(1821,1031445275242807444),(1823,58488323989294118261356106184195620868),(1824,968375087236694163),(1825,9194905620),(1827,210015110439015),(1828,8120352788),(1829,10134429716),(1832,1031445275242373267),(1834,9150287690829337993309),(1835,1720563079982800927),(1837,210014304886863),(1838,25636487259),(1839,1720563081526566943),(1840,188022327492639),(1841,127001713893431),(1843,1022438075987951764),(1844,23623114829),(1845,1157562007659970672),(1846,1139547611097129129),(1847,72846488530926476014780590),(1848,123323420585954960200024130),(1849,477902285929783029324777259165),(1850,1035953270835585078),(1851,1441220604597739537),(1852,1139547611097137335),(1854,1085498366040055973),(1855,1008926177124515936),(1856,262474421489161483201370275844),(1857,1139543212245655728),(1858,11363649242107862130708),(1860,116558701961237),(1862,116558367203465),(1865,1022421581635739802),(1866,1396163717401862197),(1867,227054990057510),(1868,188022327394359),(1869,125358553636967),(1870,25637150845),(1871,1387177408666705956),(1872,554661822473859659052858130567),(1873,1108016365720846471),(1875,11437445230550093045801),(1876,33551602663466231138934790),(1877,609136019573626447386241253544),(1878,963856087936049173),(1879,127008761110663),(1882,210014909030479),(1883,2150098845719447346883892655210500),(1884,138554371768461),(1885,262474118076930293647676858374),(1886,175934678769724),(1887,1819512527936544812),(1888,743160462661034004),(1890,1261055727171174407),(1891,16711385116),(1892,11807303351597028188180),(1893,210015110160455),(1894,14094852772111974023247),(1896,14020088513049668321325),(1897,563016477566214189),(1900,115461750924706449433526382),(1904,210015110176847),(1905,1711473419906539573),(1906,11363487112520337170452),(1907,227064653996087),(1909,14020088513049668362285),(1910,9335137994716076318908),(1912,74356059178275094828253334),(1914,76473782525628771802038429),(1917,25636085819),(1919,1139543212245418148),(1920,154487893975119),(1923,554661822473859659052858065031),(1924,1153060608197492941),(1926,609138741132487128346504085672),(1929,563003285909807135),(1933,68723839197225),(1936,176478126530639),(1937,1085493417432424617),(1938,8523220018653901873302),(1941,1950120765420961833),(1949,153933104422919),(1950,1085469776657326242),(1951,1261055727976570909),(1953,1013398437381013534),(1955,860288145685758111),(1956,59848285192545700758487175),(1962,633901771793504323591621427362),(1963,11363649248705133297709),(1964,869299743725289634),(1966,5131994375935777747448446611333268),(1975,8264965591174996852832),(1977,6789226074075533926550),(1980,76473450434699699634307231),(1981,14094753691269427855407),(1983,9445872508951536042180),(1986,9150409306713055330424),(1992,1824030971037630470),(1995,9076883578784056729766),(1996,8892159402078049992839),(1997,9150598493085333971064),(1999,77380587539282836839481501),(2000,58337681405931764137042065),(2003,4169428084752130891798),(2004,1720442132025958439),(2006,74960153085638142573183096),(2007,132506520756388),(2010,129757741392005),(2011,135805055565988),(2014,609126650177158998776142250116),(2021,2150098845719631791793987163070470),(2022,495431697299791889),(2024,596756921153919078720158818454),(2030,153937466613780),(2037,1387212592636002324),(2038,633901771793477301443161743505),(2041,1950091627557322772),(2042,132506654990502),(2048,1153054011261837488),(2061,74960522119601558419079222),(2063,9076879075184429351078),(2067,1116979577060253719),(2071,1117024657037123625),(2082,72845455265533977341075592),(2083,41210530509533317509903960959219826808),(2085,9445818463005819134127),(2089,9335151509363181977757),(2090,945823066051963421149261996076),(2092,109407245615112),(2095,193521630584911),(2098,2150098845719558045365482201071620),(2099,188022595969055),(2105,77380587539285585618550941),(2106,1139536613564719249),(2110,633901773675301922482066571421),(2111,936862535100989575),(2113,1130507972356915350),(2114,9335151509363719110844),(2120,1261122258162188310),(2122,5838635027),(2125,8412372896833290051625),(2127,1035951067718484009),(2128,1035951070872805472),(2133,131949516382249),(2134,1080963974247661609),(2136,1026920778719215657),(2138,1022421581367271574),(2139,1035927981128622134),(2141,1035953273654157408),(2145,1026906485068455964),(2147,126459139350649),(2152,51177428023221085793878941840464576518),(2155,16711942240),(2156,15033368672),(2160,16711843936),(2166,136353737015392),(2167,1040432129908023431),(2169,436896997979709460)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2692073 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x44c44fc05f1251 0x1c43f181331282 0x1ac441387510f6a 0x218e4318874914f) (w 0x39fc4c3863d114e 0xb944d184e910aa 0x21f44a488f50a36 0x229e29184dd09aa)) (q (w 0x1c4453888918e1 0x13a442a8e7f11ea 0x137426a887d1292 0x3b471d48a78a46) (w 0xd3411f48a98abe 0x35043bb81c71252 0x22246aa894105be 0x148c28d8987086a))) (q (q (w 0x22ae41387390ea2 0x3bc09485f91885 0x27b445581dd108a 0x10d434f86b1103a) (w 0x11b428d82e51346 0x229c0fd88a910ea 0x135443e89491cfe 0x22ba0fdc52309ba)) (q (w 0x3b0449448a78226 0x221c031834d0472 0x3cc3fe807908de 0x7ec2af88a91c76) (w 0x22246aa894105be 0x146c17289a30d62 0x1b5a443c523086a 0x350433481c71a52)))) (q (q (q (w 0x221c43a8397141a 0x209c40e873913da 0xb944d184350d62 0x2ae2443c5230a36) (w 0x18c4a08049055a 0x1ff403c846f0cee 0x8ac71d864f01de 0x1b6a024c523086a)) (q (w 0x1242a285090eea 0x209c40e87b513da 0x268c0fd869f0d62 0x17e4291851b05ca) (w 0x2bc43458435108a 0x221c431888703ba 0x1c646ed40498a46 0x1de41a98f3d04ba))) (q (q (w 0x1a7c11580f50d02 0x148c28d82e50a4e 0x1a060ee84351e46 0x11fc3bac07920fd) (w 0x15e471d864f01de 0x7747d78e7f0d02 0xb940fd84350456 0x15e602485230a36)) (q (w 0x24a44d186bd0291 0xe5c06689410952 0x268c4c385a110ea 0x874291851b05ca) (w 0x3b423f464f81b2 0x1dd4115864f01e6 0xcc2327c43503f6 0x193c340ce3b0a8a))))) (q (q (q (q (w 0x3ebc2d88e7f0bf2 0xb944d184351f6e 0x148c2bc80490a36 0xf0c5ee88968c9f) (w 0x18cc6b48e5f04ba 0x197c341868b0c3e 0x151419885f90b5a 0x21d416f80ed1c76)) (q (w 0x281c6a0837b1282 0x27b412988650df2 0x209c40e881b0e72 0x268c4c3869f0d62) (w 0x15e4791851b05ca 0x1dd423f81c70a46 0x77c115843503f6 0x1ce412946338c9e))) (q (q (w 0xe2c3588827103a 0x1be450383388eeb 0x24a440d811310c7 0x39bc30f8d150d62) (w 0x1dd44a082df0cbe 0x37c4304867d0d16 0x71c3198e7f183a 0x1a7c02485790c9e)) (q (w 0xb944d1898703f6 0x772024c5230a36 0x2bc460e8c9b10b2 0x1a7c024868909ee) (w 0x3a46c490a08093 0x1a2427c84f7183a 0x148c024869f0cfe 0x7a401a86808af3)))) (q (q (q (w 0x15e402485f90c16 0x148c28d82e51346 0x102e205833c8af3 0x1a7c2bc8de12141) (w 0x15e62918049086a 0x23d42bc8da5213d 0xd122bcc5230092 0x18ce237805500a6)) (q (w 0x16c2327c061139d 0x227a340c60b03c6 0x21d41c8894113f6 0x151471d80d901ea) (w 0x16b42fc83310dae 0x10d434f867d0cfe 0x1af42bc89870c7a 0x20744f688270ea2))) (q (q (w 0x146c17289a30d62 0x84c7cb47758a46 0x1b2c077825d0ffa 0xcc42a281851c76) (w 0x1a842fc8e7f10fa 0x36946f88de11b12 0x1a043ba90a10b3e 0xb944d180490af2)) (q (w 0x146c21a869f0456 0x170c51340498a46 0x3a6463d83391d96 0x151c37c8a071d2e) (w 0xcc440d83d50a9a 0xc9449086b11bba 0x18f419781858226 0x84e02486070bf2)))))) (q (q (q (q (q (w 0x38ec06c8a6101e9 0x289c0e384a310fa 0x248431e85a101be 0xcbe28d898d064a) (w 0x14cc4ee83d50bbe 0x21cc358881b140e 0x15142a8854d0a8e 0x84c4ca88f30662)) (q (w 0x18242fc80490a36 0x26f419442138c0e 0xc9449082ed1da6 0xcc42a3854d0d7a) (w 0xca6358881d13da 0xcba270c0f509c1 0xca41e2853302de 0x2b8c1bd84e11da6))) (q (q (w 0x151c4f68a0710e6 0x206c2a285510a9a 0x36f43588331103a 0x248428d898d132a) (w 0x18242fc8049064a 0x6120b7c2130c0e 0x1240b785f90c7a 0xce42e189b8830b)) (q (w 0x281c7738e971d32 0x44c358881b0df2 0x5be303816f030a 0x3a5c74c8501013d) (w 0x61650386f90226 0x84e4ca857f07b9 0x87410980e50309 0x1d12109c6b11036)))) (q (q (q (w 0xc9449080e5030a 0x1e7440a80c705da 0x84c35e8ed31d3e 0x27b471d83030a8a) (w 0x206c06c879b0e72 0x1ac45308827103a 0x146c10e884505da 0x166c3448de103f6)) (q (w 0x16c40e3869f0b5a 0x3aa2063c43502de 0x3a64289833903ea 0x281c7148a3d1066) (w 0x206c41289ed0df2 0x26e435e86b1103a 0x7d608985df1362 0x7d4027845711f1))) (q (q (w 0x378406389f50052 0x146c21a869f02de 0x13dc42c40c78092 0x28b40b889f082df) (w 0x327c02441718d7a 0x3d6420541f58a8a 0x19f43458d5d0e32 0x84e2d6865f0cb6)) (q (w 0x28f407a8cdd10d1 0xa449b86b1104a 0x7746c490b68653 0x2bc460e867f10fa) (w 0x1a7c1948e671c76 0x146c49381f5086a 0x11ba194c049018e 0x13bc0b7802d1736))))) (q (q (q (q (w 0x399c71d8af1183a 0x7d40fd84350d3e 0x249c358881b0df2 0xcbe19480c70a36) (w 0x3c8c2378a191d41 0x31c4027810300ce 0x2ff442688e31c92 0x35543f6891f033a)) (q (w 0xcbc06c80f301da 0x21a4413888b0ea2 0xca420486b106ce 0x249c4978029126e) (w 0x148c28d84350456 0x31e063804903f6 0xc1a194c64f0c65 0x206c39c86f91056))) (q (q (w 0x1104197c6b1104e 0x390c23743dd90ae 0x7ec07683dd0817 0x181c0e3851b01b2) (w 0x2bc421a85ad0092 0x109c20543dd8d3e 0x3640fd822b07ba 0xf765788035086a)) (q (w 0x27b44328495127d 0x209c40e89950e72 0x11bc22086b1065e 0x7a41ee820900f2) (w 0x71c01a86070c16 0x10d434f8af10b5a 0x141406c80c703f6 0x3a74194432f8a36)))) (q (q (q (w 0x215c4ca80ed0fd2 0x1a2c33e80c703f6 0x118c40d8a07006a 0x12435888270e72) (w 0x7d421a81c70a36 0x7a21eec32f0b52 0xf0c0818e7d0366 0x1bec37f8a030c3e)) (q (w 0x281c183866907ba 0x209c40d87390df2 0x36406381fb0d62 0xf7601a81c7065e) (w 0xcc40d180a70a65 0x1ce420489bd10f2 0x281c40e89ed104e 0x2002205c6b11036))) (q (q (w 0x26e4440879f0c5a 0x38bc251840b1386 0x11bc42b844108ba 0x2400e802b01e6) (w 0x28f440d86f901b2 0x164a015c6b1104a 0x31c44478e6916ca 0x3144128a3d0f3e)) (q (w 0x115e358881b0df2 0x3d1c4f18e611149 0x3b421583290786 0x26e431684571102) (w 0x19f406c89951386 0x206c50386f90d16 0x3b420544578d62 0x115c74e83290856))))))) (q (q (q (q (q (q (w 0x1ac440d8a070056 0x16c42fc860b1436 0x1a2c2cf83dd1dfe 0x8ac06c832f0cfa) (w 0x149c28d863d086a 0xae063804903f6 0x206c37c850f13e9 0xb423784410d62)) (q (w 0x21f40b781df1b12 0x2bc460e867f09de 0x1a7c0158e671c76 0x7d40fd851b086a) (w 0x22043c585488057 0x270c481894f10ba 0x187c6b4818d132a 0x23c0d884c3029e))) (q (q (w 0x11bc080807700a2 0x113c50d83c31e8e 0x21f430384290652 0x3074350867f09f2) (w 0x38ec36c86250b5a 0x149c34f822b1cce 0x7d402481fb0a46 0x18f402f84350d02)) (q (w 0x146c063802b05ee 0xc5469b846e80a3 0xca46388fb700ce 0x7ec1158f470242) (w 0x36417b84350d02 0xdcc0158051018e 0x146c4ca8711129e 0x31c015863d00be)))) (q (q (q (w 0xc5c842432f80a2 0x1a7c3038eff0b5a 0x14401581f5086a 0x3ad41c78cae83eb) (w 0x21ec43c886b1a86 0x2b8c2a385510a9a 0x16b42fc86bd0662 0x281c40e89ed0cfa)) (q (w 0x12ba1b9c6b11036 0x281c74e83731c96 0x1a7c18a86b11036 0x3d406c81b7086a) (w 0x17c0248a1b00a2 0x149c063863d0056 0x3a721b9c1f5065e 0xca4358881b140e))) (q (q (w 0xdcc7db8af10856 0x3bc07b81f5065e 0x31c01582f700a2 0x2032015c43503f6) (w 0x14bc2a687510fb6 0x304c7898843107e 0x3d1c51088a313ba 0x8ac19483c31eb2)) (q (w 0x1a0429189a1137e 0x36944db84351f6e 0x149c28d802b1326 0x19da028caf10d16) (w 0x69413f40c780f2 0x11bc02e80bb017e 0xfec42d82e300ee 0x8ac063890103ee))))) (q (q (q (q (w 0x10d42d8851b1326 0x24d40048da5136e 0x288202ec02b0a4e 0x14449a805d14a2) (w 0x146c293802b1326 0x1924077896e80a3 0x2da436d405d8c4a 0x25bc09480bb86f6)) (q (w 0xc820fac68906ae 0x1a7c0fa80f70176 0xd5c2d885f90d16 0x149c01589a100a2) (w 0x2bc434484350a46 0xc9c688809080a3 0x25bc6cf81288123 0x240205dc68906ae))) (q (q (w 0x1fec063875114ce 0x2ec5288593129a 0x264c34f822b126a 0x268442d84c50a36) (w 0x24429185270056 0x14427484d508da 0x10d43408af10d12 0x3643bc887e8177)) (q (w 0x2884471825d0fc6 0x40c1a28573041e 0x281c4ee83c30266 0x1fec3f787b50ea2) (w 0x1b1c48080710b26 0x216c04880bb03ea 0x13a426a846d0cb2 0x1a242fc8051098a)))) (q (q (q (w 0x3edc57885b10d16 0x148c4d0869f0456 0x10d434085270056 0x10741bd8d3c80a3) (w 0x1e2430e894d0206 0x22a4733887f0a76 0x1a7c1ab896f01de 0x79c4df896d086a)) (q (w 0x332c02881dd1202 0x18b426e84d510fa 0x216c2c987ef0df2 0x148c4d084c509d2) (w 0x6dc4db851b1326 0x1b9a048c02b0a4e 0x2ee17b864d041e 0x288415d85bd0451))) (q (q (w 0x3a7429980910176 0x1fec3f78771140e 0x10d4340822b0b26 0x13140db89b7038e) (w 0x216c03885231342 0x1440ee890109d2 0x24633e802b0a4e 0x3d443f855110c1)) (q (w 0x253205dc9a101b2 0x1b6c1bd8391083a 0x21fc2ca87f113da 0x2ec71d85450abe) (w 0x21f404885ad0bf2 0x13a426e84d51996 0x148c4d0869f098a 0x77421a85270056)))))) (q (q (q (q (q (w 0x151470a409180a2 0x2ee29385231342 0x16b40fac5f91c29 0xac4d0869f086a) (w 0x2eca0fbc5230a4e 0x13e44b783291e8e 0x3d471d867f09de 0x26840fb855110fe)) (q (w 0x17e405d82f70a46 0x146c4c980910b5a 0x1a0402881e70a4e 0x8ac34f84350056) (w 0x21fc2a88e148177 0x17e405d894d0156 0x268421a869f0b5a 0x2ee293802b0a46))) (q (q (w 0x193478682cd0cbd 0xbdc0db8377022a 0xcf46ae865e83ef 0x8ac10941fb9e1a) (w 0x149c29184350d3e 0x1c9c0688e92841f 0x19f414e8d5d04ba 0x7ec188820f1446)) (q (w 0x149c015832912de 0x1b3c21a86810a46 0x7dc17b81b703ce 0x24405d867d0b52) (w 0x7ee115805103ba 0x1c644518a5b0cc9 0x7dc51081fb1e8e 0x24405d867d0b52)))) (q (q (q (w 0x10d434085230456 0x149c02881dd0d9e 0x1d4484840918056 0x3543fd84410177) (w 0x44c2a881f78b22 0x113c05d41fb9326 0x14444b780e90fbe 0x1b6427784f9183a)) (q (w 0x7dc2a28e3b1cce 0x21fc07a81130d3e 0x24d421a81e703f6 0x146c4c980510122) (w 0x149c01585231342 0x1d443fd8ad28177 0x2ec274885b16d6 0x44c02881dd1202))) (q (q (w 0x146c4c98091126a 0xac29185271342 0x38ec07a887e80a3 0x21f402885450aa2) (w 0x268405d84dd09aa 0x14629185270056 0x1a7c71d83170ded 0x1bac825853e8123)) (q (w 0xf1c77d83f48177 0x4640a982af1702 0x281c05d8be300b6 0x16443fd87ef0f6a) (w 0x1b8c2b884d510fe 0x1a2448080910a8a 0x3bfc2d688450d06 0x8ac02889cb0c0e))))) (q (q (q (q (w 0x26844df84350d3e 0x149c01589930a46 0x3b9402d40518a36 0x1ce47f580e317c6) (w 0x1a0c07185910ff6 0x15c42d681c710fe 0x10d434f86071dfe 0x149c01585231342)) (q (w 0x16c2048c54500a2 0x148c4d0843503ea 0xac04889cb0a8a 0x37ac7c840bb8a4e) (w 0x1dec0f486f90c5a 0xb7c3f7829310da 0x2c7c5168385072a 0x18f466b81710b22))) (q (q (w 0x1af40e389bf12da 0x46641d84a31996 0x332c08c826d02e1 0x1e4c43f855f0ade) (w 0x22fa0b8c5450d7a 0x5c44d041f5872e 0x14428d89930a46 0x149c01580911396)) (q (w 0xe2c0c441718176 0x71c0b88a210313 0x151404889cb0176 0x149c01585231342) (w 0x1324402409180a2 0x28f441b85930d82 0x90c74f878f0e72 0x5c612383f88177)))) (q (q (q (w 0x2a3c51e87ad0b26 0x1a459541f78f1e 0x3944ce872d0a22 0x7dc181830b0cda) (w 0x7de6f5838b08ee 0x344c18580e50f05 0x1ed43a887390fe6 0x7dc26485930ff6)) (q (w 0x2ee6f5838b0176 0x38ec7338c1d10f9 0x7de04884350d3e 0x3b446d8c63204d) (w 0xd8c5de41fb81b2 0x5bc0048c9b16aa 0x13e460e8d8918c6 0x38ec73381f70cfe))) (q (q (w 0x153405d885b03f6 0x8ac2d081890a8e 0x25b431e84350d3e 0x24428d8993137e) (w 0xe2c29185271342 0x2ee0158a2100a2 0x3641858a890f1d 0xe2c26284d503ee)) (q (w 0xac29189a11442 0x7220c4c0510a4e 0x1e1c71d846f0df2 0x2e2458980d900ce) (w 0x10d449a8113115e 0x149c048851b1326 0xac51080510716 0x90436b41c98312)))))))) (q (q (q (q (q (q (q (w 0xc0c12986690d12 0x10d434f8a8f13da 0xdac43f41fb80a2 0xfe415680bb041f) (w 0x6240e481fb0f5a 0x268451080510716 0x2ee29185270056 0x88c1fa83c30365)) (q (w 0xd43d689350d6e 0x2a3c18986f713a2 0x26dc3418e670f0e 0x181c01b85ad08c6) (w 0x1a7c51080bb1396 0x149c0158993086a 0x71c04880510a36 0x7263858f7e8313))) (q (q (w 0x104420b8169041d 0x35f20b4cf59069a 0x5a449a811305da 0x34ac0b78e3b01b2) (w 0x264c29189a10456 0x7244e581c70a36 0x144293802b0122 0xb7c0ef84351e46)) (q (w 0x34143c841698312 0x5be1a6821d12de 0x7ee16f8f991ce5 0x5d47498c1d011d) (w 0x3c1c237420f8282 0x97405082ab0ca6 0x7ec1168407041e 0xf0c451819d17fa)))) (q (q (q (w 0x5bc49a8ddd022e 0x21fc728896f1a0a 0xb7c0b486bd0f26 0x8ac10e8f2303be) (w 0x146c4c985231342 0x6240e489cb00a2 0xac34f84350122 0x43cc45141698a4e)) (q (w 0x280a0a1c1750286 0x50c0ce88a3021a 0x1d1c54786f9060e 0x332c42d88e30e92) (w 0x50e19484c509d2 0xd7c0a183fd073d 0x316c09741439202 0xf8c451810d13ba))) (q (q (w 0x2354753416f8786 0xf0c0b7893505da 0x67408b88a282df 0x50c755840f126a) (w 0x1adc3688e5112de 0x1a2c33e826d0496 0x26dc0b7860b0b5a 0x38ec06c81e911ba)) (q (w 0x272c0b489010c46 0x1a7c21a80910392 0x264c02881c70312 0xac29189a10a36) (w 0xd1449a41438a4e 0x174c1cb8219114e 0x5bc0a1887f0602 0x26dc2d6867d0d16))))) (q (q (q (q (w 0x92c46e860b01b2 0x264c31181e91c76 0x7244e581c70a36 0x1a7c21a80910312) (w 0x149c0b4890100a2 0x37ac5c841438056 0x15343ef87c70ea2 0x110408c850f0a8e)) (q (w 0x307425184d508de 0x399c0fb84ef09ee 0xd40f2802d1c76 0x5a44808143003a) (w 0x71c0c481c91396 0x26fc4b684350d3e 0xac4c985231342 0x244028851b0a4e))) (q (q (w 0x13a43908ce4806b 0x101449a8329098a 0x50e69a887e8233 0x101480d416981da) (w 0x50c079896f0232 0x3644db899302d2 0x148c4d0822b1202 0x272c6d28fb70a36)) (q (w 0x16c4305868b1dfe 0x10d401a8af11cce 0xac29380510122 0x27343f284768233) (w 0x151c2a6841f0fb2 0x32c1c580cf01a6 0x25b448081191442 0x264c29189a1137e)))) (q (q (q (w 0x36944db80510a36 0x149c0158eff1396 0x399c06c85b10bf2 0x24421a803515e2) (w 0x5a6011899c8233 0x27341d9812f08ee 0x151c2a6841f0fb2 0x32c1c580cf01a6)) (q (w 0x26fc4b68a210176 0x146c4c985231342 0x272c6d289b700a2 0x17e4293802b1dfe) (w 0x2bc473380d90b62 0x34e0488435006a 0xcf42c78e511f59 0x8ac7ac834d0952))) (q (q (w 0x3edc028802b0a4e 0x2445788e670d16 0x10d401a85b10c16 0x8e20b7c11905be) (w 0x39440798d0500ae 0xbb4453839710fe 0xb7c0b789350226 0x146c4c9805101a6)) (q (w 0x149c0158eff1396 0xd45788e6701b2 0x46410e8091086a 0xd62ee89008057) (w 0x1462ee8da5136d 0x2c1c02bc59f1841 0x13f4728856f0ae2 0x2b403d80770ba2)))))) (q (q (q (q (q (w 0xac4e384350d3e 0x264c08689d28123 0x15944d085450a36 0x133c87940ad80ce) (w 0xac4e380d921da 0x24428d899310b6 0x16d40188af081a7 0x39440698e67029e)) (q (w 0x24421a869f015a 0xc6451848108f2 0x2684056c4cf19c9 0xf0c2678dd481a7) (w 0x130c0cb89a10c3e 0x308208cc9c70a46 0x299c49a83e30172 0x133c2c987fb0ea2))) (q (q (w 0x4642be84bd1342 0x28c22780531a0a 0x14e4e380110012 0x1f401680511201) (w 0x24d2028c02b138e 0x1444b787311b76 0x133c2c987fb0ea2 0x216c033802b138e)) (q (w 0x148c4d0851b1326 0x24442d802b00a6 0x11b428d89930062 0x1e435b82b28063) (w 0xb424f896f02f2 0x399c43e8af10b5a 0x394421a869f1c76 0xc601580310ec6)))) (q (q (q (w 0xc406c852301a5 0xac4e3809110b6 0x1774682403180ce 0x272a028c9c70022) (w 0x25342a285710196 0x3cc028896e80a7 0x26840298e511cce 0x26dc01584350a46)) (q (w 0x15c458340518b3e 0x8746828e510ade 0x16b4016827903d2 0x10d434f805115e2) (w 0x374426f40518056 0xac21a869f108a 0x14e2cf89b7006a 0xbec2b78571160e))) (q (q (w 0x271c21a869f1ca2 0x24602880f50056 0x15c4583868b00a5 0x271c21a869f0ade) (w 0x14e02880f50056 0x15468285cf1841 0x38ec25c86a10cfe 0x119c04880531cce)) (q (w 0x3d44e384350456 0xfca028c02b00a2 0x19c28d8993021a 0xac4e384cf1146) (w 0x6a44d081a510b6 0xc60288031033a 0x213c4e580371841 0x38c03381350e92))))) (q (q (q (q (w 0x14405685d080a3 0xc443f80e300ce 0x2c72028c02b138e 0x4a449a837b0226) (w 0x77402e82c11a0a 0x24042e8807900fa 0x19c01589c70d3e 0x2d40ab8d1880a7)) (q (w 0x1d0451e88e300bb 0x1ebc3d887b31042 0x3462048c4cf057a 0x133c0ac815509a6) (w 0x56c3a080b4815b 0x2b409a81450e9a 0xaf42678091049a 0x2b60db8c208123))) (q (q (w 0x2e610e86cd06c2 0x1f9c09a84711c7d 0x1ebc3d98821147a 0x30c05c837b185a) (w 0x216c03d807712de 0x25b44a680530122 0xc443f8067137e 0x14e028802b138e)) (q (w 0x1de27c825b1c75 0x216c26782bf00b9 0x1d0403b84fd00f6 0x38fc01e84710e9a) (w 0x271c03389bf12da 0x36c06c80510056 0xc6018887f01c2 0x6dc4e58e47136d)))) (q (q (q (w 0x4cc08989350aea 0x1fec3f78751140e 0xac4e380d90062 0xc6029805100ce) (w 0x24d42ee8ee7136d 0x19c01881350e8e 0x271c056802b138e 0x1582018c0510056)) (q (w 0x7741a9896f01de 0xc402780c700fa 0x1a7c115805100a6 0x146c4c94031886a) (w 0xcea018c03100a3 0x43b2029c377022a 0x2b44e340318062 0x8ac33b89010056))) (q (q (w 0x36c71f405d8062 0x1d1c3f789fb0fce 0x26dc2cf85c680ef 0x38ec24d86b280f7) (w 0xac27c86cd01de 0x21fc77380768123 0x11546a58b070b56 0x16b4048896f007a)) (q (w 0x10d434f859f0d42 0x17449a89bf12da 0xc411586771202 0x2404610802b138e) (w 0x271c018822b0cee 0x17687680510056 0x1f7c1bd8f2b1201 0x1bd46b5831d03ba))))))) (q (q (q (q (q (q (w 0x1a7c34684ef0a0a 0x38ec06c89e480ef 0xac4e3811300ee 0x146c4c9805d129a) (w 0x21fc16589ca80ef 0x3d42fc89010de6 0x16b438e81dd062e 0x19ec33e8fb71c76)) (q (w 0x24d417b8fbd1562 0x24030806300ee 0x10d434f822b0022 0x1744a6802b138e) (w 0x18622085231342 0x18e473384f90971 0x10d411580610c8e 0x124c58440618056))) (q (q (w 0xac21a88450d2e 0x1de0a6893480c7 0xaf481789b7036e 0x10d423780631202) (w 0x2534018802b138e 0x18428d899300ba 0xc741bd8b2c80c3 0x151403b869f05ee)) (q (w 0x1744a682bd00c2 0x148c4d0802b138e 0x17602880610a12 0x211434b849b1611) (w 0x10d4030805d1202 0xc8202ec0310056 0x18e6e880618a12 0x1bb403040778936)))) (q (q (q (w 0x2bc4345807700c3 0x10d434f81dd108a 0x18403140778056 0x18624d802b0d3e) (w 0x192c14a87690401 0x17746208a670452 0x1dc43a188110166 0x1c415f81450ea2)) (q (w 0x165442d87fb0fea 0x113c23784c509ae 0x24d2031c96d007a 0x1d4405c8a67022a) (w 0x135c2ca885b0ff6 0x24042a2805d098a 0x271c29189a100ee 0x113461040918056))) (q (q (w 0x18c25c809108de 0x1b8c2b8899310fe 0xc442d4861b0a36 0x8ac03081c703c6) (w 0xc401589c7086a 0x148c4d0854500ba 0x126c2fc80771202 0x1a2c1868af080c3)) (q (w 0x18402b85ac80c7 0x271c21a869f00c6 0x1dc480805d0056 0x25341a9803480af) (w 0x1d443d987fb08be 0x27ec7d382550e9e 0x26fc4b689350226 0x1841a4803480c3))))) (q (q (q (q (w 0xc5443f8da5136e 0x264c02e80d901ea 0x17601589c70a36 0x24040158c21138d) (w 0x352c25a887c80c3 0x12e422a8ea308de 0xac21a869f0456 0x2bc2031c4f90cfe)) (q (w 0x399c031806103ba 0xc421a805d1c76 0x256a02bd0ed00ae 0x203202ec7e508e2) (w 0x340c03d4063a0ce 0x271c21a869f0a8a 0x1de4e590ed0056 0x212a03dce151395))) (q (q (w 0x4345af853d00d6 0x2b602e88828123 0x1f7c37c87510fde 0x38ec48084ef0a1e) (w 0x394427e80f3087a 0x115403d855110fe 0x16b46a585f90882 0x10d434f859f160e)) (q (w 0x271c01889bf12da 0x264c02b89cb0056 0x1ee87680770a36 0x1c5c2c4406180c2) (w 0x229c4f5837b0786 0x13f440989350226 0x21fc4a68e5101e6 0x2a3c4f6884f0be2)))) (q (q (q (w 0x15c4e5802b0b1a 0x18428d899321da 0x1dc21a8e6701b2 0x4bc0b488828167) (w 0x2cc3a487f1026a 0x271c4e589bf12da 0x43b428d89930056 0x71c5788e6701b2)) (q (w 0x292205cc077086a 0x2c2423c849308ba 0x3e1485a40c38056 0xd3406185ad1f6a) (w 0xc421a869f07c6 0x30e030807b0a36 0x3e1441e8e9d0365 0x16b46d38fb50166))) (q (q (w 0x1844e584350d3e 0x394401d896e8167 0x3504185887f01b2 0x30c4a6838b04fa) (w 0x26fc4b6802b138e 0x1dc4e590ed00ae 0x2cc2fc80b900c2 0x2d1c6848b488187)) (q (w 0xc0c07286690e56 0x25341c5827d0616 0x17e4061803d1026 0x271c4df896d0166) (w 0x43b46f580610056 0x146c4c989cb0172 0x39413d406180ae 0x37ac58988a70f1e)))))) (q (q (q (q (q (w 0x28f454182a08167 0xa2c3b340c38e9e 0x1e3c502832b060e 0xe141ca80c30f32) (w 0x44c1768deb0166 0x1e5406c83688167 0x7f4277832b1c76 0xbb408980b3173a)) (q (w 0x271c05c8061126a 0x272c4df896d0056 0x1ec4db90ed00ae 0x18603b851b1326) (w 0x244079803b1201 0xf4000844712de 0x359c4db89bf12da 0x272c03088a3021a))) (q (q (w 0x1ec876802b138e 0x1dc728851b1326 0x14f4010884a8003 0x860868b5f13ca) (w 0x15342fe8b831b8d 0x2c9c31680c28077 0x472a80d480ef 0x1ec4db89cb088e)) (q (w 0x43b403088a3021a 0x2922000c51b1326 0x110407290f3098a 0x1f1c0008021162a) (w 0x25b403b88350076 0x359c02b8031137e 0x184451810d1f4e 0x264c01589c71396)))) (q (q (q (w 0x1ec4db90ed0a36 0x146c4c9805706f2 0x8607289e48003 0x1be42888667145d) (w 0x292426285930fde 0x43b401880210882 0xdc4db802b138e 0x3e7a010c00100ae)) (q (w 0x228c7b988130e3a 0x40c089810d126a 0x1634015822b0042 0x15c4728896f21da) (w 0x1bca010c01d0002 0x2bbc841887d10ce 0x3d2405083e9089e 0x8ac38e8f091f3e))) (q (q (w 0x1634018802b0d3e 0x824000857121da 0x43449a88a3069a 0xee28681030226) (w 0x11043fd81bb1491 0xec54189e50ea2 0x15c07280310042 0x15c4728896f21da)) (q (w 0x271c01a801d0002 0x15c01b89b70056 0x1df404d40218002 0x11044b1850e8077) (w 0x1fec2c984c51492 0x1d1c3a886f9140e 0xac4e390ed0062 0x402b8037136e))))) (q (q (q (q (w 0xb741f18ba880c3 0xdec1c4894d069a 0x1d5c09e8b2280ef 0x1d6451e815d0136) (w 0xc2c3c3878f140e 0x7c036885b00ee 0x4d445189350046 0x25b40308f3f0eee)) (q (w 0xd40728003137e 0xdc4db802110fe 0x271c02b90ed0002 0x352001c0510056) (w 0xc4524401f8882 0x146c4c98545003e 0x188419c401fa1da 0x1fbc010c6f9140e))) (q (q (w 0x151400f84c50b2a 0x26dc01589c721da 0x15c28d8993006e 0x843a3401f8002) (w 0xac4e38035825e 0x146c4c98037136e 0x146081800100ae 0x39a44208e5d0aad)) (q (w 0x144469787ef164e 0x1867d3862110c6 0x3640718e3b09de 0x25b4081801f00a2) (w 0x271c87686cf137e 0x15c01b89b70056 0x7e28d89930002 0x24d41258bfb10b5)))) (q (q (q (w 0x1c741898f9f0ede 0x271c876858d0456 0x264c01b89b70056 0x1fbc00f80570a36) (w 0x1460008571129a 0x144451810d02f9 0x271c87689bf12da 0x401b89b70056)) (q (w 0x15c4a6851b1326 0x93408888cc80a3 0xe240978135185a 0x2534028887f01c6) (w 0x264c001805712da 0x1eac01589c70a36 0x267409740518e8e 0x26fc4b680e30136))) (q (q (w 0x146c4c9800300ae 0x1d1c01589c721da 0x1dfc45140778fde 0x18427e810d0132) (w 0x14b427884651796 0x131c2459075034a 0x16443b7859310b6 0x21fc2b88e51076a)) (q (w 0x25b43f7805100ee 0x43b43678031137e 0xdc4db802b138e 0x146c4c9800100ae) (w 0x2940dc4051803e 0x6740cb893508ca 0xf0c0898613081a 0x218c76c88a30d76))))))))) (q (q (q (q (q (q (q (q (w 0x188472f8b230e02 0x271c34f8571076a 0x57a03bca070df2 0x1f1c325854f0922) (w 0x31a44e6875b1022 0x199c09e87fb0fea 0x2c8c04d88191716 0x1e943a986211cba)) (q (w 0x26743958007162a 0x4440838113021a 0x841f889bf12da 0x8ac03b887f01c6) (w 0xac4e390ed0006 0x402b8037136e 0x1be400f851b1326 0x271a003c051140e))) (q (q (w 0xdc4db802b0042 0x14428d89930002 0x36c43d9401f80ae 0x1de31082271cba) (w 0x444083899d0e56 0x281c003894d003e 0xc4df896d00a2 0x26dc01589c721da)) (q (w 0x15c28d8993006e 0x1dc4a640078002 0x281c01589c7137e 0xc062872b0e5a) (w 0x26dc37c862d12da 0x264c0008057006e 0x13b200fd0ed0a36 0x2404259834d0cc2)))) (q (q (q (w 0xa0c60f85dd08de 0x143c1ed89350882 0x199c36283c30226 0x397c591870110c6) (w 0x16342c181010c42 0x281c37c89c71326 0x2c543d1801f07e2 0x8ac37c862d018a)) (q (w 0xc018896d086a 0xdc4db802b21da 0x146c4c9800100ae 0x14b42324003800e) (w 0xac0a890750aae 0x3e471d401f8d9e 0x44004801f10fa 0x29242a28093096e))) (q (q (w 0x216c26284c70b06 0x1644734876f0b26 0xdc00380030fde 0x1634000851b1326) (w 0x26fc018805721da 0xe01589c712da 0x123c4768d1d20a9 0x2b5c40e89ed15c6)) (q (w 0x1ac440d8a070d7a 0x2651b8644800f 0x15dc0e380bb0b99 0xdec1c583ab0996) (w 0x143c27888f1000e 0x2431085bb11fe 0x206c37c86af07e2 0x1e32286b10b72))))) (q (q (q (q (w 0xfd440e89ed0429 0x2635888270f6a 0x1e9c288811307b5 0x46513880f09e2) (w 0x151c5398b5d144d 0x23ac2c8800718fe 0x23b447d8ecb009e 0x206c5038d430a66)) (q (w 0x28f440e89ed1066 0x148c47a86b1104a 0x289a00fc6450d7a 0x223c2c988f9066a) (w 0x14cc47688fb000e 0x20cc40d8a071a86 0x209451e881d13da 0x1e32286bd0d62))) (q (q (w 0x23aa018c8030609 0x143c2788007009e 0x1ac440d86f9003e 0xc82003c52311ea) (w 0x322441c401f83c6 0x28ec2a6854704ca 0xe2c5708d1b1ef6 0x281c41387b50d7a)) (q (w 0x1ac44128a3d1036 0x1462a38590809f 0x2402003c007075d 0xb5a003c0070a4e) (w 0x984589407786fa 0x2c6c0258a0480f7 0x24605180648097 0xfe2003c00711e1)))) (q (q (q (w 0x179c13a40938162 0x26e2b38a908133 0x148c559851f0875 0x2962ec87248147) (w 0x27a45038fa91635 0x1cac0b540b387aa 0x189c25640b9905e 0x2ee50386f91dc2)) (q (w 0x1bc2061c68f000d 0x181c38185af0d06 0x3940378a7a818f 0x28c19189268197) (w 0x13f408d8bb081a7 0x25d206dc5cb0806 0x2d2c4c9858d0092 0x60c6338c8e8093))) (q (q (w 0x1443e184770012 0x209c3da86bd1792 0x209451e881b140e 0x8fc00340098d62) (w 0x3e6159831881c3 0x1bf2080c1dd000d 0xc4d641158e16 0x4a62f189a48233)) (q (w 0x1a09ec23b000d 0xad43be414595a2 0x121c1fa83f9078e 0xa1c0da414f855e) (w 0x1ed439c83f50912 0x392451d88270082 0x38c1c486b118e2 0x3e6c044884682ab)))))) (q (q (q (q (q (w 0x5ec7a38bfb026e 0x22627588e1012e 0x25e09f80eb02e5 0x26a09fc5dd1135) (w 0xa4492409b8e12 0x15c41a34157924e 0x56e46290c682b3 0x10920aec22b0849)) (q (w 0x1474470415f82b6 0x1fa43e7842502be 0x321c0288cb882bf 0x3b9c04188b082d3) (w 0x179400386b11036 0x57c0b0896f218e 0x309a041c4250f9a 0x574041415f86b2))) (q (q (w 0x311c61540838f9e 0x149c470415d8106 0x56c4b741619516 0x574468800b02df) (w 0x20c62381610a1a 0x5ba0aec7e10f9e 0x14340418c470a42 0x322c3fc41618fc2)) (q (w 0x2a2c470800b1cda 0x22d40ae81610fd2 0x56a0aec7e109fa 0x311c0af896f0052) (w 0x23043f0815d0106 0x20c623909a82b7 0x2bc470415f800e 0x1f840ad8a4302be)))) (q (q (q (w 0x146c3f4415b82ba 0xa4293883a82bb 0x56c23d847f090a 0x142a0aec15d0fc2) (w 0x1a6c06c80e30e0a 0x12140ae8e0482bf 0x56e0ad847f08f6 0xdd2074c01901d1)) (q (w 0x48c3ae415d8b32 0x5be138872482c3 0x6fa0bac1c319a1 0x9640a3417b8996) (w 0x5f60d08bfc828f 0xd520c1c4d905b1 0x1c0c3b2418989c6 0x6ce2f48604832f))) (q (q (w 0x24720dac5eb144d 0xe2c06741b98796 0x6ee1f38ca6819f 0xd720dfc6bd1ef5) (w 0x110c05d41c3899e 0x72613289228177 0x1a0eec4070761 0xb4c00341e585a2)) (q (w 0x7ee16a800683ef 0x1a0ebc1d7000d 0xb1400341d583aa 0x80616e800683fb) (w 0x1a107c2df000d 0xd64003421386a2 0x89e1a68006842b 0x1a114c353000d))))) (q (q (q (q (w 0xb24003422b85c2 0x8fe16380068477 0x1a03fc07f000d 0x76c003407980f2) (w 0x9061a4800683b7 0x1a101c203000d 0x81c0034205840a 0x8361068006840f)) (q (w 0x1a105c20b000d 0x77c00341d983b2 0x1f603e800683bf 0x1a116c22d000d) (w 0x82400342338466 0x7ce0f980068413 0x1a11bc237000d 0x8f40034235846a))) (q (q (w 0x1e11c8006847b 0x7aa10cc21d0431 0x8740f441eb843a 0x8e610e836083d3) (w 0xd7a121c21d06c5 0x414002421d843a 0x9361c5841e800b 0xbd2129cc7b0789)) (q (w 0x2c0452a825984c6 0x15ca12dc3cb0216 0x4042d9426186ee 0x82c2e7426589b2) (w 0x9ee34f85b284db 0x1f3213ec52712dd 0x9fe27e85e50056 0x1f3a136c6ab04d9)))) (q (q (q (w 0x89c19d428784fe 0xa761f182958416 0x103c150c2031709 0x48c1f18acd0676) (w 0x13a155c325044e 0xd6a15dc6b1103e 0x280c0e742c19cee 0x1e8439187730222)) (q (w 0x1be4072818507b6 0x281c4ee8d430d7a 0xb1e0d180a8858b 0x3a7c13f82c514c2) (w 0x27746a188270e72 0x27b41b3881b140e 0x148c3fe86b1103a 0x1f240ad83c10fd2))) (q (q (w 0x169457142c58836 0x1fb4113840f06f6 0x9ec3e681d1030a 0x10ac04184fd041e) (w 0x206c50389dd0786 0x27b41b38891033a 0xf043f486b1103a 0x56c204801b0f92)) (q (w 0x9fc0e385230ffa 0x2ba00dc7d5058a 0x1f5400d896f1486 0x149c15d896e8037) (w 0x56c3e4841b0036 0x6e3e785230ffa 0x1fa213dc27d0f9d 0x9f613d83c11cc6))))))) (q (q (q (q (q (q (w 0x904136817b084d 0x1fe413e87ed00be 0x10ac521827f0bae 0x9ec00d815b0d9e) (w 0x12ac008415b8f9e 0x14cc74c883318fa 0x1af45288ddd1a86 0x56c3e6417b9cae)) (q (w 0x56c143826482b7 0x9ec041842b0036 0x8ac0d38c0e8037 0x8c183415b810a) (w 0x1a098c0e50262 0x39041e041a78416 0x512016c02d0466 0x75c7ac4233844e))) (q (q (w 0x996113813d1c22 0x3fca13dc4cb0641 0x55463888270046 0x8e07183890d62) (w 0x10420aac4610a31 0x8ec12e427d8452 0xe2c3dc427f83f6 0x89c19e42879396)) (q (w 0x3e607a80f8858b 0x44c6b585c114a5 0xa40b742c98cd6 0x28e2165c50d006e) (w 0xcec1a083c30d16 0x1aac105873f0206 0x1612166ca070df2 0x1b82168c455041a)))) (q (q (q (w 0x992169c59f03be 0x7f40f7825d05fa 0x82c11e813d03ca 0xd04397823c84cb) (w 0x80c12e42d58676 0xb76080862a85b3 0x8f216fc1e50479 0xe1416b42e18416)) (q (w 0xc0624781b285af 0x4f2181c20b1a61 0xb56104807905aa 0xc3619e8ad5046d) (w 0xc461e686291499 0x42ec2ed802b133d 0x75c00343159332 0x1e4104823283af))) (q (q (w 0x9740ea80e0862f 0x331a190c20500aa 0xc8c49243298056 0x7a2051c93d0146) (w 0xc8411b43238072 0x54007801a8643 0x7dc140400f8032 0x16ba00ac1d9010e)) (q (w 0x6634c861503b2 0x9ce139827901c1 0x1bba13cc1d509e9 0x4961208209024a) (w 0x29bc12083b904f1 0xc94490825a84f3 0x27604e800e84b7 0x52140c15d0631))))) (q (q (q (q (w 0x176c4c840158c2a 0xcdc56a82348657 0xcd61008fa0865f 0x1fc19a82a10479) (w 0x2eba150c2270402 0xcd60d4841703fa 0x66c04381f70181 0x13641db801e83ef)) (q (w 0xcde27f86dc803f 0xcda19cc2f916d9 0x153462943378566 0x26640db8996868b) (w 0x1b521a3c5df0bca 0x3182135cad704d6 0x1d2c5c04349870a 0xad41c78a3a869b))) (q (q (w 0x7260e486d686a3 0x20921a9c55d001d 0x4c00d4355875a 0x382006c017001a) (w 0x247a009c07d03be 0x5e49088690046 0x200a0efcb5714a5 0x4d409980dd0212)) (q (w 0x376404e80be8213 0xd66115809d8336 0x376404e84db001d 0x764070409d8456) (w 0xd761018c1e86b7 0xc3e5db830f14e5 0x41921afc2930151 0x1ccc1e5821f0096)))) (q (q (q (w 0xbf416c421f8f36 0xb6619f833b04be 0xd863da87391d91 0x216a04ec19b0139) (w 0xd6666585d106b2 0x86e658850d0435 0x26dc08cc5d50231 0xf0c16c8ebe86c7)) (q (w 0xbf419f42d9801a 0xda60068f4704ba 0x181c6f89053001d 0x36d41918b3a86d7) (w 0x1c0c3038d270d06 0x561de80148647 0xda21b9c51f12ed 0x42d419d80190406))) (q (q (w 0x2de11f80b686eb 0x32a2094c5dd0251 0x105211fc1fd044e 0x27721c7c19d07ca) (w 0x281c3eb85330276 0x1af43f887ef13da 0xaae0ce82aa8277 0xe7e0068227167d)) (q (w 0x345df81e51eb1 0xeb61b189828757 0x48c0f281fd06d1 0xaae11386ad0556) (w 0x89c19d835d0821 0x3d647aa435d801a 0x1fc1198dd30406 0x34113820f09d2)))))) (q (q (q (q (q (w 0x272a1d8c1ad075f 0x157c00743b39a6a 0x1f40eb43b78ade 0xe141ca8b8083af) (w 0x976006825c8773 0x2d421e0c00d1431 0x341d443c5801a 0xf6e00685308753)) (q (w 0x2e121eec00d1209 0x3460b43e7801a 0xfee0068c1e87e7 0x31da1fec00d0a7d) (w 0x342c54405801a 0x105e0068cde8817 0x112a20dc00d17a1 0x346ad441f801a))) (q (q (w 0x109e006866e884b 0x3d1a214c00d1eb1 0x347f6442b801a 0x112e0068fd0887b) (w 0x41ca226c00d09cd 0x3483e4455801a 0x11760068f5c88af 0x1a8a22fc00d17f5)) (q (w 0x345874463801a 0x119e006864288cb 0x1a92236c00d1139 0x341bb447b801a) (w 0x11fe0068ad486ef 0x3ef21b8c00d06e1 0x3477a4481801a 0x4560068114890b)))) (q (q (q (w 0x9a2243c00d1b85 0x340ee4269801a 0xefe00683be83bb 0x14a244c00d0fed) (w 0x341304053801a 0xcd6006833484c3 0xcba150c00d0541 0x34132432f801a)) (q (w 0x9fe006827e84cb 0xc32190c00d0641 0xac4e2400d801a 0x104e1e08412861b) (w 0x2dc1d48ded04b9 0x6740f28412816f 0x10ac1ba4413878a 0xeac19a44918246))) (q (q (w 0x202c07043358352 0x39404f43ab846e 0xdec62e8149105a 0x1af454083c3082a) (w 0x28320a4c5fb0226 0xeb20ccc3970332 0x264c249c9cb006e 0x1dbc2e844958436)) (q (w 0x89c16682650fde 0x86c4c989830006 0x216c10081488937 0x4ec451876f033a) (w 0x16e424d89350b2e 0x21fc00189ad075a 0x15342a887171306 0x26fc4b6858d0a8e))))) (q (q (q (q (w 0x271c367821b1326 0x1b3c00089828007 0x19c081812c8277 0x1aac3a882650682) (w 0x24d441b82270416 0x6640a58c5d05d6 0x17ec35e80e3072e 0x278411b4149935a)) (q (w 0x10a41ff8bb101a2 0x1e4708834107c6 0x99403e8d0505fe 0x89c10583350d56) (w 0x17ca0a5c1a90436 0x271c24a894d0006 0x301c00985f48007 0x3abc80f83e103fa))) (q (q (w 0x666355820b0b3e 0x1254001813b1869 0x82c5d14003938e 0x373c49a83630277) (w 0x317441b882d0f36 0x1b3c00089ad0bc6 0x260c10d89930716 0xe4e38003092a)) (q (w 0x86c4c98493138d 0x86c77389928353 0x52c24d89a0866b 0x52443f8335126a) (w 0x44d687d3105a 0x26b42f186bd0d9e 0xc4c186cf0002 0x25344db81a9138e)))) (q (q (q (w 0x27746a180a88293 0x52e37c8a0720ce 0x271c0a481191305 0x26b42f1813a8233) (w 0x1b3c10d89930002 0x373c49a8983075a 0x2b8441b882d0f36 0xc0d481190716)) (q (w 0x64e3821b1326 0x26a2001c24d025d 0x59c68641198712 0x83c02d835c8293) (w 0x6741f3840e82cf 0x51e0a3825c8353 0x105c0a081930375 0x64e0ce83e305c6))) (q (q (w 0x1d1c5478c790309 0xbb407189fb0e92 0x6ee10d8993126a 0x27cc1ca8f0114e5) (w 0x44c453812f1ace 0x37741e883d50d7a 0x1e64593862c849b 0x73c3bd8d0d0e56)) (q (w 0x3740c2882d0f0e 0xf5435e82ed01ca 0x9340c2cddd07a2 0x86c4c989bf12da) (w 0xac4d689b7126a 0x21fc000846d1396 0x253401589ad0376 0x260c01589c50002)))))))) (q (q (q (q (q (w 0x6ee2f989b70002 0x93219ac4e918c5 0xac4d689bf12da 0x86c4c980011306) (w 0x41141f3424d926a 0xd642e884e90e76 0x3743958f3b10b6 0x73c3bd824d01b2)) (q (w 0x20b43a387870262 0x37741ea83d11dce 0xbb44df896d0d7a 0x67400089830226) (w 0x272c49a81f510fe 0x93610d8993006e 0x216c1bd82e3081d 0x1d1c3c38b6b1606))) (q (q (w 0x8746ee8ee70786 0xac0ce89ad049a 0xbb40fa898310fe 0x272c00089350226) (w 0x17cc10d8993006e 0x8ca0ddc94d0376 0x3e140fac20300fa 0x25341f1816707f6)) (q (w 0x59c24e89ca82cf 0x83c1f1841106f6 0x59e43f894d044e 0x21fc0b3870b0765) (w 0x59e0dd894d0002 0x1cc40d481f50035 0x89c10783e302ce 0x6ec4a68001062e)))) (q (q (q (w 0xcd442d41679306 0x26dc186800083eb 0x3e120b3c98302ce 0x89c14a82e100fa) (w 0xba126c3e3041e 0x3a4c7c28d891a22 0x105420b81930282 0x1aac1f1848703ba)) (q (w 0x132017c02b033a 0x19b437c8a070296 0x2bdc3a38385072a 0x1c40e688e314f6) (w 0x972026c6bd13e6 0x197c3178631208e 0x5e466581411d72 0x736015873b02e6))) (q (q (w 0x18c410889f903d9 0x5b20eec40707ce 0x28b42518385072a 0x15141db8cd7185e) (w 0x26fc02680d9039a 0x6742dc83250c7a 0x77401589ad049a 0x1af43c9887f005e)) (q (w 0x86c4c980371396 0x44a681bb02ce 0x1e4c43f873103ea 0x272c00081bb0d7a) (w 0x86c4c98167006e 0x40c0389058809b 0x216c0a08e930b92 0xb8c20b86550326))))) (q (w 0xf8c01781dd009a 0x1af43c9887f0d56 0x86c4c980371396 0x25340dd8167049a) (w 0xbe2f989830002 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,136355548954677),(1,20771337624602265345131657250776203284),(2,262474118076970830992393961491),(3,792724804889280552),(4,309521583738535046932978999313),(5,2040039),(6,609123627862609962203474067496),(7,14631420108),(8,2341909111457530662967655268711712767669454790845721329694),(9,1031425481549848616),(10,9335083920729994043432),(11,58035154658973100099944501),(12,1139536614974136360),(13,9798992004),(15,8449410521610939695156),(16,1860048775423909910),(17,4464589483686458990621),(18,7708078258234935679737127974010886),(19,1261049681736171526),(20,139102516093015),(21,16175112405),(22,64986515060305552884154408),(23,1116980126815879221),(24,3925350400431674829831746381600431594044276742),(26,508963388580347924),(27,139103723774005),(29,7139687986974379670578996768505885),(35,436884902009806879),(36,1085493419378917462),(37,1396149973036736519),(39,940872213253341466814000406581),(40,193522435891291),(41,8449478081103512387636),(43,1117018615964434484),(44,1139516820878729328),(45,1157564208629350464),(46,15090697708023262388265),(47,869295341517537332),(48,20605326109425830416182819005244080150),(49,103373488231170262975479839),(57,47833118335029),(58,56630687637511),(59,1387144423317872660),(60,9195020328),(61,11363464595622852960301),(62,9195003944),(63,9731907624),(65,108311694327940),(68,2765620474207778852181455869713069750225002616),(69,1013416031312355440),(70,16107708528),(72,62569216823395208158838919),(73,11806281034482084618249),(75,66497856775239681491230772),(76,131949516029993),(77,1139543211977056444),(78,72845824128356207287140392),(79,15237470019878528548868),(81,139103322144832),(82,116556286435369),(83,309518561313305554164122075180),(84,262462633466165444101101944862),(85,959372835784204340),(86,58491711198744486762382038505127059497),(87,16711688304),(89,1860053720004730927),(91,42040324337338665733491438299640823848),(92,6491064351629503831385582300446726),(93,1860055372493676623),(94,9335137989766461972532),(97,1031427681042202664),(98,22951944211),(99,76473745668184818255888548),(101,270245117452124165),(102,36573695784006179711418397),(103,15385147566805177770004),(105,1139534415145738326),(106,436899747228860438),(107,16913473660),(109,616566683009358502742448963636),(111,7896165820435117408342),(112,828759099466383400),(115,11363649242107862032389),(116,119860929085644),(117,86321663205428),(119,117107988783156),(120,86321663090740),(122,117108525670452),(123,117107988668468),(124,7859182271294428389428),(126,16644841592),(127,8523224525002106986646),(128,125905154768936),(132,58491711151697928975877739244891136008),(138,9335137974922450829364),(139,5838921759),(140,391848905266143254),(142,968361341596360756),(146,968374534258720808),(147,1139536064412590180),(148,126459138940969),(149,1026926276277755968),(152,11364455386441161293829),(155,855785096552194183),(157,1860113651978657832),(158,828753601908244520),(159,1035914783297445918),(161,9150287690829337993269),(162,8892199939422297325608),(163,8080543199629858406557),(164,2556434542849311841009176983581035989935216990028468420612),(165,8376944683357853149216383676366892),(166,47833118335024),(167,15090877862453650563113),(169,982999349021063519966001963037),(170,9076798001593970106518),(171,1139528365683712054),(172,139103053660317),(173,72846082373759442292351016),(174,81922609283100),(175,76472417349469880168390677),(176,824246153117728854),(177,1080989267780378688),(178,1085494518219399334),(180,520009945222611798336601833894708668383276),(181,14906410421716555046953),(183,1139537163924963430),(184,435580041000900493733114465780997118459962),(186,1139543212245393596),(189,4259959620610037554637397453995076409841172535),(190,1085473623739867271),(191,262463237744553761983627837444),(193,8449478081654073696308),(194,2535563674877837189425027269066773),(195,563009331411722288),(196,8892253987565024190600),(198,60479649841214),(199,25301065790),(200,11363685274753373151252),(202,67102393593621030745907342),(203,9335174030110769053884),(204,72544072604070234184671272),(209,14020912673427523215380),(211,8523220017553651859496),(212,58337681387912967446847645),(213,68723839320117),(217,33853944789819433645621292),(218,277332120254960645426268094510),(219,127008962437172),(220,391848905736118294),(222,12839492372788973019164),(223,14094753692918695297071),(224,1040455773166428295),(225,508960088569380881),(226,562985691240636438),(228,34712057849259261828109794213942641811667414368305),(230,23021416408436926391798086854981046679879204110456),(231,114859316620756203868667949),(233,7139715221655244070559828821950492),(234,95118829191208),(235,792728653314170920),(236,125905692565544),(237,90718635196456),(239,119997324875345461044887556),(240,14094960856855441358926),(241,125905692565556),(242,106114751766568),(243,125905155432500),(244,774709854475821097),(245,1026915284114505769),(246,8523265057949247488175),(247,1026915284114505781),(249,136901613223976),(250,614091103760150470365717397520),(251,62870525909568882736169000),(252,1396146124611772423),(253,132503030833192),(254,106114751782952),(255,262463238002875734110222065670),(256,106114751537192),(257,100617059360808),(258,96218475716648),(259,127005338427432),(260,100616522227752),(261,127005875298344),(262,127004801294376),(263,132504104607784),(265,136901614297128),(266,136902151184424),(267,563012082741321788),(268,1035923583015108649),(269,1761400),(270,1116994424627699753),(271,8782545821619176142285521360666628),(272,1035951067181654112),(273,1022613432602728661172758437953),(275,106115288719400),(276,106115287646248),(277,132503030603816),(278,101716034101288),(279,136897251639360),(280,1153060607123234868),(281,8892199938872541511720),(282,6789194543930004275240),(283,828759099600830504),(284,1116998273120780329),(285,132503030849576),(286,828759099600601128),(287,9445602263833748299816),(288,101717106917416),(289,1116998273119723561),(291,18611342099260499994968268333807779889),(292,307041168527758110209454997532),(296,1441249191900184631),(297,7748189980808468422731089551130654),(298,436899197472710678),(299,9003002017000365596820),(300,2454434025279855001543575337312278),(301,11806461201007503663135),(302,12483674284),(304,9076829514694921470004),(306,571997214042835696264117919784),(308,72845898068465885511917716),(309,14020088513051010760749),(310,1040455772025577512),(312,1139537163924217958),(313,1067454278367510568),(314,16107044928),(316,1139511322648936488),(317,7859159749997756579892),(318,77378373754336014173110312),(319,132503634845736),(320,6936804524215174070300),(322,544971292731105302),(323,76171476932416914128805908),(326,128462463042699176935047215),(327,122113314206249757130063927),(328,175926222970928),(330,8523265061247782141992),(331,1139542655241158743),(334,8523265057397880832040),(336,7121298996996938539048),(337,7121271975399778410631),(340,27716984879),(341,7932969247039175237672),(343,175926222905385),(345,106115556941876),(348,136902151184436),(349,37783396452457890665996341),(352,122113314260292952658509841),(354,74356059205296692592427048),(355,4237560836368202521111438690759610017010401300),(356,103374595022301687643037749),(357,1139477233024032821),(358,15238051037565363609640),(359,40047537162667575893057693577821429896),(360,130857386958888),(361,1040457422299242536),(362,9076626847211916943400),(363,1387177408666705940),(364,8194702601991943144572082205483048),(365,8892109854234201129096),(366,8449437548705657290792),(367,7121271969902220083240),(368,8523224525002375233576),(370,1139533865389334624),(371,8523251546600273862791),(372,96724396164722114959745046),(377,562985691509088278),(378,299613528476544799992709480470),(379,12282388532),(380,12550823988),(381,12013690932),(384,33853944789828779494457388),(385,1040457421293019176),(390,9150670545176176156713),(391,63472786989190571809985776680819851295),(392,1720443784045010991),(393,56630687834167),(394,1035951073892704352),(395,1085473625350397992),(396,846777896022474804),(397,9002857885867223318580),(398,9002857885867223187508),(399,9002839868169239298100),(400,56221839806623085169639464),(401,626472924403035518565576253481),(403,990909030103818292),(404,9298244507117942702201),(405,1080981566434107478),(406,1396182408629723183),(407,472950223541218124266982146088),(408,68727597793372),(409,8855464082210779242548),(411,594280436981427430575810945076),(412,74357940935341591244529716),(413,855785096552431766),(417,495449291499429943),(418,1585335795895246925),(419,8264965570280584282153),(420,1711436584052023349),(421,136901614297140),(422,46525129951315659268101831809673789444),(424,563016478237237289),(425,1139532216055480524),(426,207266331238429),(427,527425932572828993108897931316),(428,614091105309676972555574247440),(429,8449437544859045003304),(431,274854727617041208801543684126),(432,1950094376336465940),(435,4612231012262926278687),(436,74355727132373220223869078),(437,626471413245770012428447744157),(438,9298122889581065871412),(439,9002857885867223064628),(440,105015240130715),(441,14430142560),(442,5132058765441214788802382247673896),(443,1031430430359216180),(444,5838905363),(455,77378373745322217782370461),(461,1585335794821365789),(462,19949194611137382822494212),(463,8892344059559316529192),(464,436899747228794902),(465,1130524467044843668),(466,103916399468596),(467,1085493419445690420),(468,139100905914525),(469,69520023849412203543560232),(471,77380587593311189564792872),(472,42540427911501837708258256023694049320),(475,121510330744989),(476,14610384314609596538926),(477,139100905775156),(479,9335137974922450829471),(480,106115691282591),(482,9445602261634255151261),(484,139103724937421),(493,103915527053364),(494,106115557081140),(495,954848891298914397),(499,106115557081245),(501,60478978531383),(502,609140250887782074881311670324),(503,105015575683230),(505,77379554359465331444252831),(510,139100905914420),(512,34156250018180890112696342),(513,1121500773102043188),(514,9335137974922719256721),(516,563016480384786461),(517,7859141735599918260276),(518,9335052420825128099997),(521,77378373745326614755123240),(524,954848891298914357),(525,9335137974922451017888),(526,9002880406064718839860),(527,119861197504711),(529,224307217989731),(530,58337681405932864185557137),(531,76473819184913245789143092),(532,106115691372716),(533,105015642783903),(534,563012082338471996),(536,68725987041340),(537,436899747228819511),(541,117661972242487),(542,77380587377133459648798865),(543,1026937276964839556),(546,37782658542159797596684305),(548,1468229558850871302),(549,72846303851796762539057302),(550,9335183037310157906092),(553,508967237542486078),(554,9445872502354197463197),(555,77380587606848379209236637),(556,9076838540037728886919),(557,8523364137141049639047),(558,626464157218722868461999202452),(559,67102135271649454511538321),(561,9445872497402972569652),(562,9335151512112028197038),(563,76472675441731484377055377),(564,8523224525002509697087),(566,9335137985918171078813),(568,153937466695687),(569,1121499673590276148),(571,15053020595190753755202),(573,9445872508950931685428),(574,68177841971287),(575,12819341489),(576,74356280539203979342659716),(577,2251609936497299083896645445173292),(578,9335178530960543432861),(580,1139543212245393460),(581,307041169708493862060008423452),(584,5132058765442137126006068597743656),(587,16711843942),(588,7564052382712339865754),(592,828757449729155124),(600,1139547611432755384),(605,66498779238544706425299091),(607,16712114228),(613,16443416628),(616,1860043276791767062),(620,16443547700),(634,9002857885867558862900),(637,1139531116677685405),(641,123159597482080),(643,609140250592629652908191940660),(649,188022595969046),(651,15385147558008749203476),(658,9334881264244320411700),(665,25636610158),(666,140754199961652),(667,9002839868169843277876),(668,16913195132),(670,436896997980028950),(672,9076626847213594787892),(673,66526292484151),(676,2150175606465433765494006401540125),(683,307041169708493860410606764060),(684,8449437545956878884916),(685,1022420481855488052),(689,4464571480832150511656),(692,16442687540),(698,1139516820878950452),(706,130857387475110),(707,968380035038961716),(715,68723168157727),(718,77379074744119406673248272),(721,7933045821429597528223),(725,1139527816062410804),(731,3456759802112509794809503356636015011421011972),(735,132505782591621),(738,125358553636905),(741,1121500773101920308),(744,1116968032187777040),(758,8412548518521824772136),(759,1135039062928752761),(761,16643981408),(763,5132068672287477158941551637012628),(767,8449437548707335872564),(776,9445872513898734166068),(779,8449437545957482864692),(780,1080994217999302828),(781,1135039063399170220),(790,188023401275399),(795,1080995317578129614),(797,1153060607525888052),(799,1720502066618228861),(800,8195039380925048224413741102932021),(808,1112492474402897972),(814,66524144902175),(824,9076879075184429613254),(825,8523251547150365147188),(835,76473450376138055299293236),(841,9002857885865813893172),(846,1139511871331786804),(858,1261074419808641029),(870,959370087072161844),(876,8117553797861739757620),(879,8449568153646620778548),(882,188022327001107),(892,3383639),(902,136353669750825),(906,1085494519158644788),(911,1139547611432755252),(914,14228062310),(916,1751958533056086060),(917,1823994134176776196),(920,959367336615452819),(922,8523260544995784310824),(923,226507784724509),(924,3547445),(925,66196547783641049131622548),(926,19948751844240868136501252),(929,3547409),(935,3514649),(936,3547417),(938,3318043),(943,3547423),(944,1085494519158989007),(949,1387137825644027909),(950,876630),(951,193521630584849),(955,1261055728110968861),(957,1819512527466643500),(958,1842030525603495980),(962,11252991316006586122306),(966,563003285305827357),(971,549495783079452719),(973,3547447),(975,193520556793885),(980,5838708755),(986,3547457),(987,3252551),(989,126458065264681),(990,3318087),(991,3318109),(993,14942340130748496445506),(994,15237560094622271291418),(995,14610298737421724516418),(997,116560447070239),(1000,153934245314567),(1003,14020088513050473570349),(1005,3449175),(1006,125358553636977),(1023,3416421),(1025,58488181990141856815126893760396541958),(1027,123707272642614),(1034,1860053722890649650),(1035,15034146912),(1040,3449113),(1044,15033172054),(1047,153935184994309),(1048,51177427936563469212387987541813526534),(1049,14021110831815758454861),(1053,1117012568181407864),(1060,4464589500728956428319),(1073,227056533823510),(1079,1040455772025577638),(1086,117112150016204),(1090,1843286),(1095,1860180166660776015),(1107,391846156621488148),(1110,8215222669483448878810431394062357),(1113,1153058410315161784),(1115,125352446615655),(1118,16107044950),(1119,391846156621488157),(1123,9445818463007295275182),(1129,1139543211977056432),(1133,391846156487016468),(1135,1139543210634780829),(1137,153934379515921),(1139,113945723088179528672485407),(1143,8523224525002509770911),(1155,15101247574),(1156,139101174472756),(1157,1080989267109290038),(1159,421967749342159459622661963987299036487684),(1162,1135023664799686749),(1164,131955690438742),(1168,1491011),(1181,131956697890937),(1187,1080981566434091094),(1193,1026938370905743446),(1197,1842008535035191302),(1202,1139528366354800704),(1203,115461308166804487269204030),(1215,4462635249165255850931743397904516),(1230,1842020080779714564),(1235,15101231190),(1241,1080981566433968169),(1248,1720563081056837719),(1250,1117018059967356969),(1262,25636610110),(1267,47833453608968),(1269,279253417023684628),(1270,3416445),(1272,563017030879158364),(1273,563017030409396301),(1278,3763487110844574400551),(1279,194067963502614),(1280,188570405363734),(1281,188022327238678),(1283,3383679),(1288,188022327394335),(1291,1067469668241768548),(1296,12885884992),(1302,67077592064092),(1304,126458065199145),(1305,67074571878460),(1309,66524816048176),(1310,3514721),(1311,436899745752399932),(1317,3579060207452061687830),(1318,210015110414398),(1319,1720442135448510495),(1320,68725315739703),(1321,1396146124611698710),(1322,175926223011871),(1323,66524816064560),(1324,1026943868463800416),(1326,292766964349321236),(1328,544965795038658580),(1329,16712073328),(1331,1261055728110870545),(1332,2271904725501417417617634327117868),(1333,1153060608666992819),(1334,16980549752),(1335,16980549684),(1337,262470492037476332793191841836),(1343,3088693),(1344,562997786338320406),(1345,18790662149),(1351,3416373),(1357,123709420404822),(1360,14905478176593689419829),(1367,25636331582),(1369,15101231224),(1370,126458065264741),(1372,1441220604597764125),(1374,8892402623948336406704),(1375,47832447107092),(1376,1720502064537452606),(1379,122414069709929194960519174),(1380,176477455179783),(1389,103911969529911),(1390,292766964819337236),(1392,208915598639164),(1393,208915598770236),(1394,68726725001276),(1400,125909249728676),(1404,954848893044170884),(1406,520008283667295042600010012425771446452252),(1408,175926222913567),(1417,1387141674270367780),(1418,1787965337157812228),(1423,67076719607870),(1425,210014909112423),(1427,3514711),(1430,436899745752383536),(1436,1396151622304178214),(1440,292768064666509332),(1445,16711860310),(1446,1010196854899879905402200621122),(1447,16711598134),(1451,1787965339640979460),(1457,77380550699847784177467564),(1461,153934379532305),(1463,115456917283210309908570156),(1464,1085498366040080493),(1465,9150553435095270719608),(1472,1783483730447679532),(1479,227053513662486),(1483,1139536614974136484),(1487,436884901539864605),(1488,563003284097769503),(1489,1860113651979305047),(1491,68727597662268),(1496,963857191810539654),(1499,33551491928950896100589612),(1500,126458065199205),(1501,127008962699430),(1506,36573769570976976991485972),(1515,1139533859148005463),(1516,66526292484127),(1522,131956832108655),(1536,9076874545743393079471),(1541,1026907584580083742),(1548,116558702747783),(1550,1099010815599329485),(1552,1117019159479066665),(1554,68723839303711),(1558,1441214007528095785),(1559,68725987049534),(1560,269902968640626434001976442908),(1562,136354743590953),(1563,119996218165282677155143698),(1564,508960086958440465),(1565,421967749342159459622661977500297076244501),(1566,1860113645535944726),(1570,1720545485649223727),(1572,7674638256169058181253),(1578,25636069407),(1580,170427993727007),(1582,1711436585461653564),(1583,14020660528483910164540),(1585,614081130122138649675026276472),(1590,277330608654923736974124138512),(1592,8120336392),(1596,11363649242107861958661),(1597,3129451),(1598,25636069431),(1603,1720568579890094159),(1604,175930249584699),(1610,7932955736241568268447),(1614,15301525545),(1615,8120967260),(1616,14832050273),(1617,14905446628855839596585),(1622,1026938370905522217),(1625,16643981398),(1626,2211045117290069552543043917684791),(1627,549474892828336157),(1630,12618969110134265028615),(1635,1135033565236396153),(1636,1153054011194450085),(1637,1117025213370474616),(1638,1117019166726881321),(1641,1121528813735911607),(1643,68725987049532),(1645,1108018014988132518),(1646,193522435891229),(1650,53331682820104),(1651,8523395679381877997718),(1659,4612235513111626752041),(1663,7674638255619302367365),(1666,9150242661430939549736),(1669,11437445232199360462895),(1671,4464566959640202780692),(1673,1441187618913361937),(1676,1585329197751697425),(1677,14020088513050138124341),(1681,563017030879158301),(1687,436899747228958742),(1688,1040457421293019302),(1690,68725986730013),(1692,1720437186975244319),(1694,4612122918174616682518),(1696,1387177408263913501),(1697,25636610095),(1703,1139547611433148600),(1708,210014909112399),(1715,563003285842878486),(1718,66526292500535),(1719,1135033558256984105),(1721,1135033558257049641),(1722,1135032458745421865),(1724,1387141674270367764),(1725,1396151622304178198),(1730,153935184896022),(1732,1108018014988288207),(1733,3375225),(1734,704579),(1735,130857387729111),(1741,125352446582851),(1742,9335178530960543547549),(1743,103912238227548),(1744,14647165178680061501444),(1745,62871263855893024783581320),(1746,127008962683044),(1747,129757741752484),(1751,633901471333121522784422715564),(1753,131957436178606),(1754,1139543212245663908),(1755,1396207697866973237),(1756,22951944259),(1758,8120623135),(1759,991299),(1760,8120352776),(1762,68727597441079),(1765,1441187618913443888),(1766,130857387614374),(1767,1396163717603188789),(1774,68725315715127),(1775,1026943868463743017),(1784,1099010815733571789),(1796,131957436039345),(1800,8523251547150365376678),(1801,262470492037476332793527459884),(1806,76473782561672966346342588),(1810,945892579987666630615304249388),(1818,563017030140698653),(1820,71334740861516989099909253),(1824,968375087236694163),(1827,210015110439015),(1828,8120352788),(1832,1031445275242373267),(1837,210014304886863),(1840,188022327492639),(1843,1022438075987951764),(1844,23623114829),(1845,1157562007659970672),(1848,123323420585954960200024130),(1850,1035953270835585078),(1852,1139547611097137335),(1856,262474421489161483201370275844),(1857,1139543212245655728),(1858,11363649242107862130708),(1860,116558701961237),(1862,116558367203465),(1866,1396163717401862197),(1867,227054990057510),(1868,188022327394359),(1869,125358553636967),(1871,1387177408666705956),(1878,963856087936049173),(1879,127008761110663),(1882,210014909030479),(1883,2150098845719447346883892655210500),(1884,138554371768461),(1885,262474118076930293647676858374),(1886,175934678769724),(1887,1819512527936544812),(1890,1261055727171174407),(1891,16711385116),(1892,11807303351597028188180),(1894,14094852772111974023247),(1896,14020088513049668321325),(1897,563016477566214189),(1904,210015110176847),(1905,1711473419906539573),(1909,14020088513049668362285),(1910,9335137994716076318908),(1912,74356059178275094828253334),(1920,154487893975119),(1933,68723839197225),(1936,176478126530639),(1938,8523220018653901873302),(1949,153933104422919),(1953,1013398437381013534),(1963,11363649248705133297709),(1975,8264965591174996852832),(1980,76473450434699699634307231),(1986,9150409306713055330424),(2003,4169428084752130891798),(2007,132506520756388),(2021,2150098845719631791793987163070470),(2022,495431697299791889),(2030,153937466613780),(2042,132506654990502),(2048,1153054011261837488),(2082,72845455265533977341075592),(2089,9335151509363181977757),(2095,193521630584911),(2099,188022595969055),(2122,5838635027),(2133,131949516382249),(2134,1080963974247661609),(2136,1026920778719215657),(2145,1026906485068455964),(2152,51177428023221085793878941840464576518),(2155,16711942240),(2156,15033368672),(2160,16711843936),(2166,136353737015392),(2167,1040432129908023431),(2169,436896997979709460)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2692073 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xed42b8823f08ad 0x24d2026ca6d00b6 0x272c01788a30b2e 0x45c4c94167806e) (w 0x5b601788a30436 0x16c02683b10835 0x253411389cb1306 0x31541ca830e809b)) (q (w 0x744221896d0612 0x264c4df8e691d02 0x39a474080e50436 0x28445019067018a) (w 0x2a3c37c8a070ff6 0x26fc3a487470ea2 0x264c4db88a3021a 0x16340b68935009a))) (q (q (w 0x26b410d8001005e 0x16340a1804c80b7 0xb6a0a1c001005e 0x216c0f781a504ee) (w 0x4b4033806d01c2 0x27cc740801d01ca 0x31428886670286 0x4344df8a1120ce)) (q (w 0x264c4db820f1146 0x24d4026894d044e 0x86c017858d02da 0x4015805b135a) (w 0x2edc1ca8ed080b7 0x39a435e853318aa 0x27b43f788411ace 0x16c3ec86f9164e)))) (q (q (q (w 0x4344b6802b135a 0x1344c989b71146 0xbc2c6816d126a 0x1364c1821b0002) (w 0x16e10d899302ce 0x10a4068827702ed 0xd0407683b707ce 0x260c43f81ed1c22)) (q (w 0x1f46828d3505fe 0x82c1708ff5046e 0x272c02d82270d56 0x4107804d006e) (w 0x13610d8993129a 0x44db830d1305 0x264c0b3805b809a 0x350c0da40d18436))) (q (q (w 0x1d1c7808a0710c6 0x197c318814681db 0x30441d80871d72 0xb8c0d281890946) (w 0x19c42d847709d2 0x3b40998b6b00ba 0x21fc01589ad13e6 0x1af469a8d671306)) (q (w 0x16e401b89cb01a2 0x26fc4b6804d00b6 0x4344a680010c7a 0x86c4c9802f1146) (w 0x44c0e2402f8be6 0x2b8461886d6809b 0x4344180405b8d7a 0x145c06787b31d92))))) (q (q (q (q (w 0x4d43a4874f151e 0xf1c75b405d8716 0x3062bd845e810f 0x1112067c20b0895) (w 0x1a44ad84770a9a 0x223c3cf817081a3 0x28f43d685931cd2 0x43443c3878f151e)) (q (w 0xe245a083cd078e 0x25b44c1802b135a 0x38c000863d137e 0xbc43f81190222) (w 0x4b62f9821b1326 0x24c2ab852d06b1 0x39a42c8888f0172 0x28f43d681350b26))) (q (q (w 0x1e1c3c78a8f0e9e 0x44445183cd21a2 0x25b446d80471682 0x26b40968151137e) (w 0x425400089830056 0x50e10d8993005e 0x281c3fd8afd0b21 0x13343a387510df2)) (q (w 0x51e67281350992 0x3c0424586f90a25 0xf3c7ee83a10e8e 0x318a0b3c10d21e6) (w 0x131442d816d8456 0x1cc40008ce5028e 0x26fc0a881671146 0x24d44c1812d12da)))) (q (q (q (w 0x272c01b89b70626 0x51e017821b1326 0x14b45578fcb06b1 0x18b473485910aae) (w 0x3c0437c8a070ff6 0x26fc4b687470ea2 0x18a47e6417182a2 0x2c543958b811d7e)) (q (w 0x13a40b6417780da 0x4440bb885b02db 0x40a38171025e 0x50c1be8387212a) (w 0x5440b388a30e62 0x260c096896d137e 0xdc4db8313126a 0xbc10d89931396))) (q (q (w 0xac4d689b70bb2 0x272c01b80011306 0x260c876821b1326 0x223c7758a688287) (w 0x281c51e88370a66 0x43443c3878f0e72 0x1af41e683c713e6 0x18f44df896d0356)) (q (w 0xe2c46d81110862 0xac4d6821b1326 0x40a1802f1306 0x61c5478190828f) (w 0x2e0416082b70f5a 0xe2c0368b150e56 0xd640fb80c082cf 0x3fa060c85b09ca)))))) (q (q (q (q (q (w 0x2c5410c8b8104be 0x90c037833b0112 0x59c42d90450182 0x40c088805d00ce) (w 0x26fc4b688db212a 0x427283f10c7a 0xa1c0cf821b1326 0x51c4d0812d0d9e)) (q (w 0xf341e18add126a 0x50c1c58b41078e 0x144c738405d805e 0x111c37c87fb12b6) (w 0x279c3a387511e02 0x1ed404940898266 0x1104288853d0fbe 0x19c285846f09de))) (q (q (w 0x24622780908127 0x62c05083a90e75 0x20ec206846100ca 0x20c7c282090122) (w 0x196398842f086e 0x13dc665809306b1 0x22403380650a16 0x29b406c89bf12da)) (q (w 0x4b402e89830ae2 0xdc4db8313126a 0x4017821b1326 0xfd46898ebe8107) (w 0x28f44e088028123 0x1ecc79086f9140e 0x24e08880dd0f56 0xfe404882ad03e9)))) (q (q (q (w 0x20c088872b0126 0x37407289bf12da 0x24d409687310002 0x264c01b89b70626) (w 0x1744c1802f0436 0x24603481768107 0x19428584f706b2 0x15c44df896d00ce)) (q (w 0x119c158885a80cb 0x2e0475f828307ee 0x4440498b150e56 0xe1c1be80650112) (w 0x3644df896d0106 0x29b400080dd01ca 0x4b402e89830ae2 0xdc4db8313126a))) (q (q (w 0x196017821b1326 0xfc3ef875f0301 0xdf4048873d0c5a 0xf3c0238089070e) (w 0x176403288a3021a 0x26fc4b68037136e 0xac4d680dd01ca 0x264c000805d1306)) (q (w 0xb0201fc02f0436 0x3cec5d1872b0f56 0x25b44db80ed0416 0x11e5288935137e) (w 0x19629e84c901a1 0x25b40238e810112 0x374072863d137e 0x1af44f9838b0862))))) (q (q (q (q (w 0x26b4017821b1326 0x272c02e89830056 0xb02023c001007e 0x267439584771e42) (w 0x5b442d80470222 0x37407289bf12da 0x26b435e89f30862 0x228c39880010056)) (q (w 0x24d4096838b184a 0xbc01f89cb14a2 0x1744c1821b1326 0x1cac7808470808f) (w 0x11c67b8ebf14e6 0x10c44f983cd078e 0x272c1c586bd0356 0xbc4df896d007e))) (q (q (w 0xac4d680dd01ca 0x264c000805d1306 0x279a000c5f30436 0xf9a017c43100ca) (w 0xfe1e2841303fa 0x17da023c1e504b9 0x5e416980330746 0x1761f482ce8067)) (q (w 0x2932032c57108cd 0x28f468c40838c3e 0x410d8b4a8113 0x1fec63d803a8127) (w 0x1d1c3a8828b140e 0xe0c1c98abf13d6 0x38c45f81130eee 0x3060e580ca8143)))) (q (q (q (w 0x449080a1169d 0x2860008a630126 0x149c49e84b11309 0x224a065c6a70426) (w 0xd4428810d087a 0x25ec1a787071872 0x35bc00585271442 0x400582750196)) (q (w 0xdd44bc40d181c6 0x175444981030786 0x2f945cf803508a6 0x149c4c0897b130a) (w 0x4353800b0426 0x4d2076c0d101c6 0x2a3c410830b044a 0x38c61687ad0f5e))) (q (q (w 0x444043412d8712 0x4643d48a3f165a 0x4b44b489bb0a92 0x3441c480ed0182) (w 0x21e69a80930142 0x1ecc4108a3d0159 0x3b1a050cc2d0f5e 0x486b8001010e)) (q (w 0x2b62ee816e810f 0x21c068c5290001 0x3b62938000810f 0xfc44980cb0f95) (w 0x261449e8707042a 0x45a5808701da 0x2c05640cb8436 0x406580ed130a))))))) (q (q (q (q (q (q (w 0x2b1a056c2750436 0xdf455087510122 0x1dbc0e187fb070e 0xdec06c8a5c8123) (w 0x4660e985908197 0x8403087ef09e2 0x25f404381511f4e 0x2614005816f12a2)) (q (w 0x18610d80011696 0x21441ba80150855 0x84c2ea809112f2 0x43449288930d4e) (w 0x40c08981070222 0x5bc056808700c2 0x25444be89850016 0x45a580ed12ee))) (q (q (w 0x2c0b785dd0436 0x86c00080ed130a 0x4294800114c6 0x1862a38348802b) (w 0x3a6409885131d01 0x24606282ed0226 0x2b603e80790035 0x229c1478ac912b5)) (q (w 0x4b63e184770716 0xd20a1c19504b9 0x125c0c284970226 0x25e20a3c95112fa) (w 0xa842ea842906b6 0x1dbc428820100fe 0x1af45918841147a 0x24f410a8147124a)))) (q (q (q (w 0x3b40438001092e 0x28c2043c093002a 0x3b400080870016 0x4b2043c0ed12ee) (w 0x10b40898fa71ace 0x46c00d412d8716 0x1c6c4598978828f 0xe2c1f886cf042e)) (q (w 0x4b449282130d4e 0x2c4bd897d12a2 0x21c076821b12ea 0x25440508001002a) (w 0x21c4ba838b12fa 0x25dc10d801501da 0x3b44c0401581da 0x8ba00ac0d1002a))) (q (q (w 0x21e00080150c7a 0x2492050c09300e6 0x33fa050c0a101da 0xbc26288510456) (w 0x39406e8e810a7a 0x46c09088db0036 0x21c41e1833f0206 0x224c0d5843113e6)) (q (w 0x25f45d08d350d7a 0x14a44bb838b12a2 0x1a544bc898512f6 0x353c35c88b30cf2) (w 0x2c05086a70426 0x21c00080150126 0x2860398936805f 0x1c0c050804d169d))))) (q (q (q (q (w 0x40498015005e 0x1c0c06b404d810e 0x2860008015005e 0x346005852712f5) (w 0x21041fc8eb5048d 0x14543ef8b270f6a 0x39406e8e810a7a 0x153421886bd0006)) (q (w 0x6ac1e3838b19ae 0xbfc00e801a8007 0xb5416c833f0e56 0xc08181070222) (w 0xf0c076897d12a2 0x84c353863d0356 0x13406880a10126 0x435c0008087002a))) (q (q (w 0x54000802f0e1e 0x1cac790816a805f 0x6fc418404d88ee 0x15344ce804c8143) (w 0x10c406081070222 0xe1c5800319ae 0x97c59685450645 0xc4c28ebf1946)) (q (w 0x2c4bd897d12a2 0x5431e80ed0002 0x21c1e38093005e 0x19a43618030809b) (w 0x3c845198a8f147a 0x5ac02687ad0f66 0x25444be80c10e56 0x2c4bd807506f2)))) (q (q (q (w 0xbc04380ed0002 0x33240f440318126 0xdec0cb80c70872 0x26143488e6b0062) (w 0x25ec4be89510006 0x5431e80ed0016 0x40498087005e 0xc2ec89788007)) (q (w 0xbc000800b12f6 0x4384000400381da 0x158c000c00301da 0x2e0475d81de8007) (w 0x3aea00ac3251242 0x1db41488c450096 0x1ed403983cb1672 0x206c50388270f36))) (q (q (w 0xa72017c0010d62 0x9c44dc40318246 0x136069893e8097 0x1e6c6bd8105043d) (w 0x21a4018885e80e7 0xaac44d403190f2 0xb5c1a64075925a 0x2612043c7390ea2)) (q (w 0x1344ca40938146 0x11e0fe8046809b 0xf8c19e840f05fa 0xdec62f40a3844e) (w 0x52c08880248183 0x1af43eb86f90a26 0x5e00b8000804b 0x116a011c0230001)))))) (q (q (q (q (q (w 0x8dc01681c10d16 0x82c10782270466 0xc09d8936805b 0x1ac440d850d0096) (w 0xa4c0da40c78002 0x14cc4ee85471dc2 0x1af42c885931066 0x206c503881d13da)) (q (w 0x43588825147a 0xe543018ae281a3 0x35e40481e081a7 0x262c43c80751289) (w 0xb5c05489dc80eb 0x27b441387390346 0x1ac440d8a07103a 0x1cd45d140ed8002))) (q (q (w 0x14ca096c325128a 0x13c494413b8bd6 0x27b41f88ee31242 0x52e00086b1103a) (w 0x112c4cb82d31edd 0x3afc105825f1dd6 0x22b44cc889712ee 0x206c37c818f009e)) (q (w 0x2e9c24783f11dc6 0x27b435e8d1b0716 0x1e6c6e7814b103a 0x52e00086b1104e) (w 0x21c20b3c2ed1875 0x3a0b6c925073e 0x342c487416f9ef2 0x2f5c4d1417185da)))) (q (q (q (w 0x55e0ab893682ef 0x372a0c2c965129d 0xd4a03dc38700f6 0xf040a141878ada) (w 0xbbc1c183048313 0xee071803b0317 0x25da026c04d130d 0x19449241918126)) (q (w 0x24dc434888b109a 0x6a0c9c20b040e 0x249a0cac2d31ca2 0x2720cbc93f00b2) (w 0x3c946d9409d80fe 0x48c2c28ce70d16 0x2284228820b10de 0x6964da89911266))) (q (q (w 0x19d41de81591c39 0x33c0b28dcd0d06 0x224c105826d0246 0x566228892510e2) (w 0x121400d86831d5d 0x92c0fd860f03ae 0x183471c41658416 0x57c27b887d0b7e)) (q (w 0x36fc000415f886e 0x6ee28d897a8357 0x70600383d51b6d 0x1ad400281f90b6d) (w 0x38c01d818b14c2 0x209c39c87510f36 0x43588825147a 0xc0c492400585da))))) (q (q (q (q (w 0x18f4002893b0077 0x6220e1c0010bc2 0x6410384c10b02 0x2eec6c78637033a) (w 0x24ec49e88710b3e 0x209c3cd8c591126 0x70c000863d0d62 0xea0c4c4510a36)) (q (w 0x390405641c388a2 0x82c11381c584ca 0x6240e181631216 0x431e81ab0a36) (w 0x83c0e041638a72 0x24f40e38067002a 0x298435a8135021e 0x1e6c071818b1b0a))) (q (q (w 0x1ac441387390ea2 0x400400741898002 0x83c38588df09f6 0x70649e889310e2) (w 0x209c3cd8c590312 0x24920c4c0010d62 0x6240e1c93d00b2 0x14e413a80010a36)) (q (w 0xba0b1c1bb02c6 0x1ac440d8a0718fa 0xec4bc402f8002 0x40c4c5e10077) (w 0x6940ac89848397 0xbc228851b0396 0x6ac0b1802311ce 0x5660dd80010d62)))) (q (q (q (w 0xf2c59c81f11581 0x206c50388270f36 0x72e28d837282c7 0x11620acc76d02b2) (w 0x65422e800f0cfe 0x15c40ce873b0a16 0xc1c439837b01b2 0x640e380051626)) (q (w 0xf246d2843504ea 0x6ac2d0802b0b3e 0x209c39c898b131a 0xbb434d893f0d62) (w 0x160008dbd112a 0x43c23282830029 0x62c6c280e7030e 0x83c4398ead2002))) (q (q (w 0x178413a870b08da 0x36f444a80051312 0x1e6c4c5898d05da 0x1ac441387390ea2) (w 0x1634d893f0002 0x18f42f081991311 0x24fc4938197044e 0x39c002897481cf)) (q (w 0x40ac89951316 0x167c7578194800b 0x5840af8e4881cf 0x336c0b2844b0206) (w 0x39c4c485e1034a 0x1aac4ba85710e62 0x225449388730416 0x14473802f0046)))))))) (q (q (q (q (q (q (q (w 0x262c4c681ab0d62 0x160008159132a 0x14017c907130d 0xb2c063400582b2) (w 0x35e2002c001000a 0x39e0008a6104ce 0x56600086b114fe 0x81c26084bd0285)) (q (w 0x167c5dd8d8f0ce2 0x67449d84510d52 0x3a240e088930782 0x58c62c851b127a) (w 0x1e6c39c80e701c6 0x412f86b1104e 0x50e00281bb08a2 0x3252018c03110d5))) (q (q (w 0x10a4162415f8856 0x11440c481c282cb 0x209a0c3c0010376 0x62600086b106c2) (w 0x224c7ab82eb02bd 0x36401d89250326 0x8c6898a550312 0x1ce428d8187070e)) (q (w 0x97c35888270f6a 0x6ec22881ab048a 0x14e40008143000a 0x18d41e4800e8077) (w 0x6c00382d103de 0x12ec0fe8207015a 0xed422e873b0066 0x225449f819d08da)))) (q (q (q (w 0x15c412f8c5900f6 0x39c06c8ead12ea 0x209c3da879b0e72 0x12c01b80050d62) (w 0x992003c0010076 0x18f40cc82ff015a 0x24fc0cb822702ca 0x249c355820b0002)) (q (w 0x21407980b68067 0x25d40cd87310036 0x214c44a807f21de 0x8c6898a5510e6) (w 0x97c35888270f6a 0xcc1c38001048a 0x1c01b892704be 0xec02580050356))) (q (q (w 0x31c4ca40058002 0x1ca002c03b000a 0x248417687390ed6 0x8946384007864a) (w 0x262019c00114c2 0x24f4449819d077e 0xc9410e80331d12 0x209c3cd8c590d5e)) (q (w 0x1428d80010d62 0x1ac422881628067 0xce0dd80010066 0x70c01dc5e70001) (w 0x1642039c51b0002 0x20543618593037a 0xbc40648e850846 0x392463880410172))))) (q (q (q (q (w 0x209451e87391036 0x1efc0a787510046 0x1ac441387b502d6 0x1d841b540418002) (w 0xec4c085c50d32 0x224c09180ff077a 0x239c49280411d12 0xfc4121850d0eda)) (q (w 0x1cc28d89510d5e 0x1ac401981bb000a 0x250a019c1cb0002 0x14e202cc92b00b2) (w 0x71c6d240338066 0x46878a611312 0xafc26780b480e7 0xf94212407180e2))) (q (q (w 0x504038885300ca 0x5e40b982750102 0xed42b8819d08da 0x87403980d91d5a) (w 0x24fc00086af064a 0x13444a8975006e 0x2634002800718b2 0x1e6c019804b006e)) (q (w 0x435888270e86 0xdc2f38196800f 0x1c01980010096 0x183c6ce4065800a) (w 0x10dc07f83a3077a 0xec00d81031322 0x1ac2b887310266 0x3743958975007a)))) (q (q (q (w 0x5ac417889501b2 0x1ed402588490082 0x21cc35888270ea2 0x44aa898d0046) (w 0x1941f88243005e 0x143578007124e 0x4019804b006e 0x27240158d74800f)) (q (w 0x1400089850076 0x176c0004005800e 0x41435a817e800f 0x36140c58159021e) (w 0xc94490800101c6 0xce2eb8000805f 0x250c43b846d1131 0x3164146802f0066))) (q (q (w 0x1ce43a8879b1046 0x1ac440d8a07104e 0xac45b82ed0002 0xce000800704ea) (w 0x16201bc0070009 0x413a802b0bae 0xce0028033006e 0x1054463860f0781)) (q (w 0x5d444c819d071e 0x24f4385820f076a 0x16e401785d710e2 0xa3462c87390ea2) (w 0xbb4411881b140e 0x435888270f36 0x14019800704ea 0x224a017c03312fa)))))) (q (q (q (q (q (w 0x70a01ec9250556 0xbc0008033006e 0xce23e876c805f 0x1400085df005d) (w 0xfd41be8170805f 0x1db41e58d7b00f6 0x1ed435a83251242 0x209c39c87510f36)) (q (w 0xde000850d0d62 0x1a24007841f0b45 0x3a020cdb51f5e 0x16b460e81550b02) (w 0x8b40af868b0d1a 0x13ec02081d90922 0x260434c86ad0246 0x285c49288711126))) (q (q (w 0x212400385d712f2 0xcc28d89510046 0x4002802f006e 0x26240158990806f) (w 0x401485d70bb6 0x223c4e081188083 0x1044a8802312ea 0x28f440d8a070df2)) (q (w 0x1401786b1104a 0x40198001006e 0xbc2ef8004805f 0x147c18a402f8002) (w 0xce0c880010b72 0xb9402680290125 0x25da019c0010066 0x8ec22a4037862a)))) (q (q (q (w 0x16e428f80368083 0x1360028001005e 0x3a0a024c0491321 0xa5c43887090082) (w 0x49c0248029019a 0x175c2ed804d05ca 0x1401780330002 0xbe00080050bbe)) (q (w 0x16e4000802b0bdd 0x400285b9198e 0x8f2002c02f130a 0x1cc40d480ad0406) (w 0x6a017c22707c6 0xca42f740339892 0xb8c0be80328083 0x146c43940338342))) (q (q (w 0x13628d898c8093 0x21c5ab804314a5 0xee416b879b002a 0x37a021c7391af2) (w 0x10c63c80598a36 0x27b40d181ab009a 0x209c39c82ed103a 0x1ac440d86bd0166)) (q (w 0x453081c7000a 0x25f435a804280cb 0x206c35e80b300ca 0x27b40d181ab0ea2) (w 0x1ac44138739103a 0xfa021c001000a 0x146c49f8927044e 0x146c44a40658092))))) (q (q (q (q (w 0xbe107802e80d7 0x19449f89270e2e 0x1abc03580490a36 0x1024021858d0d9e) (w 0x21ca024c0050002 0xf44ba40318062 0x124018803d927a 0x400284090086)) (q (w 0x43c3e88a528087 0x1e6c0268015802a 0x281c63e8ed30ea2 0x206c35e80b3104e) (w 0x10c07280010d62 0x25f400a4049800a 0x3b4c63e80b30092 0x209c3a8879b0d7a))) (q (q (w 0x14358881b140e 0x5602180e50002 0x1abc38b806500d5 0xbc49340438002) (w 0x1abc032851b0e32 0xb444540498002 0x10c0248895111a 0x5403a8031007a)) (q (w 0x4204858d0d9e 0x1445394015800a 0x293c3b687d7068a 0x540688c5520be) (w 0x20744f686bd0356 0x209451e881b140e 0x5600080050d62 0x3a7a016c2d7058d)))) (q (q (q (w 0x2a43e38c5d1b42 0x1f5c6ac802504a6 0x1af441986f91b72 0xb40728825147a) (w 0x281c09d8d4313ba 0x1ce440e89ed1036 0x9600086b1104e 0x223c0da80610021)) (q (w 0x14cc4ee8833004a 0x4ec1b380031a86 0x27b435e80151b72 0x206c50386f9103a) (w 0x143588825147a 0x6ac15d40038002 0x27b400183f11dc6 0x400286b1103a))) (q (q (w 0x1ad45ab8e488007 0x435888270ea2 0xca008c3251242 0x445c0401589d2) (w 0xa34192892102ce 0x3b4c3cd882305da 0x209c40d8a0718fa 0x463b680010d62)) (q (w 0x31b40d1806912b5 0x391c187810908ee 0x164c62a80510a9a 0x430c0004025993e) (w 0xce2dc8e748063 0x302c28d802f127d 0x9d401580310066 0x440008409000e))))))) (q (q (q (q (q (q (w 0xc3a018c0050006 0x83c32f40339b36 0x34c57189430bf2 0x187c0158033072a) (w 0x391c29984c504ea 0x164c62a80510a9a 0x20744f68031193e 0x3ad43b68825147a)) (q (w 0x4358881b140e 0xc600280030d7a 0x14008803d0831 0x254401280030062) (w 0x1d4435e8eb50062 0x20744f688270e72 0x209451e881b140e 0xc3b680010d62))) (q (q (w 0x36340274011800a 0x9600083f11dc6 0x20744f680050022 0x2e9a008c0010d62) (w 0x2c5423b83b90a8e 0x24401680e512b6 0xd9c06289dd1066 0x3ad409d8d430576)) (q (w 0x1d4435e862d1b72 0x20744f688270e72 0x28f440d8a070df2 0xb600086b1104a) (w 0x4e2018c54d1699 0x13c435f87c5018a 0x1ce40d140338df2 0xf640e89ed104e)))) (q (q (q (w 0x42021ca030261 0xe0028003005a 0x249c4c482270331 0xc44288288023) (w 0x99403e8f6e8093 0xf8c11382950332 0x26644a088971252 0x82c35580a2809b)) (q (w 0x1460838b14809f 0x435882a91035 0x1860008bc501da 0x39440d809f0099) (w 0x4358863d00c2 0x1434291843a809b 0x66406040658002 0x24947a18227009e))) (q (q (w 0x3a244bd893d1126 0x1b3c02680650a46 0x4358881d13da 0x14001804900c2) (w 0x27c40d404d8c7a 0x18407280010d62 0x21d40178928809f 0xbe4a0889712ee)) (q (w 0xbc291816d1279 0x38c026804f04ea 0x124001800500c2 0xf440988148805f) (w 0x44c16487971da6 0x20741768d6d1d2a 0x209c39c87510f36 0x4358881b0df2))))) (q (q (q (q (w 0xdc000404d8d7a 0x22c49240378b72 0xdc291804f927a 0xbc003804d0002) (w 0xbe00180050092 0xbc4cd852312f9 0x1974000402f8006 0x89c69881c4809b)) (q (w 0x261c49484510416 0x262a030c9991282 0x178428f893f0022 0x24fa008c63d0002) (w 0x4403040658a3e 0x460178003009a 0x201a034c20f1579 0x184032c0650116))) (q (q (w 0xc0008011009a 0x1340324011805e 0x40088007006e 0x4ca008c02f0006) (w 0x73c3bd872b008a 0xf6463d8a110086 0x19b421084f307a6 0x43435e8e6113ba)) (q (w 0x281c40e89ed0e72 0x206c37c88270ea2 0xbc00880010d62 0x4442244011800a) (w 0x11d427885130a1e 0x1efc01bc555005f 0x190406685fd0f7a 0xe2c5d38c5d15c6)))) (q (q (q (w 0x281c37c88270f6a 0x20744f68ee31036 0x1c00083f10d62 0x56c0a380ce800f) (w 0x214412f807f21de 0x63c45682c11d7e 0x25ec44989251302 0x1ed4291895110e2)) (q (w 0xfc4771881b0df2 0x209c3cd8dcf184a 0x20744f68ae3091e 0x41c58ba70d62) (w 0x1fac01b4043800e 0x1dc01e877d0f82 0x3b8c37c87390086 0x206c50381bf07e2))) (q (q (w 0x2b8c24788270f6a 0x2e9c358881d13da 0x52a01bc0010716 0x2dba021c38b184a) (w 0xf4182866d1d9a 0x1ce44ac899f0086 0x206c50386bd0df2 0x41c586b1104e)) (q (w 0x31c403381a68087 0x5c1568961038e 0x38c55c80231a82 0x373c021803702a2) (w 0x209c39c879b0f6a 0x1ac440e89ed1dc6 0x44003800107e2 0x214200bc0050006)))))) (q (q (q (q (q (w 0x22b429682c1013a 0x21c4449898100b6 0x209c3da852312a2 0x30941f88ee30df2) (w 0x2b8c247881b0176 0x2e9c358881d13da 0x1c07180010716 0xf42eb81b28047)) (q (w 0x281c188873900ee 0x2b8c247881b104e 0x2e9c358881d13da 0x215201bc0010716) (w 0x22b429682c1013a 0x25644cf889700b6 0xdc071802310ea 0x2e9c57180bb091e))) (q (q (w 0x209c3da838b184a 0x27b4771881b0df2 0x41f886b1103a 0x440018017000e) (w 0x26ca001c049000a 0x17944c480078056 0x269c001851f0002 0x9428d89868023)) (q (w 0x4358881d13da 0x146c6568000802f 0xec00b82750056 0x8e0158dde802f) (w 0x1eea012c5e50001 0x944ba89790c7e 0x4358881b140e 0x440028003002e)))) (q (q (q (w 0xf41c580a08023 0x1ce43a887b51d8a 0x1ac440d8a07104e 0x22b40b540178002) (w 0x2b8468d848f002e 0x1ed435e804f0716 0x206c37c89ed104e 0x1ac440e89510b1a)) (q (w 0x1434000843b12fa 0x9672d8ecc802f 0x429185e7002d 0x5e0088003000a) (w 0x44cf802312ed 0x6d43db802e8047 0xb4447883301ae 0x27b435e8d430a66))) (q (q (w 0x206c50386f9103a 0x43588825147a 0x1be46dc85e70046 0x5c00086b11036) (w 0x600180050022 0x26c469837b04a1 0x41dd8d9c8007 0x4628d8994800b)) (q (w 0x5e12e80010671 0x5341e582590371 0x6dc02040238226 0x270c4b8802302ae) (w 0xb600080110a1a 0xb44a7850d06d9 0x972008c0010022 0xa4195402d83fa))))) (q (q (q (q (w 0x4042d0802b01be 0x400880290a36 0x44014851b000e 0x1e293800100ae) (w 0x448486510e3d 0xddc23980da8023 0x44848cd30aea 0xde2ad85ae805f)) (q (w 0x2e9c198837b0bf2 0xf601589188077 0x4042d085db00b1 0xc7a021c001007a) (w 0x3e2022c2fb01de 0x5ea024c0010452 0x27b4192892109a2 0x206c50386f9103a))) (q (q (w 0x44c3588825147a 0x3a644fe8e96809b 0x1be401280211bba 0xe72012c113140e) (w 0x37045418cbd0dca 0xc944908355025e 0x1be441387510f36 0x408986b11036)) (q (w 0x399c2b7861a80b3 0x1c36780f5003e 0x1a02dc0010d16 0xc52021c04300b2) (w 0x10c00081011b4a 0x402240438a46 0x40218056808b 0x10c2f3803c8087)))) (q (q (q (w 0x24843728b14807b 0x42aa02cc113064a 0xd4402c8b810056 0xa141798a8308e2) (w 0x1be441387510226 0xf400386b11036 0xac13a403d8086 0xf6021803d0bce)) (q (w 0x206c503813b0099 0xf402b40438d62 0xd54434403d8002 0x10d46d38af100b6) (w 0x408080070056 0x1e01e89290d62 0xf4003802b2159 0x11fc09b40078a46))) (q (q (w 0x8241208237027a 0x1b7c00d803d8002 0x40412080c3008a 0x11600082f709b2) (w 0x179c2ef802b1369 0x400381b7008a 0x1e293800100ae 0x41d3868b003d)) (q (w 0x9bc1398036803f 0x408080e109b2 0x2b6c65086f68057 0x261450b8db50d06) (w 0x1c26c85a11b8a 0xde00081010c7a 0xdc022c0071249 0x24944be8022806f))))))))) (q (q (q (q (q (q (q (q (w 0x1d843dd40579242 0x1c02b803712ea 0x18c400b800e80b3 0x1aa438a8d8f1be2) (w 0x1642ef897b0b3e 0x15c01b84d912ea 0x118a00bc001000e 0x167c5dd8b97040e)) (q (w 0xfc438e85db12f6 0x37144c289810b1a 0x32840008101000e 0x1c4ba89810bce) (w 0x1c02b8017008a 0x15441598280802f 0x15401d800107be 0x122411b80e1130a))) (q (q (w 0x13640808229041e 0x25fa01bc001000e 0x2d5c06c801d003e 0x544288b6b11c6) (w 0x67415980071f5e 0x37c43dd401f8002 0x238c06c8179011e 0x7c42881e303ce)) (q (w 0x136464387c7002a 0xacc35e803712fa 0x224c4ba811d033a 0x209c3a880071b7a) (w 0x209451e881b140e 0x15342a380010d62 0x1c49e8985122a 0x2424776401f8a8a)))) (q (q (q (w 0x1c49e8545003e 0x1c343401f8002 0x7c64f40378002 0x24f401b8985009a) (w 0x5c31e800712fa 0x7e00389251242 0x167441283df0111 0x261438b86b1007e)) (q (w 0x8a444989810b1a 0x4c07d40378002 0x9740fe840f033a 0xbec18c80070782) (w 0x1364080831b05f2 0x156c00c80010452 0x40411480371212 0x40038dbd1126))) (q (q (w 0x1c4c0893d0bce 0xb2009c01f002e 0x1e417c80e10056 0x136415983370636) (w 0x5e00082290202 0x4e00380131249 0x4e00980071305 0x24f429083131695)) (q (w 0x2bc35780070e4a 0x660098007124a 0x1484003831312e9 0x2c003897b0026) (w 0x7e00389250026 0x5c4ba89150685 0xae408080110a42 0x2c31e800717ca))))) (q (q (q (q (w 0x1c9449e85dd0002 0x6400f86af000e 0xc6a008c0450026 0x418f40138002) (w 0x6600084a0802f 0xc6200fc0010639 0x407a402b8002 0xee00080ee805b)) (q (w 0x12fa01fc00101ed 0x4537404d8002 0x15e00084ca80ab 0xbda02cc00109b1) (w 0x417c405b8002 0x19600083a480c3 0xeea035c0011211 0x427a40718002))) (q (q (w 0x1d6000840280e7 0x149203bc0010a0d 0x41ed407b8002 0x206000847280fb) (w 0x14d2042c00107b9 0x429b40878002 0x23e00083fc8113 0x1562048c0010a81)) (q (w 0x408e40938002 0x26e00085688133 0x107204ec0010ae9 0x4124409f8002) (w 0x28e000840a8143 0x17b2054c0010b95 0x41b740b38002 0x2de00085fe816b)))) (q (q (q (w 0x185a05cc0010c21 0x431d40c18002 0x3260008230818f 0x19ca066c001084d) (w 0x434940cf8002 0x34e000869c81a3 0x11ea06bc00108c5 0x41ab40db8002)) (q (w 0x37e00086cc81bb 0xdda070c0010db1 0x41f640e38002 0x39e00081b681cb) (w 0xdb2076c0010229 0x419940ef8002 0x17e000805e81e7 0x57207ac001064d))) (q (q (w 0x405e40f78002 0x2ae00080aa817b 0x3aa07cc0010b55 0x40c140eb8002) (w 0x3fe000858681f7 0xaca082c0010695 0x407841078002 0x426000868681e3)) (q (w 0x7ca029c00100a5 0x408041118002 0x45600082288203 0x76a08ec00104c1) (w 0x404b412f8002 0x4c60008240812f 0x30a09bc00103a9 0x416e40c38002)))))) (q (q (q (q (q (w 0x4f6000827c8273 0xc820a0c00104f1 0x413d41438002 0x4960008124828f) (w 0x25da000c001068d 0x147c008c011000e 0x3c6078801a8293 0x2aca0a5c0070875)) (q (w 0x5240a5814f800e 0x41c00f40118022 0x4600880448293 0x23c33e82030019) (w 0x1c4c089851b6a 0x30c098810100b6 0x3af419f400d8022 0x392441381030f6a))) (q (q (w 0x30c1bd805b0d62 0x1ab4098813901b2 0x14844c140458022 0x722022c007008a) (w 0x1ed44f680bb1912 0x152c413881d1036 0x2e9c3588a3b0aa6 0x25444be85a10d7a)) (q (w 0x39c003897b12ea 0x40c03a414b8022 0x30bc3c683c31a5e 0x260c294897707be) (w 0x54402289750296 0x404003803d01ee 0x30c1bd81310272 0x21a006c00d0022)))) (q (q (q (w 0x80c11b403d8e36 0x260449e820f010a 0x30c0988101000e 0xcba006c00d0022) (w 0x80c048833d1d1a 0x30c080805b000e 0x11600881310272 0x1a9c043c5db1305)) (q (w 0x34061808f008a 0x1c00880e712f6 0x18f401e8086808b 0x39c4bd83f1001a) (w 0xf600380450022 0x44073808712f5 0x53a006c007001a 0x3601e800d0d5e))) (q (q (w 0x80c11a8e8d00a5 0x1c49e808503fa 0x4c409c80c30202 0x260a006c00d0022) (w 0x1c4bd800d0bbe 0x148401ec01101ce 0x86405b8c18808b 0x260a029c0910856)) (q (w 0x114003897517b2 0x1d443ed8062810f 0x2c7c421883f0a9a 0x1c3c35e89dd12ee) (w 0x25d44c088b31cd6 0x39c003897d12f6 0x21c08286a7008a 0x25ea031c3cf0022))))) (q (q (q (q (w 0x4407380071a72 0xaf458087ab140e 0x1da031c00d00c6 0x16403a834100a6) (w 0x34073805b000e 0x14e00881050d4e 0x116022800712e9 0x21c41ef878d1a5d)) (q (w 0x46c4bb801b0182 0x39ac38781030242 0x260444988b300a6 0x114031805b000e) (w 0x4401e81050d4e 0x39c2f38c2080eb 0x1de00680750022 0x21e04080cb0125))) (q (q (w 0x4403180e7027d 0x6a031c075001a 0x40c090811b010e 0xaf402d806300a6) (w 0x4403b8105001a 0x14e003893d00ea 0xf40298cd30119 0x245451640638022)) (q (w 0x334c0738be512ee 0x1c01789850d7a 0x14345d8809f020e 0x47407180a9008a) (w 0x4402c803d0d4e 0x16601e852900a6 0x25dc43880210e6d 0x30408180e712f6)))) (q (q (q (w 0x47402c811b0036 0x41407180a90d4e 0xbc4c2806300b6 0x1434029803d0022) (w 0xfca003c045000e 0x3ec02c80070e26 0x41419e82190532 0x34073805b0d4e)) (q (w 0xf402980e30152 0x36f444a40078022 0x4d2006c9271326 0x1e040ff82c300da) (w 0x2e04394810f16ae 0x1db4131837f05ea 0x281c14883f5188a 0x206c3da879b0ea2))) (q (q (w 0x282008c3cb104e 0xfd4196826318fa 0x443da879b140e 0x1ac452b88271036) (w 0x2494010c3cb1b8a 0x248428d897d1306 0x82017c007193a 0xbc4938993131a)) (q (w 0x860038921193a 0x8449f851b1279 0x37c05a801a8043 0x2544424402f80ae) (w 0xf63b6851b1126 0x11601d803f0035 0x3274098812501ca 0x1c09186ad00ae))))))) (q (q (q (q (q (q (w 0x26141aa80f680a7 0x4dc0a0837b0056 0x1ed41b483c307ea 0x4944138091067e) (w 0x14c64e86b10262 0x1ab402d803d0246 0x4bc00b403d800e 0x39200bc057007e)) (q (w 0x5c5b9801b0076 0x15c64e8131024a 0x16c356803d1306 0xba01ec0070042) (w 0xcec1018209011e 0x4c402d81410856 0x2b40cd805c805f 0x2439880a310a6))) (q (q (w 0x1af41aa8c8710e6 0x281c51e802f132a 0x225440d882502c2 0x4c400b88490d62) (w 0x25544c98991193a 0x1db402d803d12ea 0x39201ec0070042 0x5c00d803b023e)) (q (w 0x15c02d8131024a 0xf4414403b8d5a 0x24fc64e803a807b 0x1c010803d127a) (w 0x146c49d89828043 0xee00380210c7a 0x8401d89531325 0x2c40994021800e)))) (q (q (q (w 0x1eac3a3859307ee 0xee1e58b8f13fe 0xf6069807b0035 0x41c0ce83c1081d) (w 0x1bdc385861880a7 0x166003806b0172 0xb7a02ec1150289 0x1c2c09e4063822a)) (q (w 0xaa036c06b041e 0x1d600d802b825e 0x1de03c820500b9 0x4dc38b820f00a5) (w 0x4dc1d5407b8826 0xaa043c3e50782 0x2be2015c01b007e 0x50405a8ef1007a))) (q (q (w 0x16c3568125013a 0x24ea01ec06b022a 0x261401e89250212 0x1c010809b0a36) (w 0x124083807a807b 0x37c03a403f822a 0x1ee2f0805e80eb 0x1c4bc8dbd124a)) (q (w 0x640a1801a8123 0x264029824f026e 0x259a00cc20f022a 0x131424685f91c26) (w 0xcc41358c870f3e 0x6443883df0736 0x20944f68a07147a 0x1ac4107881d1036))))) (q (q (q (q (w 0x224c07f8925006e 0x146c4be89510122 0x8401e86cf0d7a 0x15c01681488033) (w 0xae06f802a806f 0x327200cc019102d 0x17200cc019000e 0x1b201ec079041a)) (q (w 0x14e08a820f010e 0x4dc3078a6b0025 0x454385806d0782 0x24aa009c06b00aa) (w 0x3ac078405581e6 0x197c709808280bb 0x9ac10785f90c02 0x1e7c26289910daa))) (q (q (w 0xe6c2f08551190e 0x265401f86bd10e6 0x3464e898d12aa 0x20744f68987064a) (w 0x209451e881b140e 0x8400c89890d62 0x4c4a34083800e 0xc940068c9d0106)) (q (w 0x1c01080191312 0x2622006c01912ea 0x84006892700f6 0x972006c0070032) (w 0x1d409b806100ee 0xb40248107006e 0x346594019822a 0x216c1008da2801b)))) (q (q (q (w 0x164c3b78095098a 0x21043af8a3d0302 0x42c1eb86ff1086 0x35c2a2818c8043) (w 0x8f4331829f0c3e 0xebc03f84e907de 0x4c385820f022a 0x25e201bc06d0786)) (q (w 0x14840064049800e 0x612006c00d1696 0x2484286847d0046 0x129c3c24023864a) (w 0x164c1618e690a26 0x98c14489ff1402 0xfac1e581b90076 0x24844df894d029a))) (q (q (w 0x8a01dc113064a 0xee006803b0086 0xcea030c0070255 0x1b6098820307d2) (w 0x3a6c2dc80290081 0xb346c54041800e 0x55c09880410096 0x195c11e40418a1a)) (q (w 0x36c01586f700f2 0x1ba40154075811e 0x8f432f866300f2 0xcec03a823b054e) (w 0x4c40a080cd1306 0x824047802a80ef 0x1da03dc1310406 0x292c1d084c50a8a)))))) (q (q (q (q (q (w 0xcec45183c3021a 0x1ec098894d005e 0x1d2017c00d1306 0x142a03ac25d0d92) (w 0x2b402284f908d6 0x1d411d823d00f2 0x88c3f785910a8a 0x5c0a0894d005e)) (q (w 0x260c03d813100b6 0x271c4e58935001a 0x3401d809b0082 0x28f47758e24805f) (w 0x206c41289ed140e 0x24ac2eb86b1103a 0x10600386bd123e 0x164c004854718d9))) (q (q (w 0x36e409d8c870b22 0x1be45038a3d1066 0x207440d882513da 0x2635e800d0d62) (w 0x28c044823b1b5d 0x1fbc66e886b005a 0x15c0308945025a 0x4c402d86cf001a)) (q (w 0x244a5893d000e 0x1b3c38c803b0082 0x11ac06e4009805e 0x8f460080790cfe) (w 0x15c04486cf16c6 0x8ec101813100b6 0x7c1bd8cd7000e 0x16c02b802d0146)))) (q (q (q (w 0x38d443f89830262 0x244e3894d126a 0xbc36786bd0e32 0xbe29380098076) (w 0xbc39283131279 0xee00680090d5e 0x26144c08e791249 0x24088803b005e)) (q (w 0x9fc6008b708083 0xdec032807d15ca 0x6c424c404580b6 0x8f421f822b06e2) (w 0x82416a812108de 0x3dc05684810152 0x1cc00f80d1026e 0x164c26280450102))) (q (q (w 0x1344ee8841147a 0x21c4353805b0222 0x1f400f4045800e 0x2a419e805d0406) (w 0x13443880450786 0x2494353805b0222 0x260449e86bd1c6a 0x24020803b005e)) (q (w 0x1d1c174887e8013 0x3e421983cb0f56 0x8e44a689cb171e 0x8e19280230226) (w 0x39a408c8c370f8d 0x1c6ba89ca805f 0x1c01489c48077 0xe342a48b2c8083))))) (q (q (q (q (w 0xf1c5c04045856a 0x3624074404d879a 0x1473380e10c1a 0x7ac226803901ea) (w 0x1c40a385710d56 0x3a01cc00700b6 0x1a0c3428d8904ae 0xe43079053000a)) (q (w 0x1635580710ae2 0xba007c6c5196d 0x281c4108a3d155e 0x1eac3d787b31e42) (w 0x1ea40078b81055e 0x54c022804d008a 0x26da007c9bf12da 0xb404d8041000a))) (q (q (w 0x34014800f10fe 0x3401d8029126a 0x2534014894e800b 0x1401489c6801f) (w 0x34011800f0076 0x1c344bc40058012 0x160038009000a 0x281c6a1835102d1)) (q (w 0x209451e88331036 0x1ac440e89ed0d7a 0x250c2f2894c8047 0x36e409d8022805f) (w 0x1ac440d86f9140e 0x9c2d34023801a 0x2c54287806f0cd6 0x3142c984a5038e)))) (q (q (q (w 0x29cc0a38b8108e2 0x1d443ff87db147a 0x151c1bd83810da6 0x210c41e883f1082) (w 0x27cc4ee8c2f1466 0x1fba013c6bd19ee 0x2edc05385910066 0x14f400e80508067)) (q (w 0x12ac253801b08e2 0x26dc5b782e71e02 0x27cc4b685330066 0x294449a805b19ee) (w 0x228c35e89ad1c6a 0x43bc4db4033800e 0x742ec885b0036 0x164c39580310992))) (q (q (w 0x28f423880c50b22 0x20fc42087510fb6 0x1d5439880331086 0x3afc4518b810efa) (w 0x9c1e183cf078e 0x16c67b89bf12da 0x21fc0168a51126a 0x1c35e89ad1c6a)) (q (w 0xbc00680231e36 0x6e00380050012 0x260a00ec007005d 0x1400d801d0046) (w 0x6e29380058012 0x2435780a50091 0x6b2002c01b000a 0x45402980ed006e)))))))) (q (q (q (q (q (w 0x6e07789ca8013 0x6b401e83af0011 0x1c2c07680130056 0x45400c801b00d6) (w 0x272a004c00d0a1a 0xa466640139ae6 0x272a009c0070026 0x101442d401d8d62)) (q (w 0x7403580291146 0x30f43a3881b14ce 0x4e08981170026 0x272011c1571269) (w 0x17c4e580bd0a12 0x23400480130046 0x2600680050a1a 0x3541b283990905))) (q (q (w 0x34f44f98c2f145a 0x4e35e855104aa 0x4c4e3801910fd 0x44c02189bf135a) (w 0x2400683251242 0xaa013c007000a 0x335c73a837b007a 0x45402f88690aa2)) (q (w 0xbe003808d0032 0xc5c2a88d9f0055 0x64017893510fe 0x140138115011a) (w 0x32d44f840198012 0x1af44f98d6719ae 0x1d1a013c3251242 0x216c4db8a6709a2)))) (q (q (q (w 0x25c1348015039a 0xb4083819d0226 0xedc2518026802b 0x2a0436780150a8a) (w 0x4c43f81171146 0x248408989bf135a 0x10c4e38007064a 0x64004800d000a)) (q (w 0x1c02f90b0802b 0x6600280150032 0x4341b2839906bd 0x4c66b8a2d185e) (w 0x24d4055887f0aa2 0x644b689bf135a 0xfc400486bd002a 0x14ac003800d000a))) (q (q (w 0x14057800d0a1a 0x53420083ea800b 0xf2c002800d0226 0x260a004c00d001e) (w 0x1c00280090fba 0x26b409389ae8013 0xb34025400f800e 0x272c00e85db1036)) (q (w 0x2fa00ac1310a1a 0x35c14d82a50ba2 0x6bc42d8545098a 0x10ac3b785910b26) (w 0x26dc1668e110fde 0x32403d81410baa 0x1c7409880150052 0x3c02d80050c7a))))) (w 0x3428680090046 0x13 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,1008906929965891625),(1,96723400707162850021875767),(2,15033303137),(3,229),(4,74961665916824312779382824),(5,2040039),(6,1835094),(7,136353804157028),(8,7646768035919282898318247483211805),(9,309517050082244056284280365078),(11,959367887646138408),(13,1135043459902087292),(15,1098981675520901268),(16,337592178795644331191764520696102361825311),(17,1117010367546884150),(18,15237573616965756837928),(20,139102516093015),(21,959370087072055336),(22,14295474325),(26,508963388580347924),(30,1085494516742414376),(31,623996741465748483414043107368),(35,106115355779112),(36,1736804),(39,8301989662818270969910),(42,8855464082206618320950),(43,2007253),(44,76473782561661419125219500),(45,1499315),(47,106115153993840),(49,869289846979493928),(52,8892402623948336406568),(53,16980123837),(54,824254949747769384),(60,9195020328),(61,1139527815995383848),(66,12953559214),(69,1013416031312355440),(78,139101174423700),(81,959367887646474397),(85,117110941868189),(86,9799016488),(87,16711688304),(89,1026922426577371176),(93,1860055372493676623),(99,140754468692125),(103,1040435979876753558),(104,1098981675520729235),(126,16644841592),(131,12953559197),(138,12953526312),(148,126459138940969),(152,12416639016),(160,139100503253032),(183,626470505961059945454511587487),(187,1008874494372872279),(223,14094753692918695297071),(257,100617059360808),(261,127005875298344),(262,127004801294376),(267,563012082741321788),(272,1035951067181654112),(286,828759099600601128),(301,11806461201007503663135),(337,7121271975399778410631),(360,130857386958888),(368,8523224525002375233576),(417,495449291499429943),(532,106115691372716),(541,117661972242487),(564,8523224525002509697087),(641,123159597482080),(673,66526292484151),(914,14228062310),(986,3547457),(1118,16107044950),(1143,8523224525002509770911),(1168,1491011),(1270,3416445),(1283,3383679),(1320,68725315739703),(1323,66524816064560),(1324,1026943868463800416),(1337,262470492037476332793191841836),(1357,123709420404822),(1370,126458065264741),(1394,68726725001276),(1491,68727597662268),(1500,126458065199205),(1516,66526292484127),(1562,136354743590953),(1566,1860113645535944726),(1604,175930249584699),(1681,563017030879158301),(1760,8120352776),(1762,68727597441079),(1796,131957436039345),(1800,8523251547150365376678),(1818,563017030140698653),(1909,14020088513049668362285),(1975,8264965591174996852832),(2156,15033368672)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2692073 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x2400ac0071869 0x17844c14009800a 0x143400780090033 0x2532004c005001a) (w 0x3452889430bc2 0x760038009000a 0x21dc05188ef1349 0x38d402d85db1132)) (q (w 0x250c49580b317b2 0x9e00386bd135a 0x85c5728469136d 0xb4101801f06f6) (w 0x16c098887f0146 0x17844a689351c6a 0x3400e80270bf6 0x15c00486bd000a))) (q (q (w 0x260038005186a 0x1400480190091 0x1c9200ec5270013 0x1abc00289790baa) (w 0x26003801d0012 0x11e4364854500b1 0x187c70480470686 0x1e4168823d00c6)) (q (w 0x17544db820d022a 0x1ac01580570c7a 0x26da00ec029022a 0x228c708810d006a) (w 0x274151842901b2 0x8c02d807b0282 0x1ac014802b003a 0x34286800f0036)))) (q (q (q (w 0x149c0048115000a 0x3c00a8004801f 0x2c094800e802b 0x3e0038005002a) (w 0x5635880251035 0x34445180ad0041 0x4c43f8107007e 0x15c00a89bf135a)) (q (w 0x3c08986bd0d9e 0xc94490800d000a 0x30d40038009022a 0x26b2009c007000a) (w 0x21fa00ac00700aa 0x178449a80ab1a46 0x18f400980150bf6 0x3c35e8009000a))) (q (q (w 0x10ec4c1400f8a4e 0x6400a40138a1a 0x24007863d0026 0x122004c00d000a) (w 0x3c004800b1772 0x5dc86c4005800a 0x2502004c005001a 0x3e00680050a86)) (q (w 0x29cc06780bb1331 0x6fc2a9854b0786 0x21d41c88ba707ea 0x5c7b7806d0146) (w 0x225c4cd89590262 0x3bac40d8a0717b2 0x265c35e881d13da 0x209c3da8c8900b6))))) (q (q (q (q (w 0x144a080090d62 0x24a40008007001a 0x142818005001e 0x1c0028a588003) (w 0x2461e89988013 0x34358881b0226 0x24a2004c0051342 0x144d0800900be)) (q (w 0x600080af0002 0x1c00289970bc2 0x268400582208013 0x400289970012) (w 0x60028977000e 0x148c4bc40058a3e 0x2003c0070002 0x67c0b740098a52))) (q (q (w 0xc438856b018e 0x224c38489550022 0x1ac441387b504b6 0x26540008523131a) (w 0x371400385e5000a 0xaa001c005127e 0x454318803d010a 0x175c2f280691316)) (q (w 0xc4ba800709ca 0xb82001c0050002 0x370452b8067055a 0xcf41e183410206) (w 0x16c09886ab0416 0x175c2f2898b0017 0x24fc0018927000e 0xc493808b000a)))) (q (q (w 0xe45e8001000a 0xc00080051535 0x2002c5430007 0x2c55a400d8a46) (w 0x1c002800d124a 0x3421d804e800b 0xc2868001000a 0x1607e80008007)) (q (w 0x179400340038006 0x429480050006 0x42f080068003 0x4800d1306) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h16 h28 h42 h44 h47 h52 h58 h59 h63 h64 h100 h108
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2692073 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3780,(R u1 Z3 1),(R u1 Z3 1)⟩,Z962,Z1642,Z2770⟩,⟨⟨Z247,Z3959,Z247,Z247⟩,Z1128,(R u101 Z1895 101),(R u121 Z2938 121)⟩,⟨⟨(R Z511 u76 76),Z4031,(R Z511 u76 76),(R Z511 u76 76)⟩,Z1288,Z2112,(R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64)⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R Z4120 u42 42),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,Z1504,Z2426,Z3545⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3861,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u52 Z999 52),(R u37 (R u1 Z1677 1) 37),(R u63 Z2811 63)⟩,⟨⟨Z343,Z3977,Z343,Z343⟩,(R u85 Z1167 85),Z1957,(R u121 Z2981 121)⟩,⟨⟨Z555,Z4051,Z555,Z555⟩,Z1339,(R u108 (R u100 Z2257 100) 108),Z3318⟩,⟨⟨Z811,Z4138,Z811,Z811⟩,Z1529,Z2541,Z3608⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3885,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1044 21),Z1765,Z2863⟩,⟨⟨Z405,(R Z3996 u42 42),Z405,Z405⟩,Z1202,(R u101 Z2000 101),(R u57 Z3112 57)⟩,⟨⟨Z647,Z4070,Z647,Z647⟩,Z1391,(R u101 Z2320 101),Z3395⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4157,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1550,Z2610,Z3651⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3941,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1077 21),(R u108 (R u100 Z1846 100) 108),Z2909⟩,⟨⟨(R u12 Z470 12),Z4012,(R u12 Z470 12),(R u12 Z470 12)⟩,Z1227,Z2051,Z3186⟩,⟨⟨(R Z697 u16 16),Z4089,(R Z697 u16 16),(R Z697 u16 16)⟩,(R Z1445 u76 76),Z2365,Z3488⟩,⟨Z926,Z1584,(R u52 Z2658 52),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3821,(R u65 Z19 65),(R u65 Z19 65)⟩,Z970,Z1647,Z2791⟩,⟨⟨Z288,Z3964,Z288,Z288⟩,(R u21 Z1133 21),(R u101 (R Z1904 u69 69) 101),(R u121 Z2942 121)⟩,⟨⟨(R u12 Z517 12),Z4036,(R u12 Z517 12),(R u12 Z517 12)⟩,(R Z1313 u58 58),(R u108 Z2156 108),Z3304⟩,⟨⟨Z755,Z4125,Z755,Z755⟩,Z1512,(R Z2433 u127 127),Z3564⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3866,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1010 u28 28),(R u101 (R u65 Z1703 65) 101),(R u63 Z2824 63)⟩,⟨⟨(R Z349 u69 69),Z3982,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1171 85),(R u37 Z1962 37),(R u121 Z3039 121)⟩,⟨⟨(R Z562 u76 76),Z4056,(R Z562 u76 76),(R Z562 u76 76)⟩,(R (R Z1364 u28 28) u59 59),(R u108 (R u100 Z2266 100) 108),Z3323⟩,⟨⟨Z819,Z4143,Z819,Z819⟩,Z1536,Z2574,Z3613⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3900,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 (R Z1059 u5 5) 21),(R Z1788 u36 36),(R u52 Z2878 52)⟩,⟨⟨(R u1 Z421 1),Z4000,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1215,Z2020,(R u121 Z3138 121)⟩,⟨⟨Z656,Z4074,Z656,Z656⟩,Z1422,Z2333,Z3433⟩,⟨⟨Z894,Z4163,Z894,Z894⟩,Z1558,(R Z2641 u116 116),Z3666⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3945,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u21 Z1083 21),(R u108 (R u100 Z1855 100) 108),(R u57 Z2925 57)⟩,⟨⟨(R Z484 u42 42),Z4018,(R Z484 u42 42),(R Z484 u42 42)⟩,Z1232,(R u100 Z2056 100),Z3199⟩,⟨⟨Z709,Z4095,Z709,Z709⟩,(R u21 Z1467 21),Z2370,Z3505⟩,⟨Z930,Z1596,(R u37 (R u21 Z2710 21) 37),Z3747⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3829,(R u65 Z25 65),(R u65 Z25 65)⟩,Z980,Z1654,Z2795⟩,⟨⟨(R Z297 u69 69),Z3968,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u21 Z1143 21),(R u37 Z1915 37),(R u121 Z2973 121)⟩,⟨⟨(R u12 Z521 12),Z4041,(R u12 Z521 12),(R u12 Z521 12)⟩,Z1325,(R (R (R Z2193 u44 44) u47 47) u59 59),Z3308⟩,⟨⟨Z771,Z4129,Z771,Z771⟩,Z1516,(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),Z3570⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1026,(R u100 Z1750 100),Z2839⟩,⟨⟨Z372,Z3986,Z372,Z372⟩,Z1190,(R Z1983 u47 47),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z4060,(R (R (R u12 Z589 12) u28 28) u44 44),(R (R (R u12 Z589 12) u28 28) u44 44)⟩,Z1372,(R u37 Z2285 37),Z3331⟩,⟨⟨(R Z828 u76 76),Z4148,(R Z828 u76 76),(R Z828 u76 76)⟩,Z1540,(R Z2590 u116 116),Z3617⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3907 u42 42),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1064 85),(R u100 Z1799 100),Z2889⟩,⟨⟨(R u65 Z443 65),Z4004,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1219,(R Z2034 u36 36),Z3166⟩,⟨⟨Z671,(R Z4081 u42 42),Z671,Z671⟩,Z1429,Z2345,Z3439⟩,⟨Z903,(R u63 Z1566 63),(R Z2645 u116 116),Z3689⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z3950 u42 42),(R u12 Z158 12),(R u12 Z158 12)⟩,(R u85 Z1105 85),(R u37 Z1875 37),(R u121 Z2930 121)⟩,⟨⟨Z502,(R Z4023 u42 42),Z502,Z502⟩,(R u57 Z1245 57),(R u57 Z2076 57),Z3206⟩,⟨⟨Z719,Z4099,Z719,Z719⟩,(R u85 Z1487 85),Z2374,Z3515⟩,⟨Z936,Z1606,(R u101 (R u85 Z2736 85) 101),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3854,(R u65 Z32 65),(R u65 Z32 65)⟩,Z985,Z1658,Z2802⟩,⟨⟨Z333,Z3973,Z333,Z333⟩,(R u85 Z1156 85),(R u101 Z1938 101),(R u121 Z2977 121)⟩,⟨⟨Z532,Z4046,Z532,Z532⟩,Z1335,Z2222,(R Z3313 u127 127)⟩,⟨⟨Z776,Z4134,Z776,Z776⟩,Z1520,Z2485,Z3578⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3880,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1038 u116 116),(R u100 Z1754 100),(R Z2856 u127 127)⟩,⟨⟨Z401,Z3990,Z401,Z401⟩,Z1197,(R u101 Z1996 101),(R Z3100 u116 116)⟩,⟨⟨(R Z639 u5 5),Z4065,(R Z639 u5 5),(R Z639 u5 5)⟩,Z1387,(R u101 Z2310 101),Z3339⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4152,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1544,Z2594,Z3632⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3914,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1069 85),Z1810,Z2901⟩,⟨⟨Z459,Z4008,Z459,Z459⟩,Z1223,Z2045,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z690,Z4085,Z690,Z690⟩,Z1438,Z2358,Z3456⟩,⟨Z922,(R u63 Z1573 63),(R u52 Z2651 52),Z3718⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3954,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1109 85),(R u101 Z1889 101),(R u121 Z2934 121)⟩,⟨⟨(R Z506 u76 76),Z4027,(R Z506 u76 76),(R Z506 u76 76)⟩,(R u121 Z1268 121),(R u121 Z2100 121),Z3210⟩,⟨⟨Z723,(R Z4116 u42 42),Z723,Z723⟩,Z1496,Z2379,Z3522⟩,⟨Z953,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2753,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3810,(R u1 Z5 1),(R u1 Z5 1)⟩,Z967,Z1643,Z2771⟩,⟨⟨Z264,Z3961,Z264,Z264⟩,Z1129,(R u101 Z1896 101),(R u121 Z2939 121)⟩,⟨⟨Z512,Z4032,Z512,Z512⟩,(R (R Z1310 u28 28) u58 58),(R u108 Z2144 108),Z3301⟩,⟨⟨Z751,(R Z4121 u42 42),Z751,Z751⟩,Z1506,(R Z2429 u127 127),Z3546⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3862,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1001,(R u37 (R u1 Z1678 1) 37),(R u63 Z2814 63)⟩,⟨⟨Z344,Z3978,Z344,Z344⟩,(R u85 Z1168 85),Z1958,(R u121 Z2982 121)⟩,⟨⟨Z557,Z4052,Z557,Z557⟩,Z1340,(R u108 (R u100 Z2260 100) 108),Z3319⟩,⟨⟨Z813,Z4139,Z813,Z813⟩,Z1530,Z2548,Z3609⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3886,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1046 21),Z1782,(R u52 Z2865 52)⟩,⟨⟨Z406,Z3997,Z406,Z406⟩,Z1205,Z2009,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z648,Z4071,Z648,Z648⟩,Z1392,Z2325,Z3399⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4158,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1553,Z2613,Z3661⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3942,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1078 21),(R u108 (R u100 Z1849 100) 108),(R Z2910 u116 116)⟩,⟨⟨(R u12 Z471 12),Z4013,(R u12 Z471 12),(R u12 Z471 12)⟩,Z1228,Z2053,Z3187⟩,⟨⟨Z698,Z4090,Z698,Z698⟩,(R Z1446 u76 76),Z2367,Z3491⟩,⟨Z927,Z1585,(R u52 Z2660 52),Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,Z971,Z1650,Z2792⟩,⟨⟨Z291,Z3965,Z291,Z291⟩,(R u21 Z1140 21),(R u37 Z1907 37),(R u121 Z2943 121)⟩,⟨⟨(R u12 Z518 12),Z4037,(R u12 Z518 12),(R u12 Z518 12)⟩,(R (R Z1314 u28 28) u58 58),Z2168,Z3305⟩,⟨⟨Z759,Z4126,Z759,Z759⟩,Z1513,(R Z2434 u127 127),Z3566⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3868,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1016,(R u101 (R u65 Z1704 65) 101),(R u63 Z2826 63)⟩,⟨⟨(R Z352 u69 69),Z3983,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1180,(R u37 Z1970 37),(R u121 Z3040 121)⟩,⟨⟨(R u12 Z567 12),Z4057,(R u12 Z567 12),(R u12 Z567 12)⟩,(R (R Z1365 u28 28) u59 59),(R u108 (R Z2272 u76 76) 108),Z3325⟩,⟨⟨Z823,Z4144,Z823,Z823⟩,Z1537,Z2586,Z3614⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3901,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1060 85),(R u100 Z1796 100),(R Z2883 u64 64)⟩,⟨⟨(R u65 Z434 65),Z4001,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1216,Z2025,(R u121 Z3150 121)⟩,⟨⟨Z660,Z4075,Z660,Z660⟩,Z1424,Z2339,Z3434⟩,⟨⟨Z897,Z4165,Z897,Z897⟩,(R u63 Z1560 63),(R Z2642 u116 116),Z3668⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3946,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u21 Z1085 21),(R u108 (R u100 Z1859 100) 108),(R u57 Z2926 57)⟩,⟨⟨Z491,Z4019,Z491,Z491⟩,Z1235,Z2057,Z3200⟩,⟨⟨Z710,Z4096,Z710,Z710⟩,(R u85 Z1475 85),Z2371,Z3506⟩,⟨Z932,(R Z1601 u127 127),(R u37 (R u21 Z2716 21) 37),Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3830,(R u65 Z26 65),(R u65 Z26 65)⟩,Z981,Z1655,Z2796⟩,⟨⟨(R Z298 u69 69),(R Z3970 u42 42),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1144 21),(R u101 Z1934 101),(R u121 Z2974 121)⟩,⟨⟨(R u12 Z522 12),Z4042,(R u12 Z522 12),(R u12 Z522 12)⟩,Z1326,(R (R Z2194 u44 44) u59 59),Z3309⟩,⟨⟨Z773,Z4130,Z773,Z773⟩,Z1517,(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),Z3572⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3876,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1029,(R u100 Z1751 100),Z2842⟩,⟨⟨(R Z378 u16 16),Z3987,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1191,(R u101 Z1986 101),(R u108 Z3090 108)⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z4061,(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,Z1373,(R u37 Z2296 37),Z3333⟩,⟨⟨(R Z829 u76 76),Z4149,(R Z829 u76 76),(R Z829 u76 76)⟩,Z1541,(R Z2591 u116 116),Z3618⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3908,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1065 85),(R u100 Z1800 100),Z2893⟩,⟨⟨(R u65 Z447 65),Z4005,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1220,(R u100 Z2042 100),Z3178⟩,⟨⟨Z678,(R Z4082 u42 42),Z678,Z678⟩,Z1431,Z2349,Z3446⟩,⟨Z906,(R u63 Z1569 63),Z2646,Z3694⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3951,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1106 85),(R u37 Z1878 37),(R u121 Z2931 121)⟩,⟨⟨Z503,Z4024,Z503,Z503⟩,(R u57 Z1248 57),(R u57 Z2080 57),Z3207⟩,⟨⟨Z720,Z4100,Z720,Z720⟩,(R u85 Z1488 85),Z2375,Z3517⟩,⟨Z941,(R (R Z1628 u28 28) u64 64),(R u101 (R u85 Z2742 85) 101),Z3760⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3858,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z988,Z1659,Z2803⟩,⟨⟨Z334,Z3974,Z334,Z334⟩,(R u85 Z1157 85),(R u101 Z1939 101),(R u121 Z2978 121)⟩,⟨⟨Z550,Z4047,Z550,Z550⟩,Z1336,(R u108 (R u100 Z2251 100) 108),(R Z3314 u127 127)⟩,⟨⟨Z805,Z4135,Z805,Z805⟩,Z1521,Z2488,Z3579⟩⟩,⟨⟨⟨Z87,Z3881,Z87,Z87⟩,(R Z1039 u116 116),Z1755,(R Z2858 u127 127)⟩,⟨⟨Z402,Z3991,Z402,Z402⟩,Z1199,(R u101 Z1997 101),Z3105⟩,⟨⟨(R Z643 u5 5),Z4066,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1388,(R u101 Z2311 101),Z3341⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4154,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1545,(R u52 Z2600 52),Z3641⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3915,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1073 85),Z1811,(R Z2906 u116 116)⟩,⟨⟨(R u12 Z460 12),Z4009,(R u12 Z460 12),(R u12 Z460 12)⟩,Z1224,Z2047,(R Z3182 u64 64)⟩,⟨⟨Z691,Z4086,Z691,Z691⟩,(R Z1441 u76 76),Z2359,Z3458⟩,⟨Z923,Z1574,(R u52 Z2652 52),Z3719⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3955,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1110 85),(R u101 Z1890 101),(R u121 Z2935 121)⟩,⟨⟨(R Z507 u76 76),Z4028,(R Z507 u76 76),(R Z507 u76 76)⟩,(R u121 Z1271 121),(R u121 Z2102 121),(R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64)⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R Z4117 u42 42),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,Z1500,Z2412,Z3524⟩,⟨Z954,Z1637,Z2764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3816,(R u1 Z9 1),(R u1 Z9 1)⟩,Z968,Z1644,Z2776⟩,⟨⟨Z284,Z3962,Z284,Z284⟩,(R u21 Z1130 21),(R u101 Z1898 101),(R u121 Z2940 121)⟩,⟨⟨(R u12 Z515 12),Z4034,(R u12 Z515 12),(R u12 Z515 12)⟩,(R (R Z1311 u28 28) u58 58),(R u108 Z2147 108),Z3302⟩,⟨⟨Z753,(R Z4122 u42 42),Z753,Z753⟩,Z1507,(R Z2431 u127 127),Z3551⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3863,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u52 Z1005 52),(R u101 (R u65 Z1692 65) 101),(R u63 Z2815 63)⟩,⟨⟨Z346,Z3979,Z346,Z346⟩,(R u85 Z1169 85),(R u37 Z1959 37),(R u121 Z3027 121)⟩,⟨⟨Z558,(R Z4054 u42 42),Z558,Z558⟩,Z1341,(R u108 Z2261 108),Z3321⟩,⟨⟨Z817,Z4141,Z817,Z817⟩,Z1532,(R u52 Z2554 52),Z3611⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3896,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1048 21),Z1783,Z2869⟩,⟨⟨(R u1 Z408 1),Z3998,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1213,Z2011,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z651,Z4072,Z651,Z651⟩,Z1393,Z2329,Z3417⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4159,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1554,Z2636,Z3663⟩⟩,⟨⟨⟨Z139,Z3943,Z139,Z139⟩,(R u21 Z1080 21),(R u100 Z1851 100),(R Z2911 u116 116)⟩,⟨⟨(R u12 Z473 12),Z4014,(R u12 Z473 12),(R u12 Z473 12)⟩,Z1229,(R u100 Z2054 100),Z3192⟩,⟨⟨Z701,Z4091,Z701,Z701⟩,(R u21 Z1449 21),Z2368,Z3495⟩,⟨Z928,Z1587,(R u52 Z2662 52),Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3824,(R u65 Z22 65),(R u65 Z22 65)⟩,Z972,Z1651,Z2793⟩,⟨⟨Z293,Z3966,Z293,Z293⟩,(R u21 Z1141 21),(R u37 Z1908 37),(R u121 Z2944 121)⟩,⟨⟨(R u12 Z519 12),(R Z4039 u42 42),(R u12 Z519 12),(R u12 Z519 12)⟩,Z1316,Z2170,Z3306⟩,⟨⟨Z762,Z4127,Z762,Z762⟩,Z1514,Z2435,Z3568⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3873,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1017,(R (R Z1734 u36 36) u42 42),Z2829⟩,⟨⟨Z353,Z3984,Z353,Z353⟩,Z1182,(R u37 Z1971 37),(R u121 Z3041 121)⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z4058,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,(R (R Z1366 u28 28) u59 59),Z2276,Z3327⟩,⟨⟨(R Z825 u76 76),Z4145,(R Z825 u76 76),(R Z825 u76 76)⟩,Z1538,(R Z2588 u116 116),Z3615⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3902,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1061 85),(R u100 Z1797 100),Z2887⟩,⟨⟨(R u65 Z437 65),Z4002,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1217,Z2026,(R Z3155 u127 127)⟩,⟨⟨(R Z669 u69 69),Z4076,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1425,Z2343,Z3436⟩,⟨Z898,(R u63 Z1562 63),(R Z2643 u116 116),Z3670⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3947,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u85 Z1103 85),(R u108 (R u100 Z1862 100) 108),(R u57 Z2928 57)⟩,⟨⟨Z492,Z4020,Z492,Z492⟩,(R u57 Z1239 57),Z2061,Z3204⟩,⟨⟨Z712,Z4097,Z712,Z712⟩,(R u85 Z1481 85),Z2372,Z3510⟩,⟨Z933,(R Z1603 u127 127),(R u37 (R u21 Z2719 21) 37),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3833,(R u65 Z27 65),(R u65 Z27 65)⟩,Z982,Z1656,Z2797⟩,⟨⟨Z300,Z3971,Z300,Z300⟩,(R u21 Z1145 21),(R u101 Z1936 101),(R u121 Z2975 121)⟩,⟨⟨Z528,Z4043,Z528,Z528⟩,Z1328,(R (R (R Z2195 u44 44) u47 47) u59 59),Z3310⟩,⟨⟨Z774,Z4131,Z774,Z774⟩,Z1518,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3574⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3878,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1036,(R u100 Z1752 100),Z2851⟩,⟨⟨(R Z379 u16 16),Z3988,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1193,(R u101 Z1987 101),Z3091⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z4062,(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,Z1375,(R Z2299 u47 47),Z3335⟩,⟨⟨Z830,Z4150,Z830,Z830⟩,Z1542,Z2592,Z3619⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3909,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1066 85),(R u100 Z1801 100),Z2894⟩,⟨⟨(R u65 Z450 65),Z4006,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1221,(R u100 Z2043 100),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z688,Z4083,Z688,Z688⟩,Z1433,(R Z2351 u42 42),Z3447⟩,⟨Z920,(R u63 Z1571 63),(R u52 Z2648 52),Z3704⟩⟩,⟨⟨⟨Z173,Z3952,Z173,Z173⟩,(R u85 Z1107 85),(R u37 Z1879 37),(R u121 Z2932 121)⟩,⟨⟨Z504,Z4025,Z504,Z504⟩,(R u57 Z1251 57),(R Z2086 u42 42),Z3208⟩,⟨⟨Z721,(R Z4114 u42 42),Z721,Z721⟩,(R u85 Z1490 85),Z2376,Z3519⟩,⟨Z944,(R (R (R Z1629 u16 16) u28 28) u64 64),(R u101 (R u85 Z2745 85) 101),Z3761⟩⟩⟩,⟨⟨⟨⟨Z35,Z3859,Z35,Z35⟩,Z989,(R u37 (R u1 Z1666 1) 37),Z2804⟩,⟨⟨Z335,Z3975,Z335,Z335⟩,(R u85 Z1159 85),(R u101 Z1940 101),(R u121 Z2979 121)⟩,⟨⟨Z551,Z4048,Z551,Z551⟩,Z1337,(R u108 Z2252 108),(R Z3315 u127 127)⟩,⟨⟨Z806,Z4136,Z806,Z806⟩,Z1525,Z2511,Z3598⟩⟩,⟨⟨⟨Z88,Z3882,Z88,Z88⟩,(R Z1040 u116 116),Z1758,Z2859⟩,⟨⟨Z403,Z3992,Z403,Z403⟩,Z1200,(R u101 Z1998 101),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R Z644 u5 5),(R Z4068 u42 42),(R Z644 u5 5),(R Z644 u5 5)⟩,Z1389,(R u101 Z2313 101),Z3351⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4155,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1546,(R u52 Z2601 52),Z3645⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3916,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 (R Z1075 u69 69) 85),Z1817,(R Z2907 u116 116)⟩,⟨⟨(R u12 Z462 12),Z4010,(R u12 Z462 12),(R u12 Z462 12)⟩,Z1225,(R u100 Z2049 100),(R Z3183 u58 58)⟩,⟨⟨(R Z692 u16 16),Z4087,(R Z692 u16 16),(R Z692 u16 16)⟩,(R Z1443 u76 76),Z2361,Z3460⟩,⟨Z924,Z1580,(R u52 Z2654 52),Z3722⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3957,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1111 85),(R u101 Z1891 101),(R u121 Z2936 121)⟩,⟨⟨(R Z508 u76 76),Z4029,(R Z508 u76 76),(R Z508 u76 76)⟩,(R u121 Z1274 121),(R u121 Z2106 121),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R Z4118 u42 42),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,Z1501,Z2417,Z3525⟩,⟨Z956,Z1639,Z2767,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3820,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z969,Z1645,Z2790⟩,⟨⟨Z287,Z3963,Z287,Z287⟩,(R u21 Z1131 21),(R u101 Z1901 101),(R u121 Z2941 121)⟩,⟨⟨(R u12 Z516 12),Z4035,(R u12 Z516 12),(R u12 Z516 12)⟩,(R (R Z1312 u28 28) u58 58),(R u108 Z2154 108),Z3303⟩,⟨⟨Z754,Z4124,Z754,Z754⟩,Z1511,(R Z2432 u127 127),Z3563⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3864,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u52 Z1008 52),(R u101 (R u65 Z1698 65) 101),(R u63 Z2823 63)⟩,⟨⟨(R Z348 u69 69),Z3981,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u85 Z1170 85),(R u37 Z1961 37),(R u121 Z3029 121)⟩,⟨⟨(R Z560 u76 76),Z4055,(R Z560 u76 76),(R Z560 u76 76)⟩,(R (R Z1363 u28 28) u59 59),(R u108 (R u100 Z2263 100) 108),Z3322⟩,⟨⟨Z818,Z4142,Z818,Z818⟩,Z1533,(R Z2566 u58 58),Z3612⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3897,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1052 21),Z1785,(R u52 Z2871 52)⟩,⟨⟨(R u1 Z415 1),Z3999,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1214,Z2019,(R u121 Z3137 121)⟩,⟨⟨Z654,Z4073,Z654,Z654⟩,Z1421,Z2332,Z3432⟩,⟨⟨Z883,Z4162,Z883,Z883⟩,(R u63 Z1557 63),Z2639,Z3665⟩⟩,⟨⟨⟨Z141,Z3944,Z141,Z141⟩,(R u21 Z1081 21),(R u108 (R u100 Z1853 100) 108),(R u57 Z2924 57)⟩,⟨⟨Z476,Z4017,Z476,Z476⟩,Z1230,(R u100 Z2055 100),Z3198⟩,⟨⟨Z705,Z4093,Z705,Z705⟩,(R u21 Z1455 21),Z2369,Z3500⟩,⟨Z929,Z1591,(R u52 Z2665 52),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3825,(R u65 Z23 65),(R u65 Z23 65)⟩,Z979,Z1653,Z2794⟩,⟨⟨(R Z296 u69 69),Z3967,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1142 21),(R u37 Z1913 37),(R u121 Z2945 121)⟩,⟨⟨(R u12 Z520 12),Z4040,(R u12 Z520 12),(R u12 Z520 12)⟩,Z1322,(R (R (R Z2191 u44 44) u47 47) u59 59),Z3307⟩,⟨⟨Z766,Z4128,Z766,Z766⟩,Z1515,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3569⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3874,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1020,(R u100 Z1749 100),Z2838⟩,⟨⟨Z360,Z3985,Z360,Z360⟩,Z1187,(R u37 Z1974 37),Z3052⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z4059,(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,Z1369,(R u37 Z2281 37),Z3328⟩,⟨⟨(R Z826 u76 76),Z4146,(R Z826 u76 76),(R Z826 u76 76)⟩,Z1539,(R Z2589 u116 116),Z3616⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3903,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1062 85),(R u100 Z1798 100),Z2888⟩,⟨⟨(R u65 Z441 65),Z4003,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1218,Z2031,Z3158⟩,⟨⟨(R Z670 u69 69),Z4077,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1427,Z2344,Z3437⟩,⟨Z901,(R u63 Z1563 63),(R Z2644 u116 116),Z3680⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3948,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u85 Z1104 85),(R (R u100 Z1867 100) u116 116),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z495,Z4021,Z495,Z495⟩,(R u57 Z1242 57),Z2064,Z3205⟩,⟨⟨Z718,Z4098,Z718,Z718⟩,(R u85 Z1482 85),Z2373,Z3512⟩,⟨Z934,(R Z1605 u127 127),(R u37 (R u21 Z2720 21) 37),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3835,(R u65 Z31 65),(R u65 Z31 65)⟩,Z983,Z1657,Z2799⟩,⟨⟨Z331,Z3972,Z331,Z331⟩,Z1154,(R u101 Z1937 101),(R u121 Z2976 121)⟩,⟨⟨Z531,Z4044,Z531,Z531⟩,Z1331,(R u108 Z2205 108),(R Z3311 u127 127)⟩,⟨⟨Z775,Z4133,Z775,Z775⟩,Z1519,(R u108 Z2474 108),Z3575⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3879,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1037 u116 116),(R u100 Z1753 100),(R Z2853 u127 127)⟩,⟨⟨Z400,Z3989,Z400,Z400⟩,Z1196,(R u101 Z1995 101),(R u108 Z3097 108)⟩,⟨⟨Z618,Z4063,Z618,Z618⟩,Z1384,(R u101 Z2304 101),Z3337⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4151,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1543,(R Z2593 u116 116),Z3620⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3910,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1068 85),Z1808,Z2900⟩,⟨⟨Z455,Z4007,Z455,Z455⟩,Z1222,(R u100 Z2044 100),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z689,Z4084,Z689,Z689⟩,Z1435,(R Z2354 u42 42),Z3449⟩,⟨Z921,(R u63 Z1572 63),(R u52 Z2649 52),Z3716⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3953,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1108 85),(R u37 (R Z1888 u5 5) 37),(R u121 Z2933 121)⟩,⟨⟨Z505,Z4026,Z505,Z505⟩,(R u121 Z1265 121),(R u121 Z2096 121),Z3209⟩,⟨⟨Z722,(R Z4115 u42 42),Z722,Z722⟩,(R u85 Z1493 85),Z2377,Z3521⟩,⟨Z945,(R (R (R Z1631 u16 16) u28 28) u64 64),(R u101 (R u85 Z2746 85) 101),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3860,(R u1 Z36 1),(R u1 Z36 1)⟩,Z990,(R u37 (R u1 Z1672 1) 37),Z2806⟩,⟨⟨Z336,Z3976,Z336,Z336⟩,(R u85 Z1166 85),(R u101 Z1941 101),(R u121 Z2980 121)⟩,⟨⟨Z554,Z4050,Z554,Z554⟩,Z1338,(R u108 (R u100 Z2254 100) 108),Z3317⟩,⟨⟨Z807,Z4137,Z807,Z807⟩,Z1527,(R u121 Z2516 121),Z3602⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3883,(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1041 u116 116),Z1763,Z2862⟩,⟨⟨Z404,(R Z3995 u42 42),Z404,Z404⟩,Z1201,(R u101 Z1999 101),(R u57 Z3111 57)⟩,⟨⟨Z645,Z4069,Z645,Z645⟩,Z1390,(R u101 Z2317 101),Z3352⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4156,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1547,(R u52 Z2604 52),Z3649⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3940,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1076,(R u100 Z1845 100),(R Z2908 u116 116)⟩,⟨⟨Z465,Z4011,Z465,Z465⟩,Z1226,(R u100 Z2050 100),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R Z693 u16 16),Z4088,(R Z693 u16 16),(R Z693 u16 16)⟩,(R Z1444 u76 76),Z2362,Z3467⟩,⟨Z925,Z1582,(R u52 Z2656 52),Z3724⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3958,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1112 85),(R u101 Z1894 101),(R u121 Z2937 121)⟩,⟨⟨(R Z509 u76 76),Z4030,(R Z509 u76 76),(R Z509 u76 76)⟩,(R u121 Z1277 121),(R u121 Z2109 121),(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64)⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R Z4119 u42 42),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,Z1503,Z2421,Z3540⟩,⟨Z959,Z1641,Z2768,Z3776⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
