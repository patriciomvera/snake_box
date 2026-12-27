import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s2751072 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138548935098396) (lf 57349) (lf 57349)) (lf 56627600613383) (lf 1712209) (lf 141303956054201)) (node (node (lf 92918464454789) (lf 16644751446) (lf 92918464454789) (lf 92918464454789)) (lf 16040468655) (lf 8255135771) (lf 3457297)) (node (lf 99516071190661) (lf 833265998702641304) (lf 53332690051153) (lf 3260741)) (node (lf 990879889489084564) (lf 14430101703) (lf 909419) (lf 3408241))) (node (node (node (lf 2483101701) (lf 98967321215016) (lf 2483101701) (lf 2483101701)) (lf 6715398561535624495238) (lf 5839167571) (lf 140754468831452)) (node (node (lf 112711552966797) (lf 139653412798566) (lf 112711552966797) (lf 112711552966797)) (lf 401453) (lf 68725718556749) (lf 3522841)) (node (lf 10256632912558071889926) (lf 368669) (lf 9445746397716005126304) (lf 3178833)) (node (lf 2214830105) (lf 1044949476048404616) (lf 1067481769849749676) (lf 3277179))) (node (node (node (lf 1543577607) (lf 139650057355316) (lf 1543577607) (lf 1543577607)) (lf 8560118005452542083208) (lf 1540278906820018198) (lf 140203706269886)) (node (lf 7674566190327676371080) (lf 1482805) (lf 139103053652125) (lf 3424553)) (node (lf 7896026202252887867526) (lf 140200551833775) (lf 13134568226422339960868) (lf 3277149)) (node (lf 123705863938193) (lf 5436448837) (lf 1144045712696787118) (lf 3539327))) (node (node (node (lf 7305658333200028598407) (lf 2031683) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879686309) (lf 14564384921) (lf 3318163)) (node (lf 15944596496389) (lf 105015642742935) (lf 140202833862875) (lf 3424567)) (node (lf 7969822190145161576596) (lf 55531042086981) (lf 130857387475110) (lf 3424613)) (node (lf 88253503491431971867082756) (lf 6376005711) (lf 1666398938913718322) (lf 125354526933016)))) (node (node (node (node (lf 1106053) (lf 12080930868) (lf 1106053) (lf 1106053)) (lf 88858040197222780681601030) (lf 6510223437) (lf 8389615675)) (node (node (lf 11342520453) (lf 126458870415456) (lf 11342520453) (lf 11342520453)) (lf 12819226767) (lf 122060556427418) (lf 3522835)) (node (lf 117108525670533) (lf 516155) (lf 1585320401457348688) (lf 3211591)) (node (lf 12819112087) (lf 14430036103) (lf 1958123) (lf 3506545))) (node (node (node (lf 4630683653) (lf 100067638165556) (lf 4630683653) (lf 4630683653)) (lf 26940786663461) (lf 5839151123) (lf 1720444884832075870)) (node (node (lf 11745239183) (lf 16913358972) (lf 11745239183) (lf 11745239183)) (lf 401425) (lf 123709890978005) (lf 3326235)) (node (lf 118207768879251) (lf 4228341815) (lf 106993846205060452603936802) (lf 3375445)) (node (lf 2214797329) (lf 647245) (lf 7449927727) (lf 3391869))) (node (node (node (lf 2617434119) (lf 125356540198966) (lf 2617434119) (lf 2617434119)) (lf 10994736881380318609442) (lf 122060287959238) (lf 141304224751841)) (node (lf 1543675923) (lf 1387137825643986964) (lf 9298167940976408625308) (lf 3195179)) (node (lf 10330320810210796666888) (lf 516145) (lf 61029808365639) (lf 3318163)) (node (lf 811043) (lf 7315497029) (lf 7047094321) (lf 13087408144))) (node (node (node (lf 13745036271621) (lf 17047249022) (lf 13745036271621) (lf 13745036271621)) (lf 1062946280693858444) (lf 14564368537) (lf 3449251)) (node (lf 46732801155093) (lf 101167352037526) (lf 15101321431) (lf 3211583)) (node (lf 1270064576834273307) (lf 14295867589) (lf 7047274537) (lf 3359079)) (node (lf 99517145063557) (lf 7449862223) (lf 2039989) (lf 138548666662936)))) (node (node (node (node (lf 1204359) (lf 15033720928) (lf 1204359) (lf 1204359)) (lf 96218610196615) (lf 15101206735) (lf 114248139091603012690067514)) (node (node (lf 11342651529) (lf 139653010145376) (lf 11342651529) (lf 11342651529)) (lf 1450033) (lf 53332555816989) (lf 3211543)) (node (lf 1237015) (lf 12819325083) (lf 1585320401323032608) (lf 3162443)) (node (lf 14966546575) (lf 14564335815) (lf 7315693613) (lf 3424627))) (node (node (node (lf 11074084997) (lf 117659824472116) (lf 11074084997) (lf 11074084997)) (lf 10920940888539839889416) (lf 1531274456545771540) (lf 14093884496544365527102)) (node (lf 927837190414786694) (lf 97318457409680) (lf 139103053766813) (lf 3309861)) (node (lf 100615582834823) (lf 8523341871) (lf 59930430971973) (lf 3490133)) (node (lf 10805813401) (lf 1695949) (lf 69826438291535) (lf 3506557))) (node (node (node (lf 10134560903) (lf 138550679928886) (lf 10134560903) (lf 10134560903)) (lf 1925295) (lf 999917878962077846) (lf 141304157634784)) (node (lf 10403094675) (lf 34638307581975) (lf 53332690001999) (lf 3326251)) (node (lf 1261025489527668744) (lf 175926021586976) (lf 13208337187768711561254) (lf 3440993)) (node (lf 29140078370853) (lf 14027432133) (lf 1657385142991847472) (lf 85772107743256))) (node (node (node (lf 9740061023700435124228) (lf 126458065109076) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 7449485359) (lf 16711884953) (lf 3383707)) (node (lf 83417800140907063963435012) (lf 136901614297269) (lf 140202699612375) (lf 3408193)) (node (lf 14698111123) (lf 14295801989) (lf 16712016103) (lf 3506535)) (node (lf 8412526037914533249156) (lf 14966989007) (lf 1876149) (lf 100066027552796)))) (node (node (node (node (lf 1597587) (lf 2031779) (lf 1597587) (lf 1597587)) (lf 127004935774343) (lf 14027432081) (lf 8389501021)) (node (node (lf 95118293082253) (lf 139653278580836) (lf 95118293082253) (lf 95118293082253)) (lf 3288719377) (lf 53332555767837) (lf 3408153)) (node (lf 47830433718279) (lf 1024059) (lf 141302345375905) (lf 3293515)) (node (lf 999903581619568790) (lf 15638143185) (lf 110016824868412175078228012) (lf 3162491))) (node (node (node (lf 13221666949) (lf 12080472116) (lf 13221666949) (lf 13221666949)) (lf 128105521160359) (lf 1761367) (lf 140754603065566)) (node (lf 82209907429036952849055752) (lf 3959857203) (lf 139103322218701) (lf 3309863)) (node (lf 14429642899) (lf 12819325111) (lf 13134568226422340206660) (lf 3424599)) (node (lf 15100813465) (lf 1794255) (lf 140203773452463) (lf 3408255))) (node (node (node (lf 11208351879) (lf 14362894422) (lf 11208351879) (lf 11208351879)) (lf 7315267629) (lf 15101272279) (lf 3227907)) (node (lf 15944596496403) (lf 1396149973036613654) (lf 69825364418639) (lf 3506485)) (node (lf 101715094446217) (lf 811075) (lf 130857454854342) (lf 3539297)) (node (lf 55528088969221) (lf 15906480269) (lf 1007667) (lf 13087473688))) (node (node (node (lf 92919001325703) (lf 139652204838996) (lf 92919001325703) (lf 92919001325703)) (lf 7449600047) (lf 8255152219) (lf 3293449)) (node (lf 99516339626131) (lf 101716973658265) (lf 14967038159) (lf 3522881)) (node (lf 121506572230805) (lf 56630687948871) (lf 15638241449) (lf 3342701)) (node (lf 25841275035655) (lf 13893165199) (lf 17249018041) (lf 123155772080156))))) (node (node (node (node (node (lf 155653) (lf 139648446742556) (lf 155653) (lf 155653)) (lf 30239724199943) (lf 6510223439) (lf 1153058409375531192)) (node (node (lf 9731907717) (lf 138552827412566) (lf 9731907717) (lf 9731907717)) (lf 12819226791) (lf 14967087323) (lf 3522833)) (node (lf 117108257235077) (lf 1116994424628740264) (lf 53332690051105) (lf 3293509)) (node (lf 990879889489084556) (lf 15503843527) (lf 876643) (lf 3441009))) (node (node (node (lf 4630585349) (lf 13087604776) (lf 4630585349) (lf 4630585349)) (lf 8486285992611741450374) (lf 6107603027) (lf 2089087)) (node (node (lf 918828891648401540) (lf 2031723) (lf 918828891648401540) (lf 918828891648401540)) (lf 3288670225) (lf 68725718556701) (lf 3162395)) (node (lf 10256777044238822162438) (lf 1024045) (lf 9445746397715736690848) (lf 3211601)) (node (lf 53328528777241) (lf 1044953874094915720) (lf 1957999) (lf 3309947))) (node (node (node (lf 2617319431) (lf 13087719478) (lf 2617319431) (lf 2617319431)) (lf 8560118009301034123400) (lf 1540282755446259734) (lf 141304359002361)) (node (lf 7674638256168252850316) (lf 3557187621) (lf 9298167940976811344076) (lf 3457321)) (node (lf 1253401) (lf 17114325175) (lf 1062977070777794724) (lf 3293533)) (node (lf 123705863905425) (lf 6241787981) (lf 7449976913) (lf 85771570872336))) (node (node (node (lf 1122313) (lf 2031811) (lf 1122313) (lf 1122313)) (lf 11879686285) (lf 136903762043033) (lf 3326211)) (node (lf 46731190542357) (lf 855785096552431766) (lf 15101321435) (lf 3473719)) (node (lf 7969822186296669536392) (lf 55531042021381) (lf 1908841) (lf 3457381)) (node (lf 88255274378863047984037892) (lf 7449747535) (lf 2072825) (lf 126454038577176)))) (node (node (node (node (lf 1204357) (lf 12215148598) (lf 1204357) (lf 1204357)) (lf 88859811084653856798556166) (lf 53331750395921) (lf 8523833435)) (node (node (lf 92919001391241) (lf 15772418144) (lf 92919001391241) (lf 92919001391241)) (lf 16040583343) (lf 1810525) (lf 3178773)) (node (lf 117110136348821) (lf 483379) (lf 1585320401457348640) (lf 3227975)) (node (lf 10403111055) (lf 15503777927) (lf 1941613) (lf 3539313))) (node (node (node (lf 4630814725) (lf 12080144436) (lf 4630814725) (lf 4630814725)) (lf 22542605918217) (lf 1744981) (lf 1720444884832075838)) (node (node (lf 13892722831) (lf 16913465468) (lf 13892722831) (lf 13892722831)) (lf 97318524493969) (lf 139103322218715) (lf 3178789)) (node (lf 10268893319) (lf 8523341883) (lf 1876069) (lf 3391829)) (node (lf 53328528744465) (lf 745549) (lf 8523735119) (lf 3416479))) (node (node (node (lf 4764917767) (lf 126456051843126) (lf 4764917767) (lf 4764917767)) (lf 1433773) (lf 999917878962077846) (lf 141304291885304)) (node (lf 5570224147) (lf 12148056213) (lf 1826911) (lf 3244331)) (node (lf 1261025489527685140) (lf 516129) (lf 61029808136231) (lf 3342687)) (node (lf 1351843) (lf 5167947789) (lf 1657385143260479568) (lf 123154966773776))) (node (node (node (lf 22541666164741) (lf 117661971955796) (lf 22541666164741) (lf 22541666164741)) (lf 1433647) (lf 16711950553) (lf 3514795)) (node (lf 46731190509573) (lf 104465886920854) (lf 140202833862863) (lf 3277119)) (node (lf 10537361555) (lf 15369609413) (lf 7047258153) (lf 3408231)) (node (lf 125905424130181) (lf 6375989263) (lf 2072805) (lf 139648178307096)))) (node (node (node (node (lf 1335431) (lf 15302156388) (lf 1335431) (lf 1335431)) (lf 127005338443943) (lf 14027448465) (lf 2072701)) (node (node (lf 9887652997286160605188) (lf 126459138850916) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 3288719401) (lf 68725718605909) (lf 3277079)) (node (lf 30238247673875) (lf 12752216218) (lf 141302345490641) (lf 3195211)) (node (lf 12819030159) (lf 14027382921) (lf 8389501005) (lf 3539315))) (node (node (node (lf 13221568645) (lf 123157382692916) (lf 13221568645) (lf 13221568645)) (lf 10920940892388331929608) (lf 1531270608053633044) (lf 141304358887647)) (node (lf 44533509398537) (lf 97318457376912) (lf 123709890928845) (lf 3326245)) (node (lf 118207768879239) (lf 69823216705591) (lf 59930430971941) (lf 3539285)) (node (lf 10805813393) (lf 1679555) (lf 69826438291503) (lf 3539325))) (node (node (node (lf 11208302727) (lf 139650191573046) (lf 11208302727) (lf 11208302727)) (lf 1053944579064430754) (lf 122060220711062) (lf 3162371)) (node (lf 10403111059) (lf 1396149973036711974) (lf 69825498701911) (lf 3375413)) (node (lf 101715094462613) (lf 565315) (lf 13208364209916567142438) (lf 3473761)) (node (lf 55528357437477) (lf 14832771277) (lf 1657384043480219696) (lf 10939990040))) (node (node (node (lf 84122371432583) (lf 15772319828) (lf 84122371432583) (lf 84122371432583)) (lf 4228243495) (lf 9150593986187843240088) (lf 3178761)) (node (lf 83418980840616371454885892) (lf 101717107875993) (lf 14967070935) (lf 3440961)) (node (lf 1286173) (lf 15369543813) (lf 136904835915945) (lf 3539303)) (node (lf 8412526040113556504708) (lf 16040730831) (lf 1745077) (lf 13087506460)))) (node (node (node (node (lf 873787397950718084) (lf 16912449571) (lf 873787397950718084) (lf 873787397950718084)) (lf 100617059360903) (lf 123709085556881) (lf 1711436586065690716)) (node (node (lf 112710479126669) (lf 15435915366) (lf 112710479126669) (lf 112710479126669)) (lf 401455) (lf 68725987057741) (lf 3424537)) (node (lf 47832447000599) (lf 434221) (lf 9445746397716005191888) (lf 3342667)) (node (lf 999903581619568782) (lf 14564335753) (lf 139104127590605) (lf 3187075))) (node (node (node (lf 13221798021) (lf 15772057652) (lf 13221798021) (lf 13221798021)) (lf 6789194545579406164104) (lf 52232641372183) (lf 140754603065534)) (node (lf 114908697059469) (lf 3557187603) (lf 123709890863261) (lf 3326247)) (node (lf 12282159239) (lf 140200551866551) (lf 13134568226422340206628) (lf 3473751)) (node (lf 15100813457) (lf 1794243) (lf 140203773255855) (lf 3441023))) (node (node (node (lf 11208417415) (lf 15033983072) (lf 11208417415) (lf 11208417415)) (lf 368677) (lf 136904298930391) (lf 3252619)) (node (lf 29138736029715) (lf 11437260579116744491030) (lf 12913288357932669026382) (lf 3522869)) (node (lf 119309428007061) (lf 1614019) (lf 130857454854310) (lf 3342691)) (node (lf 55528894341157) (lf 8707854109071898083468) (lf 811091) (lf 116558433779736))) (node (node (node (lf 10268778631) (lf 123159664394326) (lf 10268778631) (lf 10268778631)) (lf 11879702695) (lf 6241869851) (lf 3326217)) (node (lf 86321931657349) (lf 136901614280873) (lf 17114587351) (lf 3547567)) (node (lf 121506572230797) (lf 56630687883271) (lf 16712016041) (lf 3285391)) (node (lf 56628003282983) (lf 16040845519) (lf 16712016057) (lf 125354795368476))))) (node (node (node (node (node (lf 155655) (lf 11275624488) (lf 155655) (lf 155655)) (lf 56628540203047) (lf 53331750412305) (lf 8523849851)) (node (node (lf 92919001325701) (lf 139652339056726) (lf 92919001325701) (lf 92919001325701)) (lf 11745419407) (lf 14832853147) (lf 3358995)) (node (lf 117110136316053) (lf 1116994424628641944) (lf 53332689952801) (lf 3342661)) (node (lf 990879889489035404) (lf 13893165191) (lf 1007723) (lf 3457393))) (node (node (node (lf 1409392645) (lf 16644374568) (lf 1409392645) (lf 1409392645)) (lf 8486322024707295297670) (lf 5704933395) (lf 69827243532351)) (node (node (lf 1216014783430647814) (lf 2031851) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 401449) (lf 105181121531399715726917660) (lf 3195163)) (node (lf 10268893331) (lf 1024029) (lf 9445746396616225063072) (lf 3293521)) (node (lf 2214830097) (lf 1044953874766020744) (lf 8523735143) (lf 3342715))) (node (node (node (lf 4764803079) (lf 116560447045686) (lf 4764803079) (lf 4764803079)) (lf 8560118009301034107016) (lf 12617996332616565440534) (lf 141304359002337)) (node (lf 7674638256168252850312) (lf 29140480991253) (lf 9298167940976811344028) (lf 3522857)) (node (lf 18143619768329) (lf 17114325167) (lf 1892455) (lf 3342685)) (node (lf 303139) (lf 7315529805) (lf 7449976881) (lf 10939924496))) (node (node (node (lf 13745036271623) (lf 16912449603) (lf 13745036271623) (lf 13745036271623)) (lf 11611185293) (lf 15101272277) (lf 3350935)) (node (lf 29138736029701) (lf 104465954168998) (lf 123710025162959) (lf 3506487)) (node (lf 7969822190145161576584) (lf 11953868503918561476612) (lf 7047274597) (lf 3506533)) (node (lf 99517413531813) (lf 6375989319) (lf 2040037) (lf 15771828248)))) (node (node (node (node (lf 1335429) (lf 14228414548) (lf 1335429) (lf 1335429)) (lf 88859811120685952352403462) (lf 6510223377) (lf 8523833403)) (node (node (lf 10268844169) (lf 16644833376) (lf 10268844169) (lf 10268844169)) (lf 16040452239) (lf 53332555817045) (lf 3227925)) (node (lf 7822230218758660702340) (lf 1007675) (lf 12986944728738600452128) (lf 3293511)) (node (lf 12819062935) (lf 127008023044231) (lf 8389501029) (lf 3359091))) (node (node (node (lf 9463472261) (lf 13087703092) (lf 9463472261) (lf 9463472261)) (lf 26940786647049) (lf 51132995510293) (lf 1720444884831944766)) (node (node (lf 11745222791) (lf 17047683198) (lf 11745222791) (lf 11745222791)) (lf 97318390276241) (lf 123709890977949) (lf 3195173)) (node (lf 12282175639) (lf 4228309039) (lf 59930162520133) (lf 3424597)) (node (lf 6509830169) (lf 745551) (lf 8523735087) (lf 3441021))) (node (node (node (lf 4765048839) (lf 12214689846) (lf 4765048839) (lf 4765048839)) (lf 1532077) (lf 122060287959190) (lf 141304291885280)) (node (lf 82814444134824463330082835) (lf 101167217803412) (lf 53332690034775) (lf 3260715)) (node (lf 1261021641035644936) (lf 4228259873) (lf 13208364209916567371846) (lf 3375457)) (node (lf 1368227) (lf 7315628109) (lf 1657385143260479536) (lf 16644177936))) (node (node (node (lf 22541666230281) (lf 123159530176596) (lf 22541666230281) (lf 22541666230281)) (lf 3288719399) (lf 15101272217) (lf 3547567)) (node (lf 46732801187861) (lf 101717107974313) (lf 15101321423) (lf 3350935)) (node (lf 12550643867) (lf 13758931077) (lf 136904835916005) (lf 3424615)) (node (lf 99517413499013) (lf 100949364644900102929432590) (lf 2072789) (lf 10940022812)))) (node (node (node (node (lf 1597575) (lf 15436374118) (lf 1597575) (lf 1597575)) (lf 100616656707719) (lf 123709085573265) (lf 8389615725)) (node (node (lf 9887797121271134789636) (lf 16644866148) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 26941189333009) (lf 53332555767885) (lf 3293463)) (node (lf 47830433718291) (lf 483381) (lf 141302345474265) (lf 3244363)) (node (lf 855771900466610318) (lf 14564253833) (lf 68726792429645) (lf 3252619))) (node (node (node (lf 11074117765) (lf 125356405981236) (lf 11074117765) (lf 11074117765)) (lf 10920940892388331913224) (lf 1531274456545656852) (lf 141304358887615)) (node (lf 82209907356971112272592904) (lf 97318323159184) (lf 139103322218709) (lf 3211559)) (node (lf 118209782161559) (lf 69823216672815) (lf 57731139018789) (lf 3359063)) (node (lf 15100813469) (lf 1794253) (lf 110621361574202983892762670) (lf 3359103))) (node (node (node (lf 13355786375) (lf 14227767363) (lf 13355786375) (lf 13355786375)) (lf 1417261) (lf 14564384981) (lf 3187075)) (node (lf 84672462880915) (lf 1396149973036711958) (lf 69825498701903) (lf 3391797)) (node (lf 101715631349911) (lf 581699) (lf 128108608413863) (lf 3490145)) (node (lf 29139809902597) (lf 14832738501) (lf 1007715) (lf 98966247473176))) (node (node (node (lf 92918464454791) (lf 16644735060) (lf 92918464454791) (lf 92918464454791)) (lf 7449468967) (lf 1794139) (lf 3211529)) (node (lf 86321931657363) (lf 136901614297257) (lf 17114587355) (lf 3473729)) (node (lf 6241361941) (lf 8412670172895966150788) (lf 15638257833) (lf 3178861)) (node (lf 1368103) (lf 14966972615) (lf 17249018089) (lf 116558702215196)))) (node (node (node (node (lf 1089541) (lf 16912769148) (lf 1089541) (lf 1089541)) (lf 127005875364007) (lf 15101206673) (lf 17249050845)) (node (node (lf 95118293049477) (lf 16644882534) (lf 95118293049477) (lf 95118293049477)) (lf 3288703017) (lf 53332555702301) (lf 3473689)) (node (lf 47832446984211) (lf 434205) (lf 8302034753247350751392) (lf 3457357)) (node (lf 999903581619536014) (lf 1044953874766020804) (lf 139104127590573) (lf 3219847))) (node (node (node (lf 7231862348606289805445) (lf 16644472884) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8560118009301034123428) (lf 1540282755446358086) (lf 140754602934462)) (node (lf 114908697059465) (lf 3959873587) (lf 139103322218653) (lf 3375401)) (node (lf 14429642887) (lf 17114325179) (lf 13134550210374361710628) (lf 3490135)) (node (lf 88521223381137) (lf 1053962173398220994) (lf 1144045712696983726) (lf 3473791))) (node (node (node (lf 13355901063) (lf 15302418532) (lf 13355901063) (lf 13355901063)) (lf 892973) (lf 123709622509721) (lf 3260675)) (node (lf 46730922074131) (lf 105015777091751) (lf 12913288357382577635406) (lf 3359031)) (node (lf 6789122479188201341064) (lf 1630403) (lf 1071984270166769830) (lf 3375461)) (node (lf 55528357404677) (lf 1695823) (lf 811059) (lf 117657945423896))) (node (node (node (lf 11342520455) (lf 126458199326806) (lf 11342520455) (lf 11342520455)) (lf 12819243183) (lf 6376087635) (lf 3178765)) (node (lf 99516339658901) (lf 136901614280857) (lf 17114587343) (lf 3178821)) (node (lf 720662262378037388) (lf 12027664488512300269574) (lf 1117020816129425576) (lf 3342703)) (node (lf 30239321546759) (lf 16040714383) (lf 141303956185305) (lf 126454307012636))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12080021539) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628540137479) (lf 5436465169) (lf 8389615707)) (node (node (lf 10268778629) (lf 125359358771296) (lf 10268778629) (lf 10268778629)) (lf 16040452263) (lf 14967070875) (lf 3391763)) (node (lf 99516339626117) (lf 1116994424494424216) (lf 53332555735073) (lf 3162439)) (node (lf 10805797015) (lf 15503909063) (lf 1941739) (lf 3482023))) (node (node (node (lf 2483200005) (lf 138549740404776) (lf 2483200005) (lf 2483200005)) (lf 1384489) (lf 6107619411) (lf 69826438225983)) (node (node (lf 9731956871) (lf 16912449643) (lf 9731956871) (lf 9731956871)) (lf 3288670225) (lf 105181121517887267174711324) (lf 3277083)) (node (lf 100615582834835) (lf 1564735) (lf 6913040483) (lf 3342673)) (node (lf 6509830173) (lf 1044953874766004360) (lf 7449927759) (lf 3375485))) (node (node (node (lf 2617368583) (lf 123157516910646) (lf 2617368583) (lf 2617368583)) (lf 385069) (lf 122610110881991) (lf 141304358969569)) (node (lf 7674638256168252833928) (lf 3557072917) (lf 9298154428528259072156) (lf 3162411)) (node (lf 18143619751945) (lf 1144019321196298414) (lf 57731273252903) (lf 3211615)) (node (lf 319523) (lf 6241755205) (lf 7449944113) (lf 98965710602256))) (node (node (node (lf 22541666164743) (lf 16913031292) (lf 22541666164743) (lf 22541666164743)) (lf 15906218125) (lf 16711885013) (lf 3416479)) (node (lf 46730922074117) (lf 104465954168982) (lf 140202833862871) (lf 3522871)) (node (lf 7969822190145161560200) (lf 11953940561512599404548) (lf 57731273498665) (lf 3539301)) (node (lf 95119098552453) (lf 7449731143) (lf 2040021) (lf 16644243480)))) (node (node (node (node (lf 1597573) (lf 14362632278) (lf 1597573) (lf 1597573)) (lf 100617059377319) (lf 12396644407632502292496) (lf 8255135803)) (node (node (lf 11342585993) (lf 138553498501216) (lf 11342585993) (lf 11342585993)) (lf 8781505959783715618958) (lf 68725987057755) (lf 3277077)) (node (lf 7822230220957683957892) (lf 8254906427) (lf 1585320401457250336) (lf 3342663)) (node (lf 12819062927) (lf 8486466157489704943750) (lf 7315693645) (lf 3391859))) (node (node (node (lf 10000343173) (lf 116560312827956) (lf 10000343173) (lf 10000343173)) (lf 10920940892388331929636) (lf 1531274456545771588) (lf 1720444884026638398)) (node (node (lf 13892706439) (lf 139654889193596) (lf 13892706439) (lf 13892706439)) (lf 97318457409704) (lf 121510733455517) (lf 3227941)) (node (lf 14429659287) (lf 8523341879) (lf 55531981545509) (lf 3473749)) (node (lf 6509830161) (lf 12175328519692063703106) (lf 7449731119) (lf 3473789))) (node (node (node (lf 79187223900077411688054791) (lf 16644489270) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 1532079) (lf 118761685827734) (lf 141304291852512)) (node (lf 10134659219) (lf 1499191) (lf 69825498701915) (lf 3309867)) (node (lf 1261025489527685128) (lf 401441) (lf 13208364209916567371814) (lf 3408225)) (node (lf 1351717) (lf 100344827939109294114897932) (lf 1657385143260282928) (lf 138548129792016))) (node (node (node (lf 9739988966106397196292) (lf 125358553464916) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 4228259887) (lf 136904298930329) (lf 3358983)) (node (lf 46732801122309) (lf 101717107974297) (lf 17114603743) (lf 3375425)) (node (lf 14698127515) (lf 15369674949) (lf 128108608659625) (lf 3457383)) (node (lf 8412490009117514285188) (lf 14027448519) (lf 2072757) (lf 98966515908636)))) (node (node (node (node (lf 1335443) (lf 2031651) (lf 1335443) (lf 1335443)) (lf 127005875314855) (lf 15101206733) (lf 8389615709)) (node (node (lf 86321394720901) (lf 138553766936676) (lf 86321394720901) (lf 86321394720901)) (lf 3288719401) (lf 68725987057749) (lf 3375385)) (node (lf 30238247673863) (lf 483357) (lf 141302345474257) (lf 3260747)) (node (lf 999887088542466190) (lf 15638143173) (lf 68726792429613) (lf 3449251))) (node (node (node (lf 11074183301) (lf 126455917625396) (lf 11074183301) (lf 11074183301)) (lf 101716168335497) (lf 990910679573102740) (lf 141304358756543)) (node (lf 82209907429036952849072140) (lf 3691421747) (lf 123709890928797) (lf 3227943)) (node (lf 12282159251) (lf 11732696719070832541742) (lf 59930162274341) (lf 3408215)) (node (lf 10805780625) (lf 1695939) (lf 140203773452495) (lf 3383707))) (node (node (node (lf 10134610055) (lf 14228676692) (lf 10134610055) (lf 10134610055)) (lf 401453) (lf 136903762043093) (lf 3195139)) (node (lf 1220629) (lf 1396146124410372118) (lf 69825364451415) (lf 3473717)) (node (lf 119309428007063) (lf 680003) (lf 131407143297191) (lf 3514795)) (node (lf 55528894308389) (lf 14832738445) (lf 1007699) (lf 100065759117336))) (node (node (node (lf 9731907719) (lf 138552693194836) (lf 9731907719) (lf 9731907719)) (lf 4228243471) (lf 6376104027) (lf 3227913)) (node (lf 99516071190675) (lf 136901614297241) (lf 140202699579599) (lf 3506497)) (node (lf 86322065875085) (lf 1630279) (lf 16712016101) (lf 3309933)) (node (lf 30239724216359) (lf 16040714439) (lf 17249018073) (lf 117658213859356)))) (node (node (node (node (lf 1409359877) (lf 17046986878) (lf 1409359877) (lf 1409359877)) (lf 127005875298439) (lf 1008921229322190992) (lf 141304224653533)) (node (node (lf 112710479093893) (lf 138553901154406) (lf 112710479093893) (lf 112710479093893)) (lf 26941055115281) (lf 68725987057693) (lf 3490073)) (node (lf 47832446984199) (lf 1024053) (lf 9445746397716005191840) (lf 3457359)) (node (lf 1318945) (lf 972891882010476680) (lf 1135037413930598572) (lf 3244411))) (node (node (node (lf 1105927) (lf 138550545711156) (lf 1105927) (lf 1105927)) (lf 8560081976655523119240) (lf 1540282755446358038) (lf 1153061708313116862)) (node (lf 6493974569610265067656) (lf 3691405331) (lf 121510330736797) (lf 3408169)) (node (lf 14429905047) (lf 12819292335) (lf 13134568224772871192612) (lf 3539287)) (node (lf 123705863938201) (lf 1679437) (lf 1076488969238724782) (lf 3506559))) (node (node (node (lf 13356032135) (lf 15436636262) (lf 13356032135) (lf 13356032135)) (lf 7315234829) (lf 16711885015) (lf 3293443)) (node (lf 46732801122323) (lf 105015777091735) (lf 123710025195735) (lf 3408183)) (node (lf 7969714099905612644488) (lf 1613893) (lf 127558852591782) (lf 3391845)) (node (lf 55528894275589) (lf 5436465223) (lf 679987) (lf 123155503644696))) (node (node (node (lf 84122371432581) (lf 15772336214) (lf 84122371432581) (lf 84122371432581)) (lf 11879702671) (lf 8255168603) (lf 3293455)) (node (lf 117108525703317) (lf 136901614182553) (lf 1843297) (lf 3227973)) (node (lf 8117288054694580748428) (lf 12027736546106338197510) (lf 893035) (lf 3375473)) (node (lf 56628540153895) (lf 8781650092566125265038) (lf 141303956185273) (lf 16644276252))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10f2308c5850c21 0x1d42458c37909a2 0x22d634d88b38f2e 0x22de08381ed0599) (w 0x22e608381e90599 0x10fa45dc6050c59 0x175c21748bd8842 0x175c31648bf8c36)) (q (w 0x230e2ba83a09183 0x231603d80870035 0x1e04463c7ab0ebd 0x19c439a84429193) (w 0x13dc22448cb8d2e 0x233e3db8734919b 0x1a5c468c7b70db9 0xadc0a582d511a7))) (q (q (w 0x1ea246bc0e911ab 0x186c3a787a98f56 0x46c0a548d98a16 0x23762d2862a91b7) (w 0x10fc46fc8cf0d2d 0x238e2ec82d491c3 0x19ac3dd86e50c5a 0x239639c873d0cd2)) (q (w 0x239e27684e30779 0xb52474c5df087d 0x108421848eb856e 0x23be097844c91db) (w 0x1e9c478c7b70f69 0x5ac07c817c91e7 0x494095801a91eb 0x13941c0844a91ef)))) (q (q (q (w 0x684071814891f3 0x23f63d4878091f7 0x20fa47fc5cb0c36 0x240e41e89018bc6) (w 0x17a4482c5ef1155 0x24260dc8164920f 0x20ba485c5270a99 0x2232486c83d08ce)) (q (w 0x1f7a487c47108da 0x244648787e708d6 0x244e39a87b70e51 0x1d3248ac79d0e25) (w 0x24663da89178f6e 0x1e342f0491b8a1e 0xbf4412478d8ce2 0x1e74364491d85f2))) (q (q (w 0x11b4230887a923f 0x1dbc3c3873a9243 0x24962bd86029247 0x1caa493c34305cd) (w 0x24ae3a789298f56 0x10f448bc9170e69 0x24be10b855e925b 0x1d5c3aa4931870e)) (q (w 0x143c499c6f70eab 0x24de1c3844e926b 0x1132396c7970e59 0xbfc41e493989d2) (w 0x114248ec91d1042 0x24ee27d84518712 0x1bba49ec32f0c59 0x1e74352493f8f6e))))) (q (q (q (q (w 0x48634881208d4b 0xb4c4a0c8d10ddd 0x4143fa494386a2 0x11c441e49458fde) (w 0xda61b48436928f 0xb4a4a4c1b1032d 0xadc164494b8dba 0xae43148336929b)) (q (w 0x1edc3bf494f8bb2 0x24024a9c76912a3 0x198434a49558bd2 0x178c2f688748cc3) (w 0x1b3c3a487188d2b 0xba24abc249075e 0xe2400d4959842a 0x25760f282cc92b7))) (q (q (w 0x1b424afc32705cd 0x10f2368c2490cca 0x85417149619182 0x259627d88ee92c7) (w 0x251407e80ff105d 0xe8c1e883a4928b 0x25a6130825292cf 0x6a4b5c7ab0da9)) (q (w 0x213a431c81910c6 0x1b624b6c2f305fe 0xb244b7c7310eae 0xadc4b9c43312e3) (w 0x1184238888092eb 0x1d8c3c3872e92ef 0x25ee29e843312f3 0x94a4bec92b0a21)))) (q (q (q (w 0x24fc3da433b8676 0x25fe4be8434927f 0x256a398c7570e61 0x162c310495b86ba) (w 0x260e3db87689303 0x10ca4c2c60b0c59 0x1b3c12449878bbe 0x6e427785228d9f)) (q (w 0x25464a887b49313 0x18aa4c5c4850a3d 0x864121498d92a2 0x85c174498f8aea) (w 0x19c43b4854c9323 0x203c42c88f69327 0xba440548f7825e 0x49c00d4995839a))) (q (q (w 0x1e5c3d649978262 0x266e046815e9333 0x17a44cec31f1061 0x26862f18883133f) (w 0x268e3ed82fd105d 0x26963ea82f10fad 0x269417b82fd1051 0x269e265893c934b)) (q (w 0x6a4d4c32f05a5 0x1afa4d5c0fb01ea 0x3ec0b349ad8f56 0x49c4cb88c5135f) (w 0x58407a88c4932f 0x2582462c99702ca 0x19a433587bb0e7a 0x134c16986e10dca)))))) (q (q (q (q (q (w 0x1e5c39c4961865e 0x26c621e87bb132f 0x25842ec85df127a 0x1e5c370496189a6) (w 0x19624d9c7bb0dc3 0x1c36589b58f2a 0x26e63cb86c0936f 0xebc00389b50e29)) (q (w 0x26ee3ca8714936b 0x252a4dec4d30879 0xcbc4a1494b8ce2 0x5bc25884889287) (w 0x27061978350937f 0xb4a4e1c5dd05a5 0x26c06049c5856e 0x27260eb853c938f))) (q (q (w 0xd1a4e5c9190c59 0xc460ce81970622 0x14e2331c6650cc5 0x1cac3af842f0bb6) (w 0x1d5428446658cce 0x1f524e6c7bf0ebf 0x178c3f485e9063e 0x27463ab873c939f)) (q (w 0x75c11749d38dca 0x22ea4ebc56b13ab 0x1d343dd850b0696 0x1cd439c86710cd2) (w 0x276624b8421087a 0x1fa24edc32f1389 0x3b421849dd8bc6 0x13ec31c49df8932)))) (q (q (q (w 0x24b6496850a93c3 0x1cf433586e505b1 0x20c4210811b087a 0x13ec19384cb06ee) (w 0x278e0fa85e91052 0x278a4f2c92b0a15 0x108421e49e3863e 0x155c4f1863a93cf)) (q (w 0x1b744e249e3939e 0x20c24f4c7a70ce2 0x18e24f4c9e9070e 0x18ea4f1c55713c6) (w 0x245c28549eb85ba 0x278c1a1863a93db 0x111c31c49e38aae 0x179c43544478c06))) (q (q (w 0x274c22149ef93c2 0xd0c422811b138a 0x18ec41784cb064e 0xddc2f485e70c72) (w 0x278c2ab89ef03ea 0x274c16b49e3939e 0x46c15b844313df 0x1a8633686a093e3)) (q (w 0x143a4f9c4f30899 0xc7c41749f5881a 0x186a4fbc5e70bd2 0xcbc4f449f98b1a) (w 0xddc2c6861b12c2 0x85c414849703ea 0x1fba4f4c6050bd2 0x27a442049fb81c6))))) (q (q (q (q (w 0x179441a49e98bd2 0x1eb24f4c9e913fb 0xc7c4f449ff8e5a 0x196400349e98bd2) (w 0x244c4de46598cb6 0x1caa32dc4210862 0x177c21849ad935a 0x1b5439582c91403)) (q (w 0x28160b681989407 0x51c29885370461 0x1e9c217850b0c36 0x19c435e87290e9a) (w 0x134c32d89bd0e6a 0xe1c30288310842 0x17944108841106a 0x125c0fa83770bd2))) (q (q (w 0x196e26989d8828f 0x1b9430d85d905ad 0x1634338866b0f4e 0x46c22087350e7a) (w 0x2766036814e8cd7 0x27dc4f4831f028d 0x186a0a3c9cf13c6 0xa441a849e38792)) (q (w 0x144445986c093d3 0x1b1633686c48d83 0x94a373c66d0dcd 0x3a44a648b38426) (w 0x19b633686da929b 0x208236dc9b70491 0x1b2c12449b7863e 0x186c4ff84308d97)))) (q (q (q (w 0x10c42eb861a93ef 0x27da503c7290f4e 0x14e2504c5d90bbe 0x1c541d74a0b8baa) (w 0x1e163c387848e2b 0x14442e98a0d8ea6 0x13d40b78488941f 0x284e15289d69423)) (q (w 0x1b5439589870591 0xb22395c6670dab 0x3a44fd498781d2 0x285604c826893f7) (w 0x1ed44d485d91279 0x61250bc6710dba 0x1bcc1a84a19812e 0x28760b683129437))) (q (q (w 0x18b250fc2f105cd 0x234c0a74a218bb2 0x24a434c4a2385b2 0x10ba513c433144b) (w 0x194c0034a29892a 0x5ac0cc4a2b8caa 0x25540eb8896945b 0x15ac44b4a2f8bca)) (q (w 0x110446786d29463 0x28ce210811b129a 0x1a7451ac7870d85 0x132c32088ae946f) (w 0x155c1bb843d137a 0x1bf450983669473 0x45400386530caa 0x52c24a802300ce))))))) (q (q (q (q (q (q (w 0x1af450186d502a2 0x1cdc33886670d2e 0x209c0d68a390e6a 0x28cc428821705ba) (w 0x219440d81f506ee 0x1102329c0e90842 0x108408d88db11be 0x22bc1a18a388cab)) (q (w 0x19544288421137a 0x199e1bb80e9035a 0x110236ac4990a15 0x46c15b8a0393de) (w 0x22bc269862c9467 0x44417383270686 0x261c2ec81ad0296 0x19a434b86d30f76))) (q (q (w 0x3a439a87390ce2 0x209c51786530cce 0x25545198851042e 0x7d41bb88830842) (w 0x110a329c387139e 0x249c39a86678222 0x19a6285874d0ce2 0x132c338c3430c81)) (q (w 0x6b432d88410cd2 0x125c2ab8377063e 0x17a44ce85f90bd2 0x20a433588348cd3) (w 0x19a44cf8421063e 0x7d41bb85e90bca 0x132c4964669892e 0x125c496466b8c82)))) (q (q (q (w 0x28940a547398842 0x13d4320499d8862 0x28ce08b814e933f 0x51c1c38669139d) (w 0x1e5c34d41478ca6 0x134c4f689bc8ca7 0x1a6e210899c8cd3 0x51a4f6c4211379)) (q (w 0x237c0a741478bc6 0x28ee20083a69473 0x110251ec5df05ad 0xc7c43b4a3f8bbe) (w 0x29062f4882f0bc6 0x17e41734147828e 0x39607281509487 0x1a8a522c16b0301))) (q (q (w 0x179c0a346a38f36 0x110c48b850e828f 0x13fc338864c948f 0x292e0b580d49493) (w 0x1442526c33d0c81 0x29461a88a4f9266 0x2002529c12d02b9 0x108433484990362)) (q (w 0x110a52ac19f1106 0x1b0c08887870e76 0x22bc31b8a1305ce 0x1ca44ef46c38996) (w 0x1cd446287b71002 0x292436189ed14aa 0x220c41388970842 0x180c2f185e510ee))))) (q (q (q (q (w 0x7340fa838708e2 0x25542ab835d06ee 0x51c17b85e7042e 0x1edc35e46c38aaa) (w 0x284c52ac6dd1493 0x29660b7818094af 0x277a52dc2a30f9d 0x25f6210849912fa)) (q (w 0x1cf43ab86e513b5 0x297e4578a5d93da 0x88423882ff0c05 0x22bc31d828314c3) (w 0x7340fa888314ba 0x155c2aa805f06ee 0x1b0c4288955028e 0xe1c2f185e710ee))) (q (q (w 0x2444d5816694bb 0x143c4138801033e 0x1ca43a68a1313be 0x279c39a87b70d7a) (w 0xd741bb81cd03ea 0x2002531c42100be 0x58c39489ab13be 0x88436e80910f6e)) (q (w 0x7d4193828305a6 0xadc02f835d039a 0x6dc0b246dd90a2 0x298c20687cf011a) (w 0x44436e86410996 0xadc1bb81f51406 0x297c441842110a2 0x17e42fb83871106)))) (q (q (q (w 0x214444b887714ba 0x1b0c2f185e50bce 0x155c1bb81f512aa 0x7d44b045f7828e) (w 0xbdc46246c386ee 0xebc48a87468dbb 0x21400d44dd89ba 0x59a462c15d02d6)) (q (w 0x11c417f89158122 0x1b7623886dc92c3 0x31420c899f0779 0x94413d82850506) (w 0x25841104251811a 0xd740e689ab0dba 0xc7c2fb46dd80be 0x29764e98440933f))) (q (q (w 0x26ac46242db85b6 0x5940c98640918b 0x6dc04682ff08e2 0xa141fc80b10442) (w 0x249a0c9c05f039a 0x118c4b243f9825a 0x6bc12887c69357 0x1904265892d033e)) (q (w 0x155c1ae82830706 0x196c4208421092e 0x17dc0a385e7105e 0x267c1bb83871062) (w 0x69c36e87ee84a3 0xddc33546dd833e 0x20c42f3882f0842 0x297e3d889f88cd7)))))) (q (q (q (q (q (w 0x196c42084970cd5 0xddc2f3882f0dba 0x6c4462466b9062 0xc9408887ef1292) (w 0x1d343db87350882 0x2fa462c40d0a22 0xab4045824504ca 0x64c46287c7036e)) (q (w 0x29341a182530442 0x1b7439c84cb0cd6 0x73432d884104a2 0x155c02f835d06ee) (w 0x10842fb84971076 0x51c2fc85e7105e 0x267c1c388310aaa 0x11c430141938bd2))) (q (q (w 0x17c0e68a6084a3 0x19ae0c981470aaa 0x18a436ec9510b99 0xa5e2d682970e73) (w 0x942462c12d05cd 0x51c2aa899f85ee 0x181449e4a4d8326 0x2112531c4d314c3)) (q (w 0x268a361c5e70d86 0x21ac2318603063e 0x21e42f381430d86 0xe1c4d046c38bce) (w 0x18ec36183770cb6 0x64c526866b0506 0x17dc2aa8557028e 0x17a418f8840828f)))) (q (q (q (w 0x19ac141863b028e 0x155c2fb8193149a 0x64e18f88ae828f 0x17de2f485e31082) (w 0x94417b82ff0441 0x7342fb863b0506 0x250416c466b80be 0x13bc31c46c386a2)) (q (w 0x20ca4a0c55710d7 0x1f7c423887b13e2 0x7d431c84cb1282 0x155c0a385e906ee) (w 0x155c4f5855713c2 0xd0c4f888468fbf 0x11ac488887b1066 0x17a431d86390996))) (q (q (w 0x7d43ef8603088e 0x51c2ab855506ee 0x1f7e35f8a12888f 0x155433584470bed) (w 0x13a428e44478aae 0x17de2f388788aab 0x51c44886490325 0x17a4420466b888e)) (q (w 0x27fc217466b8cd6 0x268e362822e9283 0x223c2f4831f1065 0x111c33586470c86) (w 0x1edc3ae4447828e 0x27860d889608cd7 0x14ea462c2f71189 0x27c616489eb8bba))))) (q (q (q (q (w 0x18c24c6c98d0b99 0x1532318c54d0baa 0x3124ffc4410bb6 0x16943144a4d8152) (w 0x299e251843094cb 0x1742335c66b0f69 0x1e5c3dd47b592a2 0x92448f86b494d3)) (q (w 0x2640c2491f841a 0x17a4172882894d7 0x17a4174882894db 0x26664cc876094df) (w 0x1cd2538c4df0891 0x244c21847359492 0x13bc31e4913917a 0x17402f82e894e7))) (q (q (w 0x131e263851a94eb 0x255a53bc3f70b81 0x154253cc5b10b66 0x254c2a64a7b8bb6) (w 0x17343cb878294fb 0xa0c1114a7f8eda 0x29fe53f854e9503 0xba41738a751501)) (q (w 0x29fa53ac135089e 0x2a0629385a50b1a 0x1542464c8c90b99 0x1cf42ee87570ee2) (w 0x2a0e2ea854c8e7b 0x1cf6220873d05b5 0x2a1625c84170a49 0x14e23b0c7970ec1)))) (q (q (q (w 0x29a43b6497992f2 0x20b441d88e694d3 0x1dbe3c3876e91cf 0x265653a81351329) (w 0x29d626f84ad0a3d 0x26ba3b4ca490ed1 0x1e1c3b14a49810e 0x59401781608ec7)) (q (w 0x2a261bb855e950f 0x8741724a8b83ea 0x29ee53d8440951b 0xb32547c35f073d) (w 0x25a2548c02f0062 0x1542af427d84fa 0x186c47e85d292d3 0x198e33180069527))) (q (q (w 0xba254ac6051525 0x87c1744a9780a6 0x2a6e3c085ca9533 0x31254ec0a90339) (w 0xd0419d4a9f814e 0x2a862d1863a8677 0x18ba551c28705c9 0x149c2a7493f927e)) (q (w 0x2a9e273844c954b 0x2aa60fa832705c5 0xb9237cc6fb0df1 0xa140ce4aab864e) (w 0xffa556c33f05c6 0x29a43174aaf8156 0x1db63cb876c9563 0x18aa489c4211225)))))))) (q (q (q (q (q (q (q (w 0xddc1cf4ab38c0a 0xc943f84ab58882 0xc943fe4ab790a2 0xc9c31e4ab9913e) (w 0x1bfa55dc5d905aa 0x1bfe1b383af1376 0x26ee129833d0c79 0x72c01a826503dd)) (q (w 0x9961ae838e83df 0x16f21c7c5890b7d 0xd6c1ba45bd8b12 0x16fe22c88f886eb) (w 0x892110c1cd0441 0x7341114225839a 0x17062c485c08447 0x167a2d0c5870b41))) (q (q (w 0x72c0f845878b0e 0x7ce0e581f283e3 0xfe22cfc5e3145d 0x72c13e48f985de) (w 0x9f62c48a768397 0x8222c4c57f0b31 0x71c1064209838e 0x82e0e3820a841b)) (q (w 0xdf21b3c35306cd 0xd541bf437d86aa 0x7860e281e086ff 0x16d21b2c35306c9) (w 0x160c29445998b02 0x78e0e281e28a53 0x263a2dac13d1275 0x1594540493b80fa)))) (q (q (q (w 0x28be2c08a78931f 0x253a4cac2cf1329 0x197c003494f856e 0x195e32b80068cbf) (w 0x13a003c65d000d 0x1a14066404f8cde 0x19be34380cc8cbb 0x922066c6890199)) (q (w 0x1b2412446858d8e 0x92636682488d0f 0xeba344c711075d 0x1c5c1d746c78e26) (w 0x1b3638c83ae8d93 0xf3a1d7c71b075d 0x1c7c1f643cf8e3a 0x14a63ad852887db))) (q (q (w 0x1782388c78f0bc1 0x1e4c2f047138f22 0x1c5e3d086108bc3 0x184238cc7a50c21) (w 0x1e7c308471b8f46 0x18463cc86108e3b 0x1972027c7b7009d 0x1eac337465d8f6e)) (q (w 0x1c463d587108cdf 0xf3a340c7870d01 0x1e1c1f643cf8f0e 0x1c4e3cb871287db) (w 0x1a0a34fc7570d3d 0x1bec06646838df6 0x1bee3cd8706819b 0x1a22342c79b0d09))))) (q (q (q (q (w 0x1e6c30846898f36 0x1ab63ce86ac8c23 0x1a1a32bc79d0cad 0x1e7436346878f3a) (w 0x19de3ca86768d8f 0x1aba346c7950d19 0x1e5435b46af8f2a 0x1c1e3ca870a8d6f)) (q (w 0x1a380c77b0e01 0x1dec12440078ef6 0x1b263bd86c88493 0x19fa33cc7490cf1) (w 0x1d24381467f8e92 0x1c2e3a4870c8e07 0x1d0a386c7490e49 0x1d2432f471f8e92))) (q (q (w 0x1b363a486cc8cbf 0x1aa2359c6ed0d65 0x1bb435d46a98dda 0x19ee376867a8d77) (w 0x6a1dbc3b70035 0xd7400d435b86b6 0xece1d9801a86bb 0x6a1ddc3bb0035)) (q (w 0x217400d46ed9046 0x1d0e42b801a8e4b 0x6a3a4c8670035 0x216400d475790d2) (w 0x1dee421801a8eb7 0x6a3c3c85f0035 0x216c00d478f8fb2 0x1e4e416801a8f23)))) (q (q (q (w 0x6a3cac7c90035 0x641de401b8fe6 0x3e00783bc8033 0x14a200ac0150779) (w 0x201437641c98392 0x14a64098724877b 0x1d22376c80d0e85 0x207c3ab4725903a)) (q (w 0x1d26407875a8e87 0x1e1a3abc80b0ef5 0x1f4c3c7475b902a 0x1e1e40887908ef7) (w 0x1e523c7c8090f25 0x1fb400d47918f8a 0x1e4e0eb89f08037 0x20023cac1d70a81))) (q (q (w 0x218a3cbc31d063e 0x229400780150032 0x1e6e463853a8f33 0x1e76098812710c5) (w 0x1f043cfc6e705a9 0x90413081f28f43 0x8642ba893b0f47 0x1eae2d288368f4b)) (q (w 0x1ede18f83250fdd 0x1e3a3e2c8e51179 0x156a3e4c131024e 0x1d8c29d47d3842e) (w 0x183449e47d98dae 0x1fce20080c68fdb 0xcbc0218527123d 0x8bc11a853b0662)))))) (q (q (q (q (q (w 0x1be4362876106a2 0x612402c7b30f5a 0x186a0f7c2cd03de 0x186a402c605100a) (w 0x231c3d4853b0baa 0x203627d863c9017 0x202c3788351064e 0x15ac40b8805115a)) (q (w 0xc6419182a50b1a 0x26d2402c8a3035a 0x1b42407c4250846 0xebc1a885cd04f2) (w 0x1cbc30386f90f0a 0x102450748118e66 0x255a40ac58f1027 0x108c0e982730612))) (q (q (w 0x10c411a823306a2 0x194c4948a350de6 0x207e0a886990d3a 0x203c21888110f19) (w 0x282440f806b00ce 0x1634152856b140e 0x7ec10086da9023 0x208e2d185cc903f)) (q (w 0x153a416c1130cb1 0x210e29385a503fe 0xeba42bc4cf1309 0x2a9242cc4030812) (w 0x1a4c091485b83fe 0xf541ba4693800e 0x53c168823290bb 0x219e15e86da90bf)))) (q (q (q (w 0x21a62e886270a1d 0x247e2bf85810b99 0x7160e381c5045d 0x1e2a0e3c4f3137d) (w 0x4e406a493b8d42 0x217a4c2c0f902d6 0x21a242fc6c50d42 0x1a4a434c7590f16)) (q (w 0x8cc07380dd0092 0x7143508151029e 0x1ddc2c441c58d8a 0x246428547778d9a) (w 0x12342678857137f 0x29de15f82d493e3 0x14b43884a798226 0x2a062b588948a5b))) (q (q (w 0x260255ec48d085d 0x14bc3884abf8916 0x23c446084309583 0x142c3a7874d1252) (w 0x2b162d185d09587 0x1a3a40ac4951029 0x13ec2244007800e 0x2b260ff8550958f)) (q (w 0x13cc3cc4acb8a4e 0x36432f4acd89f2 0x149c2d2854c959f 0xddc1c3889d15a3) (w 0x2b562ec82d295a7 0x31a56bc1fd05ad 0x2a7a56cc0970106 0x104c0634a9f80ee))))) (q (q (q (q (w 0x2b6e04b8083001e 0x2b760538099017d 0x20b256fc4090a21 0x4f4228482d822e) (w 0x2b8e24b851095c3 0x181c18686d110b1 0x202a572c61b0a22 0x2b92573c58d092e)) (q (w 0x74c2e6835104f2 0x247c3d48ae70b1a 0x13e42254ae5892e 0x2b6454f886295d3) (w 0x1e2c37a8ae4953f 0x71435f8a350eb2 0x19c0fc82cf0466 0x3741668663060a))) (q (q (w 0x73c0ec86d101ae 0x194440283231022 0x1754303830d10b2 0x89c27f81430c36) (w 0x205443088a3102e 0x22040d68a0f0806 0x22b20e2c8ab0b1a 0xd4419386270c7e)) (q (w 0x142c2d184cb0ca2 0x1be43c287550b9a 0x7143d987af0f62 0x22ac2c684ff035a) (w 0x4e409e8862838b 0x20162f9887483f3 0x17bc44a8a81038a 0x125c40241c5854a)))) (q (q (q (w 0x7162f788ab038a 0x20161ab8353085d 0x1122408c6890e41 0x11542264815870e) (w 0x2bae1a1863c95cb 0xb62576c5830a75 0x1992577c26f04da 0x186a578c59506c2)) (q (w 0x282e2ca83c11416 0x1542003c00701e5 0x9b45524af38096 0x39c0a84af584e2) (w 0x203a57cc06b15ef 0x2014218843506c2 0x13e0278696900b 0x2bee1f283e90a99))) (q (q (w 0xd92579c04915e5 0x13ec45743658782 0x2bfe293853895fb 0x2c061e383cd0a81) (w 0x1d0406e80d9094d 0x36638a86c90cb2 0x129e2c285810c51 0x21da581c3cd0a71)) (q (w 0xf8c3144b058be6 0x2bb2583c4d50a1e 0x19c5194aed8afe 0x37406584309467) (w 0x76403582348197 0x2c162f78b049613 0x8d2585c69f0295 0x2c3e0a88b0d946e))))))) (q (q (q (q (q (q (w 0x1992588c4cb0895 0x2c42589c3c1078a 0x18343154b1186ee 0x2c5e0fa82ea962b) (w 0x22fa58cc01906b9 0x1b6a58dc3c1078a 0x22d40a74b1d8646 0x2c86193863a963f)) (q (w 0x2c8e149829d0d9d 0x6400780150e91 0x6cc54f487f90fe 0xcde3758336953f) (w 0x10ba375c52f0e25 0x24fc1a84b258846 0x13042588798927f 0x2ca63508af8964f))) (q (q (w 0x14e2595c3bf0f31 0x16541e0861b1332 0x2cb61bb844a9333 0x22ea597c3870749) (w 0x1b9c3b948bb937e 0x135426786cc937f 0x234e46982d89663 0x2cce26a84cf0e29)) (q (w 0x1af255ec4231579 0x1f04317494b9296 0x28de51b814e966b 0x125c2854b378466) (w 0x2cee20585109673 0x199259ec49710a1 0x14e259fc4970b1a 0xe2458c4b41918e)))) (q (q (q (w 0x234416a4b198702 0x174c506850c9687 0x2d1e1b683a6968b 0x181c30d4b498832) (w 0xe0427c84489697 0x2d3603b83a489f3 0xe8a5a7c4130749 0x8825a8c96706ea)) (q (w 0x2d4e2af8559050e 0x112250dc6531435 0x20c5a44b5589e6 0x7162f481c49693) (w 0xce1d280330739 0x10c25abc3750739 0x2d66285892b9256 0x18e45adc28b071d))) (q (q (w 0x8a42e64b5d8c7a 0x2d7e3c2853b154a 0x246628589190c51 0x30a5b0c6050c51) (w 0xcfc54640c38152 0x2d8e57a8350951b 0x143a5b2c6af03c1 0x1341be4afb95f6)) (q (w 0x1d94398842e96cf 0x16544cc85390bae 0xd8445f4b698782 0x22fe3d489290b2a) (w 0x14ea57bc06915ed 0x8141694b6596ca 0x81c16b4b6b865a 0xf8c1ef854c96db))))) (q (q (q (q (w 0x112257dcafb16df 0x39c21a4b7189e2 0x111c2ad4b7386c6 0x13125bac6230ab2) (w 0x1b521dac4c9076a 0x104429144c5834e 0x2c236ac4ed0993 0xa260cc81970512)) (q (w 0x1ce25bbc3b909c6 0x99239cc5a50c0a 0x18144c643f587ea 0x4040b3498d8b1a) (w 0x1e142e54b79810e 0x1e142e84b7b8e76 0x1174097893896fb 0x14e029896896ff))) (q (q (w 0x245e2858917087d 0x174a4b4c135089d 0x10345074b81881a 0x4ac0b24b838552) (w 0x1ce03981b7170b 0x14425c3c5a50c5d 0x245a5c4c5d1141a 0x1440b34b8b8916)) (q (w 0x1bf41b34b8d82c2 0x18344ab46fd9456 0x18bc31683e70b5a 0x2e3e46788f1087a) (w 0x22f25c8c0b10339 0x51c2ad4b93919e 0xa2c5514b958ab2 0x2e5e02d82229547)))) (q (q (q (w 0x2e524e5c9cb0a15 0x16ac314456d8ada 0x2e6e491854c9733 0x248c2a84b9d8886) (w 0x117c1c3839c973f 0x25464a885ca9743 0x202a5d1c5a514ca 0x260c4ff4ba5839e)) (q (w 0x9ec11149ff919e 0x2ea6534862a974f 0x11025d5c9790865 0x159429d4bad919e) (w 0x109c48b4baf8a4e 0x2ece24784cd1763 0xb5453c820510cd 0x11f4218486785b2))) (q (q (w 0x46c220447d88ee 0x2c2e58586d8976b 0x26ba5dbc929085d 0x6b40a549af810a) (w 0x2eb65d686ee9773 0x2eee269832f11c9 0x13122b6c5a30ad9 0xa340ce44c589a6)) (q (w 0x233c4de4bbd8c7e 0x4241b88436977f 0x2f0620e851c8213 0x2f0e2db83830ab1) (w 0x2d5a5e2c46112c9 0x1e7c39f4b578066 0xd641a989c88f3f 0x268e4d18766978f)))))) (q (q (q (q (q (w 0x3ec0c2802d02bd 0x2f2e043815e9793 0x1d9a5e6c5e310c1 0x6dc4cd4bcf8cda) (w 0x2f4622d89389337 0x259a5e9c6430c79 0x20aa5eac3870ae2 0x218443285e9063e)) (q (w 0x1efc5304bcd979a 0xcbc3154bd793a2 0x2f6e0dd852297b3 0x113a30ac6150a71) (w 0x2f7e02d8bdd88be 0x157a5f0c13d08a5 0x16c2274bdf97be 0x2f960df851e97c7))) (q (q (w 0x2d425f3c5b70c71 0xe2c2f385e500a6 0x147a5f4c0090ae2 0xcbc16a4beb836a) (w 0x26a25f7c2b717db 0x27d24d4c7730dce 0x1ec0af49f58356 0x2fce15b871097e3)) (q (w 0x2fd6274845915c1 0x1472243c4871315 0x6840a5498b882e 0x2fe6276851c97ef) (w 0x14725fdc4df0911 0x13bc5ed4bfd836a 0x2ffe15285d097b7 0x2cd2600c7850b9d)))) (q (q (q (w 0x2f7c5a94b358dce 0x18ba5efc571070e 0x28940a64c039236 0x2d065a08736980b) (w 0xb5a603c12f02bd 0x85c1204c098222 0x303603d81649817 0x6fc0b04c0f8262)) (q (w 0x304e1a182ea9823 0x58260ac34305c9 0x1544b44c178372 0x3066048816480ab) (w 0x15d460dc0890481 0x307e47482d6983b 0x5400780190dd9 0xcf450e46ed90e6))) (q (q (w 0xca406486da90e7 0x30861698b6b05ae 0x2362611c37913d9 0x822612c4970c0a) (w 0x309e2a6855104ea 0x2aba614c2f51249 0x181448c4aaf8826 0x3bc3314c2b892e)) (q (w 0x643bd4c2d81be 0x1dee3f2800f002a 0x523f2c4ab17f5 0xb525fdc411082e) (w 0x233c468811b11d2 0x30c6046815c985f 0xe3a619c56f125d 0xdfa146c28d07fa))))) (q (q (q (q (w 0x1b3438d4c3587be 0x1c4c3dd862c986f 0x30e610b82e48e27 0x54261dc37700c1) (w 0x15ec1284c3d80da 0x30fe113830484a3 0x2992558cab10a9d 0x1cdc5da4c418996)) (q (w 0x1e6e3cd86be9887 0x311630284d30c51 0x201a623c5e9102d 0x912403cc47063e) (w 0x191c5394c4783ce 0xf6413385a09893 0x1686236891487b3 0x57248ac09114a5))) (q (q (w 0x125456f4a538122 0x206c2f1881695bf 0x13bc28f4807900e 0x206e1558a4c902f) (w 0x1492625c09102bd 0x182c3884c4d87e2 0xf7c2eb89bc989f 0x25bc2184c51960e)) (q (w 0x314e094893692df 0x299262ac461126d 0xd640e44c5794d2 0xd662308c528393) (w 0x210a5eac45f17a9 0x159456848438ad2 0x22fe25088be95a3 0x1dda3d2c0090f49)))) (q (q (q (w 0xf0c4cc47778afe 0x2da62508b689333 0xace159824b0569 0x1e9215ac56710b5) (w 0x128457847a580fa 0x2c4e1e18b1290b7 0x2c6a505c3c31415 0xe45a84b1b8942)) (q (w 0x23c3e64c538746 0x1f44314c59904a 0x12541d74c5b904a 0x149c4e44c5d891a) (w 0x201c0708ace9393 0xf661ec8184959f 0x13ac31c4c5f8c42 0x2bcc36d4c618b6e))) (q (q (w 0xb2413783090192 0x19b44e282d7045e 0x7fc15b86e70d8a 0x95c117426f900e) (w 0x95e0ff86c504de 0x2bd413c894b045d 0x9be15a81ff0ace 0xa457980c90cbd)) (q (w 0x2344164853d05ae 0x1afc35e896b118e 0x75c2938bcd056e 0x1b6e40381ff0ace) (w 0x19b412b801f0591 0x14ea12bcbcd056e 0x95e12b87670b8a 0x1b3c36d8231045e))))))))) (q (q (q (q (q (q (q (q (w 0x9bc29381ff0ace 0xad42c081d7056e 0x160412b426f900e 0x159c118822f056a) (w 0x1b2a12bc52703fe 0x171640385810b22 0xb2236dc1c90f19 0x201c37e494b83be)) (q (w 0x2bd632286388dfb 0x307e46888cf183d 0x2f3e1648bcf0a79 0x52c46fc8df1179) (w 0x197c2d686ce98c7 0x176415d82b90c52 0x201c2c885370592 0xc2418582d298cb))) (q (q (w 0xc2e4e1854e8613 0x270e03c82150481 0x43e0088009021d 0x10f408a83791369) (w 0x136a4dac807117a 0x14e23a3c6c70e8e 0x124c2174c678b1e 0x201c33186fd075e)) (q (w 0x47415f82d698d3 0x12844f1842e98d7 0x2c724f1c7a91252 0x24a4218842f0052) (w 0x9d42cc4b1d900e 0x28ac34580f098db 0xbe452940f1900e 0x1a2e2dc864085f3)))) (q (q (q (w 0x3c2626cc4d0a3d 0x31be08d811d023e 0x31c613682750ba1 0x1e4a5ccc5d71731) (w 0x9643bb4c73918e 0x113212cc5cb0ba2 0x31de2748c758272 0x255a3dac7b50c5d)) (q (w 0x14f429d83c90b22 0xe1c5384c79900e 0x182c26b862898f7 0x31fe387837e98fb) (w 0x201c26b84d912ad 0x106c20a800e9903 0x320e3228aea8837 0x207a517c807145d))) (q (q (w 0x201c515481f900e 0x195e40386569457 0x198a407c807101d 0x201c32c4663900e) (w 0x197e403865e8cb3 0x1b42367c8070d9d 0x201c36546d1900e 0x1a1640386848d97)) (q (w 0x922343c8070d0d 0x201c4024249900e 0x1a4e4038692900b 0x2c8a4abc80712ad) (w 0x201c06c4b23900e 0x1e403800681b3 0x2e3a416c8071059 0x201c4334b8f900e))))) (q (q (q (q (w 0x30864038c2090cf 0x218a403c8071859 0x8541214c2d81ea 0x3ec4314c8580f2) (w 0x1ae41054c8781ea 0x197c3674c898cbe 0x85c2b7855a9917 0x16942b28ab08adf)) (q (w 0x28ac3394ab18a4e 0x75c646c0710ce7 0x1ac2647c2c91296 0x84648c1e30cbe) (w 0x3a44c38c8f045a 0x1b2c35b8208845b 0x324e26c862e991f 0x1c444028479186d))) (q (q (w 0x12345ac48059252 0x134c3174c37899a 0x325e08d8c62992b 0x6400780150f0d) (w 0x198c1d7488b9116 0x32402583df1933 0x22f4284802906c2 0x1d54218842f087a)) (q (w 0x1eec3df8929132e 0x326e26984210f72 0x8f264ec1d70591 0x22ca11ec2430062) (w 0x195c09048b3839a 0xcde12483368243 0x327e10c838d0abd 0x1c52078c0c901e1)))) (q (q (q (w 0xb9a650c4d1099a 0xcec3204ca385ea 0x40c2348436994b 0x46c16a410386e2) (w 0x1c1c1bf4ca7856e 0x33c0b34ca98e2a 0x7fc4e24cab82ca 0x28be517862a995b)) (q (w 0x2632657c60511b9 0x20442074cb18b4a 0x32ce350814c9023 0x1e222a9cb2d0aa5) (w 0x974137475f8ebe 0x260c4688cad0666 0x1afc463853b0d7a 0x9762b3852703ae))) (q (q (w 0x2cb61728b9705cd 0x8ba4d1c9a30a75 0x46c60f425d84ba 0x307e3318c7e972f) (w 0x199e17583770ccd 0x31fe16b85df1769 0x10fa65ac0fb02b9 0xc7c41d4cb7823a)) (q (w 0xd7241dc8a90bd2 0x6f40af80fb01ea 0x22942f1883a9153 0x11b409689089077) (w 0xbb417248a58122 0x32ee01381e09973 0x21aa65ec1a9081d 0xc6c368486b8c8e)))))) (q (q (q (q (q (w 0x32c2660c315197f 0x75c12e4cb18aca 0xe9212ec56703fe 0xaec40f4cc3811a) (w 0x11846614cc58572 0x331e0ea82349987 0x29ea339c67300dd 0xd4253dc37b023e)) (q (w 0x89c1574cc9835a 0x65431b8948855f 0x4ac060815d02ee 0x1abc3654195814e) (w 0x181c249861a8c6f 0x29ca666c3651997 0x207c1174ccf8686 0x334e06f812099a3))) (q (q (w 0x1df25f1c05f17c5 0x16a44ab4cd58da2 0x27543b48aa499af 0x3366139895693ab) (w 0x336e21983631369 0x1ebc4c1876116bd 0x2d7e29387a70f5a 0x22f266ec421085d)) (q (w 0xd2446e4b419682 0x1dbc3bf87bd0b9a 0x18142d2858d1306 0x2d162658b4499bf) (w 0x33862c8858f12ad 0x298447288e90f41 0x29923d0c32f0236 0x1be443448e59362)))) (q (q (q (w 0x13542d8862890d3 0x26c62498b2491d3 0xa760e9829d0469 0x2c52592c4d9075d) (w 0x2c4c2e94b158656 0x11642aa4b138b1e 0xf7c5cc843c8aab 0x338e0fa82e49733)) (q (w 0x103a672c0cb0d25 0x1b4442c4ce780da 0x1b2c0fe865899d3 0x33b615285d299d7) (w 0x33be30384770c35 0x142c287848f10b1 0x45408c866299e3 0x33d617682e699e7))) (q (q (w 0x143a67bc60514c9 0x19dc3654cf990b2 0xa6c4ab4cfb80e2 0x11432c4cfd862a) (w 0x1140218c7e99ff 0x10742904c7f8236 0x340e0f085409a03 0x174a682c6870d69)) (q (w 0x34141054d078786 0xcc419586ce9a0b 0x2a0e54188dc9a13 0x342e09682ef05cd) (w 0x2912686c42113c5 0x3f417c4a4581ea 0x34462ea854e9a1f 0x249a689c5a514ca))))) (q (q (q (q (w 0x21465a4d1585e6 0x2cee24d8b3a996b 0x29ea68bc11f0cb1 0x9e42a74a7b840e) (w 0x7f432f4d1984e6 0x34762308c189a37 0x1b3a68fc0ef0cb1 0x8ca690c6cd03a6)) (q (w 0x348e1bf8045009a 0x34961f483e10ba1 0x320a693c0451919 0x191431e4c8389de) (w 0x198c1bd84409a53 0xa141114d2b99e6 0x304c1a1819d00b2 0x34246494d2d836a))) (q (q (w 0xd84581842e9a5f 0x1fc460988029607 0x34b62778d2c8fe3 0x136421e83e716c1) (w 0x34ce0d480709a63 0x129269ac41d0741 0x10f269bc6c90e82 0x19ec0384c35986a)) (q (w 0xf941bf4d39875e 0xebc1b0842e9a77 0x33cc62e4d3d98ba 0x350602682309a7f) (w 0x1bf26a1c3530df9 0x8c37e4d45878e 0xf9401186fe9a8f 0x5426a4c441029a)))) (q (q (q (w 0x11f46a44d4b8046 0x10c421983c7117a 0x249c4204d498842 0x353e40f8a129a9b) (w 0x13643028d0d075d 0xd845144d5189ae 0x28861a58a209453 0x249a699c0451a65)) (q (w 0xd1431d4d538222 0x8a45524d558b72 0x67414686408453 0x1e326acc3431aaf) (w 0x11e463e837f0a92 0x255a2a4c8f1075a 0x2e1a6adc37903f6 0x8d2554cd131552))) (q (q (w 0x1b2a013c01f004e 0x3bc6694295852a 0x182c1d74cd3979a 0x3576317862d07ce) (w 0x1826afcbcd0241 0xf7c2874d61814e 0x1d0438083669ac7 0x582380c3c7094a)) (q (w 0xf342c4474188da 0x128424987149acb 0xa5614f82949acf 0xa7e18d831519a1) (w 0xa5413686730461 0x8bc5e686590d96 0x357a14acbcd103e 0x1e32668c04b0192))))))) (q (q (q (q (q (q (w 0x10ca307c6cb0c1e 0x1c626a2c4311a8a 0x29223cc479061a 0xc3c3c640a584ee) (w 0x176430d430f85a6 0x16602c82228e33 0x357e0ce83fd0c81 0x8c26a0c0451a81)) (q (w 0x350422080490082 0x35061e485d28093 0x11dc69b83cd1a0d 0x35041d743cd9a4a) (w 0xf243bb447790b2 0xb0e161878c9a0f 0x110214ac2b90529 0x189436d4d41823a))) (q (q (w 0x1b6e16b82d503fe 0x1ac61b387030d61 0x1d0609681b90e81 0xd9a53bc11d14ed) (w 0x20ec1294d698756 0x72e41d81ca84a7 0x26ea19dc83b0675 0x20ec00749bb9076)) (q (w 0x5641d8014801f 0x2b6a00cc83b0031 0x20ec58c4adb9076 0x2fee41d8bfa9633) (w 0x329220dc83b0835 0x20ec4594ca59076 0x1e3615e878c9077 0x1c92187c2bd061d)))) (q (q (q (w 0x18243c648b3824a 0x35ae007878e8f1b 0x1b3a6b6c13b05c5 0x643924d6f865a) (w 0x10445fd800f1ae3 0x543ad4d73882e 0x7826bac00f0032 0x242a6bbcae704b6)) (q (w 0xddc2204d7987d2 0x2b9c1638d769af7 0x35ae00a8d6a9afb 0x149c29d4d7f8032) (w 0x360e1a282529b03 0xf26c2c0e90fad 0x1142204d87812e 0x1344338c1e9b13))) (q (q (w 0x3c00a8d709b17 0x312e2368c4a9ae3 0xc546c6c31b0d9d 0x36460df85a09b1f) (w 0xe3a6c9c3f91081 0x6a43e14d95842e 0x36661f28bb49b2f 0x148a6cdc5270a79)) (q (w 0xa340ce4d9d883a 0x2ef61a28bbc9b3f 0x1f5231fc3450c7d 0x1f464fd87d101da) (w 0x230a4fdc1b50a41 0x1a2a6d0c4130706 0x2ef44dd468b868a 0x6c40db87c2977b))))) (q (q (q (q (w 0x369618d89569b47 0x157420082911589 0x85c2ba88c3047a 0x2b160d88a529187) (w 0x15026d3c46d1211 0x257419d4da98b1a 0x244236816292bb 0x36b60da87d09b57)) (q (w 0x258a6d7c065029d 0xd3c1e649638262 0xaec18a8804869f 0x10cc1b185270cb2) (w 0x11b45e04db19252 0xcfc19c82529783 0x343e0d88d0e9b67 0x1826dac1b10301))) (q (q (w 0x612108c211015a 0x4446a64db78136 0x36ee1b186589b73 0x27126dec0e919a5) (w 0x31b62cc8c6d065a 0x3246015831b1921 0x17026dfc3631931 0x9cc1054dc187ba)) (q (w 0x15e02b81989b87 0x94a6e2c09f001d 0x8546b64dc7841e 0x372e13a820a9b93) (w 0x2fc26e6c46d181d 0x4ec3c34bf188da 0x39c3314dcf826e 0x6846a54dd181ba)))) (q (q (q (w 0x374e2d6862a9a97 0x2c0a6d3c0911b4d 0x2c0e46389290a4e 0x36aa6eac60b14c9) (w 0xddc4974dab825a 0x9f42b74dd78aea 0x28141294dd99866 0xbcc4524ddb9b66)) (q (w 0x37762d685cc914b 0x32140e5c3390395 0x312a19cc9631386 0x96c0f149c3837e) (w 0x372c317425b8592 0x14bc37e4c85938a 0x10cc16483c70056 0x1bf607e8d908a5f))) (q (q (w 0x305a6c8c1111825 0x372e4878c17825a 0x377e40485e91031 0x378644685e91065) (w 0x4dc4314dcb9b96 0x36cc1734de38276 0x378c16681e51bcb 0x5f26f3c8b90bd2)) (q (w 0x36cc0c6c18d013a 0x4ec09b878f05ca 0x1eac66f8aa49bd3 0x37b62f288351bd7) (w 0x37a40fa8217106e 0x37a641e81b51bbe 0xba441b81f51bd9 0x379c41e8de91322)))))) (q (q (q (q (q (w 0x156a6f6c0d71bbe 0x38c3f34def84fa 0x1f442f48df18ffe 0x35c2698dcb1bda) (w 0x240a6e5c4d31bc2 0x372e6e58ded920e 0x20f4420864715d5 0xc4a6f9cddf1bce)) (q (w 0x794431825301a6 0x83c10a82cd1172 0x22b44ae8cf505ca 0x249623589248627) (w 0x37d641e895d8c8e 0x37de0df846f02c1 0xe82189c5e90625 0xfdc1f9808906be))) (q (q (w 0x2a941c7876b167e 0x190441a85f50b46 0x2f4c41f85e50c7a 0x1e3c2fac837107a) (w 0x4dc0fa820f042e 0xd0c6e48d4d05ca 0x37e66f988331082 0x37e26fdca0d0ba1)) (q (w 0x37e62658ddf0626 0x17a445688f91be1 0x21041fc87d09bfb 0x372c6fc8dfd07f3) (w 0x377c6f34dcb81ae 0x32418c8b1c9bcf 0x2ce448b85b30e9e 0xdec24b84211856)))) (q (q (q (w 0x35c6f340c98cb6 0x245c668892c963b 0xbe4446819f0932 0x38c075812d1b56) (w 0x108458e87ff1be2 0x17a406b8dcb059e 0x20dc1938ab081d7 0x2644173883503ea)) (q (w 0x37a416785e514de 0x3ac41e8dcb01ae 0xbe6075883d12aa 0x67c0d689610fa9) (w 0x20ac06b88370192 0x3242b9892e8193 0x20cc4aa865b06ee 0x20f46e582f90193))) (q (q (w 0x35c3a042f981d6 0x20f417c80c90fa2 0x37f2064cdcb01d6 0x37ca075c0d70626) (w 0xbe642080d709de 0x1d344678db91179 0x1f540d689551672 0x20f417c88331b26)) (q (w 0x377c6e580c901d6 0x377c06480eb07f2 0x3ae1e38d368193 0x218c10a8de305d1) (w 0xbe66f380f9020e 0x108426284991255 0x1ffc19289068627 0x15ec12142f985f2))))) (q (q (q (q (w 0xbe62f482f887f3 0x20cc26984971225 0x125c4ae8832898b 0x37a4262465b9226) (w 0x1f46146819a898b 0x2552495c57b1835 0x210441e865b8cb6 0x444262492d9bf2)) (q (w 0x324496883d12aa 0x24aa262c11105f2 0x33c096810d006e 0xbe441e84c50856) (w 0x25544c788349257 0x20f441b82910bca 0x37d42fa8832925b 0x44441e865b0996))) (q (q (w 0x15ec122892d1082 0xb843c7802f006e 0x7d41078215042e 0x32426280cf1256) (w 0xba4017c2f9107a 0xb866f588368193 0x20d2262c4711831 0x20f42f2895505c2)) (q (w 0x17d612a895685c3 0x32410b81f505c1 0xbe40178d4d05f2 0x3263db8954805f) (w 0xbe17c802f107a 0x20da170c5f11129 0xbe653286290ada 0xbb617a82ed1079)))) (q (q (q (w 0x1440a0402f805e 0x1461668241019e 0x216c38882bd1901 0x1ee4552826d0542) (w 0x337c65785a51962 0x10842ba889d0a4e 0x2272136c32f0c0a 0x23c6d087b9195e)) (q (w 0xdd405187991016 0x6041eb848b095a 0x15b62c6852b02fa 0x2fec1d0885d0a41) (w 0x34c0a08c5b00ba 0xb2c325856d02de 0x22e402881cf03ca 0x188c309852b044e))) (q (q (w 0x213c37e81b5065e 0xa14141819a80a3 0xddc2d18559044a 0x27443e084410c56) (w 0x50437286e701a6 0x1440fa805b05b2 0x1f9c3d084cb04da 0x108421586fd036a)) (q (w 0x4443028439179a 0x1ffa028c84f065e 0x14602880d3864a 0xa0e092812b10c5) (w 0xa162698bd71179 0xa441548c590485 0x144446456d844e 0xbc4278111050a)))))))) (q (q (q (q (q (q (q (w 0x196e256879880a3 0xf5c25680af0f31 0x3540be818110c6 0x310a057c1b50596) (w 0x255c2ae885b06ee 0xc8c2d185ad113a 0x15b44c68cb10632 0x136426b8bcd0842)) (q (w 0xcbc37e87e70f42 0x36ec21940d5909e 0xdec3888dd1057e 0xb2e49484210a4e) (w 0x3e40b580af0599 0x84c10c831110c6 0x1c5422082cb113a 0x1b9442d8d5113a2))) (q (q (w 0x3540fa82d90dbe 0x135c26c826d1172 0x1f9c08d87a10996 0x2f3421081b50dfa) (w 0x213c19786050c46 0x1f9c07e8ac4815f 0x2bc44682850236 0x34c028802f109e)) (q (w 0x2be5348aa480a3 0x216c4e88d990e8d 0x35621086df0dca 0x1d1c42d8b691535) (w 0x9b62c683e50a96 0x216c3b78d790e8d 0x9b45da87370e76 0x35621080d505ae)))) (q (q (q (w 0x1dfa136c87304a5 0xf941f48d2513fe 0x6a464b42cb8e8e 0x15d43e6889d0596) (w 0x8ec1208291055a 0x316c250849300b6 0x35c06789f70282 0x89c21081e5059a)) (q (w 0x213c3f38111179a 0xf9426d42cb8872 0x233c3d78bb519de 0x782188c75d0ec6) (w 0x149c5d785390056 0x1d741888b9287af 0x1aac345889d07ae 0xc8c36886850e96))) (q (q (w 0xb2c136826b0632 0x1f9c27f82270842 0x163442781111172 0xbc40c86fd09de) (w 0x325a165c051115a 0x1f3444e81a901aa 0x8ec12082ad0aea 0x33c0a08c5b00b6)) (q (w 0x89c0f282cd01ae 0x213c3f38111179a 0x316c11d405b8872 0xb3432080cf0502) (w 0xb5c29d81f5039e 0x1cfc39b86e7118e 0x1a2c44e80d5117a 0x181c02d826d068a))))) (q (q (q (q (w 0x163416585d90baa 0x1bf43f384ef1172 0x213c5e682270222 0x14445684ff005e) (w 0x289446d405b9032 0x8ee210843301ab 0xf841f48b7b1769 0x2a7a165c74707ca)) (q (w 0x33ba188c41d055a 0xd8416586990f52 0x6a411d8c9711b6 0x35c07c83110f9a) (w 0x13fc21081e5059a 0xc4637e858d0fce 0x6740b580ad10c5 0xc4413683450332))) (q (q (w 0x20640da84ef1172 0x213c5e6805b115a 0xa0a02dc051005e 0x2e7c5da43119172) (w 0x281c4688aba87af 0xf8616680d713ee 0x3740738d2b10b1 0x1a2c5dc8511113a)) (q (w 0x9b434c87370e9e 0xf840e781e515ce 0x2ecc26586510b1a 0xc443f381ad122e) (w 0x125c30988190842 0x213c5e68111111a 0x136e07c8a4a8623 0x9b439b8d7b0421)))) (q (q (q (w 0xf840e781e515ce 0x218c62d86510b1a 0x245c45c84cb09b6 0x343c3f3811b035a) (w 0x206442782270842 0xc4444684970c26 0x144456802f00b6 0x299c0d080d480a3)) (q (w 0x1ffc2108df10fce 0x14602880d280b7 0x2dda06ac3611a6d 0x6844ce417182e2) (w 0x1f9c3ff8df10423 0xf8615680c48623 0x13d43cc456d84a6 0x134c5dd88bc8dfb))) (q (q (w 0x14602889068e97 0x24a434f89d11a91 0xb8242dc6df0dca 0x1d456e405180a2) (w 0x1ffc24c831085c3 0x15d41c58c528623 0x15cc2dc8b7490bb 0xebc53d866290e7)) (q (w 0x1e4392492b9162 0x494294492d810a 0x263e07e82cc8a53 0xe9a4ffc6591941) (w 0x2d441d883ef06ea 0x299e37c878a944b 0x142534c5a30ab5 0x7d412040518bd2)))))) (q (q (q (q (q (w 0x13460f4a6f80c6 0x233c16c8bb51537 0x46c3b3875d0dce 0x2b7636f82d4958b) (w 0x14ec21685dd1016 0x3740738ac51b52 0x2ed2405c11b0842 0x27440a5814d1a66)) (q (w 0x1cfa562c11b0d3e 0x5a40664b1d9966 0x38c0d0823a96d3 0xdec103873c96f7) (w 0x2e4e5fd851c8e7b 0x198c56286e514f1 0x10b41658b40958b 0x46c21084a10926))) (q (q (w 0xab41704b418b1a 0x233c4c1892a85c3 0x2f5e63f814e9777 0x34ac1bd8207173d) (w 0x30661bc8a46973f 0x309a60dc4971339 0x31741d086bb06ee 0x143c57d835f0802)) (q (w 0x24a43b7874d0866 0x2bee39b873b119e 0x1ca40ee8d09171d 0x1b341b1843312f6) (w 0x125457d8c23136a 0x6b42108c3709a6 0x8142a741dd8a4e 0x4943c74afb8b52)))) (q (q (q (w 0x12b425d80189847 0xc9407d87ee984f 0x2584655812b0f1e 0x30ae04881b91b4e) (w 0x4440b281b10f6d 0x25e42174285850a 0x17c3d1824292f3 0xe8c1f782650012)) (q (w 0x149c4bc835f074e 0x15ec2108439106e 0x297a02fc835107a 0x10bc4bc87310baa) (w 0x2b9a621c58d0f47 0x172c1208781039e 0xe9c1d18401088e 0x2e542d18c4306be))) (q (q (w 0x108441a858d00be 0x179441e857b092e 0x2446158833050a 0xbc414883d128e) (w 0xd4202fc051107e 0x6a415485d314ce 0x100420e87c7050b 0x1fbc2458bfc9857)) (q (w 0x2dee2108b7b1886 0x1f1c5da81a91471 0xe74031808f06ee 0x30ac5bd835f074e) (w 0x46c2bd84210b1a 0x27f451cc83d08d6 0x210419787a10996 0x1f5441f883d12ba))))) (q (q (q (q (w 0xbc028882900be 0x20fc24b8c4296f7 0x1442108b7b1066 0x2e7e2938b9e97fb) (w 0x1b7c34c873717ad 0x1abc32c8d7d1857 0x39c5fe83611942 0x6b448b8c1b01ba)) (q (w 0x125c5e682270842 0x1f5408d8b7b1066 0x20fc017882900be 0x14441e89fd00a2) (w 0x17c2f1883c80bf 0x32ac3c7405180a2 0x2dee0df805f9492 0x25ec21980211809))) (q (q (w 0x19dc6e88ac506c6 0x149c2508d67075e 0x19de210811b0e7a 0x1654478878d145d) (w 0x10bc4bc87290b2e 0x2b123c6c6050a4e 0xd8c1d7867b1ba2 0x136433b878d06c2)) (q (w 0x46c39e87c509ae 0x1e3621087e7065e 0x186619186191a05 0xc8c13a85951901) (w 0xb64315861b0632 0x1cc437388f10f62 0x181419787330e52 0x107414287cc945f)))) (q (q (q (w 0x192c0da85210802 0x1f9c309805b0b1a 0x132c311848b120e 0x213c08d832f0f8a) (w 0x89c48e87e7005e 0x14417d8895111a 0x1acc19181e0850b 0x2dcc1b0880b075e)) (q (w 0x28bc2c68c430862 0x135c26c84210f1a 0x1f9c08d832f0f8a 0x24745e68285120e) (w 0x2254017884f044e 0x219a142c05105f6 0x10cc29c80e70b2e 0x1cdc3738929118e))) (q (q (w 0x19dc1bc8bb50e7e 0x124c08d84210e7a 0x5bc3cc45978a4e 0x1ca41658c2e8cef) (w 0x17743cf46b38866 0x10841658b41117a 0x124c250858d0236 0x7860f0880a8e7b)) (q (w 0x3232359c4210d65 0x53416c8a790086 0x1cfc34b81a90dce 0x46c45e8c2f192e) (w 0x1cf435983630596 0x124c250858d0842 0xc8c31b86188d67 0x204230cc0e7085a))))))) (q (q (q (q (q (q (w 0xd342e985cd07c6 0x1e1430c8c970352 0x22f439b873b118e 0x1acc194832d0596) (w 0x46c21084a10926 0x2ed21a6c7e70b1a 0x233c19182d91b16 0x33bc3d987a70dce)) (q (w 0x186608d82cb075a 0x1e9c37388e313f1 0x46c45e8c2f0e7e 0x108406e86188d67) (w 0x2d0c50346198b1a 0x46c35986191412 0x310c1b183610b1a 0x2d9436546198842))) (q (q (w 0x9b416b82550bba 0x227460f868b009a 0x1b3a39ec819044e 0x1cf453d865f0646) (w 0x233c4c18761176a 0x1ecc3d387ad0dce 0x46c16583ad19de 0xd8c1b0858d00b6)) (q (w 0xcb419484211886 0x1f9c1a6861909de 0x213c1138bcd123a 0xbec456888d005e) (w 0xf8c2e6405b80a2 0xc8c1a489570ba6 0x1ea43c289f90c0e 0x1cf62c687370e76)))) (q (q (q (w 0x16c23f80dd13ed 0xcb439e88bd0596 0x310c1b086190652 0x2f34210858d069a) (w 0x89c48e87e70236 0xbc02882fb109e 0xbec44a8285120a 0xd843d1405b80a2)) (q (w 0x35dc61542858b2a 0xa1465086af0cb2 0x306c48b80dd01ce 0x46c5e68421092e) (w 0x6b444a802f109e 0x247417d87e700b6 0xf202dc22700a2 0x16c48342cb813a))) (q (q (w 0xd362ae889c80b7 0xd4230cca1b029d 0x16ec320473d8536 0x16e2f8805a8b77) (w 0x132c27787a11081 0x6a43e3841d0a3a 0x132c51c478d833e 0x20a448e87d51066)) (q (w 0x16c113802f00a2 0x2bbc0218c888f47 0x1b9c1a8814f05b2 0x30bc39f86ef0d2e) (w 0x11ac3c687a3117a 0x374073842d0b2e 0x24743ea811b179a 0x20f40178829044e))))) (q (q (q (q (w 0x122c02d883300a2 0x1bdc39e89568b2f 0x1a7c1f283190646 0x1e340a58655192e) (w 0x1284249859708d6 0x1f5408d8bcd0916 0xbc4148227123a 0x20d44198051107a)) (q (w 0x1e8c359459780b6 0x20a4113891d0faa 0x165c02d8051005e 0x20f44aa805b106a) (w 0x3124420459780b6 0x165c19386b3865e 0x20cc41e802f1052 0x12f45f5459780b6))) (q (q (w 0x20f42f285968f1b 0x125c4aa459780b6 0x16c41e85970f47 0x163419181e09017) (w 0xebc3578659173e 0x133426882851942 0x306c07380dd122e 0x78621081ad0236)) (q (w 0x784357c9fd1079 0x24743ea880b179a 0x16c414822700a2 0x20f44808597005e) (w 0xa144ab41e180b6 0x133426886af0646 0x6b408d8421122e 0x245c2658bd3107e)))) (q (q (q (w 0xc9c194832d0f46 0x1d2c0d6884103c2 0x20a43ea811b0b2e 0x14448e805b107a) (w 0x89c210802f179a 0x1dbc3df8630805f 0x16c421e873b13a2 0x196a028c37909b2)) (q (w 0x13f437e405b8976 0x12b46138d6a83c3 0xb1429e42858976 0x24a446387110866) (w 0x165e0ef8974858b 0x110426c80451951 0x1a6439b814d117a 0x297416a45b18842))) (q (q (w 0x18c615b832f06ee 0x22ac32dc31f005d 0x1bf614d8ddc8d5f 0x16c445e8d2b1649) (w 0xddc21e45b18842 0x37dc07a892c8f47 0x202e0df846f02ca 0x202c408c12b1165)) (q (w 0x11bc3cb81bf135e 0x2a346f7480b805e 0x992433c217125e 0x22ce1d183a707de) (w 0x2bc46e48e386be 0x290c174832703ea 0x168c2ae40af8b4a 0x25ec16187289203)))))) (q (q (q (q (q (w 0x22447182c38866 0x2bc09b813b0e4a 0x15ec433889f0a4e 0x191c45784210872) (w 0x202c3f480e908d6 0x2be01786af0cb6 0x260c0a68a6f1549 0x1ccc39481cf0d42)) (q (w 0x17640748433179e 0xde45ce49058baa 0x233c2d84a0789b2 0x5a439489290cba) (w 0xebc69b86a90862 0x24141b18361140e 0x15ec433889f0b4a 0x3a443284ff0842))) (q (q (w 0x176440587e9005e 0x16c6457860b0baa 0x10c232eccf3075d 0x1dac4948b031a6e) (w 0x16940fa8051154a 0x290c44f82e9064e 0x182c2d881111322 0x108418e8315015e)) (q (w 0x3a4457886509fe 0x196c323880b0fd2 0x10c2057c02f0d5e 0x6844948785069e) (w 0x235c3e286df0dc6 0xcbc08d834f994e 0x1fa407480af10a2 0x13fc01784211016)))) (q (q (q (w 0x191c32d88af10ca 0x3a41a740af8d5e 0x21443f4832f0236 0x22bc05782f505fe) (w 0xbc210865b10ca 0x2be357864709fe 0x2be057865b112d 0x150a02ec05d0e49)) (q (w 0x7ae2bc81eb06e6 0x35221a7c4170f31 0x1b64467869f0e62 0xc7c45545438da6) (w 0x1abc2f280ae8b63 0x202e4d78724815f 0x1ffa433c331191d 0x241606b80ed1386))) (q (q (w 0x5e40b78b9310c5 0x34606881b901f6 0x22f416b83e51535 0x19420bcc4210882) (w 0xadc0bc4a09815e 0x28be057864c82f3 0x131251cc1af1705 0x3b41894a6f8362)) (q (w 0x314c07d805c8627 0x11c42bd89e1019e 0xc74400842b0122 0xc744008a6f005e) (w 0x282417f865b005e 0x227c1bd8db0819f 0xddc39280891186 0x110409b813b06be))))) (q (q (q (q (w 0x24a446787850866 0x1a7426984d10e2a 0x318c24a86990d2e 0x2194088899d0296) (w 0x10840748c37112e 0x33c3f481ad005e 0xbd4057865b111e 0x233c66d48c39412)) (q (w 0x54434c86971252 0x89c24a81dd00c6 0x318c08c8421186e 0x6b401780e909a6) (w 0x249c51741dd96b2 0x230e50482f51186 0x28be194832d1b49 0x235c4ce83c707ca))) (q (q (w 0x46c11d8655192e 0x30dc43288c310a2 0x6b4017842101d2 0x196c44780cf0fd2) (w 0x2be50485e5015e 0x892067c1b11969 0x914120822584f6 0x230e2d5895684f7)) (q (w 0x2826250849312ad 0x181462285c313ed 0x1d3c28484970842 0x10c4394892911e2) (w 0x170e26984970842 0x29be0d5840d0a21 0x27443b787bf1551 0xcf45024a9b8e76)))) (q (q (q (w 0x2b1661a8508940b 0x376419fc33f05d5 0x13843cc4aef842e 0x2d0617a8924964b) (w 0x147a492c2ff1249 0x24943f44b439222 0x249635780af0cb6 0x1f3a5b2c4ef17d5)) (q (w 0x67c0d484cb1b3a 0x46c19788d70f8a 0x148c2568d729707 0x1e5c27781b516ca) (w 0x21442358b83115e 0xbc492865b1682 0x2312492c6af015e 0x248c55248c58686))) (q (q (w 0x132c2d181f5117a 0x18f431d82e50222 0x942491c343124e 0x1abc05787e905fe) (w 0x134c0ee42518cb6 0x6b401780e90842 0x24944478923115e 0xbd4167825110ca)) (q (w 0x1abc32d857b015e 0x302c0e5824283bb 0x85c49782e5072a 0xbd461481dd113e) (w 0x1abc32d857b015e 0xf942668a2e815f 0x195464b88d706c2 0x2bc428811b0476)))))))))) (q (q (q (q (q (w 0x6b401780e910ca 0x249432d888f04a2 0x72e2f28896815f 0x2be357865b015e) (w 0x7761bd83791931 0x3212128c3771201 0xc743ff43958d6a 0x168414180fb0cb7)) (q (w 0x1abe01781b91b4e 0x32d407a833910c5 0xce609681b114a6 0x1abe35786230c9d) (w 0x2bec36781db18f1 0x1c443b786cd0c1a 0x1cec24a848d118e 0x22f44898a070e6e))) (q (q (w 0x149c15b84d30842 0x182c495460d8b4a 0x1c444cb876d1296 0x1ee43dd866d1606) (w 0x134c2108b870f82 0x183408e8527056e 0x240620685d08c1b 0xb246a2802b0865)) (q (w 0xd32491c96b1252 0x7d41bb85a30a96 0xc5438b434d8c5e 0x108458187110d92) (w 0xbc15b80af0c26 0x2b643e649258a4e 0x1732495c2910552 0x1104194854b19c2)))) (q (q (q (w 0x1e0416a8b6b05ae 0x133449286df0e6e 0xbc15b842109a2 0x120406f80cc940f) (w 0x92436587170cb2 0xb5c18d8329040e 0x1b9c38882d516d6 0x281c45e873f0e6e)) (q (w 0x7452483991256 0x218430982830362 0xc743ff82b70222 0xbc057812d109e) (w 0x15d444e85270842 0x10bc38d852c8733 0x140c18a86cd0ba6 0x24a41a88b130a0a))) (q (q (w 0x28642588ada8903 0xaa449587cd0832 0x1bbc24045058522 0xb5437188d10f0a) (w 0x28a44ab4481856e 0xc6c2408329065a 0x338441144819252 0xc9c194832d0c82)) (q (w 0x120436f878105aa 0x108426584d1099a 0x2bc45688610c26 0x612296c02f056e) (w 0x90401a834b1716 0x1b9c16a82d703ea 0xe6429688bd0e7e 0xa0c0d880fb0a0a))))) (q (w 0xc743ff8111056e 0x1084017812d109e 0x225201ac0af0122 0x2bc01a83998bd6) (w 0x1c5e49388ac806b 0x22b4322888d006a 0x2b72411c6af015e 0x249601782b7124a))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,207993875794555023565875363844),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(19,10920940892388331790341),(23,6235476935654773530676),(25,1044953874766020741),(26,337590683657580087131496773543472881393749),(36,846840451219166216171825692679),(39,84929621543246900267909127),(40,38387232159450403762200638),(41,127558852092039),(42,7969961814377993674887),(43,8191210140627507470471),(44,1035923583082487951),(45,1117016417478754461),(46,9298055312498387615868),(47,4381456090730783379424932338384948),(57,972878684850626695),(82,1216014784571498502),(87,9297920179767735935061),(97,7674638264415596716172),(100,136901278531636),(101,12544200348019135275027),(102,130869245464505973024653331),(103,6789163013784072274053),(104,614086269754229171809661690005),(105,16644276349),(106,168797668312490710580357389383408701423644),(108,168797668150216573936684183442075429158916),(114,10330415389651463372805),(117,2515281263158786803703399991230492),(120,163423802254450953630540414980),(129,120960574496901),(132,990910679572783237),(135,954862087519248519),(144,19949268380100378662846468),(163,1121523314164293729),(184,68010157747885589478375558),(188,465557787601701690339386409656414518788100),(198,57732591180710308773789829),(201,139654889193525),(202,42706621894078026427078628511581274247),(226,8412530502476195242009),(227,139102919516317),(228,224307217989731),(229,138555176222820),(238,2150190460839210870385628521054212),(240,140204377366732),(241,10773348923201055662084),(245,129757741392005),(247,564567155623429272985993978004),(248,1026919682362613892),(249,1026919682631049348),(252,136353871487108),(260,10846928735012546469894),(261,10847144907794660253702),(262,10847144912193109417990),(264,27808430166940115682902036),(272,819750800968704134),(273,1035923583082487942),(274,1035927981732978822),(276,886398317425758372751909134373),(278,3434430467545675139617442544597636995849723910),(285,26297272829385728552280084),(286,8560118009301034123397),(292,1806001728584532012),(296,1044962118283944007),(297,102266259734690),(299,886454532439467932373360123940),(300,61147003097275227364555517762478899266),(301,762659319474213650280250245124),(302,38387195256937462955900969),(306,1035945575865442438),(310,1148513574035144861),(311,886396201694690895436865437737),(317,574473698252265855907775185030),(318,139654017376430),(321,136349710737540),(322,8302030241948725649460),(324,67102983767830900373586054),(326,16040902799),(330,27038962371691805634444794568189611609302321119236),(331,38387896264764402096791593),(334,10920940921525658525704),(335,402911936814960925253049617778424743608324),(343,97318457409577),(345,11879645328),(346,13208364209366676987945),(353,2474711493702668040777630275248148),(354,8458066893528130193255825274339381),(357,59243748473242993550229637),(365,215426352397781691466688806934),(368,6383334645811997974663),(374,101717107875892),(380,7748497031952146794153034841309236),(388,170428262178854),(389,886458763938104537795170590758),(391,124833028297934009629335590),(392,74959156884858481591074838),(393,4685909891720541544477),(411,38085074311363111413989420),(412,74961960934120158156529817),(413,1148522920622260386),(415,100617059352726),(422,945861151974707896067482435623),(423,1117016417277452494),(428,127008022667411),(429,887298196832829572),(430,896305396087570564),(434,1459212464192790532),(435,1459221259950268420),(436,990910679573176468),(442,1026937276964839556),(446,1468220762757849094),(447,1468229558850871302),(455,131407076245678),(458,533626228256691685176575526565931592777734),(460,16980574308),(471,15053020595190753755202),(473,923326993851793540),(474,1135030266232471708),(475,932334193106534532),(477,986377388634980484),(478,756685010740740136),(486,61147003087371706902721048117766389788),(487,128452353245149422426816524),(491,2109625644049759195788039638269977),(492,8744783632610385698964),(496,62870525954606528277364872),(502,128452427041132916653998094),(506,1035950524204638342),(508,9187307307807158878344),(525,1013429776952729733),(547,1121523314164293758),(552,999917878961684615),(571,67798091974239577311694488451628417072),(572,1837537925522219101),(574,1531276106215890964),(576,171550178179482116056094542594998797515999765748359099459201007638),(579,9445746396066468855963),(595,210015244607582),(610,9187307303958264094870),(611,42540407589477549259031706479166587036),(612,9445746397715736682656),(621,99516339634323),(622,311992929939422362203222278210),(636,14497276111),(642,76473708396348117213028401),(660,8412404431376664789092),(662,22655159963118198378530402383818972975080677965846),(663,3791545928077335452654124609426299489769111558),(673,6267527041043050268294787979460628),(676,68628007662391953244709155911043006470),(681,7261652348774667755357265938145318),(682,1013430876867526816),(694,4219201763848670492047683966058632),(695,1071983720276615337),(707,138554371768492),(708,13429788191944442740780),(715,250089580634885929502739955717),(716,13503584176538181550126),(719,136897519493157),(720,8301863588420205617300),(728,16913465397),(730,140202229817479),(733,1148539964663251119),(734,139654017630382),(735,123709488226454),(736,139654017433774),(737,4686035998007800537108),(738,14610321265866765189166),(752,1945622115810689074),(762,428359293447726618612752400430),(763,139654687866964),(774,11601851327384144534587937979094317013577408880660),(775,8377615646859404097766704512614444),(776,14352134411077055889466),(778,107599010185720359486767172),(780,2287612455515962130440),(792,60148745390680774917136406),(795,1319612968828518444),(799,1153061708313116847),(809,3449113),(810,26297272838392927807021076),(811,1769950938648330244),(812,1787965337157812228),(813,16644276277),(814,2150158273491163044391430960373764),(815,1823994134176776196),(816,3318039),(817,1842008532686258180),(818,126034501659974905484714052),(819,103370500236976676494098519),(820,38386973855493775927328800),(821,3137893),(822,3547445),(823,126033542186047456325828627),(824,140203706269879),(825,19948161548430509430849540),(827,1117005970977038491),(828,3318025),(829,3350793),(831,3318031),(832,3481873),(833,3547409),(834,1751958533056086060),(835,1769972931565568044),(836,14352044320389790793794),(837,140203236507823),(838,3252501),(841,25994340335139282386731012),(842,2072660),(845,27808503967428858670661652),(847,3514649),(848,3547417),(849,3186971),(850,3219739),(852,3350811),(854,3219749),(855,42706479857785145249474301964229206101),(856,1319609671501783044),(857,75263934161626724898889780),(859,3252519),(861,3350823),(864,1337622421817655328),(865,2287643989510319243286),(866,3547433),(867,14499618272979467206722),(868,14794766178158820032578),(869,1783483730447679532),(870,14942340130748496445506),(871,1819512527466643500),(872,1842030525603495980),(874,1153045214162182304),(877,562214267069036816479660004715971211501590),(878,1724939137671036976),(880,3449143),(883,3547447),(885,127243943974902352740499493),(886,981901280825409620),(892,3547457),(893,3187015),(894,1657394489109315631),(895,262473514794756239832709087236),(896,307039356430458420304583819268),(897,3318085),(899,3252551),(901,3318087),(902,3318097),(904,1878068121400131634),(905,38387896219722907459764274),(906,14610298737421724516418),(907,1116993874939789438),(908,1711436585126035507),(909,14905536733288342437946),(910,14610388828108989612090),(911,3318109),(914,1134987379439861884),(917,15384967400829044949012),(918,3449173),(920,3514709),(922,2810153),(924,38388006945228844958466096),(926,175926021578784),(928,1013411083510292628),(929,1143994578694602878),(931,311992929976338370547801489474),(932,963850593599782998),(933,4685909891720541560854),(938,3514721),(939,819735405523927094),(941,1035908187637710950),(943,1661881595122647120),(944,3449189),(945,3481957),(948,2941225),(950,3449191),(951,3481959),(955,307042076661112988414421516332),(957,981897982155882520),(962,3481969),(963,1008886589873487968),(966,9445872500154973225117),(967,810728206269186100),(968,657604719426961424),(969,881506399244266231986032812052),(970,107598382910851808959569961),(971,16912711733),(972,136354073264332),(973,10957852425724613115940),(974,1116993323170717828),(975,1544768760739938326),(976,4686035996358532849689),(977,1540340480276619346),(978,8523422683936004055175),(980,3416445),(981,1035926878865449012),(986,38387453524886736060530736),(987,12080873597),(994,38386863152510234679238678),(996,6752319063033396625460),(1000,8818579617206003564698),(1001,1071984270166646953),(1004,11400574283493642354724),(1007,1873552973880434726),(1010,1139534415481462938),(1014,1720444882952609847),(1016,6125021676485269176348),(1017,6493974569610130817105),(1026,20941183859800062961673525163811383460534279850194700551110660),(1027,15089819494550180372486),(1029,41875063323312256233845407101609885820),(1030,140754602877118),(1031,262468981064678267941168398340),(1032,1134991228871409788),(1033,32644834489262065861394464),(1034,127008492945623),(1035,9445881507354093748384),(1037,7674633757517434462344),(1039,2150190453584585897409895756611588),(1041,42706479857789377080255857115357962325),(1046,14647012062339038109700),(1053,1040433780048076967),(1057,13208440770560342286377),(1067,1720444883154198590),(1068,15053020599039849799746),(1069,6308091860250353609142682482032660),(1070,571997214891512016748615368839),(1071,8782540868951955669640180626825224),(1073,136349240836228),(1075,2576128481994812368921111155761158),(1076,794795892453346561441669709856),(1077,140204444598497),(1081,1148554809680715945),(1087,981902380337037398),(1093,1008926177124515936),(1106,123707340431513),(1108,4381493223491685054086858595696774),(1112,12618036870511105556559),(1113,70126184012817578937352326),(1114,2892057),(1115,828761848849604741),(1116,828761848581169285),(1117,38388006895683750760792096),(1118,1540282755446382614),(1119,1878069770868924493),(1120,1720444882952806462),(1121,2576140874392338474293128824471596),(1122,140204444147865),(1123,3416421),(1124,1607845547359404080),(1125,1265563178176659478),(1126,1148536666665377990),(1127,3383639),(1128,3383607),(1129,1265545583842869270),(1130,18740379584583234373206036),(1131,25691961310803128658108438),(1132,37783433354953239219109920),(1133,10330568524683647590420),(1134,1720444884832018494),(1135,1265563178176782358),(1136,1265563178176757782),(1137,70126184012817574910804037),(1138,38387896242240905932324934),(1139,1013432525396541492),(1140,14093884496543895789647),(1141,1396149973036736534),(1142,1531274456680013844),(1143,122060287959193),(1144,3383679),(1145,3137917),(1146,815239504021577868),(1147,84122774044758),(1148,140200014946457),(1149,10330559503190271901704),(1150,3121521),(1151,37783433363966486458892368),(1152,13577299091390355341329),(1153,12080611380),(1154,614086267798590569366935740437),(1155,1482876),(1156,8302007711854148894856),(1157,13208364209916567396422),(1158,119309091897396),(1159,14563876960),(1160,14563409944),(1161,3468402264857574031380),(1162,6789226070776395014292),(1163,29319919527919614859411478),(1164,38387896273767753061204000),(1165,1724931989905735712),(1166,101715093651496),(1167,202317321011248),(1168,119307280056406),(1169,69288037731723697135179020372218626054),(1170,126472324182443418669430624081791036732834926425464854),(1171,140200082071702),(1172,3416405),(1174,9297920205609078169724),(1175,1044962120432017577),(1176,1044962121572868265),(1177,2892097),(1178,1445708813008764960),(1179,127008090284182),(1180,123709555400854),(1181,3023129),(1182,1720444884831944759),(1183,4685968442362444513312),(1184,1715922041267961924),(1185,4685720720192743718944),(1186,689132662241525788),(1187,119309092462644),(1188,8191061518541202309262),(1189,11363649242107861958661),(1190,11363577185613537116185),(1191,945882303675396962261567692846),(1192,1724939137671037008),(1193,3023207),(1194,16711122996),(1195,262470492037476332793191841836),(1196,828762948092739719),(1197,968383332164452484),(1198,1148554809278136489),(1199,101167351906367),(1200,1121489226686472340),(1201,7010591510957722378375),(1202,140202229817497),(1203,1044953874564694152),(1204,972895730301067417),(1205,3416373),(1206,101716168220726),(1207,1391662868097286164),(1208,1535756613347213332),(1209,25692699239112873404039188),(1210,25692699239113973116993556),(1211,14563876950),(1212,267426484283635825972804730948),(1213,257522057164249056065618214932),(1214,29319661241973535297241117),(1215,29319845709414273399390228),(1216,140754468700269),(1217,3383655),(1218,118209647976595),(1219,11363577184513824161817),(1220,9445881507353825247385),(1221,8302034753247350726816),(1222,38388006954236044078727216),(1223,828761848245624985),(1224,1040432681274646678),(1225,15237506058024618049606),(1226,69521204589656107308613785),(1227,3449175),(1228,37783433336941040001228877),(1229,972861642219094161),(1230,27808430166941764950343700),(1231,1153058409375260825),(1232,16711860310),(1233,267426484283635801780595769380),(1234,1121498015665127448),(1235,1720497661725851703),(1236,1616862088905768998),(1237,140204444410009),(1238,2793769),(1239,65288783422205409042309253),(1240,1531292598890307652),(1241,3137847),(1242,31240779577655527425639675988981227375052806209540),(1243,98967321813032),(1244,3449129),(1245,9445881505701738938530),(1246,12618144956902162448454),(1247,2941239),(1248,1441221703438303264),(1249,8301796027828255506580),(1250,1396149973036736550),(1251,62871706505693199774892168),(1252,107598235332395619655786537),(1253,38387896215219308503482400),(1254,1724931989905834064),(1255,16711352344),(1256,3514711),(1257,2810167),(1258,272378244514577812723161440294),(1259,10920927384338698674214),(1260,10330361346455935041553),(1261,1396185707164639270),(1262,136899399221272),(1263,12544222866021097578525),(1264,1121489226485145748),(1265,15385147574503101579341),(1266,1535780805556273184),(1267,1540282755446382662),(1268,175933739221024),(1269,13134568226422339821604),(1270,12618144956902162473030),(1271,1544764912113598486),(1272,4685909893919564873760),(1273,120411020517526),(1274,1585320401456799761),(1275,37783433354950489835978772),(1276,1711436586065633372),(1277,9445746397716005126301),(1278,136901278072884),(1279,2150175607069896720337864199553028),(1280,1531274456545517588),(1281,26297162157928486757777430),(1282,9408839379524223475862),(1284,2535563671855448907461402672087084),(1285,114861087508177387602452557),(1286,3023201),(1287,32644834489262066062721056),(1288,140202498285725),(1289,1333121018595975206),(1290,8707655931444088512657),(1291,1860056471401062438),(1292,8117288054694178070661),(1293,154485544845344),(1294,12752216221),(1295,1121500773102297238),(1296,1720444882952544289),(1297,18740379517029239962648584),(1298,70126110225840185325715588),(1299,1265558230038773780),(1301,1751936540138848260),(1302,8191210140627708854419),(1303,262470492037476332793527459893),(1304,1135032458745290793),(1305,10330424401798990340103),(1306,3481897),(1307,1337586683192983560),(1308,486445940870971409),(1309,1044953873960206417),(1310,1396161517908705302),(1311,1540278906014556182),(1312,16711843924),(1313,1157562006184059030),(1314,990879889489076371),(1315,29319919505397767626555414),(1316,7969822190145430036613),(1317,86321730322579),(1318,7674638264415596716168),(1319,1445708812874547232),(1320,3579082725449997352992),(1321,6789163015433339715732),(1322,2548009),(1323,1400675013006532646),(1324,990912325283455124),(1325,1134986279256465449),(1326,1400667318371532822),(1327,1927609368179417180),(1328,1720444885033271351),(1329,14093884498192760496183),(1330,1720444884832018526),(1331,3023169),(1332,127558852329583),(1333,8117346603139205333137),(1334,9187334333802767368244),(1335,1585320401322582033),(1336,1013430327178879174),(1337,140754602959038),(1338,77379554476576516559077533),(1339,1396163717401862163),(1340,1396149973036507155),(1341,108211478896886720403791879),(1342,13614192579538177507398),(1343,33249445004553216239992870),(1344,136354743525417),(1345,945894393560854487196821405758),(1346,9445872500154570481824),(1347,7969822190145161576581),(1348,127558852329543),(1349,127558851551271),(1350,127005942538415),(1351,972891882009985093),(1352,101167217582213),(1353,37783433354957087375491120),(1354,38388006945228844220153904),(1355,828762946817564807),(1356,1040432681274491015),(1357,849282484289657082270605697118),(1358,8191210148874247389329),(1359,9150521906049991196817),(1360,140754602672239),(1361,131403989049519),(1362,13208364209916567396390),(1363,1148541614534877334),(1364,7748766889280406320438367570681950),(1365,101167352037439),(1366,8191183131675536392342),(1367,1071978770998018193),(1368,4685936921015491215398),(1369,1720444885033402430),(1370,846816276540187612969203023894),(1371,138550680191030),(1372,138553901416550),(1373,93701196901639459355156502),(1374,1531277205727518788),(1375,140754467790941),(1376,126035018155287723565793317),(1377,314466089898014508338383159316),(1378,58492969205788484080612352138458841094),(1379,140202229817542),(1380,108202698242201285109932073),(1381,108202698242202934377373737),(1382,136354408882380),(1383,14942159953224739758086),(1384,1612358492500041798),(1385,108208011408953200889102437),(1386,1396183508611162150),(1387,11437229051169969717255),(1390,1873531533537984534),(1391,1585320400853245984),(1392,122060287959175),(1393,12987070831176964505632),(1394,122060220833942),(1395,126035128849273411945013284),(1396,972895730905170070),(1397,140754602934455),(1398,1603340298196131876),(1399,9371986446864738492566),(1400,126035128849273411609469005),(1401,13208337187768711176199),(1402,1148557009174143198),(1403,10330559504839539302405),(1404,10330559509787811454981),(1406,1135029716073300092),(1407,13134568226422474448964),(1408,13134550210374026240036),(1409,126034354081518715711144013),(1410,12147720276),(1411,115465402853049207104331808),(1412,89464348029139843910148101),(1413,1391629878721429524),(1414,10367538570177045364744),(1415,257506036793989633953746812936),(1416,972895727079120967),(1418,210015244632123),(1419,104465886789671),(1420,8043748802220791185540),(1421,14021056788617746849869),(1422,1544748417559986184),(1423,1589788262325731336),(1424,140754603065407),(1425,1819512527466668073),(1426,9408956494009484296396),(1427,1139547059999326365),(1428,15975263196342934249477),(1429,136354073264205),(1430,8486358059002946240680),(1431,8560329700476840444040),(1432,122408425186410819356295234),(1433,119688342092277903713206338),(1434,1400689310483333182),(1435,257506036793998641153001570312),(1436,12987070831177568526368),(1437,12987070831176427241489),(1438,9297978721614351212598),(1439,126035128849273411945013316),(1441,77379554490089510772932632),(1442,552153902355768864671072124960),(1443,8560262142083711697029),(1444,1044953874564259973),(1445,1711436585126035547),(1446,8560262142083242008711),(1447,8560262141533486194824),(1448,70126110225840184721735812),(1449,8560329690579020873862),(1450,120411020517574),(1451,70126110225840185393381574),(1452,29319919527918515347783700),(1453,131407076245695),(1454,1153061707776245966),(1455,115154243088435586265817129),(1456,1720444885033402462),(1457,886461786031288140784453672992),(1458,9445881507354093748381),(1459,1468220762757849127),(1460,71950185134220793582696167568776003603),(1461,1396172513025081391),(1462,11437445226701466550279),(1463,13208337187768711651407),(1464,1148538315999994054),(1465,12544240884268098854917),(1466,1148554810150944999),(1467,68010157747887788702957702),(1468,7969822201690503454853),(1469,4564077006535826366955628700680244),(1470,1914090321751965744),(1471,15101255833),(1472,13577290084191100600337),(1474,7969822190145161461895),(1475,1720444883556876350),(1476,33249297399069380650074144),(1478,7969822190145161560199),(1479,562167573797991605099480959979389916266540),(1480,549707644132965457773498335366),(1482,1121527164670107745),(1483,15237433991081509568537),(1484,115465033918152339079438415),(1485,12654961887705280823366),(1486,272378244514564324466885181462),(1488,9187523510828929777860),(1489,38387896264764402701156432),(1490,126036604683378749644513372),(1491,1035925232349929606),(1492,1616862093402554430),(1493,267426484283635822124312592404),(1494,1445703314645237782),(1495,1603340847884836900),(1496,29319919527921814218211350),(1497,4612122917624860639254),(1498,12617964804669589348377),(1499,1878051627853299780),(1500,1261061223655587860),(1501,37726193094674034116331834788630563544042649567236),(1502,77380661294707545201705110),(1503,15237582615368918777926),(1504,8302034753243592204433),(1505,140203303690447),(1506,17114521753),(1507,13134550210372281212969),(1508,66498889792906709446082693),(1509,7969714099905612644485),(1510,67),(1511,257522057164172478927826354196),(1512,136904298913942),(1514,1121523315238346888),(1515,6937351691901245574968838457573383),(1516,1720444884832075831),(1517,9445881507353825247377),(1518,136903627686038),(1519,1121523315238158504),(1520,122060220711047),(1521,118761685573767),(1522,77379554490089514531528857),(1523,1153061707843354831),(1524,136904701575303),(1526,1396185707164614678),(1527,1396185707164639254),(1528,8301755493232384573575),(1529,15385134050509878386741),(1530,15101255815),(1531,1261023840260243476),(1532,8302025743848535875744),(1533,123709689569415),(1535,1657385142991847465),(1536,1914090322020401200),(1537,38387453493361538668937248),(1539,7969961801733610045576),(1540,1396198901304148006),(1541,70126220762173494038659208),(1542,7969822190145161576583),(1543,7969822202790015082631),(1544,68010047175511386971357332),(1545,140200014823574),(1546,140200082071718),(1547,8302007711856162185364),(1548,255044968012293734397450125334),(1549,309514329408786528776199782420),(1550,8523224517305122979973),(1551,30830486412040401280090116),(1552,421967749342159458715783104809592705564676),(1553,6641517000300547833908),(1554,38388006945224996063715360),(1555,1013431426018943123),(1556,1153058408301519017),(1558,9150292209824074612868),(1559,15237433991081979469849),(1560,6789122479188201341073),(1561,1040457421293019305),(1563,29319808824936074953621524),(1564,1040435979876753577),(1565,6124994650490130194503),(1566,10330361346455935025169),(1567,1116994424628510761),(1568,1720497661725851751),(1570,14093884498193632993367),(1571,70124486732196270763475077),(1573,8301796029477522948244),(1574,9445746396616225054880),(1575,15385156568508619440178),(1576,7748752081750438496603893685411872),(1577,70126110225840184721842312),(1578,127008022667414),(1579,1616862093402497118),(1580,136348636086288),(1582,123314344747336099095494722),(1583,77380587534779236272545940),(1584,1153061707843379407),(1585,28412966877236173258014740),(1586,34896786078917436165541591087193280535101471506436),(1587,13134550210374361784388),(1588,3791296842547965798877896812522907600360095748),(1589,1396163716931960851),(1590,906265805156997957200971751477),(1591,215421516141055859897210675204),(1592,1657381842846081063),(1593,1032535084037082625523725967380),(1594,122060287959187),(1595,123709555400851),(1597,1040455223679320279),(1598,1720444884026613847),(1599,103374594950219900188172295),(1600,2576128491667288936085707345477676),(1601,140204712927415),(1602,520002970203373528736757681221962320642054),(1603,1116979029519540358),(1604,252559716987521837668862312452),(1605,262463237744553761983627837444),(1606,19948751844240868136501252),(1608,247608864262673337835715706886),(1609,14093884489945752133694),(1610,14093884489946423287870),(1611,28412966877248818111520788),(1612,262470492037476332790507159556),(1613,63639366426696328461942222926344003650),(1614,11363649242107862130708),(1615,1044962121572753543),(1616,119687567288493311217205314),(1617,1121500773102198934),(1618,9408911456361258516642),(1619,11437373172956055117849),(1620,262474119257666047147430658054),(1621,7969822190145161552008),(1622,11437445230550093045801),(1623,1720444885033345086),(1624,4686036001307274756144),(1626,55616823422432118175875205),(1627,12617996332616565317651),(1628,855784546662424742),(1629,10773132750418941878293),(1630,101553310987325458780266521),(1631,1842030525603553326),(1632,224857241853998),(1633,8560257638483614703761),(1634,2150190453584401461496005454520324),(1635,89464347812967061796225029),(1636,1441205211233648665),(1637,1711436585126027349),(1638,940932357460450251106844975108),(1639,140754602959031),(1641,25691666153874806527926278),(1642,1652879341253935148),(1643,2251609940426824538008949281472556),(1644,2150158270771006118244577152696359),(1646,1531274456680013892),(1647,13245334270802591015013),(1648,269902968825080357342314709038),(1649,104465954168871),(1650,56494056015493839418056447216622551044),(1651,831924723608170158328480210953),(1652,262472608100405034161413668908),(1653,17613609726801645310645872814238875652),(1654,1657384043480219689),(1655,1711436585126060123),(1656,1010265462141159845005571407904),(1657,15089828501747556081668),(1658,855784546662424726),(1659,1720444885033345118),(1660,1010265461440143036158426234912),(1661,2150079032935904588249800676261892),(1662,262470492037476332792856322092),(1663,14647034586384019038212),(1664,9445746397716004733073),(1666,262474118076930293647676858374),(1667,307042076661112988413951754284),(1668,1819524075560099884),(1669,104465887043737),(1670,15385147574503235821645),(1672,13208422760010325221414),(1673,115465624213968196417077286),(1674,1148518521636069526),(1675,119989097627488584571437060),(1676,13208337187768711503919),(1677,122406174453919455710953476),(1678,7932928706946014584982),(1679,119989023840511190087385094),(1680,17614319690372888063741565640026431525),(1681,807226369962101599172454383657),(1682,1657381843852976176),(1683,21460868448531279285133316),(1684,1148557008301703358),(1685,8296352310013454361379438493581316),(1686,77077507516117049029140630),(1687,1000371008844328908165869068332),(1688,115465033918169381509677135),(1690,8560302668982195986568),(1691,2515281263158786803703400460992540),(1692,17614096554156082120555970151365787652),(1693,1468229559991721990),(1694,67797524066769768370557910805874589762),(1695,17614238568164834107961725334996574212),(1696,12617964804669589348371),(1697,3689691126247949647876),(1698,6896266878942124250284575321800708),(1699,30225949706249592599814150),(1700,465562775817001839479646700767038520082452),(1701,10330487445596233957381),(1702,6789226076823037657140),(1703,402911936794673563889425295793762731180036),(1705,140200082071575),(1706,140754603008175),(1707,9408875427564709216406),(1708,9408875427564239454358),(1709,144296839210555928168030771995941166981159),(1710,8276168942867201469388755357417534),(1711,9408839390521353044118),(1712,7305658333200229924999),(1713,12986944728737727963168),(1714,13429788191944442880044),(1715,119688268305299409180672066),(1716,1459221260956901380),(1718,855785096552431751),(1719,14905446627756328017964),(1720,1135026966690889852),(1721,1135030815786934396),(1722,1035947774888738918),(1727,981897982156111924),(1728,13134568226422474448932),(1729,1148522920823586978),(1730,6715299436706505596949),(1731,59243416400319521383055493),(1732,12617964804666367746055),(1734,1819512527466700846),(1735,222108462784558),(1736,140200014823447),(1738,8818471509373396263079),(1739,702640708921819161),(1741,13134550211474074664996),(1743,8818579617206003564694),(1744,8523328114940160647304),(1745,88520953921552),(1746,262470492037476332793191899182),(1747,1013411082570768534),(1750,8301845569623112196117),(1751,10330320810210796642311),(1752,2556499644343821228872497408226830094690431195110457901062),(1753,105015642783906),(1754,990878240020308116),(1755,8117490718327281189009),(1758,3136189716049103593478),(1759,17614319690375003757757909580850020358),(1760,139654017171535),(1761,10847144917140509089798),(1762,981897979001675909),(1763,6863013048721104756898),(1764,855785096552456327),(1766,8301863596116787011719),(1767,1008906931979452512),(1768,15089819494548301324294),(1769,1720444884831682607),(1770,1720444883556876379),(1771,127005875314759),(1773,549700692219197857197966205078),(1776,15033172020),(1777,136351724003460),(1778,828762948294164630),(1782,1015860),(1783,9371990951564951273638),(1784,1116978479696093205),(1787,75263934134592488791523476),(1789,1589831148581290032)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751072,get4 s2751072 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751072 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10845818db11941 0x13440578613005e 0x6bc15483509257 0x29c1c88060940f) (w 0x7d450387cd032a 0x6560d88165138a 0x2eac12983610be9 0xca40ce8ce1015a)) (q (w 0x1b7c5b58195064e 0x2274293892b0de2 0x3d4431803f0f4a 0x33c5298a0501ae) (w 0x132c26884cd0362 0x24440c88610582 0x1ffc15b852b006a 0x2234411884f063a))) (q (q (w 0x2bc35788ad0c8a 0xb6a1c8c421005e 0xde408e832d040a 0x11e440286630da2) (w 0xc6c4a58431062a 0x25ac49487111606 0xadc05786130842 0x77216dc527005e)) (q (w 0x33845d5836106c6 0x30da2fac5270842 0x65419485f50696 0x22f44f388b1023a) (w 0x1bc436f873716d6 0xfc3d2889d05b6 0x32d406b80f510c6 0x24443082c114a6)))) (q (q (q (w 0x1ffc15b852b006a 0x2234411884f063a 0x2bc35788ad0c8a 0x6c41c88421005e) (w 0xd6017831d0ffe 0x1aaa0cac4950dfd 0x78c24681690d46 0x474337831b062a)) (q (w 0x248c16484310006 0xc7415b896b1252 0x17ac05743918842 0x1f9c01a85f5912a) (w 0x1a8e05580c4806b 0x32243de878518e1 0x1ad419789db190a 0xd2416a46af8cae))) (q (q (w 0xbc15b843b0a5a 0x105c52c800e900b 0xa0c25e851d0822 0x35c07689050ffe) (w 0x35421848238372 0x356494831d0866 0x206406888a90511 0xd846df42898372)) (q (w 0xe0c144865a9257 0x22742ba885d18a6 0x44421d8c4b15a2 0x35436f876b05aa) (w 0x2184210842b0a56 0x6e41978091056e 0x135c26c84cb111a 0x10c401587008513))))) (q (q (q (q (w 0x24a418e82c90866 0x108416a86df12d6 0x98c0514a29856e 0x2f0428e8183082e) (w 0x8fc25e80d101f6 0x25d418e81cf0ffe 0x341a11fc1b90122 0x1f3415485d30636)) (q (w 0xd7c1d38401083a 0x1e044ed81f5047e 0x47462589230dbe 0x15e45148111023e) (w 0x135c4118289112a 0x184c21084cb09b2 0xbc15b8861015e 0x223419781b90122))) (q (q (w 0x195c5c38394847f 0x1ca40ef86e711e2 0xcbc21989750e66 0x1abc2ba8a3a84c7) (w 0xe564308227113a 0x2e1c1d78c4f0f71 0x279a51dc52700a2 0x1b9462989d106ee)) (q (w 0x28ec44e83950aea 0xd7c1b083630cc6 0x1084215852b04c6 0xbc15b8861044e) (w 0xcbc3e2811d023e 0x276c1a689e684c7 0x15e436f87370f72 0x312c13188951246)))) (q (q (q (w 0x44408f811d120a 0xcbc0dc823f0f8a 0x22344888645115a 0xadc43080af0842) (w 0x244017803512da 0x122c535423f8fce 0x24a4345842f04a6 0xb5449286df113a)) (q (w 0xadc40c88610842 0x2caa131c8ad005e 0x6744ab816f0156 0x218419383290332) (w 0xd8418a8956869b 0x2184502834d04c6 0xbc18e87ff0362 0xa8426684d10996))) (q (q (w 0x14b415487cd0536 0x22b401a87e712da 0xa0a131c23f09a6 0x1ffc0d882630a0a) (w 0x25b4296802f063a 0x134c01a80af0fce 0x217444e4263847e 0x3ec1a68863124a)) (q (w 0x98c0ad815301ea 0xaa4150829b0f9a 0x244430842b0a5a 0x25b418e87ff0362) (w 0x132c01780350fce 0x8fc26984cd09a2 0x31b42e541538a56 0x199429386df0f02)))))) (q (q (q (q (q (w 0xebc2c7836112f2 0x98e3be8c5d10b2 0x198c1a6c3630b2d 0x4741318395900e) (w 0xbc2108153023e 0x1f9c01a896d10c2 0x8fc26984cd09a2 0xfbc50c841e82a7)) (q (w 0xe9c1d1861f0b36 0x55c141837303d6 0x55e2bc81b10122 0xe4421880010329) (w 0x17d20cac4211252 0xaac129415382a6 0x152c5df41eb855a 0x10bc3178c850e52))) (q (q (w 0x3572282c4211936 0x1f0421789ed092a 0x1b94373892913a2 0x26f22cbc4210dbe) (w 0x1446ae8c8513a6 0x89c21083af1936 0x1e7c45e4051805e 0x6bc49a8a068beb)) (q (w 0x36d46db86768c3f 0x183a3becb270362 0xc6c5628527040a 0x1b9c467874f05a6) (w 0xadc39987291252 0x187e206861e8c1f 0x2ac502881b0ad9 0x1f343be84fd0826)))) (q (q (q (w 0x20642fa81110c3e 0xfb22b6c1b10122 0xfb642c826314d2 0xfb4246834b122d) (w 0x134023889d0aea 0x1b443658659040e 0x1b9c16b831b03ea 0x108445e873f0e76)) (q (w 0x3bc06f82b710c2 0xcb41948623005e 0x196418d86ca808f 0xcb4023811f07db) (w 0x2bc327856d0652 0x1ffc27f82b710c2 0x1f9c4b6823f063a 0x37c06b8153006a))) (q (q (w 0x3212023c02f01de 0x23c44f6862f0a96 0x15b4327454b919e 0xc743ff82b709fe) (w 0x37c1f6479f81ae 0x1df45c8490581de 0x156c1c186330b72 0xfc103889d0abe)) (q (w 0x1b9c16b81f5120a 0x6c443088bd0e7e 0xcb419483270af2 0x1e7c19788ad02ae) (w 0x11c44a80d702a6 0x25b418e87ff056e 0xd411f84ff005e 0x2412023c0af0fce))))) (q (q (q (q (w 0xca41968047023e 0x218411f80af0f3e 0xd44b68153005e 0x1ad42a540478fce) (w 0x77c373865713b6 0x10cc4ba87330e52 0x47408f832f0842 0x183c21841578e96)) (q (w 0x279c0fa8c3a8a97 0x1b7c39b877d85a6 0x29c42e889d05b6 0x56c07a80fb10c6) (w 0x15b4088811f0f9a 0x2bc21585f50c3e 0xc743ff809110c2 0x54c4b6802f056e))) (q (q (w 0xd43278623008e 0x14ac11f84ff0fce 0xb5c18d8d048f3f 0x1cfc39b86e705b6) (w 0xbc15b8227117a 0xc6c0ef8c8a920b 0xd8c1f6493592ea 0xbc482811d126a)) (q (w 0x216452343ed8842 0xc6c02686d10696 0x123439f86e705ae 0xfb408f8913117a) (w 0x21843cf8329065a 0x54c017896d056e 0xd43278623008e 0x1e7e11f84ff0fce)))) (q (q (q (w 0x1b7c39b80a70ef9 0x3d407d839110c6 0x15b4088811f0f9a 0x218411385f50c3e) (w 0xadc18e87ff0122 0x1b4461b8cf88efb 0x2416210831b0696 0xcb419488610e9e)) (q (w 0x18dc0f1493592da 0xe4416480010636 0xca4196893512d6 0x11c327879f0efa) (w 0xadc11f84ff02a6 0x89c3f3803512da 0xd643080af005e 0x19d43528b690cad))) (q (q (w 0xc54336894b00e2 0x34e2023c4330e66 0x6a4023836106c6 0x1a640a5814d0342) (w 0xb0a023c0e901aa 0x24ac0a9c5dd0bb2 0x163c37e423f8576 0x198c32c83af0d96)) (q (w 0xc6c18a866d1296 0xb0e49584330e66 0x3540238781022a 0x184c1138421047e) (w 0x11e01780e9015e 0x1a6439b8d890299 0x11c06a83918232 0x3a443086130842))))))) (q (q (q (q (q (q (w 0x135c26c802f006a 0x2bc4468645115a 0x78c35686748c6f 0x5340d4802100e2) (w 0xc38041e38296 0x24a449184330862 0x261c18d81e30d32 0x78e07485430842)) (q (w 0x2abc6f186770331 0x16f41b58373064e 0x227440d83a111ba 0xddc3e68c33083a) (w 0x53422081a900c6 0x1a8446788f10296 0x6d445687330e52 0x3ac21843a18af2))) (q (q (w 0x213c1d085bd8866 0x1ffc0f185d9056e 0x184c1138421063a 0xd426580e910c2) (w 0x22b426b84d9005e 0x2254057888d0c8a 0xab450a41e38c6e 0x107440d8ddb0b3a)) (q (w 0x206411387cd18b2 0x197c68443a1836a 0x5441a880690b3b 0x73c1d081a90552) (w 0xc6c33687ff130e 0x21842198733063a 0x32444c343a181d2 0x35146a580ea8cef)))) (q (q (q (w 0x19dc36c87310862 0x248c37886990742 0x218430982270842 0x136401784cb01d2) (w 0x223432288ad09ae 0x44431b8895015e 0x78c08d884f022a 0xc7407543a1806a)) (q (w 0x1a9649484330862 0x22742d2854d0ed6 0x213c1d085dd15de 0x78c088811b0876) (w 0x3a443086130842 0x135c26c802f006a 0x2bc4468645115a 0xe420f1c637112a))) (q (q (w 0x136426b81e30d4a 0x10844468645115a 0x2bc07488610c26 0x5a20f1c02f006a) (w 0x198c15d866f062a 0x24a4354843306c6 0x26740b9869918ba 0x50c43083110296)) (q (w 0x27fa188c1ad01d2 0xd8c69f43a195be 0x18de21084330862 0x242c60982171139) (w 0x168c31b87291306 0x10ec42783430c82 0x108418881110236 0xbc26580e910c2))))) (q (q (q (q (w 0x22b401a84cd09a2 0x174a352c1e309a6 0x14dc4ab86a98536 0x1ab618d8987062a) (w 0x11044278dd71139 0x10cc35682b71a56 0x25ac49488cf0f0a 0x1a7424a850118ba)) (q (w 0x52c4ce86990d2e 0x1a9400280010232 0xbc07488610842 0xd40d684cd09a2) (w 0x65442746a583c6 0x96421985a30ce2 0x125428089290f0a 0x52c4ce86990d3a))) (q (q (w 0x218430982270842 0x134401784cb01d2 0x22b401a81ad099a 0x1a9405781e309a6) (w 0xfcc1fb83a4832b 0x8dc1078217071e 0x19c42bc89271826 0x654088811b109e)) (q (w 0x11cc45686a5112a 0x132c0f184ff09a6 0xd40a184390856 0x16ac38f8d2e832b) (w 0x18b20f1c0eb094a 0xd840f1860b0696 0x24a43df831b0866 0x318c39b89d10342)))) (q (q (q (w 0x184c21088bd1226 0x96601780e9015e 0x8fc06a87810585 0x1d1418e84a48587) (w 0x10cc218836319e6 0x1742352c0e90842 0x1e145cc8c930692 0x1ca439788cf11e2)) (q (w 0xb0c2d583a90d4a 0x3a412c81150232 0x108401780af0c26 0x14bc68487128587) (w 0xd8c32f84310636 0x152421e452f8866 0x1c3c29786d3119e 0x10cc218836319e6))) (q (q (w 0x46408a80e90842 0x1674316452f8c16 0x19b4478831b1296 0x3a429787330e52) (w 0x14be3058119022a 0x16b449f8cbd0f69 0xc6c3678d090536 0xd8c679865f0e4e)) (q (w 0xeac29782b902a6 0x45408c82c3075a 0xbc074842104b2 0xf1c18d81e282a7) (w 0x68449487bf0866 0x244c631873713a2 0x9660748421117a 0x22745c388671a25)))))) (q (q (q (q (q (w 0x23c421e83771866 0xc5439488cf1306 0x108433b84330636 0x225401780e9044e) (w 0x223432288ad02a6 0x4544308195015e 0xd408d884f0232 0x1bfc0d080e48587)) (q (w 0x2272072c3c701d6 0x30cc6a380e506f2 0x10cc2188377078e 0x233c34f8731087a) (w 0x218421086d30db2 0x392297c89501d2 0x10cc2188d450046 0x1f043dc86a11252))) (q (q (w 0x22744728a6506f2 0x14bc16185d915de 0x46c08a8119109e 0x184c21082590222) (w 0x54c44a802f01d2 0x2bc4468645115a 0x3964308035032a 0x168c44e856f109d)) (q (w 0x182c63e8a65127a 0x15e462c8d348587 0x351c0a881a90f9a 0xd7c08a811906ee) (w 0x265c2198d49087a 0x1ee43dd86a11252 0x3941d582c30f82 0x19144568153112a)))) (q (q (q (w 0x2bc1138421111a 0xbc01a80e910c2 0x34fc28540e5832a 0x24a4336874f1296) (w 0x6b407486370e66 0xeae6b189ec8587 0xc5429b86a90d9d 0x252c4c384330cbe)) (q (w 0x19b449487850636 0x143c3ac874f0ea6 0x3a421082c30806 0xb0e08c8115035a) (w 0x1cdc0ef858f1369 0x1084162897b1756 0x85c44e88e301d2 0xbac11c8237042a))) (q (q (w 0xb0c2ec85dd124e 0x318c08881190686 0x325c61b884f0c9e 0x3a44308421035a) (w 0x13fc2398195005e 0xd40a1843901ca 0x6b463141df8856 0xe92162c0e90473)) (q (w 0x18c20085790f46 0x233c3a781510a1e 0x1ccc39489290d42 0x50c21c84ff08e6) (w 0x14be07484210856 0x14de08c81151a8d 0xddc20085790739 0x233c3ac843d0a1e))))) (q (q (q (q (w 0x14dc0a886970d42 0x13fc23988610842 0x225421581430872 0x10cc21883c706be) (w 0x108407481ad0a5e 0x3940ef82c5112a 0xd60178035032a 0x39625e81bf1685)) (q (w 0x135c19780d515b9 0x35615b842109b2 0x2bc01780e50cb5 0x223426587e7006a) (w 0x12ac25c879881cb 0x1b542558798832b 0x6e44888a850a3e 0x81c1bd8a0283bf))) (q (q (w 0x35c2458c5e858b 0xca41968c8a8a5f 0xb5418d817914f6 0x1ca437388cf1306) (w 0x2184297842f0e66 0xc743ff82b70a56 0xd40578aeb109e 0xbc07780df0842)) (q (w 0x317c2db8b2682f3 0x1964162889d0c72 0x3bc0bc83611942 0x14ac43080d701be) (w 0x213c18e87ff056e 0x2bc26988ad15d6 0x108401784cb006a 0x233c402844082f3)))) (q (q (q (w 0x10cc39987290dce 0x132c575884f0842 0x14be01a84d3115a 0x1c6c0b480cd0bc1) (w 0x249416283290cb2 0x2bc30984210a4e 0x14b2066c02f056e 0x1a2c4dd825519fa)) (q (w 0x1b2435380cd113a 0xd841b18ca10d9a 0x1ffc0d881790a5e 0x134440c8861063a) (w 0x22b4575884f099a 0xbc265803509a6 0xe544308262819b 0x213c066811f023a))) (q (q (w 0x134426688ad15d6 0x108426580e509a6 0x1f9c01a8861005e 0x22344888a84819b) (w 0x1b54271879881cb 0x2444072878d02d3 0x196c44687e70372 0x5e601a80af005e)) (q (w 0xc4c1cac1b10ffd 0x2a6c44e452d915a 0x3ec3ce88630f4a 0x25b4296891501ea) (w 0x1ffc3738bef109e 0x22b445e83130e7e 0x14be295802f0582 0x152606b82f31229)))))))) (q (q (q (q (q (q (q (w 0x152401780ed0729 0x3d44ac88628a93 0xbcc0968a53196a 0x15e61548b808adf) (w 0x122c3c286210b16 0x1f3445e89130e76 0x2bc01a856f037a 0x69c4f245498a92)) (q (w 0x15243ff89df0932 0x317a2a4c02f0842 0x35c31e81e10982 0x10cc23c8ac08adf) (w 0x1b442b789130592 0x19b449481b10636 0x1cdc1938329065a 0x22f42fa87ff0e7e))) (q (q (w 0x152442782b7063a 0xbc210852f0c46 0x14ac01a80af0c26 0x14be0bc80cd0fce) (w 0x2e1c51d8b030f71 0x165c35745498842 0x89c246842d10b2 0x201c19780ef01be)) (q (w 0x13046db456f805e 0x14423a87988b3b 0x21841af83611b42 0x183c28289da8c6f) (w 0x167431b842f0b2e 0x22c2a4889d0ade 0x1c3c35c861f0f9a 0x47c403865f0cb2)))) (q (q (q (w 0x294c4b682b7065e 0x35c06f80ef0a5a 0x218405782270842 0x22b418987ff0222) (w 0x1bf41044505805e 0x317431086bb0b16 0x24a43c284310916 0x2e1c55887b90f7a)) (q (w 0x258c54d83271162 0x2bc1138421059e 0x227401f803510c2 0x294c07a88630f4a) (w 0x22b418987ff196a 0x826295802f0582 0x824427832f0c19 0x3d443187a5113a))) (q (q (w 0x21841608a53196a 0x22b418987ff0a56 0x26cc3574209805e 0x317442c85ab1926) (w 0xcbc0178227091a 0x183c02845498cc6 0x1c2430685490862 0x196432b86630d72)) (q (w 0x4741b083630cbe 0x25b40ab832f023e 0x218401782270842 0x822028c505115a) (w 0x1ffc28280510362 0x44401788ad0626 0x14243b78b6e80a3 0x2eec458874d0e76))))) (q (q (q (q (w 0x2e6c4584209875e 0x123462e81dd0b4e 0x183a282c421092a 0x1b9c5dd8c2105a2) (w 0x1ccc39485910b1e 0xadc210842f12f2 0x149c282870f0cb2 0x37c077811f100e)) (q (w 0x2ac20983e085a3 0x16740f08799177a 0xca46b743e19032 0x28e430f85910a93) (w 0x82423a83e10f9a 0x149c28282d106c2 0x44401a80af0842 0x197c07687ff01ae))) (q (q (w 0x47c40380ef01be 0x1e62104c02f10c2 0x130425881e117ce 0x82444e82d198be) (w 0x14ac01a80af0122 0x25b407687ff00a2 0xbc06b811114a6 0xbc07687ff0362)) (q (w 0xf8668a884e8413 0x21641f683290c1d 0x1d3c218850916d6 0x149c16d85050dbe) (w 0x1c243318659056e 0x1084017834d0cae 0x33c3d28c2c85b7 0x217443143ed94a6)))) (q (q (q (w 0x2440ad80f501f6 0xb6c44e83ed05a2 0xc7408f811d0ffe 0xbc160842b07c2) (w 0x14ac01a8861015e 0x82402886230222 0x14418e839480a3 0x3340bc852f005e)) (q (w 0xcbc51440518fce 0x77c3f340cd89ae 0x3940b44179911a 0x1f9c0dc891102f2) (w 0x12f432d4169911a 0x2bc028839882f3 0x77e2968a5280a3 0x52c4ce893b0799))) (q (q (w 0x11c0d482a90232 0x135c290841d0f9a 0x184c21084cb09b2 0x144074803510c2) (w 0x2bc25e8173005e 0x22b40a9888d036a 0x14443080af1906 0x196c0174047911a)) (q (w 0x246c3144047808e 0x176411f85ab0806 0x4642108c370586 0x3a40d684d318c6) (w 0x213c023802f10c2 0x83c6ca415380a2 0x13f411c81111826 0x2bac1a1863b0996)))))) (q (q (q (q (q (w 0x3a401a8153115a 0x213c023802f00a2 0x3aa023c0af0732 0x19544ce847507ca) (w 0x10440d487990476 0x340429087cd082e 0x218430984210996 0x22340da81730236)) (q (w 0x325c1a585f481d7 0x54e08d82b701d2 0x3a4446817901d5 0x3ae18e87ff02a6) (w 0x3174194832d197d 0x6b426888d7133a 0x46c0a980eb02f3 0x21840578421008e))) (q (q (w 0xbc02880e9006a 0x11e2ec88dc806b 0x14601a85e3015d 0x2642057c0d50199) (w 0xcc448240cd85ea 0x826237852281ab 0x1c2462e854b075d 0x195c331865906c2)) (q (w 0x134c210834d02ae 0x1d2c08e811f065e 0x172c506850e841f 0x2f3421081788473) (w 0x5e608d815301d2 0x10fa11dc98304ad 0x47c16242c393de 0xb6e4b88430858b)))) (q (q (q (w 0x182c0ee439583ae 0x2e7439b8b030e22 0x7762938421117a 0x23c421f81111551) (w 0x8ea1f0c8cf1306 0x14ec3b3875d0d8a 0xc3a11dc52703ae 0x15dc301430f91a2)) (q (w 0x6ac4ec450588e2 0x14be0d58c3c8a5b 0x25322a5c5dd12f5 0x1b7c42d896b03ae) (w 0x15be074811b194e 0x2534350822b0299 0x22f42a182c30e7e 0x3a4210811b056e))) (q (q (w 0x167658e88bc8b2f 0x1b440a686db0d2d 0xb5c4a681d10456 0x216c2a18333066a) (w 0x108408d82b70ade 0x532199c59701d2 0x1d8c3c94335961a 0x150e399872f0cda)) (q (w 0x1efc2198c650f25 0x19c3368929118e 0x1cfc39b89d100d6 0x3a4210843f0b3a) (w 0x165e4c087928adf 0x10ca306ca1d04a5 0xe2c431460f8a6a 0x3ec0ad80f518a6))))) (q (q (q (q (w 0x25bc4a5415b82b2 0x2b4129463781de 0x47c0fe82c28c77 0x1a9610f88628cef) (w 0x18da353c5ad12ad 0x18de07783630a96 0x218a354c07b02b9 0x16e42ad46ad80f6)) (q (w 0x28d43b782568d5f 0x344a35dc1d70dc6 0x1e4a364c98311e2 0x24a44638431157e) (w 0x37bc2af46db92d6 0xbac10e860c8e03 0x94c41d86ae8c1b 0x1c466ae89bc8d5f))) (q (q (w 0x1e62389cdb30c19 0x6040c2816f0142 0x1c42393cb270e37 0x198c36988cf11e2) (w 0xadc210834d0592 0x134c19787c5023a 0x1ab604386ac8e23 0x1d1607481ad16b1)) (q (w 0x1df619786bb1959 0x1ba3c6c5671b01 0x12345dd4793835e 0xb2416d83610da6) (w 0xadc210834d12ea 0x9460fa82508f3b 0x2d6219ec33d1b05 0x1ca447884d31442)))) (q (q (q (w 0x19ca3cfc4210862 0x1b1450982350086 0x10f4334873f035e 0xa9426981d7179a) (w 0x1cd421f48058ad6 0x307c026804b13ae 0x134c5e682a5100a 0x10843cf82da8e6b)) (q (w 0x275c3b485508f3f 0x206e20980c08ed3 0x174241dc7810b99 0x1cd420185ab0ebe) (w 0x1cd6269856b054a 0x188436d858b1075 0x23245d746db8ad6 0x7fc635879c8ebf))) (q (q (w 0x143a3cec1d70d76 0x19ac576483b880a 0x4b40b244a7894e 0x6a4587466b85ee) (w 0x26b4219485d80da 0x8fa433c3631612 0x10c416d89290722 0x8fe26b84d90842)) (q (w 0x34dc3c088c71601 0x136426b823f079a 0x197c6c7423f8c26 0x29dc02481f70723) (w 0x23444678a3513b6 0xcbc16486d30dae 0x75c21082b7069a 0xb2415d82949193))))))) (q (q (q (q (q (q (w 0x271214ac6bd0da6 0xcb40fb8a1314aa 0x108433b839091c7 0x1f7a472c8e3056e) (w 0x201c08f81fd0902 0x239426884cd04c6 0x37c07786130842 0x98e2b582a5179a)) (q (w 0x10fc2d58b7d0e75 0x201c6698c5d10b2 0x134c0748bcd0842 0x1cdc0244481891a) (w 0x265c024473b8d7e 0x1263e087bb0d8a 0x18a43efc5ad1185 0xc6c18a85d50092))) (q (q (w 0x120439d88c70a7a 0x10842168495091a 0x75c25388e5054a 0x37c5e684d30ad6) (w 0xae4367404981de 0x334c0fd859103ba 0xdec4ea875f0cbe 0x12439a88050b4a)) (q (w 0x108426984a711ca 0x3a45e680df01de 0x1262b582a503ae 0x2f3406f80ef0721) (w 0x7f452b8bee83bb 0x77647181dd023e 0x16ac49f831b1a11 0x1d14679865f18ba)))) (q (q (q (w 0x318c08a81190842 0xcac06a4481835a 0x24a437c874f1992 0x12041b184330e66) (w 0x2be41d040d58842 0x46408a86a10e9e 0x10c44ce87331252 0x9e42e743a18842)) (q (w 0x28ba253ccc90903 0xd1a29ec35115be 0x1672051c0a3049a 0x1cda1a3c11900ce) (w 0x96421f847b0cde 0x96615d81151226 0x21643a98d651801 0x241461b8b590eea))) (q (q (w 0xcc41a586850da2 0x2f3426986130842 0x10ca23dc3150636 0x1a5c39481510a6e) (w 0x2e3a29bcc630842 0x230c23d459d8636 0xcac5e6831b0692 0x125429b859d0662)) (q (w 0x10840d68745186e 0x96223dcbcd09a6 0x1dda12cc6130842 0xf165ff85cd078a) (w 0x59229bc067029d 0x16760de8a490f92 0x19be23781bf0a49 0x1cbc3c2831b0789))))) (q (q (q (q (w 0x87419f43c5854a 0x135c1e285bc843b 0xa6c6c7433f89b2 0x10841d087448b7b) (w 0x17ac54043a1835a 0x1d162f188250e6b 0x213c0d68d5318c5 0xc423bbc8a302f2)) (q (w 0x1ddc2688c5d19e6 0xc1c61b8b0f00ce 0x50c0d683a110ce 0xa9443088a30842) (w 0xc46412883d03ae 0x1e640f085b70ce1 0x244a1d0c4b10982 0x24a415d873b0242))) (q (q (w 0x1084218863705b6 0x2741db412183ae 0x6040c2871b02d6 0xbac306821f190e) (w 0xe840d8812d1032 0x32dc47244b18686 0x134429e46378842 0x1d5437886370a06)) (q (w 0x1b4c36c896b119e 0xd3416d82c9091a 0x1f9c258884f056e 0x228c44a81d70622) (w 0xa9418e87ff10c2 0x178c210883d104a 0x335a16dc5eb0e8a 0x264c14a44b18b4e)))) (q (q (q (w 0x12c44ea82011ab6 0xa9461b831b062a 0x149c4bd836106c6 0x29f2281c1d70842) (w 0x12c44ea8bff1ab6 0x149c152831b062a 0x1e74090848d0a0e 0x1084293897b06c2)) (q (w 0x367c338412183ae 0x140c09084cb0a0f 0xc443f381b1025a 0x213c18e87ff0686) (w 0x227443088a30f3a 0xb6c1cc883d104a 0x141a090c5e30e8a 0xf6a16dc343025a))) (q (q (w 0x130420c83118136 0x213a1b5c59b06d6 0x228c0b48c8301d6 0x147a075c88d0c8a) (w 0x4840754503964a 0x4862f188ad107a 0x1834609809d0d49 0x20640c0818502d6)) (q (w 0x6c409683430742 0x1ffc07487e701ae 0x228c131884f01da 0x20f44128399115a) (w 0x86c60943a18bc6 0x5ac04f82530766 0x6040c2872702da 0x13f40f08b271032)))))) (q (q (q (q (q (w 0x35c0d8812d05b6 0x3b43ff80e90fce 0x22b44518263109e 0x98e163829e8437) (w 0x20941d0821b0731 0x86e2f1883d0242 0x147c62680e51649 0x244432281bf097a)) (q (w 0x1f9c3ff821b111a 0x22b409080e901da 0x1b6a090c5e3107a 0x123418d83150fbe) (w 0x75c3cf848b092a 0x228c1cc82a50842 0x188c27f864f10c2 0xb9c0c780c08437))) (q (q (w 0x60c0b5810d0106 0x4446f28099030a 0x5cc25e823f0ade 0x15ac0eb82a50856) (w 0x1f3432d81bb083a 0x20643f3830710ba 0x213c0eb821b111a 0x2184152856b1192)) (q (w 0x20f409088251146 0x99c0c1410d8bc6 0x2b42898ddb01a2 0x87c1af8061073e) (w 0x321c219807b0716 0x20642c583d90a86 0x4b40dc856b0a56 0x64406082b280c3)))) (q (q (q (w 0x321c0c1826900f6 0x138c3cc87270142 0x12f40dc851309da 0x1c9c0bb84888143) (w 0x105c20882690f32 0x2845e0851d0566 0x4b40dc88190e26 0x2f240f88061097a)) (q (w 0x6e42958825107a 0x223421084bd025a 0x15ac464884f121e 0x50c0b488a310c2) (w 0x2094090821b021a 0x20f432d85e3107a 0x3ec50c40618bc6 0x178c03083988143))) (q (q (w 0x34608a839080c3 0x27540fd82010ade 0x25ec1b182a50b4a 0x75c2b484210a4e) (w 0x43418e823e821b 0x75c45188610fce 0x20942b4883d054a 0x2c546ad410d8bc6)) (q (w 0x260c4788ad118fa 0xd8c0868143052a 0x25ec10085910b1e 0x75c29389d50ebe) (w 0xa9443088a30842 0x20942b4883d0436 0x178c030889d0b4a 0x108419f410d8242))))) (q (q (q (q (w 0x1ac66341698c26 0xf8435e87291a8a 0x213c0b48259068e 0x1f9c1838333063a) (w 0xa9443088a30842 0x20942b4883d0436 0x178c030889d0b4a 0xf120bbc10d0242)) (q (w 0x23c421e8c7d06f2 0x16942b48729119e 0x162436e8c7c831f 0x1a1438f8775094a) (w 0x8ca0f8c3311a12 0x1dd4031868503f6 0x17341bb8589073e 0x1b144cb8785087a))) (q (q (w 0x1f043dd87bd0802 0xf1c0f88b870f6a 0x63c219843106be 0xc7418d831502d2) (w 0x15a415286130842 0x4340bb890f0b4a 0x228c10d8061113a 0x48441e882510c2)) (q (w 0x1241cc40618bc6 0x20f4090882500c2 0x2f2443140498bc6 0x213c096816b17e2) (w 0x228c0ee81bf0302 0x1ffc07487e701ae 0x484412839901da 0x12444684bd1222)))) (q (q (q (w 0x18407687ff01d2 0x31ea024c5e3107a 0x185c23c406188b2 0x4862b389c8821b) (w 0x203a0b4c2ff0989 0x159466f417786ae 0x7765e68672831f 0x307a078cbcd01e1)) (q (w 0xd546a341f186aa 0x5c600881708437 0x32a211fc3530dfd 0x15fc670425986aa) (w 0x9a62c084b084cf 0x275214ac427186d 0x159c11d429f8ace 0xace2368b7a8477))) (q (q (w 0x95a16dc5650ebd 0x15a45af425783ae 0xcfe1a984768667 0x98a1a3c91f0799) (w 0x5dc6344027804e 0x86e022821a84c7 0xcfa170c1b305c1 0x46c108433f923e)) (q (w 0xd562b280508423 0x54431485d90459 0x1d34350866d11e2 0x17242e3850f0eb2) (w 0x11ec06a82a90542 0x6b46318119022a 0x160c2f040d589a6 0x329c05786e70b0a))))))))) (q (q (q (q (q (q (q (q (w 0xcbc21082b702a6 0x2be08d874b179a 0x55c29a83a90e21 0x47c2698bcd041e) (w 0x183c16441538e96 0x1cdc33689291246 0x28d412b41578e7e 0xa6c2e7420f9306)) (q (w 0x1254280878512ae 0x36440a5899d0d3a 0x132c26886710b46 0xc6c0d682950842) (w 0x14c4219422d862a 0x318c34c8929045a 0x85c60981110296 0x3542b288ad113a))) (q (q (w 0x6b401a88610842 0x22544518179109e 0x1f9c44685e30bd6 0x3ac45640d58bc6) (w 0xd8430581e282f3 0x24a43df84330c5a 0x244c1a5873713a2 0x78e2108c63117a)) (q (w 0x10cc0f183c71901 0xc7418d83150862 0x44422087371252 0xddc13e826b043a) (w 0x213c10b892f0ab6 0x184c07588ad015e 0x22742b188610842 0x178c45180350aca)))) (q (q (q (w 0x35427f85eb112a 0x178c3f38049107a 0x1ffc1898716815f 0x158c41e888d0672) (w 0xbcc2f188a3006a 0x2294057812d0092 0x363206ac049015e 0x15b4075c329065a)) (q (w 0x56c1138153115a 0xc743ff85630a56 0x12401a842b015e 0x47432f82b71146) (w 0x213c1a68861023e 0x10842f1883d01aa 0x6bc04983ce83c7 0x10c44bf82550e5e))) (q (q (w 0x21641b0858f04a6 0x32843458a0518ba 0x78c26584d1099a 0x28ac33186590cfa) (w 0x2064430811f023a 0x2bc18e87ff0362 0x54c4568421069a 0x354427883d044e)) (q (w 0x178c4518049006a 0x233c3a689048127 0x17d421f8329065a 0x1aba0f1c2b70842) (w 0x78c265871b140a 0x10ac1f6815b0126 0x2bc0d8881910c2 0x158c5e18b270a56))))) (q (q (q (q (w 0xd41138153115a 0xc743ff88a30092 0x20f406a884f111a 0x27c0c240938bc6) (w 0x24c14180fb02b7 0x2f0c5938a110f32 0x158c1138153115a 0x6c44518049006a)) (q (w 0x213c446831d0ffe 0x2bc2f1883d01aa 0x24c2b2889c8127 0x178c4518049006a) (w 0x314a049c5e30732 0x47462581570f46 0xa242fa8111023e 0x10ac309809108da))) (q (q (w 0x12401a856310c2 0x2bc0dc84ff1146 0x108441e82b70126 0x354427832f0a56) (w 0x178c41e81790bc6 0x178c1cc809309fe 0x16940f840938bde 0x34241a840af8b56)) (q (w 0x36cc54e8dda81ab 0x55e4df855082a7 0x5e627e85b7155d 0x6620f1ccd50b31) (w 0x3134281422d82de 0x9f627584c884af 0x19140728257032a 0x177450140e5911a)))) (q (q (q (w 0x18620cac11b07ae 0x363a12bc06d0352 0xa264718a131a36 0x18fa024c5ef0091) (w 0x78640c826d03c2 0x6bc2068a4f140d 0x13f41a285ba8627 0xe46055881a869b)) (q (w 0x105429043a18132 0xf1607687fa8753 0x5e21e6c5ad127d 0x194c5eb41798706) (w 0x1bbc37988d1119e 0x16cc59a8b6a879f 0x37042ae43d7865e 0x26f40fa837703e2))) (q (q (w 0x1eec3738997138a 0x9ac2d6862f0f82 0x363a1ecc4d30c46 0x5b435743e187ae) (w 0x18745e181810e36 0x206406b85eb05a2 0x228c02480350ac6 0x1f9c07687ff0362)) (q (w 0x178c049883d01d2 0x22742b2839885a3 0x228c01a82d107db 0x363a168c5e30092) (w 0x158c210854507b2 0x1d2c08f865f065e 0xf641f0889c87b3 0x134c3a5811f0cbe)))))) (q (q (q (q (q (w 0x25b415b82d1115a 0x228c024803510c2 0x1f9c07780df111a 0x178c049883d01d2) (w 0x35c08881de87b3 0x77e44680e90fce 0xce43738bef109d 0x134c0ef843f0e7e)) (q (w 0x1f9c1ec82d1115a 0x20f407680e90ffe 0xd42b180930842 0x178c44688a30092) (w 0xa8414d86d0806b 0xd62f7803483bf 0xcbc3e284cb1045 0x270c0728111115a))) (q (q (w 0x6fc27f80d71222 0x25b401a80ed0ffe 0x24c07487e70092 0x1f9c0df85a10bc6) (w 0x20f407680e90ffe 0x178c024809301ae 0x2fe201ac5ef006a 0x2a244de40498822)) (q (w 0x4446d34093919e 0x85c19d82e481cb 0xce60958c2285a3 0xf664b588c70b2d) (w 0xb221f0c8e10295 0x105615d81151616 0xf3668483cd0d9d 0xf86214811507c1)))) (q (q (q (w 0xf3618a831b0799 0xf32213c8cb0295 0x25ac63943cd8b7a 0x11e62f3886e88ef) (w 0x1a1c35a80430419 0x83618a831b04e6 0x143a23dc0350d29 0x22d40a544a59bf6)) (q (w 0x13162db86408963 0x3424281c5bd06a1 0x62c20d80c08a0f 0x2ac0ce418b82de) (w 0x1a7c37b8cc88837 0x199c2ae453d8296 0x230431483270b46 0x233c26980930bae))) (q (q (w 0xd74497409391e2 0x36cc0f38c0a8abb 0x4ec09b855d05be 0x15b602281f08abb) (w 0x62e04b81b50315 0xc5e18b83210d9d 0x91e28382471b1d 0x24a283c2991991)) (q (w 0x46429b4093842e 0x1104268856c8a6f 0x10a465b456d887e 0x160e05380c08adf) (w 0x9ba08fc11f15ad 0x46c296426f9306 0xb5c2ed81568a5b 0x6542ef81579406))))) (q (q (q (q (w 0x127428841958236 0xcc414983508b0b 0x36607080d88b2f 0x1b32070c1a311b5) (w 0x9e419b459998fa 0x161620485848b37 0x16862d383791215 0x23c44678c510a1d)) (q (w 0x10fc02582588b67 0x3fc21b45bb887a 0x142c248885881ff 0xcb439e45bd8a1e) (w 0x345a2e3c6cd062e 0x10c32c45c9823a 0x17863668d8e8bbb 0x1ae22fac4130d45))) (q (q (w 0x11a407f460d8e16 0xbae09d82ea81ff 0x2f5c5fb8acf062d 0x87e10f82ea88d3) (w 0x2262175c2171971 0x171a11dc8a10476 0x6bc3e146198dee 0xfdc1c7461d834e)) (q (w 0x18de22c84488c5b 0x18fe1c385750abd 0x18e422483410c59 0x116c27386470c7a) (w 0x18b618f88388683 0x113419384cb0c5d 0x17a431642e385c6 0x18b645185e3114e)))) (q (q (q (w 0x52a317c13f05cd 0x15c42ac466781d2 0x1a8e42c850c8ce7 0x21da0fbc1f719d5) (w 0x15ac2e646a58bc6 0x15ac2a046af8b1a 0x1ad63228b5c8a83 0x147c3f281870899)) (q (w 0x1a5401a88810956 0xd441841878bc6 0x11ec44046b9905e 0x1b761c084488db7) (w 0x327237fc8c715fd 0x116436e47118fb2 0x139426446dd89ca 0xd437644c988b2))) (q (q (w 0x137c0c3471390fe 0x5440118434830f 0x24a43ac86a101ce 0x12bc50847178e9e) (w 0x53c00f814a8e3f 0x81c1bd8194803f 0xc8c18c8c808e4f 0x29e400f86628e5f)) (q (w 0x1bbc37988d10ca6 0x53c059850e8e7b 0x46c61786970e9a 0x7c2ee814e8167) (w 0x1b9c3508a7905b2 0x13441d78b3b0eb2 0xa6436586d10166 0x2ecc1a883230632))))))) (q (q (q (q (q (q (w 0x10c64c40b38236 0x134400f814f1676 0x194c3aa8a7905b2 0x1bcc37b88d1185e) (w 0x46c5d980b30dde 0xa662738d288167 0x231c3b682290a75 0x169439c87b90f76)) (q (w 0x8a62c6852719ee 0xeba2eec08d0f8d 0x8c0bb4745891e 0x54421a84310082) (w 0x10c64541778296 0x1d2e1ae8448886b 0x162636887790b11 0x1a6a3afc647199d))) (q (q (w 0x13c46bf469b8946 0xc7c40e477589ee 0x20642f4878f0bc6 0x4e009800d002e) (w 0x262a3bbc4e715e9 0x37c68f47798976 0x1e7e21284308f3b 0x15323d1c5670451)) (q (w 0x2d2a3e1c54f16ce 0xa9458747c5891e 0x83c36b47d9835a 0x12a428f420f8da6) (w 0x1f96021814c8953 0x1122402c41d0aa9 0x15843ad480f88b6 0xd7431b456183ea)))) (q (q (q (w 0x113a31bc4e90026 0x23dc009835d08c2 0x18dc44581ad0ef6 0x4c1d983b70776) (w 0xc8c2a446378872 0x1dee04783a28eb7 0x1e641ae845f158d 0x4c1d983bb076e)) (q (w 0x1d2e22f874a9037 0x20322c9c5930c35 0x4fc5ee46438c86 0x1582406c01306ba) (w 0x24fc50b8b870b46 0x1bbc478801306ba 0x1d2a2b0c32f06a2 0xa942b0874b8996))) (q (q (w 0x206c3a186370026 0x1d2a411c80d0eae 0x15ec3bd474b8026 0x1584154879108be) (w 0x1d5c41183bd0e96 0x4c1ae835b101a 0x218c40d87430c6e 0x374073865e86b7)) (q (w 0x156414385c086bb 0x15c45a942878abe 0x156604c817c877b 0xc7c39285ed0e25) (w 0xeec1d983b706b6 0x23c20f45618026 0x1d0e1ce83a30c6f 0x218c2b085e90f1d))))) (q (q (q (q (w 0x1d2e3238b648ac3 0x11023abc57116b9 0x23f42e7477b8bae 0x1d22406c58d13f2) (w 0x1a3a4c0f70202 0x1e5e68a77194e 0x206e2938d1916c5 0x64411c00f0ac1)) (q (w 0x205a433c41717f6 0x9f240bc46b0c8e 0x12b443c86ed0c8e 0x1bb623584bb096e) (w 0x2d5a437c0770b05 0x105243fc5710706 0x8d220ac0db03ae 0x126c28848a5946e))) (q (q (w 0x7fc29389a29183 0xfdc1fd844a9187 0x12fc257800e87f7 0x23262938bce897f) (w 0x10fc2208d251a45 0x23260eb88c89197 0x9ea470c4df0899 0x1852472c24117c6)) (q (w 0x178c1cc46158baa 0xa4e1498cc891fb 0x13ec31e82df0899 0x9e435749058c06) (w 0x1be43c286cb06a2 0x2ce43ac87530646 0x10bc0d68ca11a86 0xc6441c835d1646)))) (q (q (q (w 0x108421880dd0cb2 0x244e4158929092e 0x1e14365848106a1 0x1d643a983230df2) (w 0x244c58d83c90a22 0xd7406e8b230cb2 0x108429b8431085e 0x2be441c882b1062)) (q (w 0x1ea418c8929035a 0x1d64350845f092e 0x244e3a78481907a 0x1f5248ac08f0f8d) (w 0x246e0d781ad0bba 0x249658c8381001d 0x21fa48ac915074d 0x19cc14383b107e6))) (q (q (w 0xfc41e98d7e9257 0x6b425243f18906 0x2a2c2214483854a 0x110e08d88cf172e) (w 0x15c441a8229106d 0x262426588410aee 0xbc41081b90412 0x20e423786030ac6)) (q (w 0x2dfc4188035107e 0x1eac153880c926b 0x10742b888350f8e 0x208430284010aee) (w 0x11bc3018563005e 0x20c401a883f1072 0x1eda406c93516fe 0xfcc6bf893b895a)))))) (q (q (q (q (q (w 0x13bc28f83d30c72 0x20fc49a880d1082 0x20c423781b9006a 0x179c417480d96fe) (w 0x822406c80d126b 0x12b44738d7f0822 0x2102473c1b90976 0x19bc5b28401152a)) (q (w 0x16342b587b711ce 0x2474152846f106a 0x3ec5e5466f901a 0x31342438d7e901b) (w 0xb404f81670bf2 0x6fc23781850302 0x100443f402d81f6 0x12ec2568a951afe))) (q (q (w 0x11bc3db802d0916 0xa944aa858d0bce 0x239e2f288350ad6 0x1f1c01b81c302cd) (w 0x21414882a9048a 0x1edc0df89ae8387 0x11bc4738821123a 0xa1401648e792aa)) (q (w 0x21043238c610f6e 0x259a016c95511ce 0x13ac1fa8d7f010e 0x168c31c84e109ce) (w 0x242c682a514fe 0x7fc41b85670a4e 0x191c301891d134a 0x179441a846f0286)))) (q (q (q (w 0xad2142c02d106e 0xcbc3d583f59752 0x20d40a1891d134a 0x181401688370bca) (w 0x2632270c2851082 0x7fc15288291556 0x15940c78aa503ea 0xb6a275c5e5106a)) (q (w 0x2140e18241039e 0x2a940fa84eb1042 0x1eac2c68565031e 0x11bc142884109c2) (w 0xb441b85e5106a 0x17fc337402d92aa 0x2415987b68387 0x122c0e18955010e))) (q (q (w 0x70e4aa802d0bca 0x2922142c1bf0f6d 0x128c28f87ef0bfe 0xccc11489f90996) (w 0x205c42086050f56 0x20dc417858d050a 0x15ec2b881031042 0x2554016856308de)) (q (w 0xb60e185e5106a 0x20c2081c4ef1081 0x303c3c741c389d2 0x1e9c47889a68453) (w 0x20d4081860513f2 0x23b441842858bca 0x3d44a2878f00aa 0x1f246fb816501ae))))) (q (q (q (q (w 0x1cb41428829134a 0x5cc0df89f90f5a 0xb423781430f6e 0x40c30285e5106a) (w 0x37dc07a822880ab 0x50c4d2846f037e 0x8a601688290f92 0x8a43f784a31269)) (q (w 0xc8c504428580aa 0xcbc4c685ab0632 0x13862b582a5052e 0x13ae2c68605123a) (w 0x1382473c5ab1411 0x179c417858d0c0a 0x132c0818055050a 0x20ac41c85e5106a))) (q (q (w 0x20e401781c289c3 0x2443d282b28387 0x20840e18565106e 0x179c41784eb09c2) (w 0x20e441582850f6e 0x40c26585e5106a 0x32202ac95500aa 0x154237851f037e)) (q (w 0x1794337883e80ab 0x1562f180550916 0x2692064c18f15a1 0x40e0a1891d1086) (w 0x208442182290f6d 0x20fc41b818f0122 0x15432388410c92 0xfe20e1c5e5106a)))) (q (q (q (w 0x7fc65888210522 0x24243e48829065e 0x2a940fa81030386 0x20dc3d58565031e) (w 0x20d40168649107e 0x191c420846f0bca 0xb419c41c380aa 0xa1607a8df68453)) (q (w 0x24ac1c5878f0f6e 0x20fc11485710bce 0xb402a86470c92 0x17e40e1846f0bca) (w 0xd0c414402d80aa 0x70e1a1864280ab 0x8a61fd81890a45 0x1c1c3638b331ba9))) (q (q (w 0x2c5c2a742b38e12 0x7fc56a83f487f3 0xfd615a87730dce 0x1ef468484030b31) (w 0x1dbc2c785910ba2 0x2ac45528a7f0efe 0x149c2d284d30d92 0x1b9c3b6830a87f7)) (q (w 0x1386274851e8617 0xe04275c38716b9 0x166632384e70892 0x1b74143464388b2) (w 0x20d2143c3870ae2 0x1ea447889f905f2 0x2554302874f0e9a 0x19be2b28afe85f3)))))))) (q (q (q (q (q (w 0x27e413146c98b1a 0x7de15e81f684c7 0xaf60ec879b1611 0x1eea383c40309b9) (w 0xc2e31587c10616 0x23c4159c2b30f85 0x5bc0cd479b9306 0x11ac2b886028f7b)) (q (w 0x12c625885108f93 0x3c2421c1390f1d 0x10f445e80290096 0x24a44678431085e) (w 0x134c284874f0e9a 0x10446bf40f18842 0x1f463e886408a13 0x20cc41e893b12a9))) (q (q (w 0x24ee08d805491db 0x20cc1e988ed0a11 0x23361f788cc8a13 0x2dc41f883b909d5) (w 0x1ea455d861a89d7 0x110439f87370dce 0x1f5202ac95500aa 0x15408888a91276)) (q (w 0x179c41783b50842 0x107c2c6839317d2 0x122c40485e5106a 0x255430983d307e2) (w 0xddc28484ff107a 0xfc431e83b916ba 0x1f5202ac4eb1062 0x20a41de811b05fe)))) (q (q (q (w 0x15c45f4855f05ba 0xd7c5db86de8727 0x884414874305b2 0xe4c2af81f505ba) (w 0xf4c2458be90ae2 0xc9c41e850909fe 0xa2c1dc8b5d0842 0x20c41f8863d0c72)) (q (w 0x1eda02ac05509d6 0x255402a882f095e 0xee43ab8603107a 0x2ca02ac3f1107a) (w 0x117c41840b3835a 0x20a408d8aba8443 0x10bc298861b0686 0x88441c8421005e))) (q (q (w 0x24a43d484811042 0x2b8c3ac874f0dce 0x20bc4a387d5035a 0x1542f285e7106a) (w 0xfc424584010c7a 0x15641e89550a12 0x10d2110c45f1079 0xb640a7862b04e2)) (q (w 0x1a84478835114f2 0x1d643a686f90dce 0xc64257882f15c6 0xcbc00e87b70646) (w 0x4fc09c88290776 0x884570844d0222 0x100440488391056 0x154420860507e2))))) (q (q (q (w 0x14240d6883d12aa 0x2d401281508443 0xbe4286402580d2 0x6b4110883109a6) (w 0x2104284848b0802 0xbe205ac83d00aa 0x118c477422189a6 0x1444110883104e3)) (q (w 0x3c441842218faa 0x1fbc257882f04e2 0x2d43ea8221034e 0x122c20080551082) (w 0x15641e850907e2 0x15405ac5e70985 0x184c1e9850909fe 0x112202ac83d12aa))) (q (q (w 0x98416840f188ae 0x85c60588410486 0x66a110c8090126 0xd0c20f828d0366) (w 0x343430288410ce2 0x20dc4588d2b075e 0x208401480dd0442 0x11d4242842f0862)) (q (w 0xed421089130772 0x119c1cd890d0986 0x20e441586010bfa 0x13fc30983d307e2) (w 0x1d3c494882900aa 0x122c288874d119e 0x255428481ad0802 0x28d907a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,51509349614293674749765282574907785220),(7,119860593524869),(9,163),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(15,1261025489527685125),(18,693328631907169929454030012421),(19,49183586036982534820928908420217741330),(22,1121520014354227252),(23,6235476935654773530676),(25,1044953874766020741),(26,16979255381),(35,1720444883556614195),(36,1013430876934627488),(39,84929621543246900267909127),(40,761166618121920597),(41,127558852092039),(42,1153043014668943412),(43,8191210140627507470471),(44,1035923583082487951),(45,1117016417478754461),(46,9298055312498387615868),(47,4381456090730783379424932338384948),(48,127008694296791),(57,972878684850626695),(73,1022608598670481769261687382103),(80,8117288054694513614981),(81,628935202221249512693071716484),(82,1216014784571498502),(87,4685972933314735030276),(89,2535563673064448460006931931799569),(90,9298280532616964423884),(97,7674638264415596716172),(100,572025879065829446),(101,12544200348019135275027),(102,1121523313090568342),(103,6789163013784072274053),(104,2150150839503144306798763976998916),(105,16644276349),(106,122113314269300150772269088),(108,168797668150216573936684183444274720972806),(112,84628386433217747979804692),(114,1013411082570768407),(117,1819512527802261557),(120,1121518367436087494),(127,990909029164490905),(129,886440330586587715335321591860),(132,990910679572783237),(134,224308828790877),(135,954862087519248519),(143,11437373169107428777991),(144,13134545706772720951337),(163,1121523314164293729),(169,549700692145365843807141281937),(171,257522661221262924919569956886),(173,8117490718327281188997),(180,1121489226686472342),(184,8302021209458690121872),(187,56497869158019043824780075127055523860),(188,140203236384913),(195,9445872500154771898583),(197,68007870329103000978653317),(198,57732591180710308773789829),(199,1616862093603823717),(201,139654889193525),(202,31435871731111196889497625),(225,1148557009912258743),(226,8412530502476195242009),(227,139102919516317),(228,224307217989731),(229,138555176222820),(238,885524789128048197636),(239,224857241894961),(240,77380661411837422215725213),(241,311994441502579288907440308268),(245,837766848812695697),(247,564567155623429272985993978004),(248,3763487110841554223108),(249,1026919682631049348),(251,2150098842696874520912291057254404),(252,136353871487108),(260,77380439947316950446899353),(261,10847144907794660253702),(262,32040297639335176773623817),(263,11400551763843150684201),(264,227807264501402406704572997652),(269,3689691127350883926025),(270,127005875363990),(271,127006345191559),(272,562185022450960339894799786173937648066612),(273,1035923583082487942),(274,1035927981732978822),(276,5192888661883874720889247201091775),(278,8191340761509778399382),(284,33249445004549917436936224),(285,628943061603883831368224251945),(286,8560118009301034123397),(287,32040223973969267557703684),(291,14906410433264178602016),(292,1806001728584532012),(296,1044962114592628775),(297,102266259734690),(299,2287612460463764455441),(300,32040297760945562395926534),(301,762659319474213650280250245124),(302,38387195256937462955900969),(305,34714455183454150850839752194724434817053295165444),(306,1035945575865442438),(307,32946955232168386186657838),(308,33551491928950896100589612),(310,1148513574035144861),(311,1022569606016082725675769102377),(312,136904097587353),(317,574473698252265855907775185030),(318,9445881507353825239200),(321,136349710737540),(322,75263934134592488791523475),(323,1144051210053755095),(324,6003855716497035109320900632264708),(326,547235089301401893714040094745),(329,11806353090425982885913),(330,3579078225700204052500),(331,38387896264764402096791593),(332,1148557008301646014),(334,10920940921525658525704),(335,33249260523574189116170278),(343,97318457409577),(345,34897343597547565584627032956023066920596131119170),(346,13208364209366676987945),(350,267426484283635801780595662853),(353,28412966863738020437475350),(354,3800421137435417001991),(357,59243748473242993550229637),(360,77077544224957611994587298),(365,4058770141607484588068),(368,779215654804922503),(369,7748415323678461416582051009650798),(373,1040435979809628329),(374,101717107875892),(388,170428262178854),(389,314473646274736963220564008998),(391,15237452002731508555814),(392,71334740861516989099909265),(393,53332488470545),(395,222108462727197),(409,14056914439506230026281),(410,257506036793989630105254789128),(411,38085074311363111413989420),(412,810732055700734004),(413,1148522920622260386),(414,140200551743650),(415,1010270297069634516180458315824),(416,9408961000358025027767),(419,7464233774709171003056370552799260),(422,17114456239),(423,1117016417277452494),(426,6235476935105957257301),(428,127008022667411),(429,118207298977924),(430,14942245541958624911366),(434,1459212464192790532),(435,1459221259950268420),(436,990910679573176468),(437,1139536613564719249),(442,1026937276964839556),(446,1468220762757849094),(447,1468229558850871302),(455,131407076245678),(456,932333093527847048),(458,250091696365813768841123405844),(460,16980574308),(464,7637731257222756966536),(468,77379554490089513927573649),(469,7140254969859233053838438837116960),(471,15053020595190753755202),(473,923326993851793540),(474,1135030266232471708),(475,932334193106534532),(477,986377388634980484),(482,8412417914134711410709),(486,14905541226990418698272),(487,97019507005258390101475335),(491,4685936917164583174191),(492,8458398706495535807934369781587988),(496,3468379716618840866835),(502,139104865796201),(504,1004424226965717044),(506,38387453520386983515840553),(508,886422498856947903115492647010),(509,21103644626026188297306249257223061542),(522,30528586917451534510006291),(525,8191286718314249896081),(531,28412966809682178847457300),(545,124830151204843860328374297),(547,1121523314164293758),(552,999917878961684615),(564,3813849425608848524208861178863111227425628182),(571,126034501659974902867107860),(572,136904499298388),(573,2072663),(574,1531276106215890964),(577,33249297399070480161644569),(579,9445746396066468855963),(594,33249297399070480161701920),(595,911220586964542665728536731673),(596,77379554490088964776173728),(600,29319845686869884097708052),(607,995412629462950021),(610,1148544913472348350),(611,42540407589477549259031706479166587036),(612,1153045214095073440),(621,99516339634323),(622,311992929939422362203222278210),(624,9445746396616225120416),(636,14497276111),(641,14906410421716353720352),(642,1153058409173942425),(643,11806353090425982754833),(644,995410428694364212),(660,8412404431376664789092),(662,84628386433217748785111057),(663,10330613552982870097937),(667,10330568516987066195975),(670,29318738738110273448755220),(672,13134568224770857705508),(673,103064911087296948547690516),(676,1819512527802261548),(677,257522056684620191652565516308),(681,7261652348774667755357265938145318),(682,1013430876867526816),(684,6383294111765882896529),(686,574474000741979680196495859848),(688,9798992004),(694,6936836653536546730996887590084612),(695,1540282755446136851),(700,1657384043480358929),(705,7674566190327542120583),(706,1585320400316006429),(707,138554371768492),(708,307042076882518952194490089516),(713,1711436586065559629),(715,1441221702901375008),(716,1148554809278398679),(717,38085258972461381534007340),(718,4381456091638215613898853205475380),(719,136897519493157),(720,13208337187768913027151),(728,16913465397),(729,1022644862607760090003017424928),(730,140202229817479),(733,6936846558568276579038940627583052),(734,1010265461440143036156815343645),(735,123709488226454),(736,139654017433774),(737,4686035998007800537108),(738,14610321265866765189166),(739,6490633543660572011995913401925661),(740,14647106643980540108804),(750,810732054760554512),(752,32039854985043497655377966),(762,932341890627543176),(763,139654687866964),(774,2679079),(775,102762568938409255967694868),(776,14352134411077055889466),(778,13134644798061567320132),(780,8681133780854952417782216540815389),(782,85771571437601),(783,53332622688273),(790,107),(791,118210252177591),(792,60148745390680774917136406),(795,8265082710607388811401),(797,837764099563708551),(799,127008022798502),(801,140204444491991),(809,3449113),(810,26297272838392927807021076),(811,1769950938648330244),(812,1787965337157812228),(813,16644276277),(814,2150158273491163044391430960373764),(815,1823994134176776196),(816,3318039),(817,1842008532686258180),(818,126034501659974905484714052),(819,10330559516384881221654),(820,38386973855493775927328800),(821,9187451426842921345160),(822,3547445),(823,1603340847884836932),(824,140203706269879),(825,136905171460294),(827,28412966863738020437499911),(828,3318025),(829,3350793),(831,3318031),(832,3481873),(833,3547409),(834,1751958533056086060),(835,1769972931565568044),(836,14352044320389790793794),(837,140203236507823),(838,3252501),(841,25994340335139282386731012),(842,2072660),(845,309511307094012310572627050516),(847,3514649),(848,3547417),(849,8276094660117651752210928838918176),(850,136903425753172),(851,2576140874392338483305826174320684),(852,6789122479188201341063),(854,136349710696585),(855,13577366648683569217577),(856,1319609671501783044),(857,75263934161626724898889780),(858,9408979014756534567118),(859,3252519),(860,1139528367697461300),(861,11474338740137988890665),(864,1337622421817655328),(865,2287643989510319243286),(866,3547433),(867,14499618272979467206722),(868,1603350193733673028),(869,1783483730447679532),(870,14942340130748496445506),(871,1819512527466643500),(872,1842030525603495980),(874,1153045214162182304),(877,16980574422),(878,15101255887),(880,3449143),(883,3547447),(885,127243943974902352740499493),(886,75263934301227324539912276),(892,3547457),(893,3187015),(894,1657394489109315631),(895,15385071003415039746116),(896,1144041864204501158),(897,3318085),(899,2555846082668395386435645477584962),(901,3318087),(902,3318097),(904,2190757759251544510709586683265044),(905,9335034403677772824780),(906,14610298737421724516418),(907,13023815693936053395461),(908,1711436585126035507),(909,74961518311336082767323284),(910,14610388828108989612090),(911,140202431127709),(914,1134987379439861884),(915,3837386685925652897799),(917,15384967400829044949012),(918,3449173),(919,314474552821487180410968883246),(920,3514709),(922,139104864772137),(924,38388006945228844958466096),(925,125732122554547016065908743),(926,8296300305348318085153005750108166),(928,1013411083510292628),(929,574471886044236160316217000105),(930,1010196854899879905402200621122),(931,311992929976338370547801489474),(932,7896021699202881994838),(933,9408960997608910422173),(938,3514721),(941,1819522976048472119),(943,140204444491959),(944,3449189),(945,3481957),(948,2109625644956859334816091282415654),(950,3449191),(951,3481959),(954,9408843898519966613556),(955,1148557009174143191),(956,8302034751047588905117),(957,1540298698364862486),(958,4685936921012873895977),(962,3481969),(963,1008886589873487968),(966,13134568225872583925796),(967,810728206269186100),(968,657604719426961424),(969,79792682911547807630409732),(970,107598382910851808959569961),(971,16912711733),(972,136354073264332),(973,4605276765218004650449807174307656252156117058),(974,14647097636781151133702),(975,1531274456545263635),(976,4686035996358532849689),(977,4686036001307275018281),(978,8523422683936004055175),(980,3416445),(981,1035926878865449012),(986,38387453524886736060530736),(987,12080873597),(990,8191340761509778399374),(993,886463599641382996314285588558),(994,1711436585126076507),(996,1153058409308496056),(1000,9408875427564709216410),(1001,1071984270166646953),(1004,31435650162998035804749832),(1007,314470321581096005162735452204),(1010,10330352335408188260359),(1014,1720444882952609847),(1016,6125021676485269176348),(1017,6493974569610130817105),(1026,1013430876867133585),(1027,15089819494550180372486),(1029,41875063323312256233845407101609885820),(1030,7969714102104837243013),(1031,1121520017173307590),(1032,1134991228871409788),(1033,32644834489262065861394464),(1034,127008492945623),(1035,1148554809278431392),(1037,108210667240147478122979360),(1039,2150190453584585897409895756611588),(1041,981897982155833478),(1046,14647012062339038109700),(1053,12986944728737727643665),(1057,7932910682650155450420),(1067,1720444883154198590),(1068,15053020599039849799746),(1069,6308091860250353609142682482032660),(1070,31433842382078812268691473),(1071,8782540868951955669640180626825224),(1073,136349240836228),(1075,123709689569486),(1076,794795892453346561441669709856),(1077,140204444598497),(1079,936836693155217543),(1081,1148554809680715945),(1087,616563963442890313427863593164),(1093,1008926177124515936),(1106,257506036793989633953746829320),(1108,4381493223491685054086858595696774),(1112,12618036870511105556559),(1113,70126184012817578937352326),(1114,2892057),(1115,828761848849604741),(1116,828761848581169285),(1117,38388006895683750760792096),(1118,1540282755446382614),(1119,1878069770868924493),(1120,12987070831176628936736),(1121,267426484357436292723076571172),(1122,140204444147865),(1123,3416421),(1124,257522661737762750684671057940),(1125,500952475217239646101190400850580063199254),(1126,1148536666665394383),(1127,3383639),(1128,3383607),(1129,1265545583842869270),(1130,18740379584583234373206036),(1131,25691961310803128658108438),(1132,37783433354953239219109920),(1133,10330568524683647590420),(1134,1720444884832018494),(1135,1265563178176782358),(1136,1013430327178879126),(1137,454893802491338793),(1138,4706088545755186001186284773867656),(1139,21104030009140724628202379155176013868),(1140,14093884496543895789647),(1141,1396149973036736534),(1144,3383679),(1145,3137917),(1146,815239504021577868),(1147,84122774044758),(1148,140200014946457),(1149,10330559503190271901704),(1150,2072676),(1151,37783433363966486458892368),(1152,13577299091390355341329),(1153,12080611380),(1154,77380661416337724113871031),(1155,1482876),(1156,8302007711854148894856),(1157,13208364209916567396422),(1158,119309091897396),(1159,14563876960),(1160,14563409944),(1162,574469467897403976686154186768),(1163,29319919527919614859411478),(1164,38387896273767753061204000),(1165,810723255983177761),(1166,101715093651496),(1167,202317321011248),(1168,119307280056406),(1169,69288037731723697135179020372218626054),(1170,981902929958592674),(1171,140200082071702),(1172,3416405),(1173,628948804149573897388857917638),(1174,9297920205609078169724),(1175,1044962120432017577),(1176,1044962121572868265),(1177,2892097),(1178,136901277941812),(1179,127008090284182),(1180,123709555400854),(1182,1720444884831944759),(1183,4685968442362444513312),(1184,1715922041267961924),(1185,4685720720192743718944),(1187,119309092462644),(1188,8191061518541202309262),(1189,11363649242107861958661),(1190,11363577185613537116185),(1191,945882303675396962261567692846),(1192,1724939137671037008),(1193,3023207),(1194,16711122996),(1195,262470492037476332793191841836),(1197,968383332164452484),(1198,1148554809278136489),(1199,101167351906367),(1200,1121489226686472340),(1202,140202229817497),(1203,1044953874564694152),(1204,972895730301067417),(1205,3416373),(1209,25692699239112873404039188),(1210,25692699239113973116993556),(1211,14563876950),(1213,257522057164249056065618214932),(1214,29319661241973535297241117),(1216,140754468700269),(1217,3383655),(1218,118209647976595),(1219,11363577184513824161817),(1220,9445881507353825247385),(1222,38388006954236044078727216),(1223,828761848245624985),(1226,69521204589656107308613785),(1227,3449175),(1228,37783433336941040001228877),(1229,972861642219094161),(1230,27808430166941764950343700),(1231,1153058409375260825),(1232,16711860310),(1234,1121498015665127448),(1236,1616862088905768998),(1237,140204444410009),(1239,65288783422205409042309253),(1240,1531292598890307652),(1243,98967321813032),(1244,3449129),(1245,9445881505701738938530),(1248,1441221703438303264),(1251,62871706505693199774892168),(1253,38387896215219308503482400),(1254,1724931989905834064),(1255,16711352344),(1256,3514711),(1259,10920927384338698674214),(1261,1396185707164639270),(1262,136899399221272),(1264,1121489226485145748),(1265,15385147574503101579341),(1267,1540282755446382662),(1268,175933739221024),(1269,13134568226422339821604),(1270,12618144956902162473030),(1272,4685909893919564873760),(1273,120411020517526),(1274,1585320401456799761),(1275,37783433354950489835978772),(1276,1711436586065633372),(1277,9445746397716005126301),(1278,136901278072884),(1280,1531274456545517588),(1282,9408839379524223475862),(1283,175928370511889),(1284,2535563671855448907461402672087084),(1285,114861087508177387602452557),(1287,32644834489262066062721056),(1289,1333121018595975206),(1293,154485544845344),(1295,1121500773102297238),(1297,18740379517029239962648584),(1298,70126110225840185325715588),(1299,1265558230038773780),(1302,8191210140627708854419),(1304,1135032458745290793),(1305,10330424401798990340103),(1306,3481897),(1308,486445940870971409),(1310,1396161517908705302),(1311,1540278906014556182),(1312,16711843924),(1313,1157562006184059030),(1314,990879889489076371),(1316,7969822190145430036613),(1317,86321730322579),(1318,7674638264415596716168),(1320,3579082725449997352992),(1325,1134986279256465449),(1326,1400667318371532822),(1327,1927609368179417180),(1328,1720444885033271351),(1329,14093884498192760496183),(1331,3023169),(1333,8117346603139205333137),(1334,9187334333802767368244),(1335,1585320401322582033),(1336,1013430327178879174),(1337,140754602959038),(1338,77379554476576516559077533),(1339,1396163717401862163),(1340,1396149973036507155),(1343,33249445004553216239992870),(1344,136354743525417),(1345,945894393560854487196821405758),(1347,7969822190145161576581),(1350,127005942538415),(1351,972891882009985093),(1352,101167217582213),(1353,37783433354957087375491120),(1354,38388006945228844220153904),(1355,828762946817564807),(1356,1040432681274491015),(1359,9150521906049991196817),(1360,140754602672239),(1361,131403989049519),(1362,13208364209916567396390),(1363,1148541614534877334),(1364,7748766889280406320438367570681950),(1366,8191183131675536392342),(1367,1071978770998018193),(1369,1720444885033402430),(1370,846816276540187612969203023894),(1371,138550680191030),(1372,138553901416550),(1374,1531277205727518788),(1377,314466089898014508338383159316),(1380,108202698242201285109932073),(1381,108202698242202934377373737),(1382,136354408882380),(1384,1612358492500041798),(1385,108208011408953200889102437),(1391,1585320400853245984),(1392,122060287959175),(1393,12987070831176964505632),(1394,122060220833942),(1395,126035128849273411945013284),(1396,972895730905170070),(1400,126035128849273411609469005),(1401,13208337187768711176199),(1403,10330559504839539302405),(1404,10330559509787811454981),(1406,1135029716073300092),(1407,13134568226422474448964),(1410,12147720276),(1411,115465402853049207104331808),(1412,89464348029139843910148101),(1415,257506036793989633953746812936),(1416,972895727079120967),(1423,1589788262325731336),(1424,140754603065407),(1425,1819512527466668073),(1428,15975263196342934249477),(1430,8486358059002946240680),(1431,8560329700476840444040),(1432,122408425186410819356295234),(1435,257506036793998641153001570312),(1436,12987070831177568526368),(1437,12987070831176427241489),(1438,9297978721614351212598),(1439,126035128849273411945013316),(1442,552153902355768864671072124960),(1443,8560262142083711697029),(1444,1044953874564259973),(1446,8560262142083242008711),(1447,8560262141533486194824),(1448,70126110225840184721735812),(1449,8560329690579020873862),(1450,120411020517574),(1451,70126110225840185393381574),(1452,29319919527918515347783700),(1453,131407076245695),(1454,1153061707776245966),(1456,1720444885033402462),(1462,11437445226701466550279),(1463,13208337187768711651407),(1464,1148538315999994054),(1465,12544240884268098854917),(1466,1148554810150944999),(1467,68010157747887788702957702),(1468,7969822201690503454853),(1470,1914090321751965744),(1471,15101255833),(1472,13577290084191100600337),(1474,7969822190145161461895),(1475,1720444883556876350),(1476,33249297399069380650074144),(1478,7969822190145161560199),(1482,1121527164670107745),(1488,9187523510828929777860),(1489,38387896264764402701156432),(1490,126036604683378749644513372),(1491,1035925232349929606),(1494,1445703314645237782),(1495,1603340847884836900),(1496,29319919527921814218211350),(1497,4612122917624860639254),(1498,12617964804669589348377),(1500,1261061223655587860),(1505,140203303690447),(1506,17114521753),(1507,13134550210372281212969),(1510,67),(1512,136904298913942),(1514,1121523315238346888),(1515,6937351691901245574968838457573383),(1516,1720444884832075831),(1517,9445881507353825247377),(1519,1121523315238158504),(1520,122060220711047),(1522,77379554490089514531528857),(1524,136904701575303),(1526,1396185707164614678),(1527,1396185707164639254),(1528,8301755493232384573575),(1529,15385134050509878386741),(1530,15101255815),(1531,1261023840260243476),(1535,1657385142991847465),(1536,1914090322020401200),(1537,38387453493361538668937248),(1539,7969961801733610045576),(1540,1396198901304148006),(1542,7969822190145161576583),(1544,68010047175511386971357332),(1545,140200014823574),(1546,140200082071718),(1547,8302007711856162185364),(1548,255044968012293734397450125334),(1549,309514329408786528776199782420),(1550,8523224517305122979973),(1554,38388006945224996063715360),(1555,1013431426018943123),(1556,1153058408301519017),(1559,15237433991081979469849),(1560,6789122479188201341073),(1564,1040435979876753577),(1567,1116994424628510761),(1568,1720497661725851751),(1570,14093884498193632993367),(1571,70124486732196270763475077),(1577,70126110225840184721842312),(1578,127008022667414),(1579,1616862093402497118),(1580,136348636086288),(1582,123314344747336099095494722),(1585,28412966877236173258014740),(1587,13134550210374361784388),(1589,1396163716931960851),(1591,215421516141055859897210675204),(1594,122060287959187),(1595,123709555400851),(1599,103374594950219900188172295),(1600,2576128491667288936085707345477676),(1601,140204712927415),(1603,1116979029519540358),(1604,252559716987521837668862312452),(1606,19948751844240868136501252),(1610,14093884489946423287870),(1611,28412966877248818111520788),(1614,11363649242107862130708),(1615,1044962121572753543),(1616,119687567288493311217205314),(1617,1121500773102198934),(1618,9408911456361258516642),(1621,7969822190145161552008),(1623,1720444885033345086),(1624,4686036001307274756144),(1629,10773132750418941878293),(1632,224857241853998),(1633,8560257638483614703761),(1634,2150190453584401461496005454520324),(1636,1441205211233648665),(1637,1711436585126027349),(1638,940932357460450251106844975108),(1644,2150158270771006118244577152696359),(1646,1531274456680013892),(1649,104465954168871),(1650,56494056015493839418056447216622551044),(1651,831924723608170158328480210953),(1652,262472608100405034161413668908),(1654,1657384043480219689),(1655,1711436585126060123),(1656,1010265462141159845005571407904),(1657,15089828501747556081668),(1658,855784546662424726),(1659,1720444885033345118),(1661,2150079032935904588249800676261892),(1663,14647034586384019038212),(1664,9445746397716004733073),(1668,1819524075560099884),(1669,104465887043737),(1670,15385147574503235821645),(1672,13208422760010325221414),(1676,13208337187768711503919),(1678,7932928706946014584982),(1680,17614319690372888063741565640026431525),(1682,1657381843852976176),(1683,21460868448531279285133316),(1686,77077507516117049029140630),(1688,115465033918169381509677135),(1693,1468229559991721990),(1694,67797524066769768370557910805874589762),(1696,12617964804669589348371),(1697,3689691126247949647876),(1702,6789226076823037657140),(1703,402911936794673563889425295793762731180036),(1706,140754603008175),(1707,9408875427564709216406),(1708,9408875427564239454358),(1711,9408839390521353044118),(1712,7305658333200229924999),(1715,119688268305299409180672066),(1716,1459221260956901380),(1718,855785096552431751),(1720,1135026966690889852),(1721,1135030815786934396),(1722,1035947774888738918),(1727,981897982156111924),(1730,6715299436706505596949),(1731,59243416400319521383055493),(1735,222108462784558),(1739,702640708921819161),(1741,13134550211474074664996),(1745,88520953921552),(1746,262470492037476332793191899182),(1750,8301845569623112196117),(1751,10330320810210796642311),(1753,105015642783906),(1758,3136189716049103593478),(1761,10847144917140509089798),(1762,981897979001675909),(1763,6863013048721104756898),(1764,855785096552456327),(1766,8301863596116787011719),(1767,1008906931979452512),(1768,15089819494548301324294),(1769,1720444884831682607),(1773,549700692219197857197966205078),(1776,15033172020),(1777,136351724003460),(1782,1015860),(1784,1116978479696093205)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751072 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4ec3a18c3904c9 0x18144208d4d0686 0x10bc298835f0c36 0x108402883b9106a) (w 0x179c41784c30bca 0x122c41c857b05ea 0x10e427f89550c26 0xb762c68cec84cb)) (q (w 0xb7217cc5e51079 0x208417c88350ad6 0x24a441483d304ca 0x1d4c3c2874f0f52) (w 0x6b4200848b0a22 0xa3441e89550a12 0x2d61dc80b484cb 0x13fc4aa861307a6))) (q (q (w 0x1672146c83d0a12 0x179c1da42dd811a 0xf4c20f847105ba 0x255428484ff0c26) (w 0x1f544d2828d107a 0x99641e882904ca 0x122c26989cd14c5 0x3ec0538560851b)) (q (w 0x6cc0af894901ea 0xce42fc8a4885f3 0x246c3ea847105f2 0xbe60d9883d035a) (w 0x26405d833d0335 0x24a421880d702fa 0x6cc17c85110e9e 0x2024257882f0842)))) (q (q (q (w 0x107c24283f10916 0x9946bf828d1082 0x15441e840112aa 0x1edc28484ff07a6) (w 0xf4c05a883d12aa 0x2554309850909fe 0x3c42614055907a 0x2d61e983b907de)) (q (w 0x2ee0d682710fa9 0x107c0d9809702f9 0x2ee406b85e7076a 0x100428887590d42) (w 0x1f5408884850916 0x113409c83bb04e2 0x2ec22f8ae11012 0x15441880b51afe))) (q (q (w 0x2554309850909fe 0x1561e983f1107a 0xa4415282431041 0x168c320832706a2) (w 0x2d62a8854d03ea 0x3c641785e71079 0x16944c188f11505 0xa365798b6c84cb)) (q (w 0x10bc2188029047d 0xe4e097899a85f3 0x176c22483770a99 0xed61c384528737) (w 0x1ad21ddc41d17b5 0x13ec42043bd89ce 0xfbe04b839087a7 0x27e1b6809f07b5))))) (q (q (q (q (w 0xdb629180550a3d 0xbe621084cd05f1 0x172a1f8c6ff0f01 0x1594485441f92a6) (w 0x4f44214435831e 0x170223ac44d08af 0xfc42e644818516 0x12162d283f18aca)) (q (w 0x103c1be86fb0e41 0x1ce402683df0552 0x63c2a784351746 0x181429385a50aca) (w 0xbfc3f444358b1a 0x134c2d944af904e 0x13ae20c886e8987 0x142602484e31ae1))) (q (q (w 0x10cc21883c71a85 0x1206240855a8a1b 0x158201ec1070079 0x220228fc0f9020e) (w 0x1cba291c875006a 0x274468687bf1ba6 0x370a2a8c6050e6e 0xb621bfc37f0c1a)) (q (w 0x20b432c80f30fca 0x297416c459d8d1a 0x1b6a2d9c4210236 0x13cc13845c18bc6) (w 0x2860de80a084e3 0x24da279c1bb1009 0x13f46af45fd88be 0x15fe2bf85888c03)))) (q (q (q (w 0x54a1bfc04d06fd 0xec443f41538366 0x18362b388c88b13 0x95a30dc2a310b9) (w 0x159c46142578546 0x1a36071869a8547 0x1a6e3f480e9107d 0x1ad615b885b05ad)) (q (w 0x27ea284c5090a39 0x208a37dc4ad09c6 0x374237fc16f02d6 0x1ce60a8814f022e) (w 0x1d0e0d6811b122d 0x10bc014831f18dd 0x2d6448b874f1252 0x1d5e24b84211672))) (q (q (w 0x934127838f1949 0x93e30289f8849b 0x1d1a1c7c09b09d5 0x12b45f244eb88fa) (w 0x10fc268837e8e8f 0xd421bfc11b176a 0x236c1ae8b230eb6 0x1d6e35086f90a6e)) (q (w 0x21f401a85ed10e1 0x20162088d748fcb 0x192425e81b509c1 0x13a43f244e188b6) (w 0x71c402851c9087 0x20163f284bd036a 0x201427284df1ae9 0x6d43bc44df8fca)))))) (q (q (q (q (q (w 0x1f9226fc4df1086 0x164a26fc4df08b2 0x123c20743c7878e 0x1e4a1e1c3c3075e) (w 0x6c411644e5835a 0x10742438b768b27 0x43c5f847939ae6 0x1f9616081b90f26)) (q (w 0x35cc254c4e30951 0x227a402c46f0372 0x225c1bb838715a2 0x210e22d85e50892) (w 0x225c413877d113d 0x216e2bb857b0ae2 0x2fbc371876f1085 0x116c274844d0222))) (q (q (w 0x210c2cc88ae9087 0x12ec6b8459988b6 0x21760df87969087 0x6fc0b381251259) (w 0x1a6c40084af08de 0x241c06b80ed01d2 0x209c2f3887712aa 0x166409f885081db)) (q (w 0x229c1aa487d92aa 0x21dc2f2889710ff 0x209c43e88830bce 0x157417a8c3890fb) (w 0x1202005c00b0282 0xbd410b8c390c8e 0x23aa0a0c46b1852 0x195439f834b0dce)))) (q (q (q (w 0xddc0a08851176a 0x15ec2f28b51144a 0x21dc210895508d6 0x24005434b8bce) (w 0x50c2bd881d0696 0x4dc428400b9106 0x24a42198535129a 0x534392869912d6)) (q (w 0x2c031807d0112 0x229c441842100a2 0x179c43b85e5112e 0x504428400b92aa) (w 0x255400586dd0b32 0x32ac392400b8af6 0x1e5c4d780910f4a 0x17944aa890710ba))) (q (q (w 0xe0c0a0434b88de 0x12bc1a54141925e 0x21f444f800b0fd2 0x2f44005c82701da) (w 0x225c43f882681db 0x220c2f388770bca 0x18c4495434b81da 0x1794235895d115e)) (q (w 0x21dc210857b12aa 0x220c06688510bce 0x149437d88428707 0x20040da86d50f26) (w 0xe0c2fc831d17d2 0x3b41a5889f08d6 0x2e4aa88270016 0x214408d8bd11105))))) (q (q (q (q (w 0x44441384af05ea 0x4445e840ed8016 0x3341aa889e8697 0x3943f4811b10a2) (w 0x444076834b1106 0x179c44b88770016 0x2e41388a70bca 0x592072c8a700a1)) (q (w 0xaa44e040ed825e 0x179c43b434b8352 0x11bc402898886ab 0x1f943a38d728707) (w 0x262427789550706 0x15c45ad438388de 0x18e4301820907e6 0x12060dc846f0c7a))) (q (q (w 0x35cc29ac7470f2d 0x255424081550412 0x5561c184ef08de 0x35c429284bb0f2d) (w 0xbf441f846f1ae6 0xe0c27185348707 0x11bc36a82fd107e 0x9744aa43838372)) (q (w 0x1f2452d8897113e 0x2c1c1841d0a0a 0x2c20aac155115e 0x2ab40cb810f017a) (w 0xbdc2f48c170cd6 0x12a40aa8851025a 0xee42718747090e 0x2c60dc846f1ae6)))) (q (q (q (w 0x35c425d879712a9 0x149410484e309da 0x2c623781b90162 0x1c9205eca5b0469) (w 0x1bfc0c04155950e 0x104420b80fb0303 0x4ac09287250f2e 0x82605885190a2e)) (q (w 0x11bc17b8dcd02a9 0x60c05680a282ab 0x43c0b785931292 0x5c4160872517e2) (w 0x28c2fc8a868147 0x105c20e817102aa 0x145c323846f1ae6 0x82405885190a26))) (q (q (w 0x1e52051c9550856 0x225c471856b04ce 0xd7c1b984d709b2 0x21c1bb83a7088a) (w 0x4ac09287250066 0x2194441842110b6 0x2c18a80a308de 0x1b944e886df118e)) (q (w 0x2554096885117de 0x2c40888647115e 0xe2c3924033825e 0x20340af83a501ea) (w 0x1c946138a44815b 0x1e5c40680ad00f6 0x28c215846f0b12 0x22bc42d885d0066))))))) (q (q (q (q (q (q (w 0x28e2f280b10c8e 0x28c44f877d0395 0x2c432388af0016 0x2b617b82e88147) (w 0x1e5c0cf828502a9 0x1bd417b82a506a2 0x2b40fa8a13146a 0x257c2f288970016)) (q (w 0xcc051885105ee 0xfd2019c35512aa 0xf545ab40a38b4a 0x6a459b40ad873a) (w 0xf9427540b180da 0x2fbc45e844106c2 0x2344467873112ea 0x1b4c36c84210236))) (q (q (w 0x225c2cc894d1106 0x17944aa859f0d36 0x13fc43288a7120e 0x21dc01987e90016) (w 0x152c4b9410f8bce 0x10c41a3843c82ab 0x1b1449488cf0f16 0xc7411a86bf0d7a)) (q (w 0xe9c1ce806306ee 0x75c210815506be 0x14220b8c2a50ad6 0x10c42c5848b0622) (w 0xd7c235892908ee 0x2c2b581d702aa 0x51455a4209883a 0x1afc39b823500c6)))) (q (q (q (w 0x67c0d088010412 0xa94210815506be 0x15ac30d87cf083a 0xcc3f4846b03ae) (w 0x191c1dd41458016 0x1bc412388af0413 0xa7a12ec46b114e 0xc6c6c78cc50b52)) (q (w 0xd8c45382bb0cbe 0x15c444f842102aa 0x186c3e7841d02e2 0x19c43284ff08d6) (w 0x15ac1528145161e 0x2c01987e903ae 0x261c4b5825c82e3 0x19c0b884150cbe))) (q (q (w 0x186c3e78145161e 0x5541b18865054a 0x75c21080330fd2 0x516441800b0ad6) (w 0xd520b8c46b0411 0x5164aa81cb028a 0x43c428813f1271 0xd52087c14508d6)) (q (w 0x43c01989070d36 0x43e3bc89248067 0x5160b784ad0911 0x311a104c4610725) (w 0x1d64261425d8112 0xeaa142c6970d42 0xc46269873f0eb2 0x323450f8c9d107d))))) (q (q (q (q (w 0x10cc01188ab0a1a 0x2c1c64a85d9064e 0x1ca44f689d10f7e 0x130c1ef83e3080a) (w 0x134c21088650a1e 0x209a1a3c3110cda 0x287c066883f193a 0x1764219821b1156)) (q (w 0x227c6018629064e 0x27b445883df07ce 0x1d3449488cf11e2 0xc4433683470e9e) (w 0x22aa10dc4d30842 0x179445543118066 0x24a43a78ade868f 0x209c1a38a3086ab))) (q (q (w 0x46c0ff86b486e7 0x33cc59487328707 0xeae1a388968727 0xf84142821b02a1) (w 0x134c63181190222 0x1cfa10dc311111e 0xebc2dd8cf31652 0xa5463184950436)) (q (w 0x219445381ad16b2 0xc4444784d30842 0x27b41bb892a8437 0x15c4311842b119e) (w 0x3bc06f8288850b 0xa1435e86d3193a 0x229c1a3889708e2 0x223c44f88ab10ca)))) (q (q (q (w 0xa1615b88270622 0x19b40a6822b1299 0x22f4161873f0d42 0x1fa434d811b029b) (w 0x223c21084d3050a 0x20fc15b88270622 0x46c074814c850b 0xeaa0a6c2b70842)) (q (w 0x10ba161c82703ae 0xc34086871d1ad2 0x1c1449481c917e6 0x3bc06f86590512) (w 0x1b1433682c9100e 0x2194453873f0e6e 0x209c15b84210cee 0x229c144410d8586))) (q (q (w 0x238c6c741c990ca 0x219445380ef0cbe 0x18c04680bc8513 0x15c423883a3146a) (w 0x25cc164835f0dae 0xddc1d582b70512 0xb0c08689e70ade 0x108433b814d0fd2)) (q (w 0x227c15b8373104e 0x47c14440bd9156 0x37c0e486bd11a2 0x225c15b8c9d01de) (w 0x3502086c827068e 0xd8c1b0866304b2 0xadc210880712e6 0x233c398873b1a7a)))))) (q (q (q (q (q (w 0x43436986d912d6 0x13341a3889703ae 0x229c14280bd09a2 0xc44447842110ca) (w 0x2f641f8373104e 0x31ac144820f0591 0xb1441381ff0d76 0x1432086c421056e)) (q (w 0x1cc463582310046 0x1b5c36c88d1146a 0x7fc4b982c90da6 0x47e21082b7058a) (w 0x6bc20686c1045d 0x4444cd87cf14b6 0xdcc4138311111e 0x7720a6c8ab08e2))) (q (q (w 0x726118822f054e 0xb5c4588c5d0299 0x72435e88d1119e 0x3a407780df100e) (w 0x43408f80d70d36 0x7fc1b98865114e 0xadc05e82c5104e 0x1084188888f107e)) (q (w 0x1b7c1638922821b 0xadc453854905a6 0x75432f81d103ae 0x7fc08e811f90ca) (w 0x209c21082b7058a 0xd7c06f8432823b 0x8cc03183a3023e 0x1b8c1528929146a)))) (q (q (q (w 0x55c16b83770dbe 0x7fc1b98471023a 0x15dc21082b7058a 0x209c0eb88971156) (w 0x1fa434d8382823b 0x2f408681d7023a 0x20fc4138865114e 0x5bc3e840bd920e)) (q (w 0xa840e982a2821b 0x196468c86cf0b8a 0x31ac16c854f0cbe 0x7fc4688983061e) (w 0x1b14013411d8a4e 0x5546cd80df0ece 0x9a08fc1d70842 0x139414a414d81be))) (q (q (w 0x198c32b833f0cea 0x10c424685e082af 0xaec16486d90e62 0x22c40fd814d02ae) (w 0x1cdc3c089d7046a 0xd840eb84210d7e 0x536152811f06c6 0x33142468269053d)) (q (w 0x25ac64e84310572 0x231c3c685911252 0x36f445e415783ae 0x328401386bd119e) (w 0x5340ab80df0cb2 0x47c1b183610842 0xdec3b44027854a 0x227c29380270402))))) (q (q (q (q (w 0x219445388970ae2 0x223c05e83731156 0x15dc41382a50622 0x47e45589551156) (w 0xfea0a6c9551155 0xd1c44b80270402 0x223c1b98865114e 0x17a441f8827054a)) (q (w 0x9e45580bd0622 0x17a43f4869b0435 0x209c45580bd10a2 0x2144455899f004e) (w 0x188c326811f017a 0x2b7c32e40278622 0x16bc0688426823f 0x1344201848307ce))) (q (q (w 0x6b41b98865114e 0x5340748311111e 0x346413806b00ce 0x8fc1d784150cc5) (w 0x12541e4881282af 0x55e074829502ae 0x1a843a7811f0ccd 0x55c21987331252)) (q (w 0x229c033806b01a2 0xa941b9842110ca 0x6b40748295104e 0x3460a68311111e) (w 0x3a4068859f0fb1 0xdcc4558311111e 0x1fa2068c827029a 0x9c45780d1118a)))) (q (q (q (w 0x9e45580bd10a2 0x32ac40540bd81ca 0x159444f87a50362 0x24423885e5112e) (w 0xc44447897d1002 0x89c25787e90582 0x3464558027017a 0x5a4655803900b9)) (q (w 0xe941d381b712c2 0x10343e7808b08e2 0x2f42b180d10802 0x12bc3f48311111e) (w 0xe64558027044e 0x1760cf8a491021 0x5a402e81a71001 0x89c257819f08e2))) (q (q (w 0x223c45580270fd2 0x2f201cc0390622 0x12542f0405d8ac6 0x235c4ce84d1065a) (w 0xa54210811b192e 0x30e205ec0e9035a 0x1a5c04988af0686 0xbd406681110cce)) (q (w 0x2f42b28851113e 0x229c1d58051035a 0x22ac188888f10ca 0x255401c805d004e) (w 0xe1c66140279156 0x4cc2308c0c8073 0x11740948aa680a3 0x19c027853680bb)))))))) (q (q (q (q (q (q (q (w 0x13e0738dd119e6 0x13c21883931835 0x2c8c664827304ee 0x6b41d786cd12ae) (w 0x13e26684d10842 0x129a049c1ad06a9 0x14dc1ae86cf1646 0xc6437c86a10f0a)) (q (w 0x2b8c3ac87530646 0x10c421783c90782 0x6b441588390126 0x20c435c80270842) (w 0x1abc1b34093905e 0x142c13c87530f0a 0x1b3c5918ca11992 0x37441ae86590e0a))) (q (q (w 0x1be435083230a6e 0x24c0d6882b1072 0x10c407380dd085e 0x20bc01383190842) (w 0xbe205ec8310d72 0x33244ab82790d5e 0x14dc34f86f70646 0x328436686591646)) (q (w 0x1e2c59c84d1099a 0x20e418c80bd0eb2 0x37404981ad1056 0x1ae4013843101ce) (w 0x2f641788310842 0x10ec1d78dd10295 0xc6402784d1099a 0x1d3c19185371672)))) (q (q (q (w 0x1ccc49486f90d42 0x1ae40138093017a 0x6b44158839105e 0x2164460404f9062) (w 0x33c426884cd075e 0x2af44fc83668127 0x2b8c56f885908fe 0x3c424b8af91672)) (q (w 0x1c140d6882b1072 0x194c37887a91252 0x2f637b87550de6 0x1774230805100bd) (w 0x346277836c80bf 0x23c41918c8116c1 0x1dfc198832b13c6 0x15ac357898d0f02))) (q (q (w 0x2052072c4210c0a 0x2d3208fc4e708b2 0x239c07241578716 0xa1c2658831052e) (w 0x20e440b851d1082 0x240c2c6856b1056 0x396235848b054a 0xc8c41984331b5a)) (q (w 0x19942ea85db0632 0x24a42008539167e 0x15ac46389030b1a 0x7262b88ba082d3) (w 0x13e2158497009d 0x95c18c832319b1 0x6a41d78cf3166e 0x93a0e8c2a5080e))))) (q (q (q (q (w 0x1814191831901ca 0x1e3c61388171082 0x6d40e887c70106 0xe741d3838b00c6) (w 0x13c419846b0b12 0xd7c1b181c91062 0x14ac415883902d2 0x1f5420085710856)) (q (w 0x1ea4505858d1996 0x5a62b588c71206 0x6a419180d51081 0x1c840da840f102e) (w 0x128441986cd0d12 0x20e424584970926 0x1abc1f186f11056 0xc943f781690f02))) (q (q (w 0x20dc41e80f10faa 0xd7206ac2a51206 0x1c3c21888cb0232 0x1b4436784210e5a) (w 0x93c37e88310f5a 0x210414383230632 0x16342b5882b1072 0x20f407882a51206)) (q (w 0x20f42b88b75106e 0x240c35785a3106e 0x2e5441941c9854a 0x1abc2d180d50392) (w 0x5a435f87370f02 0x240c3ea83250fde 0x20f40788571054a 0x1dec52f40d5906e)))) (q (q (q (w 0x2cfc21787370e62 0xddc1af81110842 0xe941d388a91062 0x1f1c2ee81570072) (w 0x20cc24b840d0f6e 0x100406a802d08e2 0x15c4481856b1012 0xe641b883d01e2)) (q (w 0x57c02a80a10671 0x246c3e380d7074e 0x283c51c8431033e 0xd7c2e987811252) (w 0x2a4c3db85d70c2a 0xb42388833092e 0x174c3c088c70ae2 0x240c2c6856b054a))) (q (q (w 0x3560d68ae28143 0x191c301875f0601 0x20cc1138a951082 0x1e243aa87d501aa) (w 0x16342b582a50ba6 0x108469841579206 0xa1c2cb88311412 0xc64191874b1082)) (q (w 0x5a6245882b1072 0x1814191831901c9 0x205c3e38841083a 0x122c0b4819f0352) (w 0x354419846b02ae 0x2843ea83250fde 0x1be446788f10eaa 0x174c3c5877f0f12)))))) (q (q (q (q (q (w 0x20f407885710072 0x240c2c6856b054a 0x33bc12c4039906e 0x1abc2d486d08143) (w 0x1824303856b067e 0x125c07f882e81cb 0x269416e40ff8916 0x1edc56481579052)) (q (w 0x50c01c85270ede 0xd7c1cf83770f8e 0x251c20085790bba 0x15ac481858d19da) (w 0x5a641e802d1066 0x3fc4fc832301c9 0x20e41af81690f5e 0x100c3db82a50072))) (q (q (w 0x15ac481858d19da 0x5a641e802d1066 0x8cc0ec804500dd 0x149c0ff82a31592) (w 0x1f141d7867b02ae 0x1d8c36289830f5e 0x5a457f87670eba 0x100c20487c7128e)) (q (w 0x20ac41c8ced0af2 0xa940a180390ad6 0x20f401688330f6e 0x472037c9030b1a) (w 0x20a44188111051a 0x6f416e805f02ca 0x20ac41c87c70bba 0x260c3c586e70a4e)))) (q (q (q (w 0x251c5d781d90efe 0x3fc4fc85d70e32 0x231c57f835f0f6e 0x20cc2b5858d0072) (w 0x1e043d4883d005a 0x3fc51c890300de 0x20f401688330f6e 0x1e044638aff06be)) (q (w 0x240c2c6803900de 0x2c84169405f8ad6 0x3fc1d187190bfe 0x168c1bb8063128e) (w 0x7fc15a8ac90466 0x17c08189a51082 0x1ea44c18aff06be 0x1dfc37386c5118e))) (q (q (w 0x1edc037878b0f02 0xa9441e802d1066 0x240c2c6856b0286 0xcda02fc0390a4e) (w 0x342037c3510632 0x1c0c66640d1833e 0xc641e086cf12ae 0x1bc37887a901ff)) (q (w 0x16a40fd854e8207 0x1e2c37c806e823b 0x20ac41c81030ba6 0x168415289030b1a) (w 0xe42938831023a 0xf1c366406f8ad6 0xccc6848cef07ca 0x2b443d58cb10f46))))) (q (q (q (q (w 0x20ac41c86050646 0x240c01c85450b1a 0x16a407f4103854a 0x33b435781d30b4e) (w 0x231c3d4877f175e 0x16342b5876b1306 0x2a8416d40ff854a 0x1bc12a81d30676)) (q (w 0x2414027883301a2 0x20242f385fb105e 0x21041138301059e 0xa9415e80ff0206) (w 0x1634293805f0faa 0x20ac48180390ad6 0x21620abc5f91072 0xd420b4c58d0f8a))) (q (q (w 0x20cc32380d1066e 0x20ac41c86d102d2 0xa944818841059e 0x1ebc67683190646) (w 0x1d8c2d486f90f02 0xfc42428767118e 0x16342b5815715fe 0x17c11383010072)) (q (w 0x20ca0abc2a51206 0x117c235890d009e 0x726191826882d3 0x163418c87c50812) (w 0x240c0b4815683a3 0x89c183805f0faa 0x63c081415780be 0xe4481858d090a)))) (q (q (q (w 0x21ac41e4103854a 0x75608188410b46 0x191c1a080d100dd 0x40c420854502d2) (w 0xad441482db03a6 0x149c15e83f101fe 0x20e4415856b0b1a 0x17c3ea81d50072)) (q (w 0x1be41e82a51206 0x20a40ab8ce314fd 0xaf41f880ff056a 0x20ac2b5858d0a4e) (w 0x332419380391072 0xa94357878b0df2 0x20cc481805f0faa 0x125c07840d180de))) (q (q (w 0x27e424d826881ff 0xd720abc58d0f8a 0x108c19b89f71466 0x39419f83650786) (w 0x1e1457f8ced0af2 0x1eb43d786a10ec2 0xa942c6856b0f66 0x1c3438186d1035a)) (q (w 0x2d1432040e58d9e 0x3940e881570c2e 0x1b4405e8cc9064e 0x3442d185a70b52) (w 0x20cc0d683190646 0xaf4415883900de 0x149c02f87d5054a 0x21042b5858d0072))))))) (q (q (q (q (q (q (w 0xe64fe89030206 0x16ca037c04f1269 0x2f608d8a231a4e 0x1b9c35088cf17ad) (w 0xd7404987590e9a 0xcb419185490da2 0x108424b899d0652 0x20a44aa811b035a)) (q (w 0x2c7a068c82b1072 0x1b4432c80930086 0x7c45d640e58d96 0xa6c10282031992) (w 0x37407380bd01ca 0x1d5c4ce832309a2 0x2cc24b84210d1a 0x2f608d81ad0632))) (q (q (w 0x3763aa873d0125 0x332436186f70406 0x3960d6811b0536 0x37608d80dd0ded) (w 0x29dc00f80bd0b39 0x24c3ac86e70d42 0xc8c36586d1064a 0x46c0d683190072)) (q (w 0x20ac4aa882901ca 0x46c1e740bd9072 0x1142d980f28207 0x46c0a7814b0086) (w 0x28fa000c001000a 0x233c16c82d5009a 0x1a3c000869711a2 0xd4414d83250492)))) (q (q (q (w 0x46c18c81030646 0xbc37688168003 0x82c46e85471082 0x1f1c36581c10d6e) (w 0xaa414d87b70882 0xc8c1a885d90bbe 0x23c437b82d905aa 0x1a5c34f88d1119e)) (q (w 0x255418c88211072 0xaa414d8cfa800b 0x34346b382628087 0x1c1f286590bb2) (w 0x24a43d48a7705aa 0x1bbc37888d1185e 0xc64415804306a2 0x1400f814b029e))) (q (q (w 0x2f441988390002 0xc94414811b0072 0xb52003c9550646 0x11646888cf147e) (w 0x114377804306a1 0x7c0a78319000e 0x20cc41c8001000a 0x20a408d8039017a)) (q (w 0x1102000c9550646 0x46c21087a10aa2 0x10741d28377126a 0x20e42bd846b011e) (w 0xe441088291056 0x1f1c05e883312aa 0x2102002c0010352 0x2f4419800502e2))))) (q (q (q (q (w 0x600081a90f8e 0x502002c0391041 0x15944fe40078ac6 0xbc00388370087) (w 0x179c41780391042 0xb43ea88390002 0x159401789348003 0x20e441b85e5106a)) (q (w 0x1c3598828805b 0x20e42f3882f005e 0x60168001064e 0x12003caa31659) (w 0x6d43db40018002 0x116c274836d12aa 0x1b3a016c0011062 0x15cc3e9404d86ba))) (q (q (w 0x132c1df843481e7 0xddc538880f1afe 0x1b742f288350192 0x21044aa845b09fe) (w 0x44188287106e 0x2452000c02d0c8e 0x2245a3402d8802 0x3241e984748283)) (q (w 0xe1c41b895506ee 0x5040abc457089e 0x5062f288350af6 0x5a62f281571069) (w 0x1f1418c81c90a99 0x1e043bf87a91306 0xddc29385651702 0x2245ea83a3106e)))) (q (q (q (w 0xf443e382a902d2 0x20ac1df81410832 0x16342bd80011066 0x5064aa85e5106a) (w 0x2b9c378876b0169 0x3c42fc88e5039e 0x32442085650a4e 0x20cc05d8955106e)) (q (w 0x21043ba8b5d0002 0xe041c388370192 0x20d42bd82cf06ee 0x2240a089550bca) (w 0x1f543aa80d4816b 0x9ec57f82ff0eca 0x441985450aca 0x193205dc9550b1a))) (q (q (w 0x2dc400740f18eea 0x20dc5ca892b0b6e 0xec200882f0176 0xe8c1d2835f06e2) (w 0x20cc0048089016a 0x20d42bd82cf0002 0x20d40ab81410bca 0x132c4e5403b8bca)) (q (w 0xbfc09780ce816b 0x6b40d387d50fde 0x255205dc0011066 0x33e000883301fe) (w 0x290c22683270169 0x181406780011066 0x3c422440b592aa 0x44aa861312ce)))))) (q (q (q (q (q (w 0x2d2078c0890af6 0x9746e340b5827e 0x1dd412681eb0486 0x159451c87c71692) (w 0xe0405a88410b1a 0x30a4498883701e2 0x2554404857b0112 0xbd405d80011066)) (q (w 0xec41485e5106a 0x22a201dc169019e 0x1205ac389011a 0x255403780058076) (w 0xe9a01dc0011066 0x35c031843700aa 0x20cc0d68bb9029e 0x14418811b0002))) (q (q (w 0x1be19186d080ab 0xd7c06a8a6f0059 0x125c01d88210af6 0x20cc4aa85e7105e) (w 0xc9c651402d8002 0x44408d8a071052 0x18c047814f0f8e 0x2ee0008833035a)) (q (w 0xd0c1108dc91165 0x2ed4420882905ea 0x6b41d183770cd2 0xec410857b06be) (w 0x44198955092e 0x20c42f3882f0842 0x1a8405d88cf000a 0xb43ac874d0df2)))) (q (q (q (w 0xec41080051062 0x193431a8a6c805b 0x15b205dc0f3042e 0x1b844cb8c89147a) (w 0x10a41bf8c6a819f 0x20d42c6866f019e 0x20bc63f805506de 0xcb40a7801f0af6)) (q (w 0x2f408d882101a2 0x255441588290072 0x20c40008833035a 0x194c4cb802d000a) (w 0x30a200fc7610dc2 0xe616782f50176 0xe441a86c9106d 0x184c3b0801f0bca))) (q (q (w 0x2084016800112aa 0x206c037401f8076 0x1594337875d1306 0x1564aa858d1072) (w 0x20a405e832d00dd 0xc6402a88370072 0xec410802d0c26 0x25543a880930de6)) (q (w 0x7c41c882b035a 0x441980051062 0xdc0f9401f93fa 0x51c121824104c2) (w 0x1eda016c57b18a6 0x159441b802d13c2 0x441989550a56 0xbc00f87d505fe))))) (q (q (q (q (w 0x20e441780051062 0x17c4fe400593fa 0xe624b8cdc805b 0xb600f802d0fa9) (w 0x208404885e70009 0x1600f87d5005a 0xba00fc32d1991 0x1f5402788210086)) (q (w 0x4419895508e2 0x1422f8831121a 0x34405e402d9072 0x20c448680011066) (w 0x1423887d508be 0x1e3c0f38c1c805f 0x3341688dc9026e 0x202417a8343042e))) (q (q (w 0xb441b804f1042 0x6b421086691082 0x243424b84710faa 0x2554002845f1062) (w 0xee01780011066 0xec1bb892f005d 0x20842bd802d106e 0x11c448687d5009e)) (q (w 0x4419800508be 0x155c320400192aa 0x13ec572400588a6 0x339c119402d827e) (w 0xee1968684805f 0x43a021c3b916b9 0x6e4603404f88b2 0x6000883c80ab)))) (q (q (q (w 0xe3a02fc49910ed 0xafc0fb40bb8366 0x33603d8b84817b 0x334067c1250ac1) (w 0x220c013887681a3 0x3ce278804281e3 0x3fe15b820f1939 0x138c0a2410f81d2)) (q (w 0x4e609c8ae48283 0x158408484f9097d 0x42622a8ae10272 0x20340af807b0ac1) (w 0x516278844c8273 0x361a0a3c4b306d1 0xd644ca41578106 0x14468e8a870ac2))) (q (q (w 0x51a028c13508c2 0x127c3fa414788ca 0x117c0784169892e 0x72627a822c82e3) (w 0x61e324845b030d 0x21ea0e8c033111d 0x17a400041d5806a 0x21440f5c31f03bb)) (q (w 0x7ce598824683e3 0x23620f8c5e303e1 0xca0fbc607099a 0x82e0f582038bc6) (w 0x220a107c5e701e1 0x83411a421b8bc6 0x1bc435f83511426 0x836152856b03ae))))))))) (q (q (q (q (q (q (q (q (w 0x24aa110c5e71481 0x8b62b8845f070e 0x17f2118c31f13b9 0x20f8c1f1027e) (w 0x12c05741c5838a 0x134c4f68c45117a 0x2be18f88828097 0x8d618f85e301e1)) (q (w 0x2ba0f8c1f10bce 0x7c40ee40af8bc6 0x12ec256800e83e3 0x90e18f81c4847f) (w 0x77401a831f004d 0xa943574249910a 0x924215822c849b 0x392116c5f70bca))) (q (q (w 0x2f3404986d1065a 0x3743aa8329035a 0x6b45e686f70206 0x10bc014804a8127) (w 0x233c478872d0ade 0x1a92025c7a70f5a 0x125c02540dd8bce 0x12e26985c30842)) (q (w 0x3c2067c12b019d 0x10ac072c5e303d6 0xc6c3ef42218442 0x97618f81d08493) (w 0x44422942638bc6 0x59c0de879684ef 0x9040f380370562 0x4a42b08085047a)))) (q (q (q (w 0x18cc224844d088e 0x178c1168b7510e6 0x327c23182ff0c06 0xc7c00540378ae6) (w 0x178c00082270c9a 0xdc31185730c06 0x44e782ff08c6 0x21b2005c2210bd2)) (q (w 0xcb40f1403783aa 0x2f416c4129865e 0x1c4a05ecbcd05aa 0x3c00a801906b6) (w 0x2ba20dec4b9096a 0x12c12741d5825e 0xc943fd404b892e 0x7c41678bde83c7))) (q (q (w 0x14ec2048d2083cf 0x1fb413385d50ba6 0x231c3c28857127a 0x16042d685ab11e2) (w 0x24fc37786f10dea 0xcbc1528bcd06a2 0x2c0f380f08443 0x2e2f185e703d6)) (q (w 0x79e05483450335 0x8f60f3855904d9 0x208a07cc0f902d6 0x27c1d94015802a) (w 0x128c07189f684f7 0xe2c02983a2850b 0x8ac2c889ea80a7 0x309c25680148457))))) (q (q (q (q (w 0x6400a42878976 0x662d58c02802b 0x12841b0894113f1 0x13342488bb08513) (w 0x1a5c0ba814a851b 0x1b3c19682928297 0xa4e0898bb882eb 0x5c214ac5ef0001)) (q (w 0xdd4029417188ce 0xfcc31b40538012 0x14c5a9867316ae 0x7c416785e50bce) (w 0x2d5407240538ae2 0xfcc0298b51001e 0x17942f3867316ae 0xe1c11a40538ae2))) (q (q (w 0x14e2f3805303ba 0x180c19786330459 0x44403182371446 0xe1c2248bd503ea) (w 0x2e54072863f126e 0x14c2b881f10bce 0x2c2f181d1035a 0x2c5ef820e8017)) (q (w 0xc7c2f181f1059e 0x7ac019400b83ba 0x5c2005c5e30016 0x7742f1800b063e) (w 0x14bc45a8a6e8017 0x122c3d3824e80a7 0x178c18f803281cb 0x205c13e82868067)))) (q (q (q (w 0x8a20b8c46b0c8e 0x139c1de8777119a 0xec41f984c683d7 0x10e0218b5d0c72) (w 0x3420f8c2fb0001 0x448481b916f2 0x8a60d08d9681a3 0x23fc3d384090f35)) (q (w 0x16942c6856513f2 0xaca116c6050a4e 0x8b424d8501083e 0x15942938cf711d2) (w 0x8b62d2858d0c0a 0x300a11ac5e3113d 0xcbc2d283d719d2 0x16440ed82da846f))) (q (q (w 0xca401d41db8542 0x9f61bb8a8e8077 0x8b611688f3049d 0x106a14bc5d71231) (w 0x81c02642a189fa 0xe040ea404d840a 0xa9e2f8800083ab 0x2158c5f30001)) (q (w 0x17a44db410b8216 0x3f400042b3904e 0xad650f800081fb 0x20f6c1ed0001) (w 0xbf400041e583ca 0xaf645b80008573 0x215fc2f10001 0xb340004105820a)))))) (q (q (q (q (q (w 0xb1647a80008587 0x2163c8b90001 0x3dc0004107820e 0x406080800081ef) (w 0x20f4c1e90001 0xb0418142cd85de 0xb4e548800085a3 0x216ac8f90001)) (q (w 0x2c1400042d7930a 0x7be0f7800085bb 0x2177cb790001 0x136c00042f199ea) (w 0xbee4c7800085f3 0x2175c2eb0001 0xb0434d42fd9a16 0xf601e80008583))) (q (q (w 0x2180c51f0001 0x3e400043038e92 0x10cc2ef89868003 0x21c2010c0230042) (w 0xc0a011c8750016 0x3e60b0816500f6 0x59629385a50f85 0x1af2181c0fb1b0d)) (q (w 0xa6c4a1426f84de 0x1c5c56f4307840a 0x8dc26a8b3118ba 0x363c18a8cc10cbe) (w 0x27c408981170636 0x1be40f9423791ae 0x82e10587e6861b 0xa6422c811f03d5)))) (q (q (q (w 0x22ac2f686450a46 0xc7c15841eb8406 0x1044433420383d6 0x2c30980428533) (w 0x80c277864708d6 0x6d40b8404383d6 0x6d43ff40438086 0x122c5d24171864a)) (q (w 0x2a040f7c1ef0586 0x209419287ff063e 0xb0a187c8950b1a 0xa9435f822f039e) (w 0xc7c540830f104a 0x16340f7422f904a 0xc8c1f18128861f 0xd441268ced0632))) (q (q (w 0x7fc18786f10f02 0x213c1828171045e 0xc7c1528a811146 0x163441283250ffe) (w 0xc8c2cd4129912a 0x1e041a8824d0632 0xa9445186230de2 0x4a41678895104a)) (q (w 0x255a0b8c1eb0086 0x33b413c83e31416 0x255a117c58d049a 0x1ea46658a0915e2) (w 0xff4143430f8b1a 0x2640c280c10ce2 0x18c03687cd083a 0x8cc0da84ef04da))))) (q (q (q (q (w 0x82c009826b04e6 0x1b1419b8825054a 0x228c311822f0f16 0xc943ff8a8110c2) (w 0x231c09482cf104a 0x5c43d48ccb0632 0x22542c6820310ea 0x4a60f580430646)) (q (w 0x1b1c13a8723005d 0x33b41f18a0b061e 0x1bd44dc8785049a 0xc8c09483510de6) (w 0x2184451820b09fe 0x231c41282a51502 0x5c43d48ccb0632 0x22542c6820310ea))) (q (q (w 0x9b2017c1eb0086 0x378c0a9412994d6 0x4a40c2824b012e 0x3040418de282e3) (w 0xa1c0bd82a10156 0x7bc182834302e2 0xc7c5408013047a 0x163441283250ffe)) (q (w 0x13bc0cf81eb112a 0xbc0d487cd083a 0x3020b8c0430416 0x218c04b81ef8106) (w 0x8be0558aaf070a 0x5bc3cc838f04f5 0x4a412581e70b0e 0x9342d1822f00b6)))) (q (q (q (w 0x420e81710f02 0x67c0d487cd09de 0xc7c19287ff005e 0x184c1058013104a) (w 0xbe0f58043112a 0x1492021c459165d 0x116402d8a75069e 0xc64037405b8992)) (q (w 0x5c62e088aa80df 0xac42f685e70b61 0x12ac25c892483cf 0x9e01a802683d7) (w 0x1ec230813302bd 0x3ec07a83b28417 0x28e19780a281f7 0x2202057c0af1101))) (q (q (w 0x26a4688422f9342 0x9d6197830b0bb2 0x1b8c185876f1a21 0x9ee19789db0b4a) (w 0x8b2158c5c11105 0xc943fb4305892e 0x23da158c2b10362 0xac44bb80f905de)) (q (w 0x2be44080af0572 0x5207cc0fd02cd 0x20c2b041678826 0xae614c851c8563) (w 0xaca185c2990a35 0x41c0c242b38bc6 0x31041cd4311812e 0x315219cc5a50bae))))))) (q (q (q (q (q (q (w 0xacc412433b825e 0xd0614c85548567 0x8421a3c319061d 0x9c251842101c6) (w 0x6f625581bc81c7 0x2b42108c4ed0751 0x25dc228434f98ae 0x218a099c1330872)) (q (w 0x2fc159808100ea 0x1b6a040c291054a 0x2cf44224355825e 0x5a402f880086b3) (w 0x1294186878a80bf 0xf320b4c2a517fe 0x5a420185010d9a 0x6b42b48495091a))) (q (q (w 0xa5c5ac430d8b4a 0x24a43298176852f 0xa5c0f986f10de6 0x5de5c484090806) (w 0x18aa14bc37d069d 0x4dc2b0435b92a2 0xc1c197823686cb 0x216211bc1ad056e)) (q (w 0x91415943079982 0xd9e2c583da848b 0x1aa201cc039004d 0x1e415943698256) (w 0xdb61bc8a0880f3 0x3302120c2410565 0x20c05f436f8b2e 0xdc60ee87e6817f)))) (q (q (q (w 0x2a402c437385aa 0x13bc1a1819d05e2 0x67c16782290fe2 0x34b41b981a10c46) (w 0x164176892680b3 0xd0c15a888c80b3 0x1661b981ad00b2 0x2e9c11180a9017d)) (q (w 0x2fe6e780970276 0x2fc17282bf1119 0xbb416340bf8686 0x1fe43e58dcf017e) (w 0xbb41638560817f 0xa9c2be80ac8447 0x2740c284b70a2a 0x190413683f307ee))) (q (q (w 0x29cc083800d069a 0x56a006c19f09de 0xafc006800f047e 0x158408681070446) (w 0x2fc277813b026e 0x6a40d681a100b2 0x361a1819f06e6 0x88c00680070ce1)) (q (w 0x13bc1a1813b026e 0x6b40d08059017e 0x1e0cf83730352 0x68400381dd0ffd) (w 0x6843ff400786e6 0x2c3f380070016 0xa9c017400d800e 0xd0c10f830105d6))))) (q (q (q (q (w 0x3e003812d001a 0x3c00581ad1119 0x1c00587e7000e 0x69c00d400f85aa) (w 0x180411f401b8f0e 0x5ac2b0809d030a 0x7340cc8ddb0602 0x87c10e8c1309de)) (q (w 0x1c007819f0686 0x2c3f3402f801a 0x7b41ea815680b3 0xb143c381070622) (w 0x1f2c15080991116 0x9b402c81a9035a 0x87460981c9039a 0x340178343043e))) (q (q (w 0xb54003800f033e 0xb340cf8dcc800f 0x40407b8560801b 0x36166800d0e82) (w 0x18743e581a50ff1 0x57403f803105f6 0x34166819f0202 0x292c3c3400f825a)) (q (w 0xb3407e815d152e 0xc61668c30805f 0xbc3fc81a50f96 0x340cf812d001e) (w 0xdc192814c80b3 0xdc21c8920806f 0x41407b801b00e6 0x1fe40d287cb00b2)))) (q (q (q (w 0x34166819f005e 0x1ffa017c00f025a 0x187400d807308e2 0x3416680fd01ee) (w 0x1872006c1a7001e 0x340cf815d011a 0x6e166812d005e 0xc454b8a4b0f21)) (q (w 0x6bc006815d0036 0x4b4166819f005e 0x62c0be400d801e 0xdc2007c09705a6) (w 0x6e0068de1035a 0x4ec2b08107001d 0x3e00d819f026e 0x1f3200dc00d06e1))) (q (q (w 0xbe00d81a903ba 0xbe4431400f801e 0xb9c40c8db3057a 0x159c4c68dec8063) (w 0xb8444a80810566 0xc9c6d982a70132 0x29c44e85a505ce 0x22b401880111532)) (q (w 0x3c01781dd1032 0x1f9a007c007033e 0x774008c7ff0342 0x42007c00d001e) (w 0x3600782bf001a 0xbe0cd82df032d 0x3044378083076d 0x844017816b02f6)))))) (q (q (q (q (q (w 0xbe20e84ed0156 0x5ac0c881ef0765 0x26c1c7830102fe 0xbc14380150a42) (w 0x340cf841d0df6 0x3c15f864b0026 0xafc3e68007052a 0x223400d81a9001e)) (q (w 0x6c0d6800f057e 0x3623081d4800f 0x2052007c1371495 0x1fc181401b89ee) (w 0xc62b4811c805f 0x2d201bc04b004d 0x5c000404b88c2 0x5e27a810c8003))) (q (q (w 0x8f202cc48f03ed 0x6cc09440738366 0x2060d6853c80ff 0x592010c0e70041) (w 0xbfc15940838aca 0xaca053c603013b 0x79415940ad855a 0x2fe2bd82b2816b)) (q (w 0xaca073c5750565 0xaac159410585ea 0x22e04582b2821b 0xaca047c08f0565) (w 0x21415940918122 0x1d603a82b2810b 0xaca03ec07d0565 0xbcc159411d83d2)))) (q (q (q (w 0x4b617682b28253 0xaca09bc2130565 0x85c159414d8432 0x22604482b282af) (w 0xaca0adc2150565 0x89c168416583e2 0x5fe0ab855e82f7 0x41c0c4818d0679)) (q (w 0xaf41a6826c820f 0xd743cf865e830b 0xcb450d87388313 0x228c005889a8317) (w 0x4bc4bb844a831b 0x177c2ed87108323 0x65e0eb85430862 0x58c643838912d1))) (q (q (w 0x4a40488461026a 0x57c0bd80908253 0x25dc4b2417b82c2 0x10ac01385230337) (w 0x43406141a19156 0x36c15d82c88187 0x4c4093856081b7 0x132c0fa8552824f)) (q (w 0x260c4788aa905c6 0x2c4413241318b4a 0x2fb20d2c8f1170e 0x69437741c98222) (w 0x9141128240839b 0x5b431d856083ab 0x6660cc819d02d6 0x79622083e5087d))))) (q (q (q (q (w 0x7a62b481ff04f5 0x1e603c80850ac1 0xeba0f6c4fb1ab1 0x2d417d41df83be) (w 0x7be0868252816b 0x2d648e80b504d9 0x5ec0a280fb0029 0x4c00685b5025e)) (q (w 0xaa448040fb88c2 0x4fc0d981ec83e3 0xac358825a83db 0x7de2188433092a) (w 0x1122108c36118cd 0x139c0da8141009e 0x3e2027c4590026 0x11b406840f9837e))) (q (q (w 0x68e0d1858481a3 0x6c109c9670029 0x39c048846116e2 0x20342b0401b870e) (w 0x1e60928078842b 0x1f603e80890ac1 0x6cc04c80ad018d 0x85e0ab8c14815b)) (q (w 0x53403a813d1ac1 0x39c0bf4075871a 0xa443f9413d870e 0xa3a0a6c5cd0b96) (w 0x4dc1a280a9021a 0x6c407d42198b72 0x15844ad8be081f7 0xd9c0a6421d8026)))) (q (q (q (w 0x16dc00a809b0832 0x520a6c35f0b46 0xbc2b042238ef2 0x9fc03f82c507aa) (w 0x26c05d80c70182 0xbe04681b101fa 0x89627a816f00e5 0x89e13f8261055d)) (q (w 0x8a618f800706a1 0xa4a11ec34310a1 0x9065e6865f06ba 0x18ba122c4d11075) (w 0x8f642888af047a 0x16ac11c425b820a 0x6626a80188473 0x355a0bfc38702fd))) (q (q (w 0x4fc27d81b3027a 0x299c0f8413d8686 0x4f43e68265940e 0x22b427d86710b46) (w 0x1bac219427b8bc6 0xaec06d861103ee 0x254349867d084a 0xc6c05b802500ca)) (q (w 0x24a40a88667062a 0xfac350866d0d06 0x1e2c3c0878309ba 0xaa420681f1094a) (w 0x4f432087cd0b46 0x18b40b9861309f6 0x22b44308439059e 0xc9c0d680e90bc6)))))))) (q (q (q (q (q (q (w 0x1f9c24a848d04f6 0x77a04ac5e30252 0x5ce601893f0806 0x7cc0ef8b7d0de9) (w 0x5ca0fbc4d50a02 0x174a0b9c3150492 0x77c37a87851302 0x5cc26a850103e6)) (q (w 0xc542f188610c9e 0x125424684ff0916 0x6b404a86230c5a 0x1b342c582388493) (w 0x1d6437c82470c42 0x8e643081ad0a1e 0x218431684031b49 0x7cc0ef886884f7))) (q (q (w 0x193c13d823909aa 0xcac19885e310c2 0x123427f848b0492 0x254311862d092a) (w 0x4a43f34095835a 0x25604a81298bc6 0x3ae350824101d5 0x1be435082410a05)) (q (w 0x26419e81988493 0x3b204bc013012e 0x178c42740ed8362 0x1be44f480c68333) (w 0x1d640d984190136 0x187c2878c590f9a 0x31c0b681ee84ff 0x106404d80ad0306)))) (q (q (q (w 0x99462c87cd0366 0x100c3cc827f07d2 0x820b6c01307ba 0x1bc4416896b1252) (w 0x255c28180810316 0x3174366871503be 0x3a418a8495091a 0x5b20c5c1ad0636)) (q (w 0x6b4245818b038e 0x84416416d9146 0x19b449481510cce 0x17443c587810d42) (w 0x3a418d83490d96 0x7be194832d035a 0x13ec32085a3060e 0x228c0b68327065a))) (q (q (w 0x2f3424685e3115a 0x3ec3f3416d8332 0x2540b685e3115a 0xc540fb817281f7) (w 0x5ca0b6c495091a 0x1254246818b09aa 0x228c427832f035a 0x3b20cccbcd0bc6)) (q (w 0x1354353408b8116 0xc6c18a817302da 0x5b61978495091a 0x5b20fbccc118b9) (w 0x2ec643416d9146 0x71c00682090f32 0x1f9c0b681af0f9a 0x3ec0cc85e3109e))))) (q (q (q (q (w 0x23f204ac095179a 0x2ee207dc0950aca 0x157c0fa827711a6 0xe1c3f380e909f6) (w 0x158c07d889d0036 0x183c2bf416d812a 0x1a4c12f842501b6 0x9405b85cf00ca)) (q (w 0x194c340878502a2 0x1bcc37a896b1252 0x281c1f580810de2 0x1f342d1827f0552) (w 0x71c09e86710f32 0xc541ee840309f6 0x213c09480e903ee 0x1254309843902da))) (q (q (w 0x9643088a3012a 0x19b4333894b1059 0x4a607482b70d42 0x1cac36f8c090009) (w 0x1e2c2e785310a66 0xc6c1a486cb0252 0x22741c3855f03ea 0x7dc20188fd0aca)) (q (w 0x1f9c32080e90b46 0xadc19481a109f6 0x218445185630c26 0xed41f64005864e) (w 0x1442784fb027e 0x173a002c095004a 0x62c29984030b5e 0x1e143f38895129a)))) (q (q (q (w 0x1bd400d85eb12d6 0x3ec1a8889d0de2 0x21844518095065a 0x2272002c0050536) (w 0x961cc856502fe 0x254002884f0ac6 0x255c42c8018800b 0xcbc24a848d1982)) (q (w 0x300200cc3150636 0xd4449f86f50a02 0x162c00c829b0b5a 0x228c245832f0c42) (w 0x26042e7401990c2 0x77c37a85ad0f0a 0x135428081f303ee 0x12342458173062a))) (q (q (w 0x9442740fb892a 0x14456864f0032 0x1604a856309fe 0x11840e3800d0425) (w 0x1f343f383550096 0x140d781ad18b2 0x178c00980950ac6 0x2d3c00a40058d2a)) (q (w 0x1a5200cc013124a 0x178c00287ff0932 0x2142012c5b1000b 0x100c0fb404b84b6) (w 0x6204ac32d03de 0x4443e781451692 0x229c04a88d704ca 0x15940e5401990ca)))))) (q (q (w 0xc6c18a82690032 0x16d463a85610112 0x117c05f886515fa 0x123424a804b115e) (w 0x2c44f85e710ee 0x1fa404880ec8033 0x179c02f8019095e 0x22c3f4401988be)) (q (w 0x6bc0d687cf095e 0x8dc1ac408988be 0x29c30187e9020a 0x22400c86230c9a) (w 0x229c44f80bf08be 0x17c18f887710ca 0x2c00284ff0bce 0x5804a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,77077212075463598836686900),(2,968327252440162344),(3,12281348129),(5,2040039),(6,14430101657),(7,100615851245715),(8,136349912072225),(9,163),(10,14631420108),(11,9408875425915441774749),(13,1148544913002143784),(15,11806353086577759346713),(16,102770058244427991996243973),(17,14227914836),(19,8322211925),(22,140202162692279),(23,5172529493951018193276290615877684),(24,1612345298024521769),(25,16711950389),(26,16979255381),(27,4685927911616743645239),(28,1531277205459083332),(29,1751958533391704108),(30,59243416400315122732539956),(33,8560329705424642769032),(34,15237402456538739040278),(35,1720444883556614195),(36,1013430876934627488),(37,76171514082613542802341928),(38,17614360242809067532637432951517421589),(39,140202833797277),(40,968375087236645017),(41,3579082704007037354001),(42,8302007728896579109000),(43,8191210140627507470471),(44,4612172460519565484064),(45,9445849982156366151837),(46,1148541614467260563),(47,1135023664799686749),(48,127008694296791),(55,224858517356590),(57,77077212084470798561214609),(58,1040449721154461736),(60,84122774085672),(62,9799016488),(63,77077138351540448231850129),(64,3578947599866506952724),(65,108210888704659154067439694),(66,84121834528808),(71,9731907624),(72,10268778536),(73,794795288064223734269674356761),(75,77077212075463599038013581),(78,136901614051368),(79,8707854109071897763973),(80,63140865368411049205159431708470730758),(81,572013784303329321),(82,1216014784571498502),(83,9445854489604351270952),(86,7674624743720103247912),(87,14362550358),(88,31433842382079911780335633),(89,2535563673064448460006931931799569),(90,77075441197039722376364072),(93,112710479126663),(94,767554863178799545422083964932),(95,16712015912),(97,7674633752568625463336),(100,572025879065829446),(101,12544200348019135275027),(102,972878685320454279),(103,10268893316),(104,1013411081496887348),(105,16644276349),(106,12987070831176964505625),(108,168797668150216573936684183444274720972806),(109,1387137824704372755),(110,16711123028),(112,84628386433217747979804692),(113,391859900516638745),(114,1855604551035363429),(115,15638257704),(117,71946615447462618317551560152347361284),(120,138552828133500),(121,1153061707776221399),(123,84122639949876),(124,68010047175511386971242548),(125,348491183138536176822949428262715376705568),(126,86321931657268),(127,3800484172986658922516),(128,84122639835188),(129,11843201538727830822919),(130,136901614297128),(131,77076068386338228367564852),(132,122060220833949),(133,117108525670452),(134,97318524297256),(135,31133566480215799031472153),(142,90718635196456),(143,140203236532439),(144,13134545706772720951337),(147,100615582834820),(150,101717106917416),(152,8377170021391663199715618162802791),(153,122060220342407),(155,127005338427432),(156,65287897924442826694885522),(160,15101288605),(163,123709353992340),(165,15200535969096148394006),(166,4103684244259266170727619689537613359508947013),(169,67102135271651103778979985),(170,257522056684620191652699734036),(171,127005875298344),(173,100616522227752),(178,136901613223976),(179,119860794851473),(180,172881721430971720867298098974414896177184),(184,16644751484),(185,21103644608692307258293835734066831392),(186,8194885793540530644027615652159513),(187,11601895931596966603559183452558492010490273931284),(188,140203236384913),(189,614083548195143309218762883125),(192,66498521056185268395212934),(194,77076658781230528057090100),(195,1139547610023682263),(196,1002834193910409017964586123268),(198,876646),(199,1616862093603823717),(200,999917328065044566),(201,139654889193525),(202,31435871731111196889497625),(203,267426484283608800524601991188),(205,140202162200662),(208,1148554254689992789),(209,1585320400315981849),(210,1022603762376758858507292041278),(222,139103322218702),(225,1148557009912258743),(226,8412152194057900466201),(227,139102919516317),(228,1396198906136027186),(229,138555176222820),(230,794822795148248887925853184062),(232,138555176222816),(234,574473698252265853157117050920),(237,495452590638014509),(238,2039860),(239,32039854985043497655418929),(240,77380661411837422215725213),(241,125354795573348),(242,1540278906820091926),(243,213),(244,572013781216305193),(245,9335065932723656384674),(246,9408875423715948732561),(248,1657385142991986705),(252,136353871487108),(257,17114603733),(261,968361891083747463),(262,1029998152983246860678685073440),(263,138555176960124),(264,13134550210374361849933),(266,65287897924442826694869126),(267,1148544910922014760),(268,1148544910317723688),(269,136903559970902),(270,122060220285060),(271,127006345191559),(272,314468205776475773916842106912),(273,68010268689595097966444701),(274,9408825854981244616849),(275,97317853192233),(276,1441252494461616176),(277,881444743768972747298807537673),(278,2576175536713918192893777844813890),(279,1753174),(280,136899398639640),(282,136904633712742),(283,2576128494085509550728836330987545),(284,191585055368468276401519795582857459931408718990057497),(285,628943061603883831368224251945),(286,9298127388233025159222),(287,1013431426018943109),(288,1002816060207582233216747094020),(289,8412278300897062494233),(290,12986944724889436946449),(291,14906410433264178602016),(292,589386673745613768955150925868221855744004),(294,1657393389731881001),(295,1711437685778587740),(296,1044962114592628775),(297,102266259734690),(299,279245718563242001),(300,32040297760945562395926534),(302,138555175993397),(305,16710893621),(307,32946955232168386186657838),(308,33551491928950896100589612),(310,1148513574035144861),(311,735367516901874501899172282409),(312,136903896260761),(314,4685968447862754172966),(315,122060220710935),(317,614047579257453037730323144750),(318,972891877848703045),(321,136349710737540),(322,37783433354946641343520793),(323,123709890871453),(324,4612235513112969232461),(326,3579078225696647258134),(330,2072628),(331,6612380004436461027237247475892230),(332,15101280465),(334,10920940921525658525704),(335,33249260523574189116170278),(337,32644797613767974040444964),(339,1876020),(343,97318457409577),(344,80274080735366),(348,8302034753247485034656),(352,9297843628468399939605),(353,101166076821556),(354,720662261908209716),(357,59243748473242993550229637),(358,101717107744820),(363,118208037281844),(365,4058770141607484588068),(366,8322187316),(375,7969822190145161437236),(382,104465886814260),(384,86321663098932),(386,2576175536713918192893777442152514),(388,170428262178854),(389,9445746397716005208280),(390,21103644623548494534804106843036917785),(391,567611759361752436411184634296069907660844),(393,53332488470545),(395,222108462727197),(409,14056914439506230026281),(410,257506036793989630105254789128),(411,38085074311363111413989420),(412,945894396844847822922446594131),(413,15503909017),(414,140200551743650),(415,1010270297069634516180458315824),(416,1013430877068910752),(419,69288544843963920460349686803719372844),(421,1441221703438114833),(422,17114456239),(423,4686022490508392906822),(429,38387896273773801046147134),(430,14942245541958624911366),(434,100615448477828),(436,828750302635262087),(437,1139536613564719249),(438,170158797820731854187705256459707433205804),(439,123624471543818437576171552),(456,932333093527847048),(458,250091696365813768841123405844),(460,16980574308),(464,7637731257222756966536),(474,127008492937366),(482,8412417914134711410709),(483,1711436586065436741),(492,8458398706495535807934369781587988),(503,7637672708777528328325),(508,886422498856947903115492647010),(545,124830151204843860328374297),(564,3813849425608848524208861178863111227425628182),(572,136904499298388),(573,2072663),(574,1531276106215890964),(578,4685959440113609506864),(600,29319845686869884097708052),(610,1148544913472348350),(622,311992929939422362203222278210),(623,1139537164662710374),(624,1139547610023649437),(633,123709823836305),(641,14906410421716353720352),(643,11806353090425982754833),(657,139104865665236),(660,8412404431376664789092),(662,84628386433217748785111057),(672,13134568224770857705508),(676,1819512527802261548),(688,9798992004),(705,7674566190327542120583),(707,138554371768492),(728,16913465397),(730,140202229817479),(734,1010265461440143036156815343645),(735,123709488226454),(739,6490633543660572011995913401925661),(740,14647106643980540108804),(762,932341890627543176),(774,31133566403653505653219348),(780,8681133780854952417782216540815389),(781,3837107434709196111889),(790,107),(801,140204444491991),(809,3449113),(810,26297272838392927807021076),(811,1769950938648330244),(813,16644276277),(815,1823994134176776196),(816,3318039),(819,10330559516384881221654),(822,3547445),(828,3318025),(831,3318031),(833,3547409),(835,1769972931565568044),(837,140203236507823),(842,2072660),(847,3514649),(848,3547417),(849,8276094660117651752210928838918176),(854,136349710696585),(861,11474338740137988890665),(865,2287643989510319243286),(866,3547433),(868,1603350193733673028),(869,1783483730447679532),(870,14942340130748496445506),(871,1819512527466643500),(872,1842030525603495980),(883,3547447),(892,3547457),(895,927853683961716870),(896,1144041864204501158),(899,2555846082668395386435645477584962),(901,3318087),(907,13023815693936053395461),(909,74961518311336082767323284),(911,140202431127709),(915,3837386685925652897799),(917,15384967400829044949012),(919,314474552821487180410968883246),(922,139104864772137),(929,29319919527919614859599897),(930,1010196854899879905402200621122),(938,3514721),(941,589389830844650403275100561430997838856217),(950,3449191),(956,8302034751047588905117),(962,3481969),(972,136354073264332),(974,14647097636781151133702),(976,4686035996358532849689),(977,4686036001307275018281),(980,3416445),(986,38387453524886736060530736),(990,8191340761509778399374),(1030,7969714102104837243013),(1039,2150190453584585897409895756611588),(1046,14647012062339038109700),(1068,15053020599039849799746),(1071,8782540868951955669640180626825224),(1073,136349240836228),(1079,936836693155217543),(1106,257506036793989633953746829320),(1117,38388006895683750760792096),(1119,1878069770868924493),(1123,3416421),(1127,3383639),(1128,3383607),(1130,18740379584583234373206036),(1135,1265563178176782358),(1136,1013430327178879126),(1137,454893802491338793),(1139,21104030009140724628202379155176013868),(1144,3383679),(1149,10330559503190271901704),(1150,2072676),(1159,14563876960),(1160,14563409944),(1166,101715093651496),(1167,202317321011248),(1170,981902929958592674),(1171,140200082071702),(1172,3416405),(1177,2892097),(1183,4685968442362444513312),(1191,945882303675396962261567692846),(1195,262470492037476332793191841836),(1197,968383332164452484),(1202,140202229817497),(1203,1044953874564694152),(1205,3416373),(1211,14563876950),(1213,257522057164249056065618214932),(1222,38388006954236044078727216),(1228,37783433336941040001228877),(1230,27808430166941764950343700),(1237,140204444410009),(1240,1531292598890307652),(1244,3449129),(1245,9445881505701738938530),(1248,1441221703438303264),(1251,62871706505693199774892168),(1272,4685909893919564873760),(1273,120411020517526),(1274,1585320401456799761),(1280,1531274456545517588),(1282,9408839379524223475862),(1284,2535563671855448907461402672087084),(1287,32644834489262066062721056),(1289,1333121018595975206),(1299,1265558230038773780),(1302,8191210140627708854419),(1305,10330424401798990340103),(1308,486445940870971409),(1312,16711843924),(1317,86321730322579),(1318,7674638264415596716168),(1320,3579082725449997352992),(1328,1720444885033271351),(1335,1585320401322582033),(1339,1396163717401862163),(1340,1396149973036507155),(1343,33249445004553216239992870),(1344,136354743525417),(1350,127005942538415),(1359,9150521906049991196817),(1362,13208364209916567396390),(1367,1071978770998018193),(1369,1720444885033402430),(1371,138550680191030),(1372,138553901416550),(1377,314466089898014508338383159316),(1381,108202698242202934377373737),(1382,136354408882380),(1385,108208011408953200889102437),(1391,1585320400853245984),(1393,12987070831176964505632),(1403,10330559504839539302405),(1404,10330559509787811454981),(1406,1135029716073300092),(1412,89464348029139843910148101),(1415,257506036793989633953746812936),(1432,122408425186410819356295234),(1437,12987070831176427241489),(1448,70126110225840184721735812),(1463,13208337187768711651407),(1465,12544240884268098854917),(1471,15101255833),(1478,7969822190145161560199),(1497,4612122917624860639254),(1498,12617964804669589348377),(1505,140203303690447),(1506,17114521753),(1507,13134550210372281212969),(1510,67),(1516,1720444884832075831),(1526,1396185707164614678),(1530,15101255815),(1531,1261023840260243476),(1535,1657385142991847465),(1544,68010047175511386971357332),(1548,255044968012293734397450125334),(1549,309514329408786528776199782420),(1554,38388006945224996063715360),(1559,15237433991081979469849),(1567,1116994424628510761),(1580,136348636086288),(1585,28412966877236173258014740),(1589,1396163716931960851),(1594,122060287959187),(1595,123709555400851),(1600,2576128491667288936085707345477676),(1601,140204712927415),(1606,19948751844240868136501252),(1611,28412966877248818111520788),(1614,11363649242107862130708),(1623,1720444885033345086),(1624,4686036001307274756144),(1629,10773132750418941878293),(1632,224857241853998),(1634,2150190453584401461496005454520324),(1636,1441205211233648665),(1637,1711436585126027349),(1650,56494056015493839418056447216622551044),(1655,1711436585126060123),(1663,14647034586384019038212),(1664,9445746397716004733073),(1668,1819524075560099884),(1682,1657381843852976176),(1693,1468229559991721990),(1703,402911936794673563889425295793762731180036),(1706,140754603008175),(1718,855785096552431751),(1730,6715299436706505596949),(1745,88520953921552),(1751,10330320810210796642311),(1753,105015642783906),(1762,981897979001675909),(1777,136351724003460),(1782,1015860),(1784,1116978479696093205)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751072 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x663dd876d07f1 0x9618f85ed1155 0x8e4195833104f5 0x122c456864f02e6) (w 0x22ac43088a309fe 0x125424681ad063e 0x13ec044c02510ea 0x6cc0a6408b8996)) (q (w 0x1cac3c28641038e 0x1f3434c869d064e 0x186c333808100c6 0x114c0eb8111161e) (w 0x3a40d6808911fa 0x21d41c384990ffe 0x122c18f88ab004a 0x22c00282a5113a))) (q (q (w 0x3ec31381688103 0x228c27f88ad0c9e 0x226280849510c2 0x1e2c08886a10ccd) (w 0x188c26e8d2508a6 0x10e404580810112 0x12340d688611146 0x9443a8387092a)) (q (w 0xa9444e831f1156 0xc7c4558735000a 0x7b43e64081800a 0x75c07f861b109e) (w 0x23f42b4854501d2 0xc7c45584990ffe 0x20443a830d115a 0x228c4308005004a)))) (q (q (q (w 0xc7c34a88aa8103 0x20419d87e68113 0x82c10a408b913a 0xc543628d4e812b) (w 0x3b609087670636 0x4bc09c800f02f5 0x12643ff80d70362 0x2043f384610112)) (q (w 0x1dac569844e81f7 0x22b4327839907b2 0x118407d81a1025e 0x1427f848b0ad2) (w 0x2043f3831f1156 0x8d2040c08b0112 0x204044c00b063e 0x76c40f829e8117))) (q (q (w 0x3ee2d282a5062a 0x376040831f01b9 0x6c40978c750271 0x4a623180d715fa) (w 0xb0409480fb0395 0x2f3407780df114e 0x1e0448f80ec8253 0x3bc06f8121118e)) (q (w 0x15a41528bcd085a 0x3b62f1812881bf 0x3b406f85e50789 0x3b60f687ce81bf) (w 0x22bc0eb85690c36 0x8f2077c0ff10a2 0x214407787e905ee 0x178c06f80ff0016))))) (q (q (q (q (w 0x3272077c5e30396 0x1dfc33688f1129e 0x21643da8bff0f16 0x25ea07fc2a51662) (w 0x1ba407f835706a6 0x7ec36786d10d0e 0x149c18a81db053e 0xa942d2856903ae)) (q (w 0x37c31681cb01ff 0x3bc2f1848d092a 0x37c2f1805e81bf 0xc7c00280dd0856) (w 0x552002c08b0102 0x159c0eb860d0bbe 0x206002826280bf 0x192422d84e90615))) (q (q (w 0x79c43a408b830e 0x6d40e382b881bb 0x6d41a040df89d2 0x204446848b0282) (w 0x16040865b000a 0x180a040c5a506b5 0x239a077c45f017e 0x132c1da41298b5a)) (q (w 0x2354561889d0222 0x228c002832f046e 0x4f607481ad10c2 0x1d6438b811701d5) (w 0xc4c2068a6f0962 0x94a075c0e9035a 0x281420080ad0186 0x1c5c0fc8511012e)))) (q (q (q (w 0x4c0d984fb003a 0x1ccc08b82488187 0x1374211847d133a 0x2b7c28585110806) (w 0x9020a2c0e9035a 0x1a842818667022e 0x6b40a287590df2 0x26742118858828b)) (q (w 0x3304365882d0962 0x514194832d0636 0x6b443084390186 0x3ac3e688ad01d2) (w 0x3ac62c80051146 0x1ffc0128875027a 0x1f9c4518005063a 0x2cc428540c3911a))) (q (q (w 0x1bdc3ac824715be 0x29ba09ec69f0d42 0x32c03889290e9e 0x19e433081230006) (w 0x8467240038082 0x91c378896b1252 0x54433380410006 0xe07481ad027a)) (q (w 0x142c28884230e0d 0x24a43ac843115be 0x3392010c6990d42 0x1c63a787171252) (w 0x1f3420080ad02a5 0x18c0388a6f0a22 0x8433381510082 0x1421c813f09f6)))))) (q (q (q (q (q (w 0x3a442788611146 0x21d40018013115a 0x30c18e87ff004a 0x218445180050872) (w 0x10644687e7035a 0x25ac4948a011939 0x26414582ae80e3 0xffc1c8819d018a)) (q (w 0x2b3449280ab0826 0x2ae00981b30f32 0x2254540858b032d 0x30e260836b0c42) (w 0x30c055c1c70155 0x199c0a8811100c6 0x228c456864f027a 0x1f3418f88ab10c2))) (q (q (w 0xc743ff80e900a6 0x30e002888d035a 0x60c04f816b0439 0x225454081970b16) (w 0x2ac260841906d6 0x5440888063012e 0x13ec0d980210cce 0x1f3443088a30872)) (q (w 0xc743ff80e900a6 0x30c3118005035a 0x21d418f88ab0082 0x9644687e7004a) (w 0x52020c9f30029 0x18e22c85bf11c2 0x36ca04bc0131375 0x4c13640ab8026)))) (q (q (q (w 0x316009833c8187 0x7aa039c01300e5 0x4c03f40cb8026 0x4f6009895a80ff) (w 0x61205ac0130169 0x4c08341458026 0xbe009802e820f 0x52009c0130449)) (q (w 0x12f406f414d8282 0x196c01280df88b2 0x54e09780258b62 0x55621c84cb0321) (w 0x1694098877f03e1 0x3d409e844e8263 0x6c4097815f101a 0x9404880f588c2))) (q (q (w 0x3c431415f8cb6 0x14407a807b02b2 0x54c42781b1101a 0x196c456815f03d2) (w 0x22745e2802508c2 0xcec012400f804a 0xc7c447400f801e 0x6b41528176804b)) (q (w 0x7341a8407b81d2 0x2f34116884881eb 0x18b411b41538c5a 0x178c0074159979a) (w 0x5a618f889e82bf 0xc7c3f4815910ed 0x97400581690326 0x566007815f0bce))))) (q (q (q (q (w 0x214c42380031089 0x3bc0828bcd0fae 0x18b40af85e70c9a 0x14007843902b2) (w 0x3232001c00f0066 0x158408b8113003a 0x16d463a866702a2 0xb040758afd0042)) (q (w 0x188c21c88a710ee 0x178c18f81ad179a 0x190c01285e708be 0xc7c3f4401d8bc6) (w 0xc00285e3003a 0x188c025401d801e 0xc00e831f0bc6 0x33141ca4003801e))) (q (q (w 0x16441b18aa50672 0x65c02f876b0f72 0x18b45e6884500e2 0x150200ec5a50ad2) (w 0x231c3c28267067e 0x1bd426a84cf1982 0x238c11083150de2 0x6b466481d70ad6)) (q (w 0x7a444d87e31126 0x961978bcd054a 0x1644509830904dd 0x226411d86bb03fe) (w 0x9402fc8a10097 0x7a40198888804b 0x179402f80250016 0x361400e40258016)))) (q (q (q (w 0x179442485e7108a 0x7622f800b1096 0x1be43aa836f0d45 0x18941fc87730ee2) (w 0x15a45e6807a8067 0x182c019405f8b4a 0x3d419385a50baa 0x1c2019c2a50ad2)) (q (w 0x8342f3887101d2 0x2c3f18893035a 0x64314407b8c5a 0x4fc49f8033064e) (w 0x1b3c2f388551662 0x76c14f858f03f6 0x75c293831505b6 0x117c0d6805f08f2))) (q (q (w 0x6615285a50ad2 0x3fc1d6860b052d 0x1c24019c79d1662 0x1a1c36586cf0fb6) (w 0x163c0fd82010bce 0xc5416d81db053e 0x645e687e103ae 0xa942f2807b0b4a)) (q (w 0x9400e84390c5a 0x660078003000a 0x332450981fb066d 0xc6c18a86f10d7e) (w 0x179c43c80e900e2 0x228415285e51132 0x2c00280190fd6 0x3c00180250c5a))))))) (q (q (q (q (q (q (w 0x137c18e87fc8033 0x13843fd401d9112 0x17e0078887063a 0x1e040418b6f17fd) (w 0x149c2d285690ed6 0x1ac091833480f7 0x2f1c09080fb0052 0x1ec4b588c701b6)) (q (w 0x80434386910e12 0xc540ed829f03f6 0x15a42d2805f03ae 0x94316800b003a) (w 0x642f282a50872 0x3c12e800f0006 0x1c403d401d8032 0x1a1c36587090f3a))) (q (q (w 0x76c14f81fb0402 0x1f6c2f287e1062a 0x2f343f185a503ce 0x2c00282a5003a) (w 0x10e400780030c5a 0x4fc065844a803b 0x74422f84e90116 0x744488853063e)) (q (w 0xc00780250032 0x225c08788768033 0x200200ec851113e 0x3a418e805301da) (w 0x90c00e402590ee 0x2c21c85e30bce 0xa60e1801d8bca 0xb401482430049)))) (q (q (q (w 0x2c21c85e5003a 0xc00c823104c6 0x1932001c00f000a 0x2742f180ef16fe) (w 0x3a00cc45f12ca 0x7a4025401d8bca 0x29043878032804b 0x17b436886cf0d96)) (q (w 0xa7c42881fb0402 0x16940a981db062a 0xa945e688531092 0x2c01284390c5a) (w 0x4c46d14025877e 0xc740d8812f1006 0x5401282f700a2 0x15a422f800d04e2))) (q (q (w 0x7413180190112 0x26ac002800f0006 0xd3a001c00f0006 0x16302837909b2) (w 0x5c2007c47b1155 0x25a00cc31f0006 0x1344345895704aa 0x6ac6d7401d8996)) (q (w 0xa6073889c804b 0x282436585c903c9 0x9c210832d0652 0xce143871a805b) (w 0xc00c85e3041d 0x11c405f80a68007 0x12e05787dc8033 0x249a00cc6490031))))) (q (q (q (q (w 0xc7c001405186ca 0x249c09d80508007 0x10c63b807c80a3 0x39c22c80610532) (w 0x14e20c81668087 0x5202fc10d1499 0x1d12030cbc30e3e 0x13a4084406b8936)) (q (w 0x51c024814c80e3 0x1260da84b708ca 0x18e09f877900c5 0x10203dca2d0ac1) (w 0x259c230812f001a 0xc153400d870e 0x1f600182948083 0x12c434f849d0c31))) (q (q (w 0x20e0d6811b01c2 0x752044c00303b9 0x5d2045c561010a 0x28cc12083190646) (w 0x1d6438b86f90d42 0x2b7c0ef4097835a 0x29e013821a813b 0x30a03bc0770561)) (q (w 0x2641c28aaf0502 0x1dc05d8583002a 0x2be00181b30002 0xb1205dc0030585) (w 0xc08540bf8006 0x36e00180f68197 0x37b2070c0030201 0xc16b40e98006)))) (q (q (q (w 0x3b600182dc81d7 0xbba077c0030389 0xc17e40f78006 0xf6001803c81f7) (w 0x3f207fc0030599 0xc00040fd8006 0x40600183008003 0x2472082c00302c9)) (q (w 0xc08e41098006 0x1e00180068217 0x3e2087c0030259 0xc05a40f98006) (w 0x34600180d0816b 0x512089c0031975 0xc08341178006 0xe001802e820f))) (q (q (w 0x33c2b080db02c1 0x2672017c0cd01ee 0x336102804d1412 0x692067c0891119) (w 0x3de19788d10392 0x13cc0dd85f50379 0x270462c87cd0522 0x50c06f80110696)) (q (w 0x4860e888aa823b 0x1f9c084809101a1 0x3c4053852281a3 0x197c0348148814f) (w 0x29e419186cf009a 0x81410388d10ca6 0xd4436186ef0de6 0x1a60d483190552)))))) (q (q (q (q (q (w 0x13406683790ca9 0x13608d8421004e 0xd740ca836d1339 0x1c9c1918549009a) (w 0xcb408d8421004e 0x88a026c1a90652 0x15840da8141022e 0x2fd4273845918ea)) (q (w 0x3ac07e8094819b 0x29204ac461025e 0x19605c80b700ca 0x67c0d380950ffd) (w 0x2d4407a8028812b 0x3843e6813d0552 0xbc0b181b701b6 0x4bc23081090122))) (q (q (w 0xe1c0aa40298082 0xa40518221113a 0x25419788950856 0xa6020888d0fce) (w 0x1594048800d1139 0x118401485631502 0x1043f38895109e 0x125c074400d81ba)) (q (w 0x25603e88aa8053 0x2741a840a59176 0x1ec418c86f90eaa 0x254197824f0f66) (w 0x2f3401480a509aa 0x6b44f888951146 0x104427832f111a 0x58a006c0dd001a)))) (q (q (q (w 0x3f452589770d5a 0xa63f3813501fe 0xa43ff832501d1 0x227418288aa8053) (w 0x4fc174815700fa 0x223401480ef021e 0x343168861112a 0x224440804101ba)) (q (w 0x16940ff8274801b 0x1f602088948053 0x276087815b1ad9 0x296006802701d9) (w 0xde43a803700f9 0x21d442780071849 0x79c01b807d0b1a 0x22400684d3014a))) (q (q (w 0x32c024400d819e 0x12607e8c10806f 0x6d4274845900c5 0x1f9c488802e80c7) (w 0x42400684ff0372 0x94455940a58fce 0x2344478804505b2 0xb9c0858de2816f)) (q (w 0x27604e81010176 0x2be205cc8df029d 0xd7432f8363144e 0x32e2108119022a) (w 0x2e4631806706b9 0x1ffc0df805a80cf 0x188c309864b001a 0x1f9c074804b064a))))) (q (q (q (q (w 0x212401488928097 0x22402540b98082 0x33e02081e28097 0x13fc090811d0095) (w 0x11c07b40db801a 0xcbc06d86ef11e2 0x2272023c00d08b2 0x3402380438086)) (q (w 0x15940214047909e 0x10444a800d008e 0x270406f80108087 0x11e1528143001a) (w 0x2f4361822b17d9 0x1ffc008811111f6 0x2c2427480df0896 0x234446389b90ca6))) (q (q (w 0x11c37786f10de6 0x11640f3838710ea 0x228c44a8143001a 0xa444e82a5065e) (w 0x10c020884f1502 0x12c00684ff0242 0x34c0e0805a8087 0x188c309864b001a)) (q (w 0x4a2023c34b0f9a 0x2acc191824f0632 0x1bbc37888f10f52 0x1c443a804700b7) (w 0x228c427832f01a6 0x345e68043112a 0x1ffa021c0410096 0x34023c32500c6)))) (q (q (q (w 0x8a021c04301d2 0x10a014c8450052 0x2e2021c22f0112 0x225400588930ad2) (w 0x4243f3404b8082 0xac32b4063820a 0x29dc364853b0e46 0x266437388c7081e)) (q (w 0x2043e087b90552 0x13fc1978bd91962 0x142c68605001a 0x3241bd85270b4a) (w 0x1cba015c5650086 0x1e8c1998031078e 0x1694293818f090a 0x1ffa018c84d1096))) (q (q (w 0x643ed4037806e 0x13fc013812110ea 0x14a200cc043001a 0x3e40248b8d010a) (w 0x1f8423780fd037e 0x1c60208063001a 0x11bc07c80790091 0x1f8a03cc063001a)) (q (w 0x6403880790056 0x1e43eb40718016 0x2940f38bcd00e2 0x184c0158ab880e3) (w 0x33c55b800b0032 0x6430980a500e2 0x340200cc1e7179a 0x132c3e680b701ca)))))))) (q (q (q (q (q (q (q (w 0x1e841a580e7036a 0xac069805b113a 0x21d4090832f0236 0x228c42788950c96) (w 0x3427f86230a46 0x79c5e680430872 0x6604480410032 0x1ee453082891901)) (q (w 0xc8c2d685ab061e 0x213c197898d0057 0x18142108bcd1146 0xa401382a50632) (w 0x12c02181e70ad6 0x2f3401840718032 0x9c2c68605054a 0x10c0f3856b0052))) (q (q (w 0x1c400580190096 0x26340c6802a8063 0xc64018832f0146 0xa401384210c0a) (w 0x64152804b0ad6 0x665e6804303ce 0x5bc27180570f79 0xae12c80448053)) (q (w 0xd1a007c00f0085 0x32c412a87b90536 0x27419380ab195e 0x159406882850ffe) (w 0x2184451800d000a 0x2254007858d0c0a 0x21d42108019021e 0x16020804303ce)))) (q (q (q (w 0x55c0738a8d0e01 0x43c3118005113a 0xc9400740058032 0xd42006c00d006e) (w 0x225443088a300b6 0x1c0068875001e 0x10400282a50032 0x19c144872e8063)) (q (w 0x342407d87e70196 0xc8c01883270662 0x21844518019000e 0x1444a800f0c0a) (w 0x10c00688750842 0x30a002c0890082 0x33ba006c0ad021a 0x24a426e89b10a62))) (q (q (w 0x3e00288bf0f52 0x3a00cc32d0a0d 0x1d6428580d5080a 0x62441680250d42) (w 0x1b3c24b892916e6 0x6b418c80190d96 0x20b4012400f8646 0x3c34c8af70482)) (q (w 0xc6400c86cf0d96 0x2a7a007c1ad0646 0x22b4075800d801a 0x1f3462c8053000a) (w 0x16343288a3901e6 0x184c27f84970aca 0x79c43a8881115a 0x142a2807d01d2))))) (q (q (q (q (w 0x94027888c804b 0x34c0028881115a 0x371401e402581d2 0x22c1cb834d002e) (w 0xd1414181250216 0x2d41b4802f02ba 0x18c45680fd0362 0x34c00287e70122)) (q (w 0x306200bc54501d2 0x14fa017c4d1080a 0x231c08980650796 0x1d643a784b10d06) (w 0x1aac2ca8b3b0816 0xec4ab806b0cfe 0xc8c1a4806f0a92 0xbc018c32d035a))) (q (q (w 0x6b408d85270166 0x2b402f80c2805f 0x1f3462c81b300a6 0x2ecc18c871f005e) (w 0x2f34101888d035a 0x22b445180e900fa 0x9442780170236 0xbe07480d3000a)) (q (w 0x2ecc29380310165 0x13440d6811b0632 0xc621084970e86 0x4c00080530019) (w 0xc43e68c590366 0x306c3a180d70996 0x228c5e681ad092e 0x1ffc210811b115a)))) (q (q (q (w 0x94017887501c6 0x5c03e80e9109e 0x1340344031800a 0x1074000800c806f) (w 0x22b427787cd18b2 0xdc006c005036a 0x1ffc018888d0aca 0x2f34017887501c6)) (q (w 0x46c451807d01d2 0x5e012884f002e 0x142017c1010175 0x1400b88ad021e) (w 0x1ffc19280268063 0xc4004810b005e 0x5c0f38875021e 0x2b40614009804a))) (q (q (w 0x5e04780530432 0x2204004801b1139 0x6e00287e7115a 0x9656f88bf0e9d) (w 0x125c2c6800f1471 0x1d40808012801f 0x24cc007402f802e 0x125c01787cd14de)) (q (w 0x22544518bcd01d2 0x2204456889d109e 0x6c0f380090046 0x2232007c041000a) (w 0x2274456800f023e 0x3e00288810012 0x8427d827717ed 0x8c4468df10932)))))) (q (q (q (q (q (w 0x2f341c385ed023e 0x22b4004889d1146 0x3c00887ff1102 0x22ac002801b0286) (w 0x34a007c00f01a6 0x148c3288d55016a 0x1f9c0f38023014e 0x10e44568009113a)) (q (w 0x46002800f09fe 0x744fa84430e99 0x2cc1968061077e 0x22ac32883191766) (w 0x46c27f88ad1146 0x1f342f68005035a 0x44456871f002e 0x39c5e6884f001e))) (q (q (w 0x5e0028009113a 0x52a00dc3251155 0x11a2010c11b185e 0x1d3437386a1119e) (w 0x362017c11b0eb2 0xc8436840318206 0xcb4194802f0b7a 0x20a010c1ad0042)) (q (w 0x140426885c70062 0x46c146849d0042 0xcb46174021835a 0x6b4285874d005e) (w 0x294414d802e8063 0xaa01bc1ad0a22 0x10242e386ef0206 0x6b408d828d006e)))) (q (q (q (w 0xc5a015c03109a2 0xcb401781a30d9a 0x8401884d10056 0x1ffc146801b0c26) (w 0x46c00488a3002e 0x213c0078011035a 0x24c00f4017979a 0x94191801d03be)) (q (w 0x2ecc3a184d10ca2 0x148c21084970632 0x6b400b8023014e 0x2f3427f80110236) (w 0x227445688951146 0x213c00784390012 0x2232008c041000a 0x28200bc01101a2))) (q (q (w 0x1143d488bf03ca 0x1bc408188cf185e 0x46c21083510dde 0x22b401980c28037) (w 0x156a00ec005036a 0x34ea00fc5b9026e 0x325c32a803f0e16 0x95406b81010a92)) (q (w 0x2f0c00f80c3003a 0x39c00682a90036 0x38c3ff889d1146 0x29c2c6884f002e) (w 0x10e400481e70046 0x22344568895001e 0x6e02080050022 0x223400d81a90019))))) (q (q (q (q (w 0x5c07187ff0022 0x240f38023109e 0x85c44e400d801e 0x24006810f115a) (w 0x255a004c089000a 0x2cec00c8323048a 0x46c0d68bb30632 0x1a843ac869f0dee)) (q (w 0x3e0448874801b 0x24077800d0a59 0x2c449400d8082 0x24540856b0ad2) (w 0x79c007400b8082 0x9e41398a7e801f 0x3bc4464011866e 0x22b200bc0090082))) (q (q (w 0x66c3f34019800a 0x5e00b80191102 0xc0f083a10029 0xa8c53f81cf0b46) (w 0x23444a852703fe 0x2407e801300a6 0x89c060401b8082 0x54001809b018e)) (q (w 0x14c00d889d02f2 0x368c07e808d0026 0xc9451c87ff0f9a 0x225432882a50b1a) (w 0x5c0138497006a 0x643f3884f111a 0x2c020800f0012 0x2ed403b827c8007)))) (q (q (q (w 0x1ccc39f816b0072 0x2b8c3ad80730802 0xc6426580d70f9a 0x306c006809708e6) (w 0x6b408d80d30e86 0x108424b80030286 0x228c00b8439004e 0x64427888d10c2)) (q (w 0xe0f38009001e 0xe4416583d50dfd 0x15840be807f04c2 0x2fc0808a9f00ee) (w 0x9ac061809910de 0x216406981b300de 0x16450787cd0802 0x2c152858d1472))) (q (q (w 0x1c44a88611146 0x5c01384970006 0x3c0048019111a 0x38402a40038082) (w 0x17409986ad0ac2 0x1ffa003c45909ce 0x1c61f8325019a 0x2400c8003012a)) (q (w 0xa74134824c800f 0x1e1410883191996 0x1bd446387a91372 0x163400586f10de6) (w 0x3600780090a4e 0x1c64180470241 0x1e00c800309fe 0x31ac1198cff1595))))))) (q (q (q (q (w 0x1b2c36f86bf0ed6 0xa8c0e981d9061e 0x7fc53f85a90b4e 0x24005858d0a4e) (w 0x241528319001e 0x6e11f8180802f 0x3f40dc8a4b0271 0x13bc262801a803f)) (q (w 0x4ac14181070037 0x227407e8779003e 0x2254430884f002e 0x1040dc84ef1146) (w 0x29c27f890f01a6 0x7e0f3800f1102 0x7642a4802d0311 0xc8c0fe87330e7e))) (q (q (w 0x95c058885f114a 0x3c08d81a900da 0x271c00a40218012 0x6d400e80130152) (w 0xa404c80c48027 0x4c08080af0b06 0x40bc8077153e 0x6d401087cd083a)) (q (w 0x1f9c07187ff09de 0xa9400b889d003e 0x2184451884f0016 0x79c0538881112a) (w 0x560208009001e 0x3e40248087024d 0x5e27f890f01fe 0x3411483230021)))) (q (q (q (w 0xa9400582cf0a4e 0x24002806d0b1a 0x266f1807a800b 0x227410f81010036) (w 0x21844518319000a 0x6d41a184ef112a 0xc64002400b8082 0x27c1258586800b)) (q (w 0x87c0808009003a 0x105c25d8005113a 0x2254451800b0762 0x6d41a184ef10c2) (w 0xfbc00940058082 0x10741a181010012 0x6d4277800100ee 0x2401480ae8013))) (q (q (w 0x13bc20e8001153e 0x1f32000c1b50686 0x5c3f38001000a 0x79c00a8523014e) (w 0x1c05380d3001e 0x79c00780030032 0x112 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H3 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h32 h44 h56 h58 h59 h64 h79 h100 h120 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2751072 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3959,(R u1 Z3 1),(R u1 Z3 1)⟩,Z946,Z2011,Z3097⟩,⟨⟨Z179,(R Z4130 u60 60),Z179,Z179⟩,(R u85 Z1159 85),(R u37 Z2296 37),Z3395⟩,⟨Z499,(R Z1441 u96 96),Z2437,Z3637⟩,⟨(R Z720 u94 94),(R u100 Z1796 100),(R u37 (R u21 Z2716 21) 37),Z3827⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4017,(R u1 Z38 1),(R u1 Z38 1)⟩,Z983,(R u57 Z2067 57),(R (R Z3208 u94 94) u125 125)⟩,⟨⟨Z293,Z4153,Z293,Z293⟩,(R u56 (R u32 Z1197 32) 56),Z2346,Z3439⟩,⟨(R Z533 u15 15),(R u32 (R u30 Z1514 30) 32),Z2485,Z3689⟩,⟨(R u32 Z789 32),(R u100 Z1867 100),(R Z2802 u120 120),Z3870⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4049,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1039,(R (R Z2194 u44 44) u59 59),(R (R Z3263 u123 123) u125 125)⟩,⟨Z401,Z1288,Z2375,Z3510⟩,⟨Z562,Z1597,(R Z2567 u58 58),Z3746⟩,⟨Z818,(R u37 Z1906 37),(R Z2856 u120 120),Z3886⟩⟩,⟨⟨⟨Z139,(R Z4097 u60 60),Z139,Z139⟩,(R u85 Z1103 85),(R u100 Z2258 100),Z3326⟩,⟨Z470,Z1384,Z2411,Z3575⟩,⟨Z614,Z1729,(R (R Z2646 u113 113) u123 123),Z3778⟩,⟨Z904,(R u37 Z1960 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3984,(R u65 Z19 65),(R u65 Z19 65)⟩,Z957,(R u56 Z2025 56),(R u57 Z3112 57)⟩,⟨⟨(R u100 Z183 100),Z4134,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1169 85),(R (R Z2325 u105 105) u125 125),Z3410⟩,⟨Z503,(R u30 (R u21 Z1449 21) 30),(R (R Z2456 u44 44) u64 64),Z3644⟩,⟨(R u79 Z756 79),(R u100 Z1800 100),(R u101 (R u85 Z2742 85) 101),Z3831⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4034,(R u1 Z44 1),(R u1 Z44 1)⟩,Z990,(R u57 Z2080 57),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u79 Z334 79),Z4159,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u56 (R u32 Z1202 32) 56),Z2356,Z3449⟩,⟨Z542,(R u32 Z1554 32),Z2511,Z3707⟩,⟨(R u32 Z794 32),(R u37 Z1873 37),(R u56 Z2813 56),Z3874⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4057,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 (R Z1059 u5 5) 21),(R (R Z2217 u105 105) u123 123),Z3302⟩,⟨(R u1 Z408 1),(R (R Z1312 u28 28) u58 58),Z2381,Z3519⟩,⟨(R Z586 u28 28),(R u32 (R u30 Z1608 30) 32),Z2606,Z3756⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1911 37),(R u56 Z2878 56),Z3905⟩⟩,⟨⟨⟨Z152,Z4102,Z152,Z152⟩,(R Z1128 u94 94),(R u100 Z2264 100),Z3333⟩,⟨Z475,(R (R Z1391 u89 89) u123 123),(R u79 Z2415 79),Z3608⟩,⟨(R (R Z642 u5 5) u15 15),(R u100 Z1749 100),(R u56 Z2654 56),Z3784⟩,⟨Z923,(R u37 Z1972 37),(R u122 (R u121 Z2976 121) 122),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4000,(R u65 Z25 65),(R u65 Z25 65)⟩,Z968,(R u100 Z2042 100),Z3129⟩,⟨⟨(R u100 Z187 100),Z4140,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1182,Z2333,Z3424⟩,⟨Z512,(R u85 Z1487 85),(R (R Z2461 u44 44) u64 64),Z3661⟩,⟨(R u79 Z765 79),(R u100 Z1849 100),(R u56 Z2766 56),Z3837⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4040,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1013 u28 28),(R (R Z2140 u44 44) u58 58),(R Z3237 u59 59)⟩,⟨(R Z349 u69 69),(R (R Z1232 u96 96) u120 120),Z2365,Z3495⟩,⟨Z546,(R u32 Z1562 32),Z2553,Z3713⟩,⟨(R u79 Z804 79),(R u101 Z1889 101),Z2823,Z3878⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4063,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1068 85),(R Z2221 u123 123),(R (R Z3316 u96 96) u120 120)⟩,⟨(R u65 Z437 65),Z1358,Z2387,Z3525⟩,⟨(R (R Z591 u28 28) u44 44),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R Z2618 u59 59),Z3760⟩,⟨Z894,(R u101 Z1932 101),(R (R u56 Z2884 56) u64 64),Z3918⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4117,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u21 Z1133 21),(R u100 Z2269 100),Z3341⟩,⟨Z480,Z1424,Z2420,Z3615⟩,⟨(R u79 Z657 79),(R u100 Z1753 100),(R u100 Z2681 100),Z3791⟩,⟨Z933,(R u101 Z1986 101),(R u122 (R u121 Z2981 121) 122),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4012 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,Z972,(R u100 Z2050 100),(R u30 Z3178 30)⟩,⟨⟨Z287,Z4147,Z287,Z287⟩,(R u32 Z1190 32),Z2342,Z3433⟩,⟨Z521,(R u32 (R u30 Z1504 30) 32),Z2481,Z3668⟩,⟨(R u79 Z773 79),(R u100 Z1861 100),Z2778,Z3865⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4044,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1024,Z2170,(R (R Z3258 u123 123) u125 125)⟩,⟨Z379,(R u57 Z1242 57),Z2369,Z3505⟩,⟨(R u79 Z551 79),(R u79 Z1591 79),(R Z2562 u58 58),Z3719⟩,⟨(R u79 Z810 79),(R u101 Z1895 101),Z2850,Z3882⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4084,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1080 21),(R u100 Z2254 100),Z3321⟩,⟨Z460,(R (R Z1366 u28 28) u59 59),Z2399,Z3569⟩,⟨Z605,(R u37 (R u1 Z1678 1) 37),(R (R Z2641 u113 113) u123 123),Z3764⟩,⟨Z899,(R u101 Z1941 101),(R u57 Z2925 57),Z3927⟩⟩,⟨⟨⟨Z175,Z4123,Z175,Z175⟩,(R u21 Z1144 21),(R u37 Z2284 37),Z3357⟩,⟨Z491,Z1434,(R u79 Z2426 79),Z3619⟩,⟨Z704,Z1782,(R u100 Z2689 100),Z3817⟩,⟨Z942,(R u101 Z1997 101),(R u122 Z3091 122),Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3960,(R u1 Z5 1),(R u1 Z5 1)⟩,Z953,(R u56 Z2019 56),(R Z3103 u123 123)⟩,⟨⟨(R u100 Z180 100),Z4131,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1166 85),(R u101 Z2304 101),Z3399⟩,⟨Z500,(R Z1442 u96 96),Z2439,Z3639⟩,⟨(R Z721 u94 94),(R u100 Z1797 100),(R u37 (R u21 Z2719 21) 37),Z3828⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4021,(R u1 Z39 1),(R u1 Z39 1)⟩,Z985,(R u57 Z2070 57),Z3211⟩,⟨⟨(R Z296 u69 69),(R Z4156 u60 60),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u32 Z1199 32),Z2348,Z3441⟩,⟨(R Z538 u15 15),(R u32 (R u30 Z1515 30) 32),Z2486,Z3690⟩,⟨Z790,(R u100 Z1868 100),Z2806,Z3871⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4052,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1040,(R (R Z2195 u44 44) u59 59),Z3291⟩,⟨Z403,(R u30 Z1293 30),Z2376,Z3512⟩,⟨Z565,(R u79 Z1598 79),(R Z2590 u113 113),Z3747⟩,⟨Z821,(R u37 Z1907 37),(R u56 Z2862 56),Z3896⟩⟩,⟨⟨⟨Z141,(R Z4098 u60 60),Z141,Z141⟩,(R u85 Z1105 85),Z2259,Z3327⟩,⟨Z472,(R Z1388 u89 89),(R u79 Z2412 79),Z3577⟩,⟨Z615,Z1732,Z2647,Z3780⟩,⟨Z906,(R u37 Z1961 37),(R u122 (R u121 Z2973 121) 122),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3986,(R u65 Z21 65),(R u65 Z21 65)⟩,Z959,Z2026,(R u57 Z3117 57)⟩,⟨⟨Z184,Z4136,Z184,Z184⟩,(R u85 Z1170 85),Z2329,Z3412⟩,⟨Z504,(R u30 (R u21 Z1452 21) 30),(R (R Z2458 u44 44) u64 64),Z3645⟩,⟨(R u79 Z761 79),(R u100 Z1801 100),Z2753,Z3832⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4036,(R u1 Z45 1),(R u1 Z45 1)⟩,Z992,Z2117,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u79 Z335 79),(R Z4165 u60 60),(R u79 Z335 79),(R u79 Z335 79)⟩,Z1214,Z2358,Z3488⟩,⟨(R u79 Z543 79),(R u32 Z1557 32),Z2541,Z3708⟩,⟨Z795,(R u37 Z1875 37),(R u56 Z2814 56),Z3875⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4058,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1060 85),(R Z2218 u105 105),(R (R Z3312 u96 96) u120 120)⟩,⟨(R u1 Z421 1),(R u122 Z1334 122),Z2382,Z3521⟩,⟨(R (R Z588 u28 28) u44 44),(R u32 (R u30 Z1609 30) 32),Z2613,Z3757⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1912 37),(R (R u56 Z2880 56) u64 64),Z3909⟩⟩,⟨⟨⟨Z155,Z4114,Z155,Z155⟩,Z1129,(R u100 Z2266 100),Z3337⟩,⟨Z477,(R (R Z1393 u89 89) u123 123),Z2416,Z3610⟩,⟨(R u79 Z645 79),(R u100 Z1750 100),(R u56 Z2660 56),Z3786⟩,⟨Z925,(R u37 Z1973 37),(R u122 (R u121 Z2977 121) 122),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4002,(R u65 Z26 65),(R u65 Z26 65)⟩,Z969,(R u100 Z2044 100),Z3158⟩,⟨⟨(R Z268 u5 5),Z4141,(R Z268 u5 5),(R Z268 u5 5)⟩,(R u32 Z1187 32),Z2335,Z3427⟩,⟨Z515,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2469,Z3663⟩,⟨(R u79 Z767 79),(R u100 Z1851 100),(R u56 Z2767 56),Z3841⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4041,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1014 u28 28),(R (R Z2141 u44 44) u58 58),Z3245⟩,⟨Z372,(R (R Z1233 u96 96) u120 120),Z2366,Z3496⟩,⟨Z547,Z1566,Z2554,Z3715⟩,⟨(R u79 Z805 79),(R u101 Z1890 101),Z2824,Z3879⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4064,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 (R Z1075 u69 69) 85),(R (R Z2222 u105 105) u123 123),Z3317⟩,⟨(R u65 Z443 65),(R (R Z1363 u28 28) u59 59),Z2388,Z3563⟩,⟨Z594,(R u37 (R u1 Z1666 1) 37),(R Z2619 u59 59),Z3761⟩,⟨Z896,(R u101 Z1933 101),(R (R u56 Z2885 56) u64 64),Z3921⟩⟩,⟨⟨⟨Z172,Z4119,Z172,Z172⟩,(R u21 Z1140 21),Z2272,Z3351⟩,⟨Z484,Z1428,(R u79 Z2421 79),Z3616⟩,⟨Z671,(R u100 Z1754 100),Z2682,Z3792⟩,⟨Z934,(R u101 Z1987 101),(R u122 (R u121 Z2982 121) 122),Z3948⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4013,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z979,Z2052,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z288,Z4148,Z288,Z288⟩,(R u56 (R u32 Z1191 32) 56),Z2343,Z3434⟩,⟨Z522,(R u32 (R u30 Z1511 30) 32),Z2482,Z3670⟩,⟨(R u79 Z774 79),(R u100 Z1862 100),Z2796,Z3866⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4045,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1036,Z2188,(R (R Z3259 u123 123) u125 125)⟩,⟨Z383,(R u57 Z1245 57),Z2370,Z3506⟩,⟨(R u79 Z555 79),Z1592,(R Z2563 u58 58),Z3721⟩,⟨(R u79 Z812 79),(R u101 Z1898 101),Z2852,Z3883⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4086,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u30 (R u21 Z1081 21) 30),Z2255,Z3322⟩,⟨Z462,(R Z1367 u59 59),(R Z2406 u15 15),Z3570⟩,⟨Z607,(R u101 (R u65 Z1692 65) 101),(R (R Z2642 u113 113) u123 123),Z3774⟩,⟨Z901,Z1957,(R u57 Z2926 57),Z3929⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4124,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u85 Z1156 85),(R u37 Z2285 37),Z3359⟩,⟨Z496,Z1435,(R u79 Z2427 79),Z3620⟩,⟨Z706,Z1785,(R u100 Z2693 100),Z3823⟩,⟨Z943,(R u101 Z1998 101),(R u122 Z3093 122),Z3953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3982,(R u1 Z9 1),(R u1 Z9 1)⟩,Z954,Z2020,(R u57 Z3106 57)⟩,⟨⟨Z181,Z4132,Z181,Z181⟩,(R u85 Z1167 85),(R u101 Z2311 101),Z3401⟩,⟨Z501,(R Z1445 u96 96),Z2444,Z3641⟩,⟨(R Z723 u94 94),(R u100 Z1798 100),(R u37 (R u21 Z2720 21) 37),Z3829⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4031 u60 60),(R u1 Z40 1),(R u1 Z40 1)⟩,Z988,(R u57 Z2074 57),Z3227⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R Z4157 u60 60),(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u56 (R u32 Z1200 32) 56),Z2353,Z3443⟩,⟨(R u79 Z539 79),(R u32 (R u30 Z1516 30) 32),Z2487,Z3694⟩,⟨(R u32 Z791 32),(R u100 Z1869 100),(R u56 Z2811 56),Z3872⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4054,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1041,(R Z2196 u59 59),Z3293⟩,⟨Z404,Z1296,Z2378,Z3515⟩,⟨Z570,(R u79 Z1599 79),Z2594,Z3749⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1908 37),(R u56 Z2863 56),Z3899⟩⟩,⟨⟨⟨Z146,Z4099,Z146,Z146⟩,(R u85 Z1108 85),(R u100 Z2260 100),Z3328⟩,⟨Z473,(R (R Z1389 u89 89) u123 123),Z2413,Z3578⟩,⟨Z616,(R Z1734 u36 36),(R u56 Z2648 56),Z3782⟩,⟨Z920,(R u37 Z1969 37),(R u122 (R u121 Z2974 121) 122),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3996,(R u65 Z22 65),(R u65 Z22 65)⟩,Z962,(R u56 Z2031 56),(R u57 Z3118 57)⟩,⟨⟨(R u100 Z185 100),(R Z4138 u60 60),(R u100 Z185 100),(R u100 Z185 100)⟩,(R u85 Z1171 85),Z2330,Z3415⟩,⟨Z509,(R u30 (R u21 Z1456 21) 30),(R Z2459 u64 64),Z3649⟩,⟨(R u79 Z762 79),Z1811,(R u56 Z2764 56),Z3833⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4037,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1001,Z2135,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u79 Z343 79),(R Z4166 u60 60),(R u79 Z343 79),(R u79 Z343 79)⟩,Z1220,Z2359,Z3489⟩,⟨(R u79 Z544 79),(R u32 Z1558 32),Z2547,Z3710⟩,⟨(R u32 Z796 32),(R u37 Z1879 37),(R u56 Z2815 56),Z3876⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4059,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1062 85),(R (R Z2219 u105 105) u123 123),(R (R Z3314 u96 96) u120 120)⟩,⟨Z429,(R (R Z1335 u89 89) u94 94),Z2383,Z3522⟩,⟨(R (R Z589 u28 28) u44 44),(R u32 Z1614 32),(R Z2615 u59 59),Z3758⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1913 37),(R (R u56 Z2881 56) u64 64),(R Z3915 u60 60)⟩⟩,⟨⟨⟨Z158,Z4115,Z158,Z158⟩,(R u21 Z1130 21),(R u100 Z2267 100),Z3339⟩,⟨Z478,Z1422,(R u79 Z2417 79),Z3613⟩,⟨(R u79 Z647 79),(R u100 Z1751 100),Z2675,Z3787⟩,⟨Z926,Z1983,(R u122 (R u121 Z2978 121) 122),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4004,(R u65 Z27 65),(R u65 Z27 65)⟩,Z970,Z2046,(R u30 Z3167 30)⟩,⟨⟨(R Z272 u5 5),(R Z4145 u60 60),(R Z272 u5 5),(R Z272 u5 5)⟩,Z1188,Z2340,Z3428⟩,⟨Z516,(R u32 (R u30 Z1501 30) 32),Z2473,Z3665⟩,⟨(R u79 Z771 79),(R u100 Z1853 100),Z2770,Z3854⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4042,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1015 u28 28),(R (R Z2143 u44 44) u58 58),Z3246⟩,⟨Z375,(R (R Z1234 u96 96) u120 120),Z2367,Z3500⟩,⟨Z548,Z1571,Z2557,Z3716⟩,⟨(R u79 Z807 79),(R u101 Z1891 101),Z2832,Z3880⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4081,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1076,(R u100 Z2251 100),Z3318⟩,⟨(R (R Z455 u89 89) u105 105),(R (R Z1364 u28 28) u59 59),Z2390,Z3564⟩,⟨Z597,(R u37 (R u1 Z1672 1) 37),Z2630,Z3762⟩,⟨Z897,(R u101 Z1936 101),(R u57 Z2923 57),Z3923⟩⟩,⟨⟨⟨Z173,(R Z4121 u60 60),Z173,Z173⟩,(R u21 Z1142 21),Z2276,Z3352⟩,⟨Z486,Z1429,(R u79 Z2424 79),Z3617⟩,⟨(R u30 Z690 30),Z1763,(R u100 Z2683 100),Z3810⟩,⟨Z936,(R u101 Z1995 101),(R u122 Z3089 122),Z3950⟩⟩⟩,⟨⟨⟨⟨Z35,Z4014,Z35,Z35⟩,Z980,(R u100 Z2055 100),(R u122 Z3196 122)⟩,⟨⟨Z290,(R Z4151 u60 60),Z290,Z290⟩,(R u32 Z1193 32),Z2344,Z3436⟩,⟨Z528,(R u32 (R u30 Z1512 30) 32),Z2483,Z3675⟩,⟨(R u79 Z775 79),(R u100 Z1865 100),Z2797,Z3868⟩⟩,⟨⟨⟨Z87,(R Z4047 u60 60),Z87,Z87⟩,Z1037,(R (R Z2191 u44 44) u59 59),(R (R Z3260 u123 123) u125 125)⟩,⟨Z386,(R u57 Z1248 57),Z2371,Z3508⟩,⟨(R u79 Z556 79),(R u79 Z1595 79),(R Z2565 u58 58),Z3722⟩,⟨Z814,(R u101 (R Z1904 u69 69) 101),(R Z2854 u120 120),Z3884⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4088,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u30 (R u21 Z1085 21) 30),Z2256,Z3323⟩,⟨Z463,Z1372,(R Z2408 u15 15),Z3572⟩,⟨Z612,(R u101 (R u65 Z1698 65) 101),(R Z2643 u113 113),Z3775⟩,⟨Z902,Z1958,(R u57 Z2927 57),Z3930⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4126,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1157 85),(R u37 Z2287 37),Z3372⟩,⟨Z497,Z1436,(R u79 Z2428 79),Z3632⟩,⟨(R Z718 u94 94),(R Z1787 u36 36),(R Z2695 u120 120),Z3825⟩,⟨Z944,(R u101 Z2000 101),Z3095,Z3954⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3983,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z956,(R u56 Z2021 56),(R u57 Z3111 57)⟩,⟨⟨(R u100 Z182 100),Z4133,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u85 Z1168 85),(R u101 Z2317 101),Z3403⟩,⟨Z502,(R Z1446 u96 96),Z2450,Z3642⟩,⟨(R u79 Z751 79),(R u100 Z1799 100),(R u101 (R u85 Z2736 85) 101),Z3830⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4032,(R u1 Z43 1),(R u1 Z43 1)⟩,Z989,(R u57 Z2076 57),Z3231⟩,⟨⟨(R u79 Z331 79),Z4158,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u56 Z1201 56),Z2354,Z3446⟩,⟨Z541,Z1553,(R u57 Z2490 57),Z3696⟩,⟨(R u32 Z793 32),(R u100 Z1870 100),(R u56 Z2812 56),Z3873⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4056,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u21 Z1044 21),Z2201,Z3296⟩,⟨Z405,(R u30 Z1305 30),Z2380,Z3517⟩,⟨Z576,(R Z1601 u96 96),Z2604,Z3752⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1910 37),(R u56 Z2866 56),Z3901⟩⟩,⟨⟨⟨Z149,Z4100,Z149,Z149⟩,(R u85 Z1112 85),(R u100 Z2263 100),Z3331⟩,⟨Z474,(R (R Z1390 u89 89) u123 123),Z2414,Z3579⟩,⟨Z617,(R Z1735 u36 36),Z2651,Z3783⟩,⟨Z921,(R u37 Z1970 37),(R u122 (R u121 Z2975 121) 122),(R Z3937 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3998,(R u65 Z23 65),(R u65 Z23 65)⟩,Z967,(R Z2033 u36 36),(R u57 Z3124 57)⟩,⟨⟨(R u100 Z186 100),Z4139,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1180,Z2332,Z3417⟩,⟨Z510,(R u21 Z1462 21),(R (R Z2460 u44 44) u64 64),Z3651⟩,⟨(R u79 Z764 79),Z1817,(R u56 Z2765 56),Z3835⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4039,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1011 u28 28),(R (R Z2138 u44 44) u58 58),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u79 Z344 79),Z4167,(R u79 Z344 79),(R u79 Z344 79)⟩,(R (R Z1230 u96 96) u120 120),Z2362,Z3491⟩,⟨(R u79 Z545 79),(R u32 Z1560 32),Z2551,Z3712⟩,⟨(R u32 Z797 32),(R u37 (R Z1888 u5 5) 37),(R u56 Z2816 56),Z3877⟩⟩,⟨⟨⟨Z113,(R Z4062 u60 60),Z113,Z113⟩,(R u85 Z1066 85),(R (R Z2220 u105 105) u123 123),(R (R Z3315 u96 96) u120 120)⟩,⟨(R u65 Z434 65),Z1341,Z2385,Z3524⟩,⟨(R (R Z590 u28 28) u44 44),(R u32 (R u30 Z1620 30) 32),(R Z2616 u59 59),Z3759⟩,⟨Z883,Z1931,(R (R u56 Z2883 56) u64 64),Z3916⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4116,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u21 Z1131 21),Z2268,Z3340⟩,⟨Z479,Z1423,(R u79 Z2418 79),Z3614⟩,⟨(R u79 Z648 79),(R u100 Z1752 100),Z2677,Z3789⟩,⟨Z932,(R u101 Z1985 101),(R u122 (R u121 Z2979 121) 122),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4011 u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,Z971,(R u100 Z2048 100),(R u30 Z3168 30)⟩,⟨⟨Z284,Z4146,Z284,Z284⟩,(R u56 Z1189 56),Z2341,Z3432⟩,⟨Z520,(R u32 (R u30 Z1503 30) 32),Z2475,Z3666⟩,⟨(R u79 Z772 79),(R u100 Z1858 100),Z2771,Z3861⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4043,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1023,(R Z2165 u105 105),Z3247⟩,⟨Z377,(R u57 Z1239 57),Z2368,Z3501⟩,⟨(R u79 Z550 79),(R Z1579 u15 15),Z2560,Z3718⟩,⟨(R u79 Z808 79),(R u101 Z1894 101),Z2849,Z3881⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4082,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u30 (R u21 Z1078 21) 30),Z2252,Z3319⟩,⟨Z459,(R (R Z1365 u28 28) u59 59),Z2394,Z3568⟩,⟨Z601,(R u37 (R u1 Z1677 1) 37),Z2639,Z3763⟩,⟨Z898,(R u101 Z1940 101),(R u57 Z2924 57),Z3924⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4122,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u21 Z1143 21),(R u37 Z2278 37),Z3353⟩,⟨Z488,Z1430,Z2425,Z3618⟩,⟨Z702,Z1765,(R u100 Z2687 100),Z3816⟩,⟨Z941,(R u101 Z1996 101),(R u122 Z3090 122),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4016,(R u1 Z37 1),(R u1 Z37 1)⟩,Z982,(R Z2061 u120 120),Z3198⟩,⟨⟨Z291,Z4152,Z291,Z291⟩,Z1194,Z2345,Z3437⟩,⟨Z532,(R u32 (R u30 Z1513 30) 32),Z2484,Z3684⟩,⟨Z777,(R u100 Z1866 100),(R Z2801 u120 120),Z3869⟩⟩,⟨⟨⟨Z88,Z4048,Z88,Z88⟩,Z1038,(R (R Z2193 u44 44) u59 59),(R Z3261 u125 125)⟩,⟨Z400,(R u57 Z1251 57),Z2373,Z3509⟩,⟨(R u79 Z557 79),(R u79 Z1596 79),(R Z2566 u58 58),Z3724⟩,⟨Z816,Z1905,(R Z2855 u120 120),Z3885⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4090,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1086 21),(R u100 Z2257 100),Z3325⟩,⟨Z469,Z1373,Z2409,Z3574⟩,⟨Z613,Z1712,(R (R Z2644 u113 113) u123 123),Z3776⟩,⟨Z903,(R u37 Z1959 37),(R u57 Z2928 57),Z3931⟩⟩,⟨⟨⟨Z178,Z4128,Z178,Z178⟩,(R u85 Z1158 85),(R u37 Z2290 37),Z3388⟩,⟨Z498,Z1440,Z2435,Z3635⟩,⟨Z719,(R Z1788 u36 36),(R u37 (R u21 Z2710 21) 37),Z3826⟩,⟨Z945,Z2009,Z3096,(R Z3958 u60 60)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
