import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1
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
private def s2728311 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10469572636) (lf 57349) (lf 57349)) (lf 1368103) (lf 140200551833775) (lf 827465)) (node (node (lf 92918464454789) (lf 138550545711156) (lf 92918464454789) (lf 92918464454789)) (lf 11611185293) (lf 1053962173398220994) (lf 2023635)) (node (node (lf 1237015) (lf 126459138850916) (lf 1237015) (lf 1237015)) (lf 29140413874196) (lf 1098999269451923604) (lf 17249067261)) (node (lf 121506572230797) (lf 33539064504349) (lf 69825364418591) (lf 3178845))) (node (node (node (lf 1089541) (lf 10603790366) (lf 1089541) (lf 1089541)) (lf 127005338427527) (lf 869299194305118384) (lf 13429720636300764741676)) (node (node (lf 113809185431687) (lf 12885491776) (lf 113809185431687) (lf 113809185431687)) (lf 11879702695) (lf 5436465223) (lf 17114783959)) (node (lf 87421443301523) (lf 34638307581975) (lf 15034138776) (lf 3293443)) (node (lf 999903581552427150) (lf 103916399665309) (lf 122609976598687) (lf 3309935))) (node (node (node (lf 1105927) (lf 14362001443) (lf 1105927) (lf 1105927)) (lf 828759099802173604) (lf 15369609413) (lf 17114718439)) (node (node (lf 5570207763) (lf 15302418532) (lf 5570207763) (lf 5570207763)) (lf 11879702697) (lf 16040845519) (lf 16846119099)) (node (lf 7895918115861830975622) (lf 106115288719541) (lf 68725987057741) (lf 3309861)) (node (lf 6510092317) (lf 9298010295745849426076) (lf 106993846205060452603936802) (lf 117657408552976))) (node (node (node (lf 7305658333200028598407) (lf 126455112319016) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1532079) (lf 1035945575395639430) (lf 130857723101360)) (node (node (lf 86321931657363) (lf 1925192) (lf 86321931657363) (lf 86321931657363)) (lf 3691421747) (lf 1008921229322190992) (lf 9335178535360133824700)) (node (lf 102814874558611) (lf 4094124083) (lf 14832738461) (lf 3211583)) (node (lf 55528894341157) (lf 69823216607263) (lf 7449927751) (lf 117657945423896)))) (node (node (node (node (lf 155655) (lf 126454307012636) (lf 155655) (lf 155655)) (lf 56628540203047) (lf 9371810785588751483038) (lf 1925227)) (node (node (lf 86321394720901) (lf 13087719478) (lf 86321394720901) (lf 86321394720901)) (lf 15906218125) (lf 7315497029) (lf 2056371)) (node (node (lf 47830836387863) (lf 139653278580836) (lf 47830836387863) (lf 47830836387863)) (lf 103916265447589) (lf 51682885648454) (lf 17249067201)) (node (lf 990895282651873420) (lf 68723839311925) (lf 123710025195735) (lf 3293535))) (node (node (node (lf 4630683653) (lf 126454441230366) (lf 4630683653) (lf 4630683653)) (lf 1035927981531652230) (lf 1153027620231119024) (lf 16980484301)) (node (node (lf 96217938911367) (lf 126456722931776) (lf 96217938911367) (lf 96217938911367)) (lf 11745419407) (lf 7449731143) (lf 16577650871)) (node (lf 100615985504407) (lf 34088551759894) (lf 8255152219) (lf 3178773)) (node (lf 6509813789) (lf 106115557138589) (lf 8265145767599913156766) (lf 3219847))) (node (node (node (lf 4765048839) (lf 1925155) (lf 4765048839) (lf 4765048839)) (lf 828759099802157192) (lf 1630279) (lf 17114718383)) (node (node (lf 10403111059) (lf 1925187) (lf 10403111059) (lf 10403111059)) (lf 106114751766697) (lf 1712209) (lf 68727664902236)) (node (lf 1677910037) (lf 106115288719513) (lf 15101305051) (lf 3309863)) (node (lf 6510092305) (lf 35738356211759) (lf 6778806309) (lf 138548129792016))) (node (node (node (lf 40133315338245) (lf 139649252048936) (lf 40133315338245) (lf 40133315338245)) (lf 1417261) (lf 745549) (lf 1007699)) (node (node (lf 10537312403) (lf 125358687682646) (lf 10537312403) (lf 10537312403)) (lf 3691405331) (lf 12470404365078690807826) (lf 69826438225983)) (node (lf 120409073901723) (lf 12819341499) (lf 1826911) (lf 3326271)) (node (lf 95119098552453) (lf 106115691405471) (lf 61029808136231) (lf 10201423896)))) (node (node (node (node (lf 9518817198302440767492) (lf 139648446742556) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 100617059377319) (lf 35738289143856) (lf 1007723)) (node (node (lf 112711552868493) (lf 125356540198966) (lf 112711552868493) (lf 112711552868493)) (lf 4228259887) (lf 15906513101) (lf 9224480056518695862450)) (node (node (lf 30238650327059) (lf 139653412798566) (lf 30238650327059) (lf 30238650327059)) (lf 134702322458773) (lf 14967038151) (lf 141304224555201)) (node (lf 6375596055) (lf 68723570810925) (lf 140202833862871) (lf 3342691))) (node (node (node (lf 11074084997) (lf 139648580960286) (lf 11074084997) (lf 11074084997)) (lf 216195324652584968) (lf 581699) (lf 139104127590573)) (node (node (lf 1187857) (lf 139650862661696) (lf 1187857) (lf 1187857)) (lf 16040452239) (lf 4058707078566841466894) (lf 8389615675)) (node (lf 118209782161559) (lf 105015642742935) (lf 14967087323) (lf 3211543)) (node (lf 4362330129) (lf 139101174472861) (lf 6510338129) (lf 9663963152))) (node (node (node (lf 11208302727) (lf 100066832859176) (lf 11208302727) (lf 11208302727)) (lf 385059) (lf 56630687948871) (lf 131407143362735)) (node (node (lf 1220629) (lf 16913031292) (lf 1220629) (lf 1220629)) (lf 12953460909) (lf 53331750363153) (lf 68726725247036)) (node (lf 10268893321) (lf 101716973658265) (lf 14832853149) (lf 3260715)) (node (lf 319523) (lf 69823350956079) (lf 130307497435301) (lf 10200834072))) (node (node (node (lf 40133852274697) (lf 13087703092) (lf 40133852274697) (lf 40133852274697)) (lf 4094009381) (lf 1679555) (lf 67076786634802)) (node (node (lf 10537345173) (lf 138552827412566) (lf 10537345173) (lf 10537345173)) (lf 12550856883) (lf 14698602707) (lf 69826371108926)) (node (lf 1286173) (lf 12819325083) (lf 69825498701911) (lf 3162443)) (node (lf 125905424130181) (lf 140200686117047) (lf 1071983720075411622) (lf 86871887822876)))) (node (node (node (node (lf 1204359) (lf 100066161770526) (lf 1204359) (lf 1204359)) (lf 127005875314855) (lf 106115691389105) (lf 2056427)) (node (node (lf 918828891648401540) (lf 138550679928886) (lf 918828891648401540) (lf 918828891648401540)) (lf 7449468967) (lf 15906611405) (lf 2007269)) (node (node (lf 47832447049751) (lf 17047576702) (lf 47832447049751) (lf 47832447049751)) (lf 9002839869819446395028) (lf 1843415) (lf 3187075)) (node (lf 855771350710796430) (lf 95509714830349899919622172) (lf 140202699612375) (lf 3309933))) (node (node (node (lf 13221601413) (lf 12885426211) (lf 13221601413) (lf 13221601413)) (lf 101716705222823) (lf 1630403) (lf 69826438291535)) (node (node (lf 936845489248256140) (lf 14362894422) (lf 936845489248256140) (lf 936845489248256140)) (lf 35737416622097) (lf 14027448463) (lf 16980599003)) (node (lf 100615985488007) (lf 9076653869361651925142) (lf 16846119067) (lf 3293473)) (node (lf 4362313753) (lf 139100905906333) (lf 15101321425) (lf 105562780467216))) (node (node (node (lf 13355835527) (lf 11274879016) (lf 13355835527) (lf 13355835527)) (lf 10994736881380318609442) (lf 127007486173319) (lf 16040730801)) (node (node (lf 29139004497941) (lf 15033172040) (lf 29139004497941) (lf 29139004497941)) (lf 11879653521) (lf 15101206733) (lf 9445872513900345131228)) (node (lf 10404369013426501156891) (lf 833265998702641304) (lf 15101304989) (lf 3178813)) (node (lf 29140078370853) (lf 69823216705567) (lf 1099004218327990436) (lf 105563317338136))) (node (node (node (lf 84122371432583) (lf 125356405981236) (lf 84122371432583) (lf 84122371432583)) (lf 12685025453) (lf 1794255) (lf 2007251)) (node (node (lf 99516339626117) (lf 15033262176) (lf 99516339626117) (lf 99516339626117)) (lf 1482805) (lf 1810629) (lf 9445881521099733975230)) (node (lf 6241361941) (lf 9224227824150620029082) (lf 69825364451415) (lf 3342667)) (node (lf 810742502202318980) (lf 105015911309471) (lf 843877) (lf 100066027552796))))) (node (node (node (node (node (lf 155653) (lf 117658213859356) (lf 155653) (lf 155653)) (lf 30239724216359) (lf 140200551833759) (lf 827433)) (node (node (lf 92919001325701) (lf 139650057355316) (lf 92919001325701) (lf 92919001325701)) (lf 15906218149) (lf 1679437) (lf 2023603)) (node (node (lf 30238247673875) (lf 15301697636) (lf 30238247673875) (lf 30238247673875)) (lf 270245118056103956) (lf 1761367) (lf 141304359002337)) (node (lf 846763051944411276) (lf 68723570860085) (lf 69825364353055) (lf 3293533))) (node (node (node (lf 1409359877) (lf 117658348077086) (lf 1409359877) (lf 1409359877)) (lf 127005875298439) (lf 9445602264933595545776) (lf 16980484325)) (node (node (lf 96217938927759) (lf 117660629778496) (lf 96217938927759) (lf 96217938927759)) (lf 12819243183) (lf 6376005711) (lf 17114783927)) (node (lf 100615582834835) (lf 34088551858214) (lf 1794139) (lf 3326211)) (node (lf 2080612377) (lf 139100906021045) (lf 140202699579551) (lf 3342703))) (node (node (node (lf 2617319431) (lf 15033172003) (lf 2617319431) (lf 2617319431)) (lf 792726454291169416) (lf 13758931077) (lf 16040911055)) (node (node (lf 3025491222364862709779) (lf 15435874371) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 106114751783057) (lf 14966972559) (lf 9372081034554964132026)) (node (lf 7896026202252887867526) (lf 101717107974313) (lf 68725987057693) (lf 3211559)) (node (lf 4362280977) (lf 1564735) (lf 15504023779) (lf 123154966773776))) (node (node (node (lf 1122313) (lf 11275165736) (lf 1122313) (lf 1122313)) (lf 1925295) (lf 4899528713) (lf 1153052362329948336)) (node (node (lf 99516071190675) (lf 16912449608) (lf 99516071190675) (lf 99516071190675)) (lf 3959857203) (lf 1728595) (lf 9445872510601273245884)) (node (lf 120407060603027) (lf 4094124059) (lf 16980353181) (lf 3244351)) (node (lf 55528894275589) (lf 96111964126363120197550110) (lf 6912794663) (lf 123155503644696)))) (node (node (node (node (lf 286727) (lf 10469859356) (lf 286727) (lf 286727)) (lf 56628540137479) (lf 9371806279240076607646) (lf 893035)) (node (node (lf 112709673787525) (lf 12214403126) (lf 112709673787525) (lf 112709673787525)) (lf 8707709976289488437388) (lf 7315628109) (lf 1859795)) (node (node (lf 30238247673863) (lf 15435915366) (lf 30238247673863) (lf 30238247673863)) (lf 134702859493557) (lf 51682885648406) (lf 141304358772929)) (node (lf 990895282651824268) (lf 68723839311917) (lf 140202833862875) (lf 3318163))) (node (node (node (lf 4630814725) (lf 10604077086) (lf 4630814725) (lf 4630814725)) (lf 1384489) (lf 1153027620096901296) (lf 16980484269)) (node (node (lf 113811198828687) (lf 12885778496) (lf 113811198828687) (lf 113811198828687)) (lf 16040452263) (lf 5302181903) (lf 2056315)) (node (lf 118208171548823) (lf 105015777091735) (lf 6376087635) (lf 3227925)) (node (lf 2080579601) (lf 139101174472885) (lf 9371950412022486253726) (lf 83572547584016))) (node (node (node (lf 2582715319200744800263) (lf 16912449571) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 385069) (lf 47834058006599) (lf 16040714415)) (node (node (lf 14161207443) (lf 1597547) (lf 14161207443) (lf 14161207443)) (lf 97318390276241) (lf 53331750412361) (lf 68727664902204)) (node (lf 13745439023113) (lf 101717107875993) (lf 139103322218715) (lf 3162411)) (node (lf 10625612833327407104016) (lf 35738356211743) (lf 7315693605) (lf 139647641436176))) (node (node (node (lf 22541666164741) (lf 100067638165556) (lf 22541666164741) (lf 22541666164741)) (lf 3288703013) (lf 745551) (lf 1007667)) (node (node (lf 12147925139) (lf 126458199326806) (lf 12147925139) (lf 12147925139)) (lf 12282405043) (lf 1761491) (lf 69827176546398)) (node (lf 981886983952629915) (lf 12685107379) (lf 53332690034775) (lf 3350935)) (node (lf 125905692598437) (lf 140200686117051) (lf 131407143297191) (lf 15771828248)))) (node (node (node (node (lf 1106053) (lf 10603487262) (lf 1106053) (lf 1106053)) (lf 96218610196615) (lf 106115691421881) (lf 1941739)) (node (node (lf 95118293049477) (lf 126456051843126) (lf 95118293049477) (lf 95118293049477)) (lf 7449485359) (lf 14832738501) (lf 16980549861)) (node (node (lf 47832446984211) (lf 16912449643) (lf 47832446984211) (lf 47832446984211)) (lf 6936804533563976614036) (lf 14430036119) (lf 17248821441)) (node (lf 6375858207) (lf 68723570810909) (lf 140202833862863) (lf 3228009))) (node (node (node (lf 13221568645) (lf 11274616867) (lf 13221568645) (lf 13221568645)) (lf 97318121824421) (lf 680003) (lf 130307497500845)) (node (node (lf 114910844559501) (lf 589891) (lf 114910844559501) (lf 114910844559501)) (lf 8781505959783715618958) (lf 14027448519) (lf 8523833435)) (node (lf 100615985488019) (lf 135801968320663) (lf 14832853147) (lf 3227927)) (node (lf 6509813777) (lf 103915996946589) (lf 6510321745) (lf 92368640737296))) (node (node (node (lf 13355786375) (lf 105564391079976) (lf 13355786375) (lf 13355786375)) (lf 483375) (lf 56630687883271) (lf 140203773255855)) (node (node (lf 29138736029715) (lf 17046683715) (lf 29138736029715) (lf 29138736029715)) (lf 11879686289) (lf 15101206735) (lf 139105067180221)) (node (lf 828746454143238280) (lf 106115288604825) (lf 139103053766813) (lf 3309867)) (node (lf 417827) (lf 69823350956063) (lf 1099008066820260036) (lf 92369177608216))) (node (node (node (lf 40134926016521) (lf 12080185396) (lf 40134926016521) (lf 40134926016521)) (lf 7315234853) (lf 1794253) (lf 2023669)) (node (node (lf 99516071190661) (lf 139652339056726) (lf 99516071190661) (lf 99516071190661)) (lf 12282388627) (lf 14430134419) (lf 140204578824383)) (node (lf 4093878299) (lf 16845889723) (lf 53332690001951) (lf 3195211)) (node (lf 99517413499013) (lf 106115691307167) (lf 1108012517094375590) (lf 10469269532)))) (node (node (node (node (lf 1597575) (lf 105563719991326) (lf 1597575) (lf 1597575)) (lf 127004935774343) (lf 106115557171377) (lf 1941613)) (node (node (lf 918828892453707908) (lf 139650191573046) (lf 918828892453707908) (lf 918828892453707908)) (lf 4228243471) (lf 14832738445) (lf 16443547829)) (node (node (lf 47832446984199) (lf 139654889193596) (lf 47832446984199) (lf 47832446984199)) (lf 9002857884217955877012) (lf 1761433) (lf 3195139)) (node (lf 999886538786652302) (lf 106115557187765) (lf 122610245099679) (lf 3211631))) (node (node (node (lf 11074183301) (lf 548899) (lf 11074183301) (lf 11074183301)) (lf 101716168335497) (lf 1728707) (lf 69826438291503)) (node (node (lf 936845489248256136) (lf 15033172035) (lf 936845489248256136) (lf 936845489248256136)) (lf 11215908654132681342992) (lf 14966972615) (lf 16980598971)) (node (lf 118208171532423) (lf 9076626847213796245654) (lf 9224371956933029675162) (lf 3178789)) (node (lf 6509797401) (lf 7084401006900703232156) (lf 17248821471) (lf 9664225296))) (node (node (node (lf 11208417415) (lf 117659019165736) (lf 11208417415) (lf 11208417415)) (lf 1433773) (lf 127008023044231) (lf 15906513073)) (node (node (lf 29138736029701) (lf 15301640264) (lf 29138736029701) (lf 29138736029701)) (lf 12953460881) (lf 123709085556881) (lf 9445872513900345131196)) (node (lf 87421711769747) (lf 864792845361676440) (lf 123709890863261) (lf 3244349)) (node (lf 29139809902597) (lf 34638307647519) (lf 9003074083391570215076) (lf 10201096216))) (node (node (node (lf 92918464454791) (lf 126455917625396) (lf 92918464454791) (lf 92918464454791)) (lf 11879686285) (lf 1925327) (lf 2007219)) (node (node (lf 10537312389) (lf 15772418144) (lf 10537312389) (lf 10537312389)) (lf 29140480991253) (lf 1810581) (lf 9445881521099197104318)) (node (lf 6241624093) (lf 1548349) (lf 52232909938719) (lf 3162451)) (node (lf 1026919682631073957) (lf 140200551866551) (lf 6913040457) (lf 105563585773596))))) (node (node (node (node (node (lf 286725) (lf 123155772080156) (lf 286725) (lf 286725)) (lf 30239321546759) (lf 140200551768223) (lf 598057)) (node (node (lf 92919001391241) (lf 105565330604086) (lf 92919001391241) (lf 92919001391241)) (lf 12684992653) (lf 7315529805) (lf 2056419)) (node (node (lf 47830433718291) (lf 15772450916) (lf 47830433718291) (lf 47830433718291)) (lf 32988905898004) (lf 52232641470487) (lf 141304359002305)) (node (lf 990878240020267148) (lf 35738221977645) (lf 105784551419033653416149022) (lf 3342685))) (node (node (node (lf 2483101701) (lf 123155906297886) (lf 2483101701) (lf 2483101701)) (lf 819750800968704134) (lf 1153027620231151800) (lf 15906676941)) (node (node (lf 113810124972175) (lf 123158187999296) (lf 113810124972175) (lf 113810124972175)) (lf 16040468655) (lf 7449747535) (lf 16577781975)) (node (lf 118207768879251) (lf 34088551858198) (lf 6376104027) (lf 3350935)) (node (lf 2080612369) (lf 139100906021021) (lf 140202699514015) (lf 3252619))) (node (node (node (lf 4764803079) (lf 15301640227) (lf 4764803079) (lf 4764803079)) (lf 828755251310133384) (lf 15369543813) (lf 16040911023)) (node (node (lf 10134659219) (lf 15436636262) (lf 10134659219) (lf 10134659219)) (lf 12953460911) (lf 16040714383) (lf 2072701)) (node (lf 7896026205551422750854) (lf 101717107974297) (lf 68725718491165) (lf 3227943)) (node (lf 6509764625) (lf 35738356244535) (lf 1053968771944571074) (lf 126453501706256))) (node (node (node (lf 22541666164743) (lf 15771959336) (lf 22541666164743) (lf 22541666164743)) (lf 1925307) (lf 360328107062231048) (lf 140753461969072)) (node (node (lf 10268876947) (lf 17046683720) (lf 10268876947) (lf 10268876947)) (lf 3557187603) (lf 6107619411) (lf 2089087)) (node (lf 102815008776339) (lf 4228341811) (lf 139103053652125) (lf 3277119)) (node (lf 88255274378863047984037892) (lf 96114251527134608856825886) (lf 61029808365607) (lf 125354526933016)))) (node (node (node (node (lf 286739) (lf 15771861020) (lf 286739) (lf 286739)) (lf 88859811084653856798556166) (lf 1581121) (lf 909419)) (node (node (lf 95118293082253) (lf 117659958689846) (lf 95118293082253) (lf 95118293082253)) (lf 1433647) (lf 14027432133) (lf 1859763)) (node (node (lf 47830433718279) (lf 15772467302) (lf 47830433718279) (lf 47830433718279)) (lf 101716973625493) (lf 47834259308566) (lf 17249050849)) (node (lf 1302559) (lf 68723839311901) (lf 123710025195679) (lf 3162467))) (node (node (node (lf 9463472261) (lf 15771877406) (lf 9463472261) (lf 9463472261)) (lf 26940786663461) (lf 1597507) (lf 15906480301)) (node (node (lf 927837190414786694) (lf 15772155968) (lf 927837190414786694) (lf 927837190414786694)) (lf 12819226767) (lf 7449862223) (lf 8523849851)) (node (lf 100615582834823) (lf 101717107859607) (lf 6376087579) (lf 3293461)) (node (lf 4362330137) (lf 106115557073053) (lf 1843297) (lf 85771570872336))) (node (node (node (lf 9597689991) (lf 17046683683) (lf 9597689991) (lf 9597689991)) (lf 368675) (lf 56630687899719) (lf 140203773452495)) (node (node (lf 12013756563) (lf 1925315) (lf 12013756563) (lf 12013756563)) (lf 11879686313) (lf 53331750395977) (lf 68727664771132)) (node (lf 1677910025) (lf 106115288703145) (lf 123709890977949) (lf 3195179)) (node (lf 10625756967207314882576) (lf 69823350956087) (lf 486444291670442020) (lf 85772107743256))) (node (node (node (lf 40133852209157) (lf 105565196386356) (lf 40133852209157) (lf 40133852209157)) (lf 4094042157) (lf 12175328519692063703106) (lf 811091)) (node (node (lf 86321931657349) (lf 14362173526) (lf 86321931657349) (lf 86321931657349)) (lf 12550840499) (lf 1794259) (lf 69827176546366)) (node (lf 981886983818403986) (lf 12685107355) (lf 69825498701915) (lf 3227975)) (node (lf 99517145063557) (lf 106115691372719) (lf 1108016365720846534) (lf 138548666662936)))) (node (node (node (node (lf 1204357) (lf 92369580261406) (lf 1204357) (lf 1204357)) (lf 127005338443943) (lf 106115691421873) (lf 1958123)) (node (node (lf 112710479093893) (lf 12214689846) (lf 112710479093893) (lf 112710479093893)) (lf 4228243495) (lf 15906480325) (lf 2072821)) (node (node (lf 30238650327047) (lf 16913358972) (lf 30238650327047) (lf 30238650327047)) (lf 9002857885867424759972) (lf 16577650839) (lf 1157564759124213952)) (node (lf 87421577519247) (lf 68723570745373) (lf 123710025097375) (lf 3178861))) (node (node (node (lf 10000375941) (lf 12080021539) (lf 10000375941) (lf 10000375941)) (lf 101716168335525) (lf 811075) (lf 9298226494919463764140)) (node (node (lf 792713258540826760) (lf 1597512) (lf 792713258540826760) (lf 792713258540826760)) (lf 1450033) (lf 14966989007) (lf 8523833403)) (node (lf 118208171532435) (lf 7010591510958326464662) (lf 14967070875) (lf 3195163)) (node (lf 6510092319) (lf 139100905971885) (lf 53332622934096) (lf 98965710602256))) (node (node (node (lf 10134610055) (lf 11274838056) (lf 10134610055) (lf 10134610055)) (lf 483363) (lf 98531217785703672605851654) (lf 17248936173)) (node (node (lf 29139004465171) (lf 17047249022) (lf 29139004465171) (lf 29139004465171)) (lf 106114751733905) (lf 123709085573265) (lf 141304224653533)) (node (lf 32437673631771) (lf 864792845495992488) (lf 15101305037) (lf 3326251)) (node (lf 811043) (lf 34638576148511) (lf 1099008066820260004) (lf 98966247473176))) (node (node (node (lf 40134926082057) (lf 117659824472116) (lf 40134926082057) (lf 40134926082057)) (lf 7315365933) (lf 1925325) (lf 2056437)) (node (node (lf 10268876933) (lf 125359358771296) (lf 10268876933) (lf 10268876933)) (lf 12550824083) (lf 14698569875) (lf 9445881521099734106334)) (node (lf 51129237069845) (lf 12550824091) (lf 69825498701903) (lf 3244363)) (node (lf 125906229502117) (lf 140200686117039) (lf 1108016365720617126) (lf 92369446043676)))) (node (node (node (node (lf 1597587) (lf 10603749406) (lf 1597587) (lf 1597587)) (lf 100617059360903) (lf 141300197728441) (lf 68726792429645)) (node (node (lf 87420906365063) (lf 12885450816) (lf 87420906365063) (lf 87420906365063)) (lf 7449600047) (lf 8707854109071898083468) (lf 2007221)) (node (lf 84022336846697872777953286) (lf 9002857885867424645268) (lf 15101255833) (lf 3227907)) (node (lf 999903581552459926) (lf 106115557187741) (lf 140202699612319) (lf 3244399))) (node (node (node (lf 13221798021) (lf 1597475) (lf 13221798021) (lf 13221798021)) (lf 101716168319113) (lf 1859779) (lf 69826438094895)) (node (node (lf 936845489248239752) (lf 15033983072) (lf 936845489248239752) (lf 936845489248239752)) (lf 106114751783081) (lf 16040714439) (lf 17114816731)) (node (lf 118209782210711) (lf 9076653869361651826838) (lf 1810525) (lf 3195173)) (node (lf 4362313745) (lf 9298023808194401697964) (lf 17248821469) (lf 13087408144))) (node (node (node (lf 13355901063) (lf 123156577386536) (lf 13355901063) (lf 13355901063)) (lf 1532077) (lf 963883583311200390) (lf 140753462198480)) (node (node (lf 29139004465157) (lf 15435874376) (lf 29139004465157) (lf 29139004465157)) (lf 7084346957107568115856) (lf 14027432081) (lf 9445872513900345000124)) (node (lf 102815008792731) (lf 1531963) (lf 139103322218653) (lf 3277117)) (node (lf 55528894308389) (lf 69823216672815) (lf 1099008066820014244) (lf 13087473688))) (node (node (node (lf 92919001325703) (lf 12080472116) (lf 92919001325703) (lf 92919001325703)) (lf 15906250925) (lf 1794243) (lf 2056439)) (node (node (lf 12147990677) (lf 138553498501216) (lf 12147990677) (lf 12147990677)) (lf 32988906012708) (lf 1613973) (lf 9445881518900173848766)) (node (lf 86322065875085) (lf 35738222026805) (lf 69825364451359) (lf 3227987)) (node (lf 1026915284316102788) (lf 140200551866527) (lf 843849) (lf 10469531676))))) (node (node (node (node (node (lf 548869) (lf 125354795368476) (lf 548869) (lf 548869)) (lf 56628540153895) (lf 9371810785588751548590) (lf 1621351947657871400)) (node (node (lf 756688309476966532) (lf 12214362166) (lf 756688309476966532) (lf 756688309476966532)) (lf 15906349229) (lf 6241755205) (lf 2056403)) (node (node (lf 30238650343447) (lf 138553766936676) (lf 30238650343447) (lf 30238650343447)) (lf 103915996995749) (lf 47834326425623) (lf 17249067233)) (node (lf 990895282651873428) (lf 35738221977629) (lf 105785658228184424664121374) (lf 3211615))) (node (node (node (lf 2483200005) (lf 125354929586206) (lf 2483200005) (lf 2483200005)) (lf 1035923583082487942) (lf 1153027620231151792) (lf 15906676909)) (node (node (lf 113811198713999) (lf 125357211287616) (lf 113811198713999) (lf 113811198713999)) (lf 12819226791) (lf 6375989319) (lf 16577781943)) (node (lf 87421443301511) (lf 30239925518358) (lf 6241869907) (lf 3178761)) (node (lf 4362330141) (lf 106115557138605) (lf 9371954918371161194702) (lf 3187075))) (node (node (node (lf 2617434119) (lf 15435874339) (lf 2617434119) (lf 2617434119)) (lf 828759099802173576) (lf 1026932878448541828) (lf 17114718415)) (node (node (lf 10403094675) (lf 876611) (lf 10403094675) (lf 10403094675)) (lf 11879702673) (lf 8781650092566125265038) (lf 68726792364093)) (node (lf 1253401) (lf 106115288719529) (lf 12839366271999406604316) (lf 3260711)) (node (lf 6510092313) (lf 69823350956091) (lf 1876069) (lf 15771762704))) (node (node (node (lf 40133852209159) (lf 138549740404776) (lf 40133852209159) (lf 40133852209159)) (lf 128655344124076) (lf 647245) (lf 140753327751344)) (node (node (lf 99516339626131) (lf 123159664394326) (lf 99516339626131) (lf 99516339626131)) (lf 3959873587) (lf 5839151123) (lf 69827243532351)) (node (lf 120407194820755) (lf 4501284810151336230938) (lf 9298167940976811278492) (lf 3309887)) (node (lf 99517413531813) (lf 106115691405495) (lf 56631493189671) (lf 126454038577176)))) (node (node (node (node (lf 548883) (lf 138548935098396) (lf 548883) (lf 548883)) (lf 88859811120685952352403462) (lf 4362592317) (lf 876643)) (node (node (lf 112710479126669) (lf 123157516910646) (lf 112710479126669) (lf 112710479126669)) (lf 3288719399) (lf 14832771277) (lf 1728691)) (node (node (lf 47832447000599) (lf 138553901154406) (lf 47832447000599) (lf 47832447000599)) (lf 103915996881045) (lf 51682885550102) (lf 17249050817)) (node (lf 4228112411) (lf 33538661785629) (lf 123710025162959) (lf 3228003))) (node (node (node (lf 10000343173) (lf 138549069316126) (lf 10000343173) (lf 10000343173)) (lf 22542605918217) (lf 565315) (lf 139104127590605)) (node (node (lf 927837191354310790) (lf 138551351017536) (lf 927837191354310790) (lf 927837191354310790)) (lf 16040583343) (lf 7449731087) (lf 8389615707)) (node (lf 118207768879239) (lf 135802102669463) (lf 4501428942933745877018) (lf 3162391)) (node (lf 6509813785) (lf 139101174472877) (lf 6510338141) (lf 86871082516496))) (node (node (node (lf 10134560903) (lf 98967321215016) (lf 10134560903) (lf 10134560903)) (lf 483373) (lf 47833655336967) (lf 140203773452463)) (node (node (lf 7748434236364146507923) (lf 16912449603) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751766673) (lf 44535388905489) (lf 563017030879117372)) (node (lf 13745371906056) (lf 106115288703129) (lf 16980353243) (lf 3244331)) (node (lf 303139) (lf 35738356146207) (lf 125909316706469) (lf 86871619387416))) (node (node (node (lf 22541666230281) (lf 12080144436) (lf 22541666230281) (lf 22541666230281)) (lf 7315267629) (lf 1695949) (lf 679987)) (node (node (lf 99516339658901) (lf 15772336214) (lf 99516339658901) (lf 99516339658901)) (lf 12148170899) (lf 1728659) (lf 69827176415294)) (node (lf 981886983952621714) (lf 16845873339) (lf 53332690001999) (lf 3342663)) (node (lf 125906229469349) (lf 106115691372703) (lf 1108016365720846502) (lf 139648178307096)))) (node (node (node (node (lf 1597573) (lf 98966650126366) (lf 1597573) (lf 1597573)) (lf 100616656707719) (lf 141300197744829) (lf 1925347)) (node (node (lf 112711552966797) (lf 15772074038) (lf 112711552966797) (lf 112711552966797)) (lf 3154436111) (lf 13758931085) (lf 16980549813)) (node (node (lf 47830836371463) (lf 17046683755) (lf 47830836371463) (lf 47830836371463)) (lf 9002857885867424759956) (lf 9076798001593970114710) (lf 3162371)) (node (lf 105014032031887) (lf 95507501207548606221221916) (lf 140202833862815) (lf 3195245))) (node (node (node (lf 11074117765) (lf 12214255651) (lf 11074117765) (lf 11074117765)) (lf 92919941079177) (lf 1614019) (lf 1957999)) (node (node (lf 936828446616682632) (lf 14362001475) (lf 936828446616682632) (lf 936828446616682632)) (lf 35737416622121) (lf 16040730831) (lf 17114833147)) (node (lf 118209782145171) (lf 9076653869361651925158) (lf 14698569883) (lf 3244315)) (node (lf 1946361873) (lf 139100905971869) (lf 15101321437) (lf 100065222246416))) (node (node (node (lf 11208351879) (lf 13087604776) (lf 11208351879) (lf 11208351879)) (lf 876603) (lf 127008023109831) (lf 16040960209)) (node (node (lf 15944596496389) (lf 14362001480) (lf 15944596496389) (lf 15944596496389)) (lf 12953460905) (lf 14027448465) (lf 139104127525053)) (node (lf 10404368998033204142098) (lf 864792845495992472) (lf 16980386013) (lf 3211569)) (node (lf 1351717) (lf 69823216705591) (lf 1062975421309026468) (lf 100065759117336))) (node (node (node (lf 79791760605864921497911300) (lf 123157382692916) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11879686309) (lf 1695939) (lf 2007267)) (node (node (lf 12147957909) (lf 126458870415456) (lf 12147957909) (lf 12147957909)) (lf 837769598330101906) (lf 1810643) (lf 9445881521099734106302)) (node (lf 4093878293) (lf 16845856923) (lf 69825498701855) (lf 3293515)) (node (lf 125906229436549) (lf 140200686117023) (lf 9076870067985174806694) (lf 98966515908636)))) (node (node (node (node (lf 106662426886276) (lf 13087522846) (lf 106662426886276) (lf 106662426886276)) (lf 127005875364007) (lf 141300197728433) (lf 68726792429613)) (node (node (lf 96216999387271) (lf 13087801408) (lf 96216999387271) (lf 96216999387271)) (lf 4058562945784431820814) (lf 1695823) (lf 17114783975)) (node (lf 84023517438318590189256710) (lf 1499191) (lf 1843353) (lf 3252619)) (node (lf 999903581552459918) (lf 139101174472891) (lf 140202699579599) (lf 3285391))) (node (node (node (lf 7231862348606289805445) (lf 589859) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 6789194545579406164104) (lf 1613893) (lf 13503516619794991923246)) (node (node (lf 1543675923) (lf 15301640259) (lf 1543675923) (lf 1543675923)) (lf 97318524493969) (lf 13893165199) (lf 17114816699)) (node (lf 118209782145159) (lf 9076653868811560468630) (lf 68725987057755) (lf 3227941)) (node (lf 6509797393) (lf 9298023808194401632412) (lf 1153045214564942032) (lf 9664266256))) (node (node (node (lf 13356032135) (lf 125355600674856) (lf 13356032135) (lf 13356032135)) (lf 1925293) (lf 1035941177349128326) (lf 140753462198448)) (node (node (lf 10182728842672787832836) (lf 876616) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1466419) (lf 15101206673) (lf 9445872513899808129212)) (node (lf 120407194837147) (lf 4228358203) (lf 16980353229) (lf 3162431)) (node (lf 29140078338053) (lf 69823216672799) (lf 1892455) (lf 10201137176))) (node (node (node (lf 84122371432581) (lf 15772057652) (lf 84122371432581) (lf 84122371432581)) (lf 12684992677) (lf 1925339) (lf 2023651)) (node (node (lf 12147925125) (lf 139653010145376) (lf 12147925125) (lf 12147925125)) (lf 32988906012692) (lf 14832672917) (lf 9408965512754617893054)) (node (lf 103914386186381) (lf 68723839311931) (lf 69825364418639) (lf 3277139)) (node (lf 1026919682631049348) (lf 105015642808479) (lf 843817) (lf 13087506460))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x142248ec44d0a11 0xcf248fc4510ade 0xc7219ac3350d06 0xecc189c3130cf6) (w 0xce219ec0f903e6 0x7b4189492185d6 0x1ab4377492381f2 0x60a493c3df124b)) (q (w 0x99a494c27f0502 0x1bba1f5c3eb07ea 0x125c04c492b8cd2 0x1b8c33a86de925b) (w 0x1b8e2b9850e8dbf 0xea4497c34f062d 0x24ce2bb89269263 0x175e2eb86770bb9))) (q (q (w 0x9641ee82030645 0x1c7c39d874f03ca 0x4438b871d0e32 0x24d615880ac8bbb) (w 0x24de341868d0bdd 0x6140c5836d02dd 0x24ee33583249273 0x24f62ca858d0901)) (q (w 0xc9249fc66f0a15 0x250e08c894185c2 0x251634a86b70db1 0x251e0ad80e70305) (w 0x25260908127003d 0xbfa4a5c1190a19 0x253e1c3894d81b2 0xbc40b649518cde)))) (q (q (q (w 0x424371495385e6 0x1d1e3cf87468dc7 0x2556440862310f1 0x255e1a8834f10a5) (w 0x25661f483f304cd 0x256e35b87050db9 0x21724aec7a90ee5 0x1adc36e495f8a3e)) (q (w 0x1a741d5895a92c3 0x2596202826692c7 0xce24b3c51f11b1 0x174a4b4c6a30806) (w 0xd2c442496b8c46 0xd4c428496d90a6 0x1f624b6c96d0692 0x25b43eb87d3068e))) (q (q (w 0x25c633486ea92df 0xd343ec49738a12 0x1b6a4bac9570fa6 0x241413349778d6e) (w 0x1bba4bcc1e703de 0x84c133497b879a 0x25fe10d806092fb 0x23d24c0c70312c1)) (q (w 0x1ea439a49838bf2 0x1cc6398811c8e6b 0xc5a4c2c0f70fed 0xb2413349878d06) (w 0xa6c14b83229313 0x262e16b842a852f 0x1b7a4c6c2e10601 0xd4c427498f8c46))))) (q (q (q (q (w 0x1dda4abc95710da 0x96423687530f16 0x264e10b833a9323 0x265607582ef062d) (w 0x25ca4cbc0eb003d 0x108a255c4ab095e 0x79c18944af85ae 0x2666324865e92e7)) (q (w 0x1d524cdc3f70851 0xce23aac2590e4a 0x24ac284499d8d46 0xfbc10b8334933f) (w 0xedc34b86dc9343 0x269635d82669347 0x2612399c7a50e65 0xd2c435498581e2))) (q (q (w 0xd1442849a7909e 0x99a4d3c9a706a2 0x18a436f49a984ee 0x1a9c2fa49ab8aca) (w 0xedc18b49ad8432 0x84419a49af8d2a 0x26ce1fd82669363 0x26d60f782d70491)) (q (w 0xcea4dbc6b30ddd 0x1d4c12c49b98d46 0x26ee2ae89a28ea7 0x13d627a81630a75) (w 0x142a4dec2d70851 0x207c00f49bf9256 0x4ac0978125103f 0x22e44a48822824b)))) (q (q (q (w 0x1aa419d4125824a 0x4be17589ae8257 0x25260968123003d 0x226a4d7c2d7048d) (w 0x10aa4a4c8d51292 0x3fc4cb49c18762 0x270e2a186cc932f 0x169a4e2c3cd0645)) (q (w 0x66425d89c78a6a 0x1e9c3a549c98342 0x272e06f82590e52 0xbfa4e6c6c10d21) (w 0x6d43e749cf8cde 0x11b44ae879a93a3 0x1adc37a495d8c7e 0x1ce03987aa93a7))) (q (q (w 0x443a787a50e39 0xe8c1da826693ab 0x276634486fe93af 0x14224edc2e105f9) (w 0x154c29d49dd8ae2 0x18bc2ea49df82be 0x278617083228c5f 0x278e1d283b904cd)) (q (w 0xdc420349e58316 0x1c8a4f3c1a10336 0xbbc06747238e4a 0xfe413f82668e4b) (w 0xbac4908319062e 0x27ae178869093d3 0xbc413349ed8d82 0x27c61e689e093df)))))) (q (q (q (q (q (w 0x10924f9c6ad0d99 0xdec21349f587ce 0x12cc316848093ef 0x27e621c86650cbe) (w 0x27ee332827d0cb9 0x99a4fec65d0c6a 0x12cc33249ff8d7e 0x280e0e388b09403)) (q (w 0x10ac21483ad12b1 0x1c7c38e8010940b 0x199424886348e3b 0x5740ce46358cbe) (w 0x281e1bd86cc8e3f 0x1e8a4e6c4f11399 0x186c3304a098eaa 0x122624486c89417))) (q (q (w 0x283610f89ef0671 0x1a42507c2eb0629 0x99c50682f106e6 0x8541334a11843e) (w 0x28561e186ec9427 0x96250bc15d0311 0x186c36449d593aa 0x286e0fa8a0e9433)) (q (w 0x1afc50ec2f50d21 0x1d3e3a78258943f 0x99a3bac77508d9 0xe841334a218736) (w 0x57c29d4a238766 0x289e35e859d144b 0xbda514c27f062d 0x23414542f7819a)))) (q (q (q (w 0x28ae335897a8517 0x1eca516c0890315 0x1752517c07500e2 0x6ec3fd4a318c62) (w 0x19ac3774a33838e 0x1c6438b8010946b 0x1c66080850e8e2f 0x12024ffc61913fd)) (q (w 0xf2c1944a3782be 0x28ee35b86f69473 0x282251ec1091031 0x1bbc14e863f078e) (w 0xb841934a098dd6 0x29060dd87f4947f 0x1762521c1c710a5 0x19bc2864a45888a))) (q (q (w 0x29260ad8186948f 0x1b32525c08d0171 0x293e17f8a4d8cd6 0x2e2528c0930315) (w 0x3442804a5385a6 0x216c2b8886894ab 0x13bc179869094af 0x296e0ad80ce94b3)) (q (w 0x13bc1798a5d81d2 0x29861fe86fe94bf 0x298e442821910a5 0x54a532c07f016d) (w 0x57c0c34a678202 0xddc1ba869094d3 0x29ae15480b486ef 0xef2532c08914c9))))) (q (q (q (q (w 0x1afc5304a6d86da 0x29be15480ac94c3 0x25a2538c6690a11 0x2766094840313b2) (w 0xefa510c3a71441 0x12fc51b4a7384fe 0x10e449e81a1033a 0x16041e986ee946f)) (q (w 0x1994248865e94eb 0x29de15480ae8923 0x29e622685810a1d 0x10a421282c31441) (w 0x1a2413b831494f7 0x2ea53ec27d0db6 0x9742044a7f8146 0x4c0a04a8184b6))) (q (q (w 0x2340c54a83802a 0x1d403787be950b 0xe741d68266950f 0xbb40fe83149513) (w 0x17c19d4a8b84ba 0x10e44cb4a8d80ba 0x2a3e2e185ee932f 0x249a548c53302d9)) (q (w 0xb142144a938b02 0x10ac1f68a88952b 0x2a244fa4a978852 0x2a5c16882c504ce) (w 0x21fc49e881693eb 0xb444ac493d90e2 0x89a54cc4250856 0xcdc19c82a1025a)))) (q (q (q (w 0x2a7622485f69537 0xda45394a9f8c6e 0x10a2539c319062e 0xe9c51089590542) (w 0x10ac16789589543 0x28c1594aa3884a 0x2a844ac82c3154b 0x2a8655183a71442)) (q (w 0xf9c1f682d104cd 0xcda553c4250856 0x1c4c32f4aa9843e 0x2ab61f382669557) (w 0x1b7a557c15d06f1 0xfc419b4ab18aae 0x5740c34ab38d46 0x2ade2ff88dc956b))) (q (q (w 0x16c1124ab98c0a 0x1b6a55dc2a70662 0xa8c4d44abd8c46 0x2afe02985f29353) (w 0xc5c18e82ed1351 0x2a40d0431d8856 0x2b0e2b481a09583 0x1bda562c0330bb1)) (q (w 0x2b1e34f85f70d0a 0x2b2633b868d0629 0x2b2e33b868d0631 0x198a391c7230021) (w 0x2b361628429055e 0x2b3e2e186a50be5 0x2b461bd83c30849 0xcea569c2c51441))))))) (q (q (q (q (q (q (w 0xfb45104ad58446 0x2ea56bc42b0852 0xda42044ad9813a 0x26ce20089b295b7) (w 0xc6256ec69d0631 0xcda56fc69b03ee 0x1adc20086f70556 0xa9c19d4ae18d46)) (q (w 0x198a571c2eb1242 0x1a7418b4ae58c36 0x2ba63538aa895cf 0x2b6a575c6a71241) (w 0xc6256dc92115c6 0x4c0a24a299452 0x26cc4904145802a 0x2b8c4f48ada95db))) (q (q (w 0x2bb24f4c2eb062e 0x27fc37b4adb8d46 0x2bbe4ac842895db 0x2bc61d7839f04cd) (w 0xf0612d82610781 0x17b2579c6890ded 0xfbc19a4af58b86 0x2be635686ec95ef)) (q (w 0x1fe257dc6ad14e9 0x27fa57ec899071a 0x2bfe37e86f90c92 0x1aac19283c30df1) (w 0x4a44b44b018cd6 0x259457f4b0385d6 0x259634f864114c2 0x2c1641781191131)))) (q (q (q (w 0x2b4e56b8ad3154d 0x2b5e1d382d10855 0x1b64583c6850bb5 0x99c1fe86f89613) (w 0x184c36d4b0b93fe 0x109418b831d0d12 0x19f437e431d8756 0x160449246fb8df6)) (q (w 0xdc14081fc8dfb 0x24d62628934961b 0x29da496c0391259 0x15c5374a7780ae) (w 0x1b0e30c86c294df 0x171222fc43908bd 0x10e422e45c5887a 0x111e21b844688bb))) (q (q (w 0xbda230c43908c1 0xd1458142f786ea 0x24c6077893086eb 0x83a310c60b0c41) (w 0x744106420f83a2 0x13a621984e8841b 0x18fa22ac43108a9 0x183c2e0463f8c1a)) (q (w 0x7960e781e48b83 0x18ba4d0c1391341 0x1a4c518462f8d26 0x291634c8a449463) (w 0x28e253cc10914f1 0x1a4c5844b038232 0x29f61da8a7c9613 0x27e2506c6a71419))))) (q (q (q (q (w 0x15fc255425f84be 0x27e63538a108957 0x422eec1cf0bb9 0x1c6c00847218e42) (w 0x1c6e3a582588023 0x9623a5c74d04b1 0x1dc423642598ea2 0x1d463b9846c8e9b)) (q (w 0x11b23b8c77708d9 0x1df4274446d8ef2 0x1dde3bf84e88ee7 0x1702274c77b09d1) (w 0x1e442e047798f1e 0x17063c685c08ef7 0x1cba3afc7a70ebd 0x1e9c38d472f8f4e))) (q (q (w 0x1d363d3874c8e37 0x1702274c7a709d1 0x1ea439e45c18f4e 0x1df63d487968e7b) (w 0x1d2a008c7a90021 0x1ea43a8474b8f52 0x1cae3d2872a8ea3 0x1d1239fc7a50e7d)) (q (w 0x1e943b647458f4a 0x1dfe3d287928edb 0x1de23b9c7a50ee5 0x1e7c12c47798f4a) (w 0x1cb63c5872c84b3 0x1e0a39cc78b0e71 0x1e2c3c447838f16 0x1c863c587208f13)))) (q (q (q (w 0x1da23b8c78b0ee1 0x233400f47698ed6 0x11de23b801e8ed7 0x7a21dc43b003d) (w 0x20f400f4437886e 0x1e36465801e8f17 0x7a216c42d003d 0x10f400f44398872)) (q (w 0x11c6238801e887b 0x7a23ec47d003d 0x230400f478f90ae 0x1e4e45a801e8f23) (w 0x7a3cbc89f003d 0x235400f479f91a2 0x1e9e45c801e8f4b 0x7a3d4c889003d))) (q (q (w 0x1f7400f483d918a 0x215e45e801e8fbb 0x7a438c871003d 0x1ffc00f47bd8f7a) (w 0x7600e8480803f 0x120200bc0170901 0xd1c4d0401b8036 0x1dee0ea877a8903)) (q (w 0x1de22e0c1d50b81 0x1a5c53e477983aa 0x222650683348fff 0x227e09681230f2d) (w 0x22d6302860311b5 0x22e617282e313a9 0x22f618282ff03b6 0x28a4460c03103f9)))))) (q (q (q (q (q (w 0x48c21b48c58632 0x46419248cb825a 0x1a9c2f948cd8796 0xeea46ac21911a3) (w 0x1b6433386bb059a 0x268634986230dbe 0x17541768627077d 0x1a6c56583130632)) (q (w 0x136432e49d583de 0x164c00d4a0d8c4a 0xa1c36e4a118b16 0x2c3e1ef894294fb) (w 0x2c460f782ef0631 0x197a4cec9b31339 0x113c38e4b138c82 0x2c56285850f09ce))) (q (q (w 0xc6258bc2e11199 0x18044844b1983da 0x18044104b1b91ca 0x18044454b1d904e) (w 0xe343fb4b1f9122 0x180443c4b218712 0x18044714b2390e6 0x48c4384b25920e)) (q (w 0x8544ff4b27825a 0x2c4c37b85ef0c4e 0x2ca62e1869f0c82 0x1904595c2190bdd) (w 0x2cbe35185c3165b 0x10a2598c5630dbd 0xb3c5564b3387ea 0x2ab621584250586)))) (q (q (q (w 0x1b7259ac3ed0851 0x18dc3764b378ac6 0x2ce634286ab0bee 0xbb459dc03b0629) (w 0xa8c1338a8b9516 0xc7421584250ffe 0xc4c586818a8fff 0x1b7413e89a4967b)) (q (w 0x1adc37c49a58dbe 0xeac34b87fe967f 0xbb454583168fff 0xb3c16182669517) (w 0x2d06081871c859f 0x26da5a1c3c30841 0xbb455749b78ada 0x166c27889de968b))) (q (q (w 0x4d406749df8d72 0x56c17784f3168f 0xba41924b4981ce 0x20625a6c1031697) (w 0x20c25a7c89b07ee 0x2d3e5a783ef07e2 0xc925a8c341141d 0x1aec36e4b538cde)) (q (w 0x7f613b81fc96ab 0x2d5e07580ff0859 0x5c00d801d0f2d 0x2d6e335832296b3) (w 0x1e925aec205064d 0x2d7e48c80170036 0x1bba5b0c3f7084d 0x42c5a04b6387b2))))) (q (q (q (q (w 0x2d9608383249683 0x182c30886cb1225 0xe5e3ac839696cf 0xd7c1f282590ec9) (w 0x2dae01c844696d3 0x3f40c58501092e 0x18443644b6d8d3a 0x2dc635886cc96df)) (q (w 0x2dce14882930dd9 0x2d6e148828f16b6 0xc5a5b0c70916c1 0x2a925bac2eb0682) (w 0x1c044e94b7787fe 0x2dee2018b3e96f3 0xfc421183a715fd 0x1e7a5bec7090682))) (q (q (w 0xca25bfc13f026e 0x2dba148c291051e 0x9b43684b6f8c16 0x2e0e1bf8b709703) (w 0x2e1640d85a31161 0x283a5c3c6410cc9 0x2e261a086970756 0x22725c5c3f10845)) (q (w 0x1b725c6c8cf0e1e 0x1baa5c7c31b0d12 0x1bba5c8c6110c1a 0x2e561e38b938d6a) (w 0x2e5e380870f1161 0x2e5c45787091235 0x2e3e34b8b8e9733 0x14025cdc6410df5)))) (q (q (q (w 0xf421b4b9d89d6 0x2e8610f833e973f 0x5c00e801b0f21 0x2e061378b809747) (w 0xc9a5d2c6410dfd 0x3f42804ba7845e 0xf0c3774ba989d6 0x2d664568b589757)) (q (w 0x198a5d6c79d0c7d 0x15d43774baf85a6 0x2ece35a86ec9763 0x274a5dac107064d) (w 0x18ac4bb4bb78c8e 0x2eba5dcc697076a 0x135c05c4baf8c6e 0x18dc50a4bbb814a))) (q (q (w 0x190c22b84c6942b 0x2ef62d080a509ae 0x2efe3d685630f91 0x1a5c4b0c70112c1) (w 0x2bfc16884269783 0x18825e1c70907ee 0x18fa5e2c7710f32 0x2aec28b4bc78f46)) (q (w 0x19042f74abb8dfe 0x191410f85ee9793 0x2df41688afe9797 0x2df638486a307e2) (w 0x7400b801b0f4d 0x180c4744bcd91de 0x2f4634286fe979f 0xc925e9c6bb0dc1)))))))) (q (q (q (q (q (q (q (w 0xfac57f4a2b9456 0xfac5764bd58e12 0x2bb638482d1058a 0x1a741d480fd16e9) (w 0x2f6616d842697af 0x190457686410921 0x18dc3754bdb8e12 0x17b4155826697bb)) (q (w 0x18ac34286bb0be6 0x24aa5efc6df0dba 0x135c05b4be18786 0x1aec36d4be3814a) (w 0x2f9e32285f497cb 0x99c4eb862b0db5 0x2fae00d8b9e97d3 0x17b25f6c017088d))) (q (q (w 0x1dc25f7c6f50d0a 0x1dd25f8c5750ada 0x2d7a5f9c5750ada 0x20725afc919003a) (w 0x1bfa5fac8d30b46 0xabc5104bf7897a 0x2a865518aa114f6 0x2fe616882c504cd)) (q (w 0xc625dccbb907d5 0x3fc00f4bfb8d12 0x2c340c14bfd81fa 0xb1c05c4bff8636) (w 0x300e35786c89803 0x28aa5fec0eb17f9 0xaac1124a2b879a 0x1712602c5f30bda)))) (q (q (q (w 0x2cec18b45c58c2e 0x301e35686ea9677 0x62a4fec64713f9 0x157c4a24c09811e) (w 0x28c05c4c0b8c52 0x101437b4c0d858e 0xffc5544c0f8c92 0x3f451183169553)) (q (w 0x304e04e80b49823 0x3056586868f0635 0x208a60bc4ff0635 0x180442c4c19820e) (w 0x41c1e583249837 0x307e24a8446983b 0xc8a610c6bd1449 0xc9a611c3c90412))) (q (q (w 0x1d3c3908b410416 0x2243cb4c258ea6 0x309e05d80bd013a 0x30a603d80810f2d) (w 0x2d6427885511841 0x30a461384dd09ae 0x2e143dc8b4905b2 0x71451988531036)) (q (w 0x1b9445a81c7035e 0x217a610c5ad0e2a 0x17e44304c1b9836 0x2ec01680b89853) (w 0x30b632086609857 0x201a617c211066d 0x30ce4008c318c02 0x30d645386011141))))) (q (q (q (q (w 0x1b2a51cc1071471 0x3240b74c378712 0x30ee3ca86209873 0x140261ec11b0419) (w 0xb404d4c3f8ba2 0xc5a016c0b90176 0x1a5c18e4c4181de 0x310e3518a3a863b)) (q (w 0x311609081270f1d 0x1422623c70d0db1 0x188c36c4c498ad2 0x2bc45fc8b349897) (w 0x2b52626caa7073e 0x12cc22e4ad58d4e 0x314631383ea989f 0x314e34f864115d9))) (q (q (w 0x2afa62ac36d02d9 0x18943334abf80a2 0x316610e833498af 0x313262dc7051475) (w 0x28c0cc4c4d8e1e 0x2b5c1f5842498bb 0x21642fe886098bf 0x318e56585d898c3)) (q (w 0x1752632c08d0179 0x1752633c62703ea 0x4e43c74c698b86 0x16c1134c6b8266) (w 0xec42b1895a98db 0x414086872298df 0x31c63ba846d162a 0x10aa255c4ab0961)))) (q (q (q (w 0xb3c21044b1859e 0x283c1f389a898e7 0x286e1d98a1a98eb 0x31de0e881d30645) (w 0x10c463cc10f0a19 0xd344c54c7b8866 0x10941b889a89317 0x170c3484c7d8856)) (q (w 0xc5c1778b9e98ff 0x57c40e4c818626 0x6ec3fe4c838ffa 0x321e0e3889c990b) (w 0x32260d781bb1905 0xea4640cc810a01 0x31c2164c8b81fa 0x322664488ba991b))) (q (q (w 0x682647c6490df5 0xfd437d8c918562 0x40408c88d3103a 0x146c45b850d13ba) (w 0x3232649c4330862 0x27744694c8d81ea 0x324c45b8705192b 0x23242188af10a36)) (q (w 0x277445b4c938866 0x234c21984310a36 0x14cc29a8c9312b6 0x77442a4c93919e) (w 0x1a546494c9786a6 0x1ab44694c93919e 0x10d421986710e12 0x1a744374c9985c2)))))) (q (q (q (q (q (w 0x17e44614c999932 0x1ab446986f50c82 0x22fc21a84330ce2 0x1a7443782e10d32) (w 0x22fa64cc6731932 0x111417e8153192e 0x1ff421683930066 0x46440e815f02ce)) (q (w 0x146c45b850d0202 0x10c41708c8d0a02 0x14cc6498c990866 0xce29c85370a6a) (w 0x22fc64bc6011165 0x59c0d4881c9937 0x14043fe8445085a 0x326464d8c8d1916))) (q (q (w 0x14dc29a85331926 0xcc437834f0a72 0x14de28f88ba8067 0x22fa019c8870066) (w 0x18040318855136a 0x10bc21884650c0a 0x26d663d88b6885f 0x1f6c4438c8b8a32)) (q (w 0x3643fe4c938066 0x1b741bd83b105fe 0x326620688cf171a 0x2c041fb81071039) (w 0x1ab446986a10df2 0x1f6c6498c889603 0x180445f40338066 0x320a649c6231913)))) (q (q (q (w 0x22da641c1b50382 0x147c3ed4c9d8a32 0x327e219843118f2 0x6b428ec51d0fb5) (w 0x1ff40dc851c9943 0x22dc650881d02be 0x137c2df451d993e 0x22ea651c70d1943)) (q (w 0x22744438c830a3a 0x10c44a540338066 0x322c3ed451d8866 0x320e443851f1297) (w 0x12725d2c69f1749 0x5c2b0844309ba 0x1b4404480a50c36 0x23240e4840f0f76))) (q (q (w 0x10b42d783c30342 0x15a40e087fd02b6 0x10c428685090202 0x28c4f24c8b8866) (w 0x1bea4f2c8c90112 0x279449a4ca58e02 0x684080850c926b 0x158c2168ca5126a)) (q (w 0xf0c219843102b6 0x24d61e688d3191a 0x1ff2652c7010db9 0x322c46789350382) (w 0xedc516842c926b 0x1ff43dd815b0ac6 0x24d2645c1c10392 0x24d621984311892))))) (q (q (q (q (w 0x31261a881ef0625 0x329e34f86410de9 0x32a6219843113b9 0x62c1aa82bf13c5) (w 0x27940448153016a 0x2504216810100fe 0x1eec437815b0ac6 0x7040e48c8b0ffa)) (q (w 0x227464689351192 0x272a1aac8870066 0x7042d78b81051e 0x19c420882ff0d62) (w 0x10cc170838913c2 0x3c00388c71076 0x18144594007886a 0xd4441dc855001f))) (q (q (w 0x56c216807f02a6 0x7040e487fd0f76 0x404003886f191a 0xd54467850d0a12) (w 0xcc2198431126a 0xd5644e8887028e 0x22741aa81b51039 0x231e28d88b686ab)) (q (w 0x14321aac8bb06aa 0x215249ac4330862 0x147c1aa49cb8c0a 0x279611985ee86ab) (w 0x191c5c0c5930df5 0x7400b842c9917 0x32ae34d8b10991b 0x1eec0a980851395)))) (q (q (q (w 0x32b61a7842f09a2 0x32be1b683a902d9 0x1b7a658c60310a9 0x1c4c2df4cb38762) (w 0x32de16b899a996b 0x1474469881d0e12 0x146c45d88b713ba 0x3c42a83530a3e)) (q (w 0x1b7265cc4330862 0x32e44434cbb8762 0x31f4189435586aa 0x5ac15e8aee98fb) (w 0xdb41d483a71442 0xc4a63ec8c918fa 0x32c265cc1ef069a 0x20ea65ec42d03da))) (q (q (w 0xd3463e4cbf83de 0x6ec45d4c7d8e26 0xea43fe8c7d1983 0x215434e834d062e) (w 0x32f445f80cd0c06 0xd543ed8cbf117e 0x32e441d4c7d8066 0xce0198c9b195e)) (q (w 0x33418c834d1075 0x31f464d869b0066 0x169437d403396ae 0x158c37040cd8c8e) (w 0xebc36d4c7d8d2a 0x32be31886930d6e 0x19c2625c6991895 0x32f621a84330d56))))))) (q (q (q (q (q (q (w 0x1ff462585571981 0x10345c682e1197a 0x1aac64c4cbf8d8a 0x1b1465f85630ce2) (w 0x1a6417084350866 0x2fd60d78bf4997f 0x1aac3848cc19602 0x2c02661c6ad11a6)) (q (w 0x330c45d870b0b22 0x19c435586ad11a6 0x31ec45b84350866 0xb8464d8cbf119e) (w 0xd543ed803310de 0xb844a64033910e 0x26ee35b89ba8e17 0x252e44383551295))) (q (q (w 0x22744a581c71175 0xce1aa87db0066 0x54a1aac2e116c9 0x7243dd494b810a) (w 0x1ab44bd4cbf80fe 0x331e1ef8354998b 0x1752664c13b0a2d 0x71c3ed4ccb8c46)) (q (w 0x333e2b88cc4999b 0x2a3a668c2e105fd 0x22fc34f86410436 0x17f430088551186) (w 0x91a669c8b30c0a 0x325266ac07d06a6 0x3256219843119a6 0xca669c38705fd)))) (q (q (q (w 0x1ec56c4cd7992a 0x10bc26484d10f76 0x24cc437881d069a 0x234c356867105c2) (w 0x21545c682d70e12 0x227421a84330c0a 0xcc6668ad99166 0x17f44614ccd910e)) (q (w 0x10cc170867099b3 0x25642104cdb886a 0x335c4638ccc99bb 0x146c64a88b6999b) (w 0x6bc40e4c958066 0x1eec268842e99af 0x23241a68cd71542 0x10be459860510aa))) (q (q (w 0x1ff266fc4c90b69 0x13240dd80bd0302 0x3302670c53d0b6a 0x1ec6708c990d5a) (w 0x21540e287bb05ae 0x31ec35588b7001e 0x10bc43782e119b6 0x330c45b400f8fb6)) (q (w 0x21bc4678cdb18f6 0x1b6a3ddc69d0d2a 0x324c299856318aa 0x2c0446788b31932) (w 0x1eec1708cdb0d56 0x21ba580c5690032 0x3c4da8b01085e 0x22ca007c7db0f76))))) (q (q (q (q (w 0x3c64347bb8bfa 0x333464a87db0066 0x327c443400f910e 0x22ec64e800f1176) (w 0x15642df400f801e 0x26d616b86668067 0x3232580c6bb17f1 0xa9c2144c558036)) (q (w 0x188c5f24c878482 0x31564648c5497cb 0x10aa646c05b0489 0x1a4c55e4c9585aa) (w 0x32661e68410957b 0x14ea637c69518dd 0x1bea64ec58b0d7a 0xc9264fc4b5096e))) (q (q (w 0x330e1708cc1879a 0xe2417e4ccd821e 0x137404780bc99c3 0x22ec2b18c8499c7) (w 0x324c4594c859906 0x197a642cc850dbe 0x1c2c3fe4c93896e 0xeac1d88ce590de)) (q (w 0x233c5c68c8506f6 0x2f52642c89d110e 0x1a84464825b17ea 0x2a246724ce791a6) (w 0x23241bd8ce71442 0x22ec63d88b7113a 0x22ea672c8871906 0x335a5facc8317ea)))) (q (q (q (w 0x1a8444e8bf51786 0x22ec63d88b711a6 0x2fd667288871906 0x22723adc72b0eb5) (w 0x1ab466d886f085e 0x320c45d8c8517ea 0x2b64443442f910e 0x2c6256ccc831176)) (q (w 0x22cc3028855069a 0x2b645ab8b47085a 0x207443782df0d3a 0x1ab44998cdb0ce2) (w 0x13ac217870911a6 0x22746428c7b116e 0x221c00784350866 0x22ec0e38c831176))) (q (q (w 0x170c2e9442f9906 0x2d1e325865e95b3 0x2e3455e8af1058a 0xb8465e81c1113a) (w 0x1b1464188bb1192 0x1f6a5abc8870c46 0x21ba5c6c42f0a36 0x170c2ea81ef16ae)) (q (w 0x18142fe88551186 0x22cc30088bf0c46 0x31542b187fd0d2a 0x22725abc55f0a9e) (w 0x14244634007800e 0x10bc3ed84330862 0xf0c1fb800697eb 0x10bc4438c831176)))))) (q (q (q (q (q (w 0x24d440e8101033a 0x15a428d88b70a3a 0x10bc3ed800f17ea 0x1e66d86ad11a6) (w 0x2d5e5ab88cf110e 0x272e0a983511395 0x321621787db009a 0x32142168cbf1395)) (q (w 0x66c656889d0e4a 0x147449a881d0202 0x146c27b88b3116e 0x21bc07b8bf50ad2) (w 0x320c45d800f16ae 0x13de21787db110e 0x272e03e80830859 0x9125abcc9f0cc5))) (q (q (w 0x2c444e54bf58436 0xd440f7869b0492 0x9144be842c990b 0x9e44e58a4505da) (w 0x32145888acb0632 0x325c45f81ef1892 0x23241a880f70d3a 0x25f641d842f0fb6)) (q (w 0x21ba624c2250bdd 0x233c443897d000e 0x278c0788186800f 0x3c464819d080a) (w 0x1c27b842f0fb6 0x147440e89dd11a6 0x14242b489350202 0x320c45d8431110e)))) (q (q (q (w 0xfdc0ce40078866 0x1c3fe81c1113a 0x234c40e81010ad2 0x277428e89350a12) (w 0x221c00784330862 0x22da003cc831176 0x26a2003c007171a 0x91c19d833505e2)) (q (w 0x215410c834b048a 0x23242fe86051186 0xbcc19d400f800e 0x215410c89cb085f) (w 0x1c2fe86051186 0x14762ac898089ef 0x99a443c6a71185 0x17bc5308627043e))) (q (q (w 0x232434c86410ba6 0x20742e180070d4e 0x233e2b485370ae6 0x142249ac69312d5) (w 0x10c428d88b7119e 0x13dc00748cf8866 0x10c44ee8536801f 0x233c46988c70866)) (q (w 0x233e386898e89ef 0x1b624b5c6a9067d 0x1a4c35b86230e02 0x13dc3dd88c292fb) (w 0x207432089d889ef 0x15a42b8857311a6 0x230c28480070d4e 0x22fc2fc84330862))))) (q (q (q (q (w 0xd2c65849cb89ee 0x13dc45f80071396 0xfc419a44f7918e 0x155c3818944917f) (w 0x13de27b8536918f 0x2b7229bc2190675 0x221c00749cb81ee 0x1422007c0070bfa)) (q (w 0x3c45948878b02 0x3c1a5883a801f 0x1114644400f800e 0x1c00788cb1166) (w 0x1a6c18c400f89ee 0x38c18c44f785d6 0x1bd241dc69b03de 0x164c5db48cb8b22))) (q (q (w 0x2b7614081f893b3 0x33625c6c5ad0a41 0x6825dbc0070432 0x17cc25e845d00b2) (w 0x1a342fe88c30bde 0x2edc2b48007067e 0x1a9c66c4bb79166 0x189c2ea4c83800e)) (q (w 0x1eec46185c3190b 0xffc1fc826703d6 0x181442a8c83176e 0x1c46486991166) (w 0x42440e81010a12 0x1f6c21884330a1a 0x1eee64d88b7001e 0x2ede3518403067d)))) (q (q (q (w 0x2962641c343062d 0x2e7c1338c550d82 0x17542e981eb0882 0x325e34c80071192) (w 0x189413389ed18a9 0x116c3228c970c4e 0x1a6456785ef08ae 0x13ac35488c90b86)) (q (w 0x215464480070432 0x1eec4598cd90c0a 0xd0c0f784f68f77 0x11bc26989fc89ef) (w 0x24fc19349ed8e0e 0x2d161fe8b4493fb 0xb1c13389ff1446 0x2744bf4c5585a6))) (q (q (w 0x23c0c2497f88b6 0xbb418a4c898ab6 0xaf44c44c9783de 0x1914160865e9313) (w 0x91a64dc6df13c6 0xcda656c2150582 0x1a7c2f64cb18d4e 0x17c4352845c997b)) (q (w 0x14942364cbf8bde 0x1a9c4f54cd78916 0x190434f85f493d7 0xf5c1ee899099b3) (w 0x339e01e81f899cb 0x1eba674c5c311a9 0x2742675c1c9036a 0x1c3c36f49d1838e))))))))) (q (q (q (q (q (q (q (q (w 0x278c5e94ced8762 0x743ee4bd384ce 0x33be3f580170036 0x33c627780eb0e49) (w 0x310a679c37102d9 0x24fc1924c439366 0xda41334cf5821e 0x1b7436c828719ef)) (q (w 0x9c3918cd699f3 0xbf436682ff0d96 0x22e645c82fe99f7 0x1ab467ec3931385) (w 0x34061c886cc99ff 0x176a681c0f31451 0x2d740f24d058c66 0x1d3c390873f0236))) (q (q (w 0x9cc3684d078ea6 0x1432684c39105fa 0x342e08d83270092 0x34361e68571137d) (w 0x343e0e781d319c1 0x26fa688c2311065 0x2112689c58107a6 0x17fc2fc883309ee)) (q (w 0x345e075878a9a2b 0x2c62617c3ed185d 0x264a68cc69d01fe 0x48c3c54993827e) (w 0x3dc68a4d1b825a 0x346a68ac6a7108e 0x34761a182eb1a32 0xc4c124827919ed)))) (q (q (q (w 0x347e42481ed0106 0x34861a182eb1395 0xdc44f48679019d 0x79c56d826707ce) (w 0x212468f878b1a42 0xcec10b892115c6 0xd0c68a82eb1a3a 0x38c079878a8cf3)) (q (w 0x347419d82170cf2 0x19e61a182eb1a2a 0x3ac68acd190f15 0xd0c175833b042e) (w 0x7b401782449a3b 0x20e4689884c9a3f 0xc3c0f38c751366 0x91412388130622))) (q (q (w 0x4fc02781391082 0x21241988d1f0f16 0xc4606281010686 0xc4419b805b1a29) (w 0xd0c1758d1d018a 0xcc62fc88448623 0x13c1228c7583de 0x3141998d1f0f16)) (q (w 0xc4435388470686 0x1a9c63a88468667 0xfb44d84d158622 0x212468a83151442) (w 0xc44339834305d6 0x6e43f94d158666 0x19e43e888491446 0x19cc18a8d151072))))) (q (q (q (q (w 0x19e61a182eb0622 0x84419a82a30481 0xcce19983430cf2 0xcca33cc1091a25) (w 0xc44353884718ea 0x2114300883e8623 0x3462188c31109ee 0x142a199c34305d6)) (q (w 0x87c54744f78ad2 0x31d62ff8832951f 0x20fa68ac76d0f39 0x34864198d1d8c0a) (w 0x137c05d43118622 0x25c64b8850a9a47 0x7bc692c62318d1 0x17f442288471a4f))) (q (q (w 0x1e2a694c6970c02 0x34ae00b801b003a 0x34a4696c6051065 0x34be08783269a53) (w 0x28ea694cd29107d 0x2712698c6410d3e 0x25fa699c1d303a2 0x1a1c28b497f80f6)) (q (w 0x16846954d358dfe 0x34ba69bc8490b36 0x1baa69cc1d303a2 0x1ec269dc6ad0ae2) (w 0x4041a8894b0392 0x7441888837064e 0x1f4407b8d2d03a6 0x20fc18888371a72)))) (q (q (q (w 0x34fe34f86f89a7b 0x34f669e851f1085 0x20dc69e8d390fa1 0x14644204d3d8622) (w 0x189c4ff4d419a7a 0x19d40f782150baa 0x30842f78d210d0a 0x190437f86fb0d0a)) (q (w 0x168c3508d29081a 0x35044218d3d1082 0x28e44098c770786 0x20dc699884d03a2) (w 0x20fa188c7d10622 0xc444234a398bfa 0x34f4420851b1472 0x308630088448623))) (q (q (w 0x189c5108c9704cd 0x7bc12085d5042a 0xb5c34d85c3069a 0x180430288451066) (w 0x34a618888391092 0x20fa5f3c21517cd 0x12cc65f4d299a52 0x190431a4d338be2)) (q (w 0xe6c64b4d3d8e12 0x1e2a6a0c34d0d36 0x1a6c5888acb158a 0x2624120824900a2) (w 0x20e41a688491a82 0x345a562c1ef0622 0x9040288ac5005e 0x7bc6a089890492)))))) (q (q (q (q (q (w 0xc4441c8849069a 0xbe694884718ea 0x2b5c51083eb1529 0xbc198431198be) (w 0x1fca017cd29108e 0x34407883030726 0xbc41a81cf03a6 0xcc61f889bc8607)) (q (w 0x2b162f784bd08b9 0x4b4588c07d02a5 0x20c179878a98bf 0x86462f81530676) (w 0x6cc3d84c758d4e 0x346c0948a651026 0x117425f84b318ea 0x317e62f850308c2))) (q (q (w 0x17f44238ce91841 0x308628f884318be 0x317e0e981d1064d 0x108415a82d71a21) (w 0x54c0318c770786 0x73c0e88c5f0202 0xd4c6964c5f9072 0x20ca62fc83918be)) (q (w 0x20e41a486051842 0xe4c3f98c5f106e 0x20fc68782fd06f6 0xbc41a81cf0606) (w 0x343c41a430383a6 0x5242874c21805e 0x190c55f845c98bf 0x33a416b85ef048e)))) (q (q (q (w 0x211441985c30432 0x17f43008605108e 0x2b1656288d498eb 0x20e42818c75107d) (w 0x28e44234c759842 0x348251ccc750d4e 0x308441c8a39068e 0x2ca46288b129473)) (q (w 0x28e4697883698a3 0x74c0e883030fa2 0x314c3848c508607 0x211c41988451072) (w 0x17f430286011842 0xbc419b4a399092 0x73c0e9830098a3 0x211263ac02f106a))) (q (q (w 0x1fca687c603157a 0xdec1c386dd0ac6 0x345e34385009a23 0x20d268dc3530849) (w 0x344634a802f1a22 0x27c442686b705fa 0x20d4181884b039e 0x34860e981d1005e)) (q (w 0x109c4198b011a1d 0x212417e837b1a36 0xf0c0178835039e 0x74c690883918ee) (w 0x33a580c3031096 0x1c3c425416582ca 0xafc53f4d0f8606 0x27c4380884c9a43))))) (q (q (q (q (w 0x7445808d0f1072 0xbc41a83031096 0xd245534b018fa2 0x2112687c37b1092) (w 0x263c21f861b0b9a 0x1a1c2b185010dbe 0x20e41c38d110fe6 0x20d40ea81cf1a1e)) (q (w 0x212c34a837b005e 0x37a687c0d10606 0x3400283990eb6 0x1f423adc255049a) (w 0x74c17e83011a1e 0x20dc0178835039e 0x147c3e84d0f9602 0xc0c0bb875a9a53))) (q (q (w 0x103c08e89be8eb7 0x15c4006800b036a 0x1ca43978701109a 0xbf43ad838701be) (w 0x343c694884318ea 0x3400281d31602 0x20d4181884b039e 0x1a9c57a4005805e)) (q (w 0x17f409c8847146e 0x125c41f84470f16 0x14041e186370072 0x19a4271892b0dd6) (w 0x212c2b186951092 0x2e69c88370606 0x19c4355870d1a21 0x56c0c581d50016)))) (q (q (q (w 0xc0c4258563030e 0x73c17e837b01a2 0x31d406c87f303a6 0x19e4409802f106a) (w 0xffc0d0400b800a 0x1e2c1338139013e 0x70c3d88089011a 0x56c0ae800b0ad2)) (q (w 0x71c421818b030e 0x34e417e883706f6 0x34406c87f30ac6 0x74c33c8c751026) (w 0xc0c42581cf1092 0x2e002802f106a 0x62c3438b6b0a01 0x1fcc36e898f1356))) (q (q (w 0xbf406880d906f6 0x1a540e781d30602 0x1c44002802f106a 0x36181884b0aae) (w 0x142c3af83e31255 0xe640d781490eb2 0x31d406c8d3905fa 0x20e400688430ae2)) (q (w 0x9340e781d30016 0x20d4181825504a2 0x2a3a005c005005e 0x158c652400d8d4e) (w 0xbf406c837b0fe6 0x2c42686b70602 0x1a540e781d3000a 0xbc41a83031096))))))) (q (q (q (q (q (q (w 0x143c54f8970800b 0xcd419b81010d1a 0x34aa005c5710d4e 0x146c420411d9092) (w 0x123408e424d800a 0xb0432f86670c96 0x17542e9803d03f2 0x1a1435c83b913c6)) (q (w 0x21243118c4b131e 0xbf2128c693005e 0x20d40e781d306f6 0x158c1284255805e) (w 0x140421f85cc84a3 0x31d406884eb0d2a 0x1442081d5039e 0x211412a86df0c36))) (q (q (w 0x199a0eac56304a2 0x31d2128c62909b2 0x1f440ea87f301b2 0x212c0178835049a) (w 0x31dc41b41d59842 0x109c21583c3068e 0x20cc0ea883905ae 0x73c17e837b1a3a)) (q (w 0x7560e9802f106a 0x212a126c51b0fa1 0x9560ea8a390e02 0x20dc08e845719d1) (w 0x2e744e286b90882 0x158c31188390dc2 0x21040e981d10e1e 0x47634c81d5000a)))) (q (q (q (w 0x90417980310f15 0x116c289833b048e 0x1a941a38ce90432 0x1a42181c0051082) (w 0xddc17b815f0d86 0x61c24d8d3685ef 0x40417b819d0306 0x31dc19388130786)) (q (w 0xb5c1818837176a 0x954426811d0e2a 0x211435285c30d32 0x7442fe8601108e) (w 0x13ac06882fd06f6 0x1fcc00288410a32 0x1814419830101b2 0x20d40e781d303aa))) (q (q (w 0x14420824d005e 0x3c3ed4005907e 0xbe21a8778801f 0x170208ec4350ef5) (w 0x1c1465741cf886a 0x74e3808d3083a3 0x2d820eac69d1751 0x1a7c596424d85b6)) (q (w 0xbde3538aa884ab 0x286a181cc7b001d 0x1a4c5f244358d36 0x173635489928b83) (w 0x335a397c13b12fd 0x1a6c64b475b8c16 0x1dee1a8883a8ef3 0x2b4a3c5c47b13d9))))) (q (q (q (q (w 0x1a7c5ed47b18682 0x1f6e34e8c108fa3 0x2ee2188c7090621 0x1a7464047f38e12) (w 0x20ce15e8c869027 0x2fa241ac67d1671 0x1a8455d48378d2e 0x17c433f85f49073)) (q (w 0x17d6177877a8be3 0x24023bdc4750fa1 0x26323e8c5ff0c06 0x125c0c4483b83ba) (w 0x79c5c444978926 0x2e3c3438c3e907f 0xedc2b186dd0dbe 0x745f5484181fa))) (q (q (w 0x140401e8c1e9087 0x268c5c786df0d0e 0x1a542b180fd076e 0x211e55c8c60908b) (w 0x1ce54380730fbd 0x19cc32685930de9 0x47433848498cea 0x212e0f18300823b)) (q (w 0x3282426c70313a5 0xb4c333497f8e0e 0x125436f49938c56 0x27b63518b7a9347) (w 0x286e1af83610645 0xc4462807d0875 0x43c0a74a378d1e 0x1adc3828d3e9473)))) (q (q (q (w 0x2a7e4828ba2951f 0xed631583b50dbd 0x142a554c3511881 0x85c1224abb820a) (w 0x180c4344ad380fa 0x1f410982469603 0x7b40f387a504ce 0xbb4177834f1232)) (q (w 0x2cb407b8312965b 0x1e1c2c34b2d869e 0x234c48b87518ea2 0x2ce6226850c8f0f) (w 0x2dae08982e9064d 0x7b44de841f0491 0x26f620a8248883f 0x28844c482ab047d))) (q (q (w 0x26f420f4b7b8c2a 0x3dc04181ed0626 0x159c280441f869e 0x11c423e8437137b) (w 0x1a3c1778c8d171f 0xea41d5869d0632 0x2ea622385009747 0x2ee62bb857311e5)) (q (w 0x2ee441185711061 0x16c16b8cd49773 0x25e410a890097b7 0x20025f2c6010bfa) (w 0x2c741238be50352 0x48416b83a90736 0xeac34e8bdb171e 0x107c0a88ba30752)))))) (q (q (q (q (q (w 0x10ea5d1c0f7069e 0x107c5d184ef17b6 0x2f6e2fe890c9747 0x17dc4c48be591c2) (w 0x2e3c02d805d047e 0x2b2c341868f16f6 0x2e8c2fa81ef0632 0xd3c07b869d02a2)) (q (w 0xea41cd83ab083e 0x2c465888b8e96f7 0x17d40f783190d1e 0x107c1a780f70d3a) (w 0x2e8e5bd83a90756 0xc6434782ef1621 0x107c1a780f70d3a 0x2382588c3a90756))) (q (q (w 0x2fae4828be98c02 0x2ea2608c5fd121d 0x33c40b584730a66 0x3dc0a9416b89de) (w 0x5aa5d4cb7b069e 0x28dc5c7416b8d3a 0x26f251bc0f70d3a 0x193c2f84447888e)) (q (w 0x19842d38c90937b 0x12642478b8f8e12 0x1266237834f0852 0x140424a848d171d) (w 0x10a4223846f0932 0x33c40b5816712b2 0x2ea403e8a3709de 0x2c445f58a211312)))) (q (q (q (w 0xe6c1d48b7b1746 0x3dc34e83a70756 0x111e28d841f069e 0x2faa24ac64f0dfd) (w 0x126607b84471972 0x2c9458f89331639 0x2dd418b8cb9165a 0x1c24387869d01ee)) (q (w 0x126466e834f05ae 0x3dc18981e705ae 0x111c4c5834f088e 0x16041ef89be888f) (w 0x180447a44998232 0x236407b8cb9146f 0x28dc46c4b11888e 0x2dee0918856965b))) (q (q (w 0x1f442b85f502d5 0x91a0b5c0f702a2 0x17f447b4b8f869e 0x107c0b58b8f042a) (w 0x262451083a911b2 0x111c58888fb0736 0x215c2fa8a3682d7 0x107c22388d900fa)) (q (w 0x49c09088569623 0x2c445d1c153171f 0xd3c07b844702d6 0x6fc3f8416b883e) (w 0x6cc3d6441f8f5e 0x14da20fc41f0352 0x111e33d86730696 0x16fa588c55d0dc1))))) (q (q (q (q (w 0xcd25d4c4d90ab6 0x16d25f5c3ef068e 0x1dda610c5270a56 0xbac641452b8a56) (w 0xab41428cf6987f 0x6740cd8185030e 0x1acc2bc86ea855b 0x4242c089709883)) (q (w 0x4242bd850a98eb 0x31de49d86ec8af7 0x264263dc76f08a9 0x320600285790afe) (w 0x320e26d84d5002d 0x1402643c70313d9 0x2822646c6770d16 0x1445e4a09800a))) (q (q (w 0x1c5e0028716917b 0x1c8a008c0050021 0x1438e4723800a 0x1c8600287208e3b) (w 0x1d523a9c0050ea5 0x143a74755800a 0x1c6e002871a8e9f 0x9623a5c0050e95)) (q (w 0x1458a4259800a 0x26460028990962b 0x2d025b4c00516d1 0x146124b41800a) (w 0x31c60028c70984b 0x22e2648c00519c9 0x1467d48b9800a 0x160028d06992f)))) (q (q (q (w 0x832652c0e90f1d 0x1d4a3a4c7210e92 0x24dc19d4caf8e42 0x335e2e18b2a9973) (w 0x339647481dd10b5 0x1de03b87170e4d 0x1c9e0f287210e81 0x7400b801b10ad)) (q (w 0x1c8c2364cf791f6 0x15942a98cee99f7 0x343e544842a9a0f 0xfdc3eb89430f9d) (w 0x2782688c3c307e2 0x268a68ec20907ba 0xc412044938926 0xa1c0c549a3848e))) (q (q (w 0x284c2f84d298512 0x34b61a28ae29a57 0x1d363a687810a8d 0xbf417f80270e4d) (w 0xa1c13e84268e4f 0x1ab417f88829a5f 0x1422698c6cd0cd6 0x1cc269bc57f0896)) (q (w 0xd0c50747318022 0x86c22d85f29a73 0x15ac3ba4d3f8d4a 0x8444f74d438ade) (w 0x2b7a4f7c335133a 0x1bfa6a2c0f3068a 0x1a9c29b4d479366 0xb8408783248a6f)))))))) (q (q (q (q (q (q (q (w 0x1604084850a9a93 0x353610c85f69a97 0x353e30282d710c9 0x249266bc6a719ad) (w 0x14c22e4d519772 0x2cae3538b2a9aa7 0x27926aac4490be1 0x17b24f2c6170c2a)) (q (w 0x18546abc5ef00be 0x3bc3f54d598c2e 0x332622d8cc89ab7 0x27826aec5fd11c1) (w 0x1a642e94d5f840e 0xcdc63683389ac3 0x1ba6374832898db 0x27f26b1c69f0ded))) (q (q (w 0x23bc2b88d65821e 0x17c42f682010d4a 0x143a6b3c6170c2a 0x1c8c63d4d69821e) (w 0x35ae35686c898f7 0x1c6619f84490e31 0x23826b6c6a70bee 0x19bc63c4d4f9a9e)) (q (w 0x339c2e94d6f864e 0x139c3384d718baa 0x35d607681529ae7 0x316a6bbc1130a15) (w 0x18144704c5b8d3e 0x17402c89e69af3 0x35ee6bc886493cf 0x31226bec26313cd)))) (q (q (q (w 0xd144e54c4988b6 0x146c4774d7f85d6 0x36060e385710fd6 0x146c6c1cd5908b9) (w 0x360448c869f197a 0x11ec30a81c70fd6 0x23ec6a788ad0c2e 0x24144bc85d49b03)) (q (w 0x185c309826504c6 0x185c30a8b2a92f3 0x17c46be8cbe9657 0x2cac0da882d08f6) (w 0x22b447d86170c2a 0xc8a6becd7b1a9e 0x35f41008d85946a 0x225c6c08919079a))) (q (q (w 0x353c4568d7b1656 0xc4c6ad880c9afb 0xdec0e081c710fe 0x80411c841113c2) (w 0x1bfc4f285ef0786 0x2cac44b8d7d0d3e 0x185c30a861911f6 0x35ec6a788ad056a)) (q (w 0x3e4073876a93cb 0xdec1c68313101a 0x1bfc48a83c30822 0x185430c869f109a) (w 0x27946a788ad056a 0x35ec11982390436 0x10e407c816c8ed7 0x19cc0ce85ed018e))))) (q (q (q (q (w 0x6441898315105a 0xca41bd82df0202 0xf346c28c99138a 0x8cc3b58919080e) (w 0x1854100821b0472 0x185c23f826504c6 0x22b418f8d7b056a 0x2d4c63c40c79a9e)) (q (w 0x279c65f4191821e 0x24644778499105a 0x17bc2f8869f0d4a 0x11ec1318615018e) (w 0x31e6a7831f0c2e 0x20342f786731621 0xe241c38201122a 0x186420889e106f6))) (q (q (w 0xad430b86130c2a 0x1bfa132cd4f115a 0xf0c1e689190d3e 0x21fa203c6150c32) (w 0x101c4f280c704ca 0x225a063cd4f115a 0x31e6bd80c71656 0x1a7c48c83cd133d)) (q (w 0x23bc59585ef112e 0x185c30a805f08b6 0x15a46bd8d4f115a 0x1d2a132c449018e) (w 0x3612203c74304e2 0x1444063447f879a 0x99623d826508ba 0x185c30a86a71a99)))) (q (q (q (w 0x203630a85f08ed7 0x80465e847f1231 0x18543b58897101a 0x35ec6a788ad0c2e) (w 0x31e13280c70ad2 0xcda132c1290669 0x1a6c4bc447f85d6 0x1a84465476b920a)) (q (w 0x61a30cc6150c32 0x325a406c189006a 0x1cfc3a7482d8afe 0x19cc34183149197) (w 0x267e3aa87a292f3 0x197c063c0c717c9 0x1b2a4f2c6150c26 0x8044f849e78d5a))) (q (q (w 0x185459585ef112e 0x15c43774b118c2e 0x15c42da4b53879a 0x9961e182649a9b) (w 0x117a6a7c1dd05f9 0x1c2432f4d5b80b2 0x35ee06386130c2a 0x35f606d80d31849)) (q (w 0x1daa6c0cb410e9d 0x15c46b44be997d2 0x185c3098d609ad3 0xbfc138874e9ac3) (w 0x1b40a58b41131a 0x52e17088c90c12 0x180421f8d611209 0xf741eb814b08ca)))))) (q (q (q (q (q (w 0x32fc10089e1064e 0x2fa443f82e11a7e 0x132430b847b0c2a 0x1a9462488e10892) (w 0x359c2248d6911de 0x31c330861704c6 0x246418f86130c2a 0x21920a5cbe51af6)) (q (w 0x181443242638ed6 0x225c4708bdb1656 0x22b438988fb0296 0x1dae17182fc8297) (w 0x2f6e2ba86390dd5 0x52e3f5814b13c9 0x1f1a4f2c7eb038e 0x185433084df0386))) (q (q (w 0x1f1e47d80c70c26 0x1f1a5f2c71b0f29 0x52e0a587eb13ca 0x13bc179813314b9) (w 0x1d3c102871c8f8f 0x41408687228fd7 0x1ac41c186ca820b 0x29761a1892093cb)) (q (w 0x10a25f4c05d08b9 0x10c6b74c49868e 0x1d0a65fc10f008a 0x1d4a6b0c20d0e96) (w 0x31226b3c3d1078e 0x187c4c84c4987de 0x1c442ae8cb29af7 0x362610083289b0f)))) (q (q (q (w 0x98a6c5c4df0cc5 0x2384131c6050c02 0x11c089882c9b1b 0xe244f88325124a) (w 0x197c38689150d5a 0x184c3048615079a 0xb8447d80c71192 0x35744868b2b112e)) (q (w 0x363443f8d7910ca 0x184c30a8aaa905b 0x2c4248ac8fb018e 0x243441688ef0d4a) (w 0x21fc6bc88651aba 0x20b648a88ad1b1a 0x356423d850308b9 0x20b448c869f197a))) (q (q (w 0x18546ae890d0c2e 0x23bc3838618922b 0x23ec4168919122a 0xe140ef82fc8c33) (w 0x8343a1874b0022 0x1bc44ee82990bd2 0xf34089811b1256 0x18241708a2b13e2)) (q (w 0x18642b88b951192 0x18266c185ec83bf 0x2332416c0831ae9 0x15cc464c119127e) (w 0x245608d871c91f7 0x37a555c3c50e9d 0x1822588c7170e52 0x185c23d86150d3e))))) (q (q (q (q (w 0x278411682fc8c13 0x77c48c4d598822 0x2384131887f0c12 0x35e44328b2b112e) (w 0x77e4778d5d121a 0x8040a9810113f9 0x26342b8824701a2 0x138448c81d7010a)) (q (w 0x1a6433086090baa 0x21fc4708601120a 0x77c456835302d6 0x11ec23a861511de) (w 0x52c06386170c26 0x2cac44b86190b5a 0x35744868d7910ca 0x53a063c14b0a36))) (q (q (w 0x321a032c065021a 0x5dc208414b8b2e 0x98e138875283bf 0x41439184530a19) (w 0x15c154822688eb 0x2edc201847b8342 0x20445db87f08c13 0x14a433846138ff2)) (q (w 0x18262cb86088a53 0x142430ac4a9180d 0x165c4bf46178afe 0x219638386fa8c33) (w 0x21fe32085970806 0x1b2a44bc40303a5 0x52c45848ad8c3e 0x238645288851036)))) (q (q (q (w 0xf92477c3c315f1 0xfdc54749058ec2 0x246635886ca921b 0xca22f2c5e50ce1) (w 0x1a8c4884a8f8bd2 0x1d72595c33b0d4e 0x2bfa3aec39904b2 0xc1257fcbc3075a)) (q (w 0x22b25e1c38503c2 0x1c0c4dd48ad8716 0x1f8c3f787cd0fda 0x52c3e749bb8faa) (w 0xdd44124c878fae 0x31c1a28ada9abb 0x2cf61d98b3c9aeb 0x4be0778345025d))) (q (q (w 0x26e26aecd5d111d 0xdfc48c49b9868a 0x22fe1a488be86ff 0x24661d587110855) (w 0x35e61a483f10671 0x99a6c1c2230be5 0x31c19c83e707da 0x363e17589b89b1b)) (q (w 0x3646308860f0ce1 0xc1248cc34f1231 0x2d8a6c9c1d9070a 0x1acc2364b638d6a) (w 0xb840ec85dc9b2b 0x27403045dd83ba 0x1ad41af86ee80c3 0x19042e18cbc9b2f))))))) (q (q (q (q (q (q (w 0x24240a588269b33 0x35e26cdc89111ea 0xec44424d798d46 0x31c4d94d9d8ff2) (w 0x1dae1c1876a9367 0x176a6cfc3b1084d 0xc4a6d0c6930dae 0x15c1134da3869e)) (q (w 0x1c3438788a480af 0x2b7601b8adc9b4b 0x369e0ec838f0609 0x472061c1130185) (w 0xc9c19282070dce 0x1a7c2e18bc8823b 0x1a8c1f886f88dcf 0x36a638688769793))) (q (q (w 0x1f8a6d5c12d0f3d 0x1a142e94d5d9aba 0x1a7c327884c9b5b 0x2d2e0898b4a909b) (w 0x21ec4aa869315b1 0x31c1f5495590f2 0x99e063826687d7 0x22224acc0c712b1)) (q (w 0x31c4fc4889818e 0x28160638a0493f3 0x278a31ac0c70c69 0x31c51149e3818e) (w 0x28860638a209447 0x2a5a544c0c71511 0x31c54c4a97818e 0x259606389649533)))) (q (q (q (w 0x26a23d8c0c70f61 0x31c55349a9818e 0x2a8e0638aa2954f 0x2bc2577c0c715dd) (w 0x31c4eb4af1818e 0x2c2e0638b0a93af 0x2b6a4f4c0c713d1 0x31c53d4adb818e)) (q (w 0x2676063899c94f7 0x1ffa00bc0c7002d 0x31c55647ff818e 0x269606389a4955b) (w 0x6a167c0c7059d 0x31c00e401b818e 0x28460638a10803b 0x2bb25efc0c717bd))) (q (q (w 0x31c41b4aed818e 0x2f560638bd4906f 0x1f6a5f6c0c717d9 0x31c55047db818e) (w 0x2fe60638bf89543 0x1fca188c0c70621 0x31c62947f3818e 0x31360638c4c98a7)) (q (w 0x31ca4fac0c713e9 0x31c2584c73818e 0x33e60638cf88963 0x2622621c0c71885) (w 0x31c64d4989818e 0x31560638c549937 0x320a5e9c0c717a5 0x31c1564c83818e))))) (q (q (q (q (w 0x33760638cdc855b 0x34f2421c0c71085 0x31c6874d3d818e 0x351e0638d469a1f) (w 0x284a695c0c71a55 0x31c4f74a13818e 0x220c486887a818f 0x1cc2486c81710da)) (q (w 0x1e7a398c00f017e 0x1c4c3d849ef8242 0x21dc6ae88fe9b5f 0x36c600b88709abb) (w 0x20426d9c1390669 0x36d63fc87f106ea 0xe5a6dbc3c90ea5 0xf543a843978e36))) (q (q (w 0x1fba3a8cc911322 0x743d44c87990e 0x19145bb4db9802e 0x36ee10f82c716ef) (w 0x1e7a6decca30f6d 0x6c41e4dbf803a 0x31226e0c017003a 0xb846854dc385ae)) (q (w 0x32de65b88169b8b 0x10a421583a707d5 0x28841f584249b8f 0x371e6e382bd0592) (w 0x318e0f7869b18c5 0x1bec5b086491511 0x37261fb870905ae 0x36c600e801b1b61)))) (q (q (q (w 0x109421582c907d5 0x37360f58c849b97 0x28826e7c07d0451 0x31a419c1ef1066) (w 0x161a063c1290806 0x1082234c46708d2 0x26222c3c9591312 0x1fcc2574dd1873e)) (q (w 0x5c00e878e895f 0xeac38284ae8fe7 0x374e1d5898a895f 0x10ac21283e71311) (w 0x2bc44c48b349bab 0x323a59acdd5073e 0x37664eb8dd7880a 0x261a6edc40504cd))) (q (q (w 0x22401f49878ce6 0x37761c486d0807f 0x36fa6efc66b05f9 0x10426dfc0170036) (w 0x378617e872704d6 0x378e1be83850ea5 0x1eb26efcddf0d99 0x113c2864de58386)) (q (w 0x1a7c20284949bcf 0x99c04987a8892b 0x62c0c3815d02b6 0x379e08d8de69bd3) (w 0x2f063808dd91781 0x25ca21ac4351679 0x2cf620089b31446 0x26e26ecc1b10f55)))))) (q (q (q (q (q (w 0xafc05a49b9842e 0x6140c5819513c6 0x28c05a4deb8112 0x38407688569bdb) (w 0xb0416682669bdf 0x37a64f18de89be3 0x2346f9c15d04cd 0x37d64f1818b030e)) (q (w 0x34e2643cc870fd9 0x99a69cc69b03de 0x24426fbc3ff07f2 0x37446244df999d2) (w 0x28ec26085a89893 0x154c5ac4dd1967e 0x16742d28b589bf7 0x7400d801e9bfb))) (q (q (w 0x9fc36f4dff802e 0xab60ad82ac9c03 0x1f3407380f90fb9 0x26e617589b89c07) (w 0x38162ce85a519ed 0xbf26d5cdab1131 0x14da703c38503c2 0xb3432f4e0985e6)) (q (w 0x6c3f94e0b8c82 0x36e600d8db88fe7 0x14da706c3e704cd 0x2ad41334e0f85d6) (w 0x1a3446a4e1193c6 0xa541064e138a6e 0x385e5b58b4b1c2b 0x161a70cc2191961)))) (q (q (q (w 0x1a3419b458782ba 0x38762c381869c37 0x108424d82d50131 0x161c4ac8e1d0306) (w 0x161e3888dd28937 0x37526e9c2171b65 0xab2624c7111892 0xb244ac42ad8242)) (q (w 0x2bba68dcd1b0856 0x38761d7839f1312 0x34b2706c3ed1c19 0x4e442b4e1f8d4e) (w 0xffc4d84e218266 0x16342ca8db09c47 0x85410d8de89c4b 0x389e32b85f09bd3))) (q (q (w 0x16fa714c27305f9 0x38b63868e2b89a6 0x22ba717c71313e9 0x1042718c7130e1a) (w 0x1a4c6d64e3396e6 0x9026d6cc4b0c46 0x1dd271ac9a303fe 0x2fe42134e378e8a)) (q (w 0x2a5c15e8a889c73 0x36344f44a979baa 0xe5a71dc2eb1452 0x30bc5104e3d84ea) (w 0xcdc1e186fc9c7f 0x390e70689b09c83 0x91a71fc2eb1c7d 0x7ac5184e459aa6))))) (q (q (q (q (w 0x39263218be89c8f 0xea449189730935 0x392e32285ee92e7 0x2d1613389ff1689) (w 0x198a726c5951c59 0x1c346254e4f8c96 0x394e31882669ca3 0x1de45648a3104cd)) (q (w 0x91412482a113ae 0x395609087a88ef3 0x395e041807d0f3d 0x39660778a230625) (w 0x396e37686370bdd 0x99a3bcc1ef0ef1 0x79c1334e5d851a 0x288c18b831305da))) (q (q (w 0x39860e287ca9cbf 0x398e577827f0855 0x72732c01303fd 0x1bb2733c54d0ab6) (w 0x194c37f4e698532 0x20c03e843c9cd7 0x7bc2fa87791996 0x12f46f88e448ef3)) (q (w 0x14dc70982f1126e 0xf447194e138432 0x3916033814e9c67 0x49c4f74e6d821a) (w 0x39be31b85f093df 0x3952738c64d08b9 0x4843d24e55824e 0x2a3421c4e73824e)))) (q (q (q (w 0x39d61508228951b 0x2da273bc201064d 0x35241938e79852a 0x39f65f286209cf7) (w 0x354a38fc3fd0e3d 0xffc19f4e7f897a 0x48c09687929d03 0x3a160af81849d07)) (q (w 0x350a743ca891b95 0xaf42144e898e8a 0x33ea743ce8707ea 0x39ba67dc45308a2) (w 0x232c0f24e6f8892 0x3a2e22e85f69197 0x28ea6dbc3c51b6d 0x3a3634f864f080a))) (q (q (w 0x260268dce1d1a35 0x332a70ec55d13c6 0x3a3e3498e510d0a 0x332a748c2bd1349) (w 0x31c4b481eb0d1a 0x99a063c6930252 0xcfc34682f11c96 0x210a749c6a71bee)) (q (w 0x36b435c84d309b2 0x26867288e8f1342 0x2cd23aec2710eb9 0x3b46f54b35868e) (w 0x2f7a747c0851caa 0x1b725efcbe713c6 0x75c2ec4e9593c6 0x18ac2d28b0a9d2f)))))))))) (q (q (q (q (q (q (w 0x278c36e86db1a0e 0x37ea74cc6b7181e 0x101c1064dfb8aca 0x17760ed85dc880f) (w 0x16fa74dc2a31349 0x117274ec4bb0966 0x7441f54e9f80b2 0x1bdc2608b3e83a3)) (q (w 0x256421344c18d6e 0x3a8e6d388bc9d43 0x2e2752c62b07d5 0x18ac4ac4ea78502) (w 0x1b6e36d84231d53 0x3aae0e98ea512ed 0x19040e98ea50cbd 0x180c47a4ea598a6))) (q (q (w 0x332a757c85d1d5b 0x188c0ff4ccb8d26 0x3ace58089089d63 0x17ba62dc64f18b5) (w 0x2fe44cc4eb58c9e 0x188c55e839f15e2 0x1f924ccc6b70fa2 0x180c4274eb78c06)) (q (w 0x1a6c6934eb990f2 0x3aee75288e49a4f 0x2666488899910c1 0x12cc3f28cd508b9) (w 0x199432f8d2b0c46 0x284c16b8af10c8a 0x254a66ac39f075e 0x254e0d081990b1a)))) (q (q (q (w 0x2bc41d783eb18b5 0x31261a38c4898b7 0x38e241fc83f1c19 0x6c3c94e3992b2) (w 0x109a75ec01d002e 0x84471a4e919d22 0xa347514e35868e 0x3afe2e08bf89d47)) (q (w 0x197c35c864316b1 0x9fc13b8493157a 0x170c2ea8d710ba6 0x229c45486930c46) (w 0x124e11586030bfe 0x3ad2705c62b1c15 0x3ad634f82671426 0x2282760c6290ccd))) (q (q (w 0x19442f74ec38c0a 0x1aec5ac82671426 0x2d7a328c67d0d72 0x99a762c6410c86) (w 0x2f2c36f8ec78c56 0x3b2636e86850d76 0x3b2e31582790cbd 0x117253fc2c714fd)) (q (w 0x39342f88e930272 0x32e2766c9e3043e 0xa8432f4cb98d4e 0x3b3a768ce4b1d9f) (w 0x9fc2ea42ab8556 0x3b4e0dc88049d9f 0x154e35c85530dc1 0x376a76ac2011cdd))))) (q (q (q (q (w 0x2f2c1334ddb87fa 0x1f3a76bc6850d76 0x17c47668449110e 0x1574281821f0c8a) (w 0x3b32443c3b913c6 0x3b364f183b90c8a 0x278a144c2890305 0x310a76ccc430c9e)) (q (w 0x37dc4444edb8c9e 0x3b7e3908de29dbb 0x3af2729c6bb1ca5 0x1fca770c59d0b4a) (w 0x1a146b84ee38b3a 0x177417e4ee58db2 0x1b7472986de9dcf 0xda41dd4e5393c6))) (q (q (w 0x3a0610f8e809dd3 0x28c63188e011461 0xbf2700c64f0019 0x3b45164eeb83b2) (w 0x28b63538e8081db 0x2ac05482b11d15 0x35161758d448153 0x3952707c3431c1d)) (q (w 0xd2c5694e558252 0x276638189d895a7 0x942420c69b1081 0xd3425742518e1a) (w 0x2f2e3538bca895f 0x351a2bdc4e50af5 0x1b144aa4d478d46 0x31ee2188c7a92ab)))) (q (q (q (w 0x38fa061c2e90185 0x288c5a242e9869a 0x37561a38dd4968b 0xcc26e3c34d1b8d) (w 0xd1c54b43318e12 0x38fe1a98e86952f 0x1de268dc3531a35 0x1a4c729477986a2)) (q (w 0x2cf61a18b3c9ca7 0x33ea4b9c34d12e5 0xaa405444318862 0x2bfe1fb8afe8153) (w 0x32da419c34d1065 0x2470b4cb786a6 0x31e1a580c699f7 0x194270bc7011d31))) (q (q (w 0x8646f446518d0a 0x28265c88a089bd3 0x17444098013183d 0x1a24370868f0a02) (w 0xc4c34b8563062e 0x21122e8c3b701fa 0x139c06148139082 0xcc61a383308187)) (q (w 0xab23bcc6930ef1 0x1c2457f40e181c2 0x21060948e8e855b 0x211659f884d19f1) (w 0x20da426c0751471 0x1aec7634aff87fa 0x278c59fc6dd0dbe 0x3a1e0f78cca9d03)))))) (q (q (q (q (w 0xcfa6afc3c31abd 0x2fa2747c67d0d12 0x335c6748e13097a 0x345668a863e97d3) (w 0x1adc7468aff03a5 0x1c841314aff8e02 0x3a660af819c84c7 0x3132776c1db0601)) (q (w 0x71c3e64eef8692 0x10147354ef18382 0x13542df4e6b8b4a 0x3bd645a88589de7) (w 0x205477bc603104d 0x1f44614885e9df3 0x21742ff88f68fa3 0x1f4c2ff87e69853))) (q (q (w 0x3ade75b87d29df7 0x244260dc8b51835 0x1bc277ec8690bfe 0x15c44ee8d851daa) (w 0x392a77fc3cd1b0b 0x1a3419c4f018cfa 0x9fc6b84f038cfe 0x26ca782c5c318d2)) (q (w 0x382e38081d31c16 0x3c1e6f8825f1d69 0x21ea784c1690a75 0x23da785c8790bf2) (w 0xf0c37849839306 0x17c43468637067e 0x142c22481010be6 0x3c362b886a713ba)))) (q (q (w 0x2c4a787c34b1c25 0x31a438086e70466 0x2fa2788c6230d26 0x157464d4f138696) (w 0x1e922aec70d0c46 0x3bc72f4f158272 0x275c5aa826681df 0x17e446e4b558d2e)) (w 0x78cc6011e2f 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1182075622925584638699248678375628351238979588),(3,1491011),(5,571985728915503451014106456151),(6,1071983720276615343),(7,548888),(8,1769950938648330244),(11,119860593524869),(13,119860593524871),(14,119860593524883),(15,702641815212294172),(22,62871669684270893469147278),(23,218259904036963),(25,1153045214564843677),(31,59243416400319521383055493),(43,1035923583082487951),(48,59847953106111429574983815),(50,391835709247488007),(57,83572547723273),(59,178283314408939000453610389508),(84,74357461319992923332534415),(97,391843405895991315),(99,77078356084358838245122201),(102,1153061706232479903),(112,8191345248066774179987),(118,8117414155484079988869),(119,73751264213558706180432025),(130,15089828501747556081668),(142,8275537585286510760625446454632470),(146,689133764974657566),(149,7932928714643804045462),(151,1139511323186667673),(162,963870386419851397),(165,1148557008301383839),(178,63475505413779753958277267),(181,1008912431551160473),(200,391851654649405465),(231,213861857525859),(232,1148557008569901247),(233,140204712976574),(234,990910128676315293),(239,292768063861006357),(242,10773348923201055662084),(254,1026918033095172228),(262,10847144907794660253702),(263,10847144912193109417990),(294,1148524020469325969),(296,139103322087600),(298,1148544913740587177),(300,1806001728584532012),(303,9445804942310728138925),(305,2150098844510521513756265575137284),(306,6789226069127060463679),(307,12483674284),(324,8744603462786566275220),(325,71333560125763489279221905),(328,30239858483222),(331,30239925592079),(341,140753327480999),(342,9408947485158948462749),(359,106115355779217),(372,9076667382909313130665),(379,8523224525002509770911),(385,5839020087),(392,140200686059701),(393,846777897163456660),(398,9445872482560236757140),(408,140200686051497),(409,100617462030469),(410,855785096552431766),(414,828761848849604741),(426,279253417023758361),(442,1148518522441425049),(443,9076897086833086128283),(447,68726725025851),(459,262462633392378466706752110620),(474,1153060607593193645),(480,1135011022027219100),(501,140200686117036),(515,2150187976193350061137708989063174),(527,86871888756833),(534,80273342496835),(535,9076626847212990808211),(536,262474421489161483201370275844),(538,544749234625593171526932471956),(539,108311694327940),(540,109411205955716),(541,116008275722372),(542,124804368744580),(547,9039945028248259469462),(554,12027736546106405347334),(558,117661570228358),(559,126457663250566),(560,126458200121478),(564,12913288357932668919838),(566,15053020595190753755202),(568,112709740839044),(570,1012666085185398941849200246788),(571,113809252466820),(573,69521425837986203972133014),(574,120406322233476),(575,9076653869361651949734),(576,869295344739147911),(580,563017029805252677),(584,140753461944496),(585,9445872482010211549225),(586,9408965504507206557855),(587,923346238124040346),(588,69824827285535),(589,3914970574576477838235238428475524),(597,38387453479846891496267846),(599,1148557006153883817),(600,9445602263833949700241),(608,9445881522749001294014),(628,1751949738842415122),(634,9224371956933029240979),(635,122601385639958),(654,9408979022453115682973),(660,441403896880578610),(661,1801492083522560018),(667,8523224525002509721750),(681,9335151509363181977757),(686,9335092958720137961629),(701,50033617788953),(707,1139534413736353961),(736,1153060608197230779),(738,15436906723),(742,7932928714643804070023),(744,139100570427549),(747,129757741613220),(750,21103644531929143198848045331077283846),(754,4501505510174120886311),(760,130857387475110),(762,1031423831812808851),(772,631418941572030871145016451222),(777,440756830163169145189180882972),(778,572025878461669447),(779,572025877991931983),(780,1148541614802854033),(784,1639370194458083372),(791,1139536614974398628),(794,9445868003702573760684),(799,1648378493358686254),(808,626473528496897839022126473280),(828,572004985794191385),(865,1144052860663316666),(877,5192923331761572637269983491391647),(879,1153060608667254972),(881,436896997308620825),(883,140203236565158),(884,4685972946511357853718),(893,1153061708313116862),(894,572025877991768095),(901,270246217769000985),(907,1751936540138848260),(908,609126650398519927660924878935),(909,1751958533056086060),(910,1787965337157812228),(911,9408839379524156366998),(912,1823994134176776196),(913,1842008532686258180),(914,7748447747163028619411),(915,2028404386586195586886435954900998),(917,3252501),(918,3318037),(919,8523364128893101547655),(920,16321605477540953281576964),(921,3252503),(922,3219739),(924,3318049),(926,3219749),(927,3252517),(930,3252519),(931,3285287),(932,252559716987521837668862312452),(933,1769972931565568044),(934,262472305979671133941301526556),(935,1783483730447679532),(936,144295676237479092629783422816950273032236),(937,1819512527466643500),(938,1842030525603495980),(941,15053034108739421585474),(942,307041168638452088749129244700),(943,3187007),(948,3350847),(949,68723436593188),(950,3252551),(952,14942340130748496445506),(953,1787978535861379090),(954,14610298737421724516418),(955,1801489334743490578),(956,1139536611954204825),(957,140203236368577),(958,3219821),(959,3252585),(961,3318109),(963,628911624662493794067850821662),(964,3318111),(965,1148556458747240655),(966,80273342496875),(967,756685010740740136),(968,1026900988382969956),(969,80273342496840),(971,864771401797632064),(975,1134987379439861884),(978,1143994578694602878),(979,963850593599782998),(980,819735405523927094),(984,140750441865397),(989,67),(990,657604719426961424),(995,100615985537171),(1000,15436906664),(1005,828761849185288349),(1006,684627416702812184),(1013,17613609726801645310645872814238875652),(1017,981897982156013608),(1023,77380587534764394476380328),(1030,990895282651873413),(1033,140754468380829),(1039,711649014467035166),(1046,6789163013784072274053),(1049,9445764396169515409577),(1050,9261305965378909757502),(1051,9445872513896452366510),(1052,5172633490890096238072543470485671),(1053,454893802491289620),(1054,1035908187637710950),(1055,9334921801040758481065),(1056,5131994374424140835062396730089526),(1057,981897982156251301),(1058,42540468506039465927905355483297071324),(1059,1884328),(1060,9445881518349948297423),(1061,454892702778163205),(1062,3210062261837581459476),(1067,1008886589873487968),(1074,1148548761964495038),(1080,810728206269186100),(1087,1148544913673478303),(1091,344404141346378171941390128907256163090456),(1092,8523251547150365327510),(1099,1148557008704037023),(1103,7084373967159050666048),(1110,563017030409134125),(1114,1867817),(1116,2150098844208105591415719610859524),(1118,2150098844208105591415721020260358),(1119,9408708772936409096342),(1120,1026915284316102793),(1122,604183654732200676539210301577),(1123,140204713017569),(1124,423386198091161631),(1125,262473513614020486333089488900),(1126,391848905400533023),(1127,1139536614907412668),(1128,1040455772025577638),(1130,1040455772025577641),(1136,76471642207855933670211614),(1143,105011884302446),(1149,436896996973273119),(1154,118479379190005248588890142),(1158,626464761902786407186028724254),(1162,119989097627488584571437060),(1164,9335065917328211706009),(1166,463922444504809545),(1167,463924093772251215),(1168,9076653869361651949718),(1169,6936804533563372576901),(1170,69827377741886),(1171,572025878461472799),(1172,779213455781740692),(1173,69825297276990),(1174,108313439240333),(1175,73751596286481079238598804),(1176,9002880402216092672153),(1177,572025878662799391),(1178,139103590695108),(1179,130857387319462),(1180,66498963570875804693971084),(1181,67624126308374),(1182,8302039248048467902494),(1183,51682885394454),(1184,34088551882774),(1185,391847256133115935),(1186,1153061709319864540),(1187,6936791010669057171596),(1188,9371635123209427206198),(1189,6789163011584847675537),(1190,270245118056046617),(1191,292763116192899097),(1192,373834506756661273),(1193,557130448407167381323044274318),(1194,9334935305786890158132),(1195,833250047998459944),(1196,106115691282591),(1197,9408979022452780179644),(1198,274854729019115366590001463342),(1199,92369245175848),(1200,1148557009576755388),(1201,1148557007965921461),(1202,9445881510652762488991),(1203,10268442696),(1204,9408668240540568117398),(1205,7932955736241568268438),(1206,833250047998476328),(1207,833201119059836952),(1208,572017632124526614),(1209,7121258456903845126292),(1210,833265441161150488),(1211,9445881522748867313852),(1212,1112492474403037348),(1213,572024229194113079),(1214,140204712960220),(1215,1148541614937571473),(1216,9408979022453115945148),(1217,126459139850336),(1218,84122639171612),(1219,1112492474403037332),(1220,106115355779241),(1221,1153027620096876713),(1222,30240126828564),(1223,1153060608197492924),(1224,262470492037476332793191841836),(1225,1153060606787821713),(1226,1098981675520925843),(1227,109413554888838),(1228,77380587543771592656928870),(1229,9445881489759491457183),(1230,9408668240540568223894),(1231,1652879341253935148),(1232,5192923325414011229617768054988956),(1233,828759099802173573),(1234,77380587606836832189685934),(1235,833250047327371304),(1236,105015844151461),(1237,1153060606586618013),(1238,1071983718196240553),(1239,869295894495019144),(1240,7010591510958125162646),(1241,140200551833772),(1242,1153051260939149481),(1243,69825498669118),(1244,77075773324008039138902151),(1245,45943830283361617287807000),(1246,1148544911861473446),(1247,572008835561537558),(1248,9445872482560236716189),(1249,563017030140657693),(1250,571992890495352870),(1251,9371954918370892693659),(1252,628941247698974383220349649038),(1253,828761849185206425),(1254,74357940935341591244529842),(1255,45633759518740),(1256,86871619936321),(1257,9445881522749001547998),(1258,623990997887383082222459519124),(1259,139100905971886),(1260,1148557009711014095),(1261,32989040255012),(1262,572010484829143110),(1263,1139531116677685405),(1264,34088551882790),(1265,139100905914525),(1266,68726724976693),(1267,69827377856572),(1268,5152341179578412069757485218709652),(1269,75566866777478066511241399),(1270,9445881522747390484639),(1271,9297875169613139968124),(1272,571992890495377446),(1273,69827377725500),(1274,1153027619828457629),(1275,1153027620231053373),(1276,4949479939901214698630587385962646),(1277,140753461969069),(1278,423386197419933718),(1279,140204578291884),(1280,1153052360383717552),(1281,1144019866924883993),(1282,9445602261634255151261),(1283,103912238432348),(1284,38387896237737305700835372),(1285,130855843790957),(1286,1153052361860325581),(1287,9002857885867559002276),(1288,1148541615004549255),(1289,1040433780048076967),(1290,131404458352762),(1291,8117414171977157157004),(1292,130300517498972),(1293,33539064520742),(1294,75566940623001156505264275),(1295,77078097897519442973646995),(1296,106115557138606),(1297,103915996954781),(1298,75566055071195379098968221),(1299,9408830389920510238877),(1300,9002839869819446468756),(1301,572008834085085206),(1302,8523220018653901873302),(1303,756683907134595081),(1304,9445872502354264948909),(1305,105563586043929),(1306,69825297104947),(1307,125359358738505),(1308,391843405828882440),(1309,9445881522749001547966),(1310,6715326459403781218327),(1311,30240126844950),(1312,756690505815097369),(1313,864783493941755929),(1314,125909249327237),(1315,47833453846550),(1316,8117414156583860076691),(1317,7674638263315883761806),(1318,68725651243059),(1319,563000534983155732),(1320,8117414164280441471109),(1321,936843839980814476),(1322,1098999269451923477),(1323,9371909852130196578344),(1324,9224480056518695641235),(1325,63475173286816934754680979),(1326,9076653868811761819798),(1327,824246153520529555),(1328,9408947493956987871391),(1329,8523260544995784310824),(1330,7674552683927042113669),(1331,828746454008922135),(1332,8117553784115361456276),(1333,6494042135699504857224),(1334,9298023808193998979227),(1335,113260906021007),(1336,67626274054214),(1337,5111771392894879038909064716451988),(1338,572024228724351007),(1339,113260906135695),(1340,4685936913317500280857),(1341,9445602264933327085713),(1342,77380587633871627382128813),(1343,936844940431990920),(1344,1144019871287582878),(1345,963857191877664901),(1346,8117414164280441471121),(1347,79167588868105),(1348,106115557081245),(1349,73752887558569537844977832),(1350,74356280539203979342659716),(1351,4095641094161963606038),(1352,995397782700515474),(1353,572025877991710751),(1354,1153027620231119023),(1355,1153027619761234077),(1356,1153027620096901279),(1357,4990042272347147856988088550359193),(1358,9076870067985174544455),(1359,1026940575633997924),(1360,9445602261634590695569),(1361,9445602263833815277713),(1362,71938096822548198350643345),(1363,1153027620096901303),(1364,73751411787513494880100505),(1365,119687567144360528807575596),(1366,9445602263833815474321),(1367,75564874335441879278280861),(1368,1153060608667295932),(1369,9408708773487305965734),(1370,8117414171977157157012),(1371,15435628585),(1372,1884201),(1373,423386199231766547),(1374,1153060609606852796),(1375,1108012517093875847),(1376,8191210148874180280455),(1377,855771350442295391),(1378,609136323133382032338839715974),(1379,77380661366797577248817318),(1380,1022420481855627428),(1381,1022418282630906004),(1382,9445795929613512671407),(1383,1040457422433992870),(1384,1153027619827474493),(1385,824251651548455047),(1386,8523224525002509566087),(1387,1153027619828441261),(1388,1099008066954502340),(1389,9408668240540769550486),(1390,98967322140813),(1391,8449437547608159715461),(1392,77380661434325732129390767),(1393,9076626847213997645974),(1394,1153052360450637933),(1395,846777897163571348),(1396,8523251547150365376687),(1397,8523251547150365401238),(1398,1148553160883183793),(1399,9445602261634255257759),(1400,139101174472878),(1401,9445881518900173586611),(1402,1108016365720871110),(1403,7121271975399778410646),(1404,69827377872958),(1405,572025877991792671),(1406,9297978754048064987190),(1407,1148557008704020639),(1408,139649252048997),(1409,391848905400434719),(1410,9297978755151536250903),(1411,9261364533069014925476),(1412,77380587570812985120686244),(1413,77380661402821424854696095),(1414,125355601207437),(1415,572004985123282975),(1416,19948309149407446254534660),(1417,1153061708178972848),(1418,119989355976491107170304004),(1419,391848905400557599),(1420,73751264213560905203613829),(1421,17047519358),(1422,15302115358),(1423,15302311990),(1424,810733703222796349),(1425,15302295604),(1426,16913301628),(1427,6752319063033396625460),(1428,77380661335271279808610473),(1429,55617340012335922936791142),(1430,15302656096),(1431,1148544913941913769),(1432,1153060608666992797),(1433,9445881489759491457199),(1434,1153060605781270697),(1435,9445872513900344737949),(1436,463918595878494230),(1437,9002857885867424759941),(1438,77076068480927015890034836),(1439,9445872510600199241902),(1440,14647012062339038109700),(1441,869298094524989503),(1442,9408654724793481027741),(1443,1153051260871901359),(1444,968373436358566035),(1445,47832917008403),(1446,34088551653395),(1447,869299739899117598),(1448,9002880406064719110308),(1449,4686022487208918261815),(1450,9445872497403442348204),(1451,77380661366800326631866544),(1452,981897982156210240),(1453,69822679752751),(1454,247725470047715335),(1455,1144034165945630846),(1456,1148524020469465247),(1457,69825297080351),(1458,279253416822431769),(1459,16912310332),(1460,311992928795602618697247981598),(1461,47832447107091),(1462,8412706204990915911837),(1463,8389484636),(1464,68725651243067),(1465,69827176046639),(1466,9002880406064719110292),(1467,69822218383805565361184913),(1468,1148557009711120606),(1469,67706598095883976588689504),(1470,1148539963723669685),(1471,9298127387684947132540),(1472,9445881514501254799550),(1473,68725651284027),(1474,8228216236355917185054),(1475,1153061707843240112),(1476,1139516820879220900),(1477,77380661164111953577566384),(1478,14362542177),(1479,8264857501485405077600),(1480,8523702366),(1481,69825297104955),(1482,69825297129531),(1483,141304223744064),(1484,141295700901952),(1485,1153061707843354814),(1486,1098999269787467924),(1487,108312969494662),(1488,74357461157846294518423702),(1489,554652754054306383652457578592),(1490,1148555359436914878),(1491,2029367050631890780169),(1492,1153045214564819101),(1493,105011884277854),(1494,1783486482179801134),(1495,9445795929612170174575),(1496,572024229395554366),(1497,69826370846779),(1498,247725469846462489),(1499,9408663734191356371094),(1500,1144031963700273247),(1501,932341890560434316),(1502,1040449725315408017),(1503,995374690807808016),(1504,9408979010358152175775),(1505,454899300049461268),(1506,269902968788186869195566759980),(1507,1837529677708247086),(1508,9445881521098123124919),(1509,127008761110703),(1510,981902380337037398),(1511,125358687567913),(1512,9408947493957323702462),(1513,76473561164703735578198173),(1514,1148553159809441964),(1515,106115154485405),(1516,1153027620231151761),(1517,572024229798355023),(1518,131400163344478),(1519,5192923330552646988809733282275485),(1520,105011884048467),(1521,932332543772033160),(1522,1643872141999194156),(1523,1108012515215138985),(1524,8523427204028574392489),(1525,7121267464103569645718),(1526,1026940575633998021),(1527,77380661402830224773333190),(1528,122408425186410819356295234),(1529,119688342092277903713206338),(1530,8523224517304988532871),(1531,77078245480477032680317118),(1532,12953534641),(1533,9261364504478491115668),(1534,99515802632220),(1535,4949472500775113761823840569344148),(1536,936844939492442252),(1537,68726725247067),(1538,74357461319984127709347974),(1539,69827377872990),(1540,8117490733720443977873),(1541,140754603188429),(1542,936844940431990924),(1543,9445881521099733590175),(1544,138553901154377),(1545,6493970066010503446663),(1546,604183655728356383366185123981),(1547,73752629344685452112052388),(1548,7895918079571503816727),(1549,1867944),(1550,292764215704543257),(1551,130307430326404),(1552,53332421533776),(1553,463906499438460975),(1554,144296838723706290810476723457673614475268),(1555,4219216619733235869011128433573952),(1556,126458870956128),(1557,936845489248256133),(1558,1148547662855405744),(1559,74356059178275094828277929),(1560,125354795147292),(1561,15302098972),(1562,15302393920),(1563,563017030878896181),(1564,981886983952621719),(1565,1747456585514975276),(1566,727939573918184966781059522583),(1567,9002857885317668872340),(1568,69826371084375),(1569,9445881522748464226476),(1570,6198822165229935296552),(1571,9335178535360133865692),(1572,9335065917328345866399),(1573,1153060609606852828),(1574,139101174431927),(1575,117661771554950),(1576,9076653871010986516646),(1577,140203236270257),(1578,9408654726441876037777),(1579,1153047412648550576),(1580,7010591510958125006983),(1581,1148557008704118973),(1582,7010550965365929853073),(1583,423386198426460181),(1584,15436415016),(1585,8449491592453157101716),(1586,7674638263315883761800),(1587,1099004218327867565),(1588,1099008066954502308),(1589,6752265023136403062824),(1590,609136019573626447386241253544),(1591,140204712665245),(1592,17614177713508382658974751463701684228),(1593,7121298999747664085137),(1594,572017631654305817),(1595,572017629976780822),(1596,391858252256043033),(1597,30830486416546749686530052),(1598,1139548160517439645),(1599,75566940623003906559590578),(1600,2576128491667288936085707345477676),(1601,1013429776952729733),(1602,1099004218327802020),(1603,68007685731043025174642712),(1604,8301958157414907936913),(1605,1153061707440578750),(1606,124809335308436),(1607,1153061707239112879),(1608,2576128490155799620174094440783916),(1609,1153051261006373040),(1610,9445602263833815359633),(1611,170161456337575601869779096912309474443270),(1612,571992890830938160),(1613,77380587570814084632092829),(1614,9408852908469007302810),(1615,1153061706366836926),(1616,1153045214564941969),(1617,1139534415682830481),(1618,6198813155830516449320),(1619,1153061709118496990),(1620,69825498636355),(1621,8449437547607555735699),(1622,1040432680737775752),(1623,262463237744553761983627837444),(1624,8523251547150365376678),(1625,9445872506202152771741),(1626,1013431976714698945),(1627,633902376256369086662053363742),(1628,8781690611767021191318),(1629,77380587633871626241056925),(1630,1148548762367180998),(1631,391843405828792327),(1632,571992890495352854),(1633,571992890495377430),(1634,572025878461554743),(1635,571987392802840601),(1636,74357461301979076927676551),(1637,139103590695076),(1638,4685864843627626668057),(1639,4686035998007800373303),(1640,32989040254996),(1641,292763116192899092),(1642,5192923326018068189456621086998552),(1643,1071983720276615337),(1644,140203236311206),(1645,67074706038837),(1646,7121289990348714901663),(1647,114905475432540),(1648,562985691106394148),(1649,923334691171475592),(1650,8412679160296561352741),(1651,887308094182588581),(1652,1040457421293019305),(1653,86871083065409),(1654,1139540462862344349),(1655,981897982155882520),(1656,99516138307731),(1657,981889732597473426),(1658,423386197889835033),(1659,1008926177124515936),(1660,77380587633871626241040558),(1661,10847144930335655264275),(1662,563017030140600349),(1663,572025878662783005),(1664,563017029805056045),(1665,73751264213560905472090245),(1666,73752924623204367514050724),(1667,9335047910074916995096),(1668,563000534513369133),(1669,391858251249369095),(1670,4685909891719199383574),(1671,9445602261634255274141),(1672,77076142303916159324823576),(1673,572004985794191382),(1674,1472738107891236910),(1675,1130537661654139028),(1676,828761849185247365),(1677,9445872482559229943961),(1678,572013781216305199),(1679,6789217063577542893701),(1680,7674633757517367353480),(1681,1013406682913554568),(1682,1139544861647347876),(1683,1139537714687156393),(1684,1067474069576982676),(1685,8781690619463803961513),(1686,9076622342514455814294),(1687,1153051809688305837),(1688,9371756706103030153236),(1689,8781690634858510205062),(1690,631423777755100336306609701014),(1691,572004986935435337),(1692,1031427681043259561),(1693,572025879535558743),(1694,77078319199902630703136940),(1695,1040455773166313607),(1696,1031430430090764457),(1697,119687567288493311217205314),(1698,1031424932129742981),(1699,9408965508355497320620),(1700,391847256133115929),(1701,572004986935042073),(1702,572010485164728400),(1703,454896551270432809),(1704,76774685463631068784238654),(1705,117661570228361),(1706,130857387212871),(1707,1108016365720846471),(1708,19647332235249081842548777),(1709,126457663250575),(1710,67704494910301063121977368),(1711,860244157368016937),(1712,262474118076930293647676858374),(1713,9445881521099197178046),(1714,423386197419933721),(1715,14905541226988472623148),(1716,4685909891719534927897),(1717,69827377856604),(1718,4827785482278566801817606686490711),(1719,3210048751038498021398),(1720,73753182891143742128226472),(1721,549493036447842323),(1722,9408663735841026416790),(1723,423386199232012307),(1724,9408708772937214402710),(1725,20771398479259925572409339057071931438),(1726,144296838723706290810587421937615168020501),(1727,100617461989529),(1728,2150098843603716468584700197396484),(1729,9076838540037124972679),(1730,69820151992636555179573303),(1731,1139540463197888669),(1732,91813382119446),(1733,9445804952208077619345),(1734,74356059178275094828253334),(1735,9408663735840623763606),(1736,7181320242),(1737,292763115857453076),(1738,123315119627687931564097602),(1739,69825297096763),(1740,140203236565190),(1741,76472970373431441928667166),(1742,9334903781686459678748),(1743,9445872482560639369373),(1744,76473007717346079250292900),(1745,7121289988698641997972),(1746,141304223498304),(1747,238715522013962260),(1748,1157564204535513140),(1749,76167972019532010070442038),(1750,1153060608197492932),(1751,123708011634869),(1752,981897982156111924),(1753,7010591510957521100935),(1754,54709649410832983379918876),(1755,14905446628856175190060),(1756,981897982156128310),(1757,1040432130981879953),(1758,76472860125378540367953936),(1759,1135026966690889852),(1760,1035947774888738918),(1761,1153027619761234079),(1762,391858251249393671),(1763,1153061705292882089),(1764,9408839382823362355357),(1765,9445881489759759958185),(1766,1099004218327802025),(1767,69519950026403262925840521),(1768,5192928284428498070106432943407262),(1769,7010591510957722427527),(1770,1153027620096893097),(1771,1153061707238989983),(1772,684626312559845400),(1773,140200551743647),(1774,563009333223759925),(1775,563000534983155748),(1776,16616688747296235092697038377055305734),(1777,14905446628856040955950),(1778,702640711069302809),(1779,391858252457369607),(1780,5132021624519178293435735890624566),(1781,42041297915282561720822145164371886213),(1782,6494042131301458346120),(1783,8264848494286016135264),(1784,12483698857),(1785,783720903834050715),(1786,76472675441731484377055377),(1787,105015642783903),(1788,76775239046128054444212326),(1789,9335047910077265846336),(1790,9408843892471847182400),(1791,981897982155915292),(1792,1148544913941913775),(1793,6678405983748827086872),(1794,9408848406517640323168),(1795,454899300049502253),(1796,8523224525001905586323),(1797,1148557008704037033),(1798,106115691372716),(1799,1040432131384615062),(1800,76472675441738631336927380),(1801,8523359633541422194838),(1802,10847144917140509089798),(1803,631425893670531615489743061016),(1804,8523251547150365376681),(1805,9076820505846466666662),(1806,9408979022453115568285),(1807,8523220020303169265814),(1808,8264965591174996852832),(1809,6789226074075533926550),(1810,8302039248048468779060),(1811,1067480119307190438),(1812,490925348289396781),(1813,1153045214564942031),(1814,1139534415682830543),(1815,1013416031379972253),(1816,141302344679488),(1817,572024227247915055),(1818,564558995337248886891071504553),(1819,10884056434532395089986),(1820,9445602263833949601951),(1821,628947897897719350262158770324),(1822,269902967459890680502558244892),(1823,9445881489758484668569),(1824,4989928379747691980159077558444063),(1825,58337460022479933414908054),(1826,328776518169952263),(1827,1139536614974136489),(1828,1076487318897483927),(1829,1108012517094187174),(1830,1139534415548506271),(1831,9445795929614452129967),(1832,1139548160047980764),(1833,9445872502353861918877),(1834,716156463525953590),(1835,9297920205609078169724),(1836,6789217066326187810969),(1837,74357461319966531831939134),(1838,12483657775),(1839,73751264213558706180432020),(1840,1143993478645817369),(1841,9445602261634255200415),(1842,1026919682631049351),(1843,1013431426018943123),(1844,572024227046481959),(1845,9408965512752537133215),(1846,391853301433532423),(1847,127004733988935),(1848,9408915964910768808070),(1849,9371662145907978174590),(1850,1035927981732978822),(1851,91812912316438),(1852,311992928795602618697113722910),(1853,1405091241687656415246162025162602923925118998),(1854,32947139744644019507281964),(1855,131406002446473),(1856,9445872510600199127197),(1857,824242854582845512),(1858,8117553768172308562060),(1859,1139536614974202025),(1860,89162190343223924555874370),(1861,609138438938087858917432672390),(1862,9445881522747994398879),(1863,1130507972356915350),(1864,633901773675207332047558770857),(1865,8523220015354763010198),(1866,77380587633871626240901277),(1867,1099004218327990309),(1868,8191340761509711290518),(1869,77380587606836832391102641),(1870,1153045214430617799),(1871,117661570228367),(1872,9445602263833278513311),(1873,3549684143876860696452596303560710),(1874,1153061709319823553),(1875,7674638263316420632718),(1876,1139541010806202527),(1877,77380661434358720699572412),(1878,125359358738473),(1879,125359359328352),(1880,9335119953376310501508),(1881,139653278924926),(1882,9408879933363091505321),(1883,125355601100824),(1884,125356406538292),(1885,9445872503451561214024),(1886,119860593524808),(1887,9445872502352050094257),(1888,1153060606788083888),(1889,12885426217),(1890,1076487319165960318),(1891,139104127238318),(1892,633901773749102415626188062903),(1893,1153060608801218733),(1894,5132021626032217347535217639022749),(1895,9003074083391570157741),(1896,77380329325407001470845103),(1897,1008892084880941081),(1898,127001042673703),(1899,9335183040058936975532),(1900,633902378470208070085325979805),(1901,77380661434351570652618924),(1902,8523224525002106986646),(1903,2150098845719558045365482201071620),(1904,1148540514217484360),(1905,77077249176143169047486504),(1906,5192923329947888922090038879420584),(1907,172881056005568493751888534610895322628102),(1908,7084410015749225414812),(1909,270245118056177705),(1910,238718270792957957),(1911,139101174423705),(1912,85772108308545),(1913,9445746397716005118097),(1914,15302197320),(1915,125354929102878),(1916,125355601149982),(1917,126455112728600),(1918,139653413142654),(1919,69820151992636555179597879),(1920,1130530515231039654),(1921,1022421581367271574),(1922,73753182900152591254454440),(1923,5192928279894472853236560499785897),(1924,75566055071195379099197599),(1925,126459139489844),(1926,69822218338743176177311826),(1927,8523359632990726725782),(1928,1148557008704413865),(1929,8523427204028507168921),(1930,76773541770015293968515198),(1931,15435866184),(1932,1884261)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2728311,get4 s2728311 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2728311 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c6446d85fd1201 0x3c6e00e881e9e33 0x19146568d531a55 0x5c21e4cad84c2) (w 0x1b7278ec01b003a 0x31ea78fc6850cee 0x2b8467c4f218afe 0x3ad2570c6b70e06)) (q (w 0x26cc658868d05e2 0xdf43934f238432 0x158c7644f25849e 0x3b347644f278d4e) (w 0x158c6dd8e809e53 0x36ee41287c3100a 0x22e252dc4ef14b5 0x3cae5e1830503c6))) (q (q (w 0x233a796c10d0a15 0x1fca797c6231e0a 0x1302798c54f0abe 0x15cc4864f3387e2) (w 0x32ca486c5690ae2 0x316c4ad4cb38ac6 0x3cde32286649e6b 0x26926cfc2db1b3d)) (q (w 0x3b2279cc4270586 0x29f44a24f3b8d4e 0x2bc24a2c6950d6e 0x29f61bd8d9d1d46) (w 0xec474082c5084d 0x1a243158c7c9d47 0x1a9c44483390772 0x18ac3704f3d86b6)))) (q (q (q (w 0xcfa79fcedd13c6 0x941314f4185be 0x1c3c429426386be 0x2cde59b87cc9e87) (w 0x16b47a2c5030a41 0x383410f8f409e8f 0xdec1d78af105fe 0xfbc5ec4f418d4e)) (q (w 0x153c2af8cee9e93 0x23fa799cf331e97 0x21ca7a6c70d0e02 0x158c4a24f4f8c0a) (w 0x209447f88051dba 0x3d4e30288e49ea3 0x3d562ab86951302 0x87c5708e531021))) (q (q (w 0x77459583391b36 0xdec17f830505be 0x177c7a885571eaa 0x36ea570c6950d4e) (w 0x18ac4fc4b2b8d2a 0x1b7434386890676 0x1a543538ab11e3e 0x1ff445c49f98aae)) (q (w 0x10444f1860d056e 0xcec1e1821f0dda 0xb7c33581db0672 0x27e41bd82ff060a) (w 0x70c0dc8ae11656 0xd6c24986a71b26 0x2d43428abe8ffb 0x65c79f82d310ae))))) (q (q (q (q (w 0x96c0c5818901f6 0x3cf452f808d0772 0x1f0c4028edd0ac6 0x1a54353835b104a) (w 0x70c0cbc1b90e1a 0x1947a387fd1b4a 0x2d23fec1010212 0x1a34370827d157e)) (q (w 0x88c04e833b0d12 0x62c07d887113f3 0x1fdc52f83b9011a 0x6e42ab8edd0f6a) (w 0x21b443b88170386 0x40408487fd0d2a 0x1ff6353835b1e8e 0x3b1a55fc1ad1141))) (q (q (w 0x1b7434486bb05ee 0x2b862ab86951562 0xb9449f8f210a19 0x2b841bd82ff0cde) (w 0x23642ef814b11ca 0xd6c7a38abf1042 0x53c035807500ca 0x1bc0cb4abf8ffa)) (q (w 0x22407d818a80df 0x1d45438793032f 0x129c63d4ae18aae 0x19bc172893f0a1a) (w 0x4e40998ae09657 0xbfc1bd88011042 0x6e403788d91656 0x3d1c55f88a1035a)))) (q (q (q (w 0x53c035807500ca 0x1d443985df0ffa 0x1e3a037c7fd029e 0x2340c580fb13f2) (w 0x1a9c76e8a5f0772 0x2da3fec5570d2a 0x6140af81951906 0x53c04480fb00c6)) (q (w 0x1fd43fe810118d6 0x6e42ab88150f66 0x214c42e81ad0386 0x1be1ad8f4700de) (w 0x21440cac6051115 0x2940d0406f80de 0x3d224fcc5950ffb 0x2ea52fc7c30e1e))) (q (q (w 0x2afe05281a1096a 0x209443b8f4114bd 0x269410f8e8e94bf 0x1c3c4d2c4270dba) (w 0x297c0db88050ac6 0x4247a0882507de 0x21dc03786950202 0x1d446c4a5f9e8e)) (q (w 0x3d1c42e8a5f029e 0x2b867a089a494bf 0x99c55886311ded 0xfbc1f683e715e2) (w 0x1a54080810915c2 0x3ce21f3c7110aae 0x320e38885570d2a 0x320c46d86311c19)))))) (q (q (q (q (q (w 0x7741bd8ab100e6 0x1ac595830105fe 0x177c1f3814f00ea 0x254a035c0650e22) (w 0x2bc4516868d0152 0x205c1f789a50762 0x1a9c28181010212 0xf9e38885570d2a)) (q (w 0xf9c0a7807510e5 0xfbc40a406b80d6 0xf9e080810915c2 0x3ce43d9807110b1) (w 0x254e38885570d2a 0x129c022846318f5 0x19bc172893f0a1a 0x844a9837b05fe))) (q (q (w 0x177c1f78ae118d6 0x1a542ab871107ce 0x24ac1e18f3888c7 0x1ecc3fa850b0762) (w 0x20540d581a30b02 0x21a41f3814f08c6 0x1a54035884f1e6a 0x1bc52f87110aae)) (q (w 0x1c2068a7c80d7 0x3a6c21543e7912a 0x1c441f38463884a 0x223c03286950aae) (w 0x1ac428886b06b2 0x1f92035cf4700de 0x1be18281dd1e5e 0xf9e2ab86951e75)))) (q (q (q (w 0x1f8c2ab869500dd 0x1ac3e987d51e8e 0xdec38683e680df 0x3d1c3f187d700de) (w 0x158c519406b80d6 0x268c14181fe80df 0xa8c13343e78482 0x269631b897092a7)) (q (w 0x2b1252fc1c71109 0x397253ec2190d4e 0x62c6f1815d0126 0x8407d8721030e) (w 0xebc71a8af0958b 0xd1c76482d717d2 0x2b8638885570d4e 0x2cae2a7855f1bfd))) (q (q (w 0x71c4024c7b8ac6 0x364e7648c838ac6 0x364a6cdc1c710ed 0x3b226c9c6a70372) (w 0x1a9c6c988a500de 0x364e0e18dba80df 0x3c326ddc1b9038e 0x21b445288b1139e)) (q (w 0x273c0d68dba939f 0x864705806f06f6 0x3a3c50a85ee80df 0x18ac37086850d56) (w 0x1f0a4e7c6a71d26 0x3ec0e180631bd6 0x273c0808e21029e 0x209410c8c83100a))))) (q (q (q (q (w 0x71c7a681ad038e 0xb645bb4c838372 0x209440287c313c6 0x6e464181c70386) (w 0x29125bbc219035a 0x1ba641c5c303e2 0x1c625bbc06b16ee 0xf0c31b85f1126e)) (q (w 0x3c34334892b0dd6 0x2e5c38cc6a70ae2 0x1bc5bb88a50432 0x3b22037c69500d6) (w 0x33e25bbc6a70aae 0x39fc46a4b978d0a 0xad41218b970bde 0xcfc51683c30822))) (q (q (w 0x17c25cbc2190d4e 0x112412185bf0cb2 0x24fc28680630ad2 0x209a32cc66f029e) (w 0x2dcc1578f2b19ae 0x20ac41884090822 0x2e5c1e18369103a 0x1964080810d067e)) (q (w 0xc1416f866b03ae 0x140c5bb837b05fe 0x1a9c10c8557035a 0x10f421c88d48813) (w 0x1026386840891ab 0x1b643f882871db1 0x260435b87030296 0x6b40dc85570812)))) (q (q (q (w 0x6e476687f68297 0x155c353870d1d92 0x205a204c14b0a06 0x52c2048b73835a) (w 0xcfc50a8eca8297 0x1962204c6a71d26 0x19ac0eb84090202 0xdec17f830505be)) (q (w 0x864353870d1d92 0x155c2d6818d11c2 0x38744a28eda8cb3 0x143a470c5570e06) (w 0x31d42c086371aaa 0x68c3fd88e11162 0x21b432c881b0212 0x1bc03582190296))) (q (q (w 0x307c370406f8d2a 0x1394359852e8297 0xe3c3a9452f8af2 0x1c3c59a438f8702) (w 0x1be035806f0cb3 0x1a7c38185971089 0x15744d046b38d6e 0x155c58f870d108b)) (q (w 0x2dde0e3888e942b 0x1ac0378885142a 0x15a44d28664942b 0x1edc16b8ca309be) (w 0x1c440a7888b00e2 0x1a542ab8f351136 0x36f40db8d9c934b 0x36e435c858d0dba))))))) (q (q (q (q (q (q (w 0x206416b8e4d04a2 0x1c442ab89a50212 0x98a4d2c40d0d2a 0x11417f8301053a) (w 0x24fc4b884e71256 0x226c2b8850b0a1e 0x53c0dd87f918de 0x3a8a022c895000e)) (q (w 0x1c3c2b18cb31d52 0x206434a81bb0ff2 0x269444780450212 0x1ac037886b142a) (w 0x14b439a8158808b 0x23840d387cc80df 0x1f5c36287ef190e 0x6f43d541598d2a))) (q (q (w 0x221c2b487cd1946 0xdec17f866f127e 0x1a9c0ac870d1d92 0x1f542ab86950fae) (w 0x382c3f74159808a 0x1140ac87d884c7 0x29d420487ce82b3 0xdec17f82df0cd6)) (q (w 0x864353870d1d92 0x1f5434a806b0fae 0x102608080450aae 0xeec4d982f1067d) (w 0x1c0c4c088e1128a 0x56408084090fde 0x1f5c10c86a70aae 0x1143ec869500d6)))) (q (q (q (w 0x102610c871882b3 0x98a296c2e305fd 0x5643f187d70812 0x32c20acc04500d6) (w 0x18dc1e185f70d1a 0x143c4b8892b0892 0x1f92131c6a70a16 0x140c1a3860117d2)) (q (w 0x2a7428447358fbe 0x221e378892b0c6e 0x1143eb873502b1 0x32fc203404580d6) (w 0x33441ee83d71156 0xc941938cc31472 0x1ae08782e1131a 0x31dc31b8d550321))) (q (q (w 0x5660878d89021e 0x21dc40b85570d65 0x220c34a81c7035a 0xf340ac440790da) (w 0x1ac39ac86d0d67 0x912035c22b0bbe 0xc9c51c820100c6 0x43c170898d03ae)) (q (w 0xc7c1ab806b080e 0x5cc037406b808a 0x30c3a1850b031e 0xd7c3a4820d09ce) (w 0x334414a806700da 0xb846a483271472 0x1be087831f000e 0x68400a80130285))))) (q (q (q (q (w 0x2d426d8e250136 0xebc57880a31a42 0x1c4416a8f390762 0x139c3a440158aae) (w 0x24344fe850b0187 0xf0c1ee801510ee 0x1c440b87b502b2 0x1264031806700da)) (q (w 0xc7c00385031472 0x1a54035840d021e 0x177c022822b00de 0x155c0dd8876802b) (w 0x220c6378f350fee 0x177c0378695002a 0x56035822b008a 0x1d0c2738d910e95))) (q (q (w 0x9c41af820d0e92 0x334414a8025197e 0x26346a483271472 0x43c18f800705c2) (w 0x1be76a897080d7 0x21c20a1cd6913fa 0x1ac439417381d2 0x542ef80450456)) (q (w 0x26345d3806a802b 0x21ca0c7c10f05c2 0x28e40c7884f109a 0x5602285df002a) (w 0x30a0c7c0e91491 0x33d44fe850b07ba 0x30e087831f000e 0x50a203ce6f12e1)))) (q (q (q (w 0x2fe20a1c571021e 0x316c755484d873e 0x33bc241899091c3 0x11642bc857f0532) (w 0x1ae441a897b0dda 0x1fa418f80070d56 0x1b7241ac201079a 0x2b143ee88350e1a)) (q (w 0x330c4f8811b0226 0x1c28e87ef031e 0x1f3c34a87e9063e 0xdf41bd82e1119a) (w 0xe1c3e68563070a 0x1adc5a987ee8a3b 0x24ac77f48358d56 0x1fba4bdc3cd0ae2))) (q (q (w 0x20d436e897b0e02 0xe1c3e685630fc6 0x147434a837b0fb2 0x1f5402287d919a2) (w 0x212c3a4451d802a 0x18c402382990fca 0x27841928b4b0dda 0x8ac74883c312b2)) (q (w 0x1b7436f83590d56 0x33443e7837b08c6 0xb8418f8007161e 0x3cd43f787d50d2a) (w 0x1a542ef87110aae 0x3d1428e8015008a 0x3cd42608f4a802b 0x24ac6c240459a22)))))) (q (q (q (q (q (w 0x12428744c18ae2 0x20d608d83270a3b 0x26061bd8387166d 0x27c24d2c1c10f99) (w 0x3b9250accc3187a 0x1a544c04a319462 0x1a542b18e949303 0x85474087f89493)) (q (w 0x1aac72d4a9d8432 0x17c259bc67d0d0a 0x196c32b82431aa6 0x94232bc5bf1c5a) (w 0x14043218bed1be2 0x1a1c35d86b90bde 0x155c34a867d0d0a 0x195c732845c96a7))) (q (q (w 0x2e5e2df8e271c5a 0x2d4c36e86d9050e 0x3640688503153a 0x171c2ab85690d2a) (w 0x12f400d845c974f 0x284c22085f30bde 0x1a1c35d86b90a02 0x30f62e186950cfa)) (q (w 0x201c41386a71e51 0x140c4228c5b9122 0x160434a801501b2 0x211600a8ba70aae) (w 0x3a4c3328139189d 0x3a041dc82c10c8a 0x1a9c34a8ec917be 0x20945d3c5630432)))) (q (q (q (w 0x2114447880517bf 0x5406c85030b02 0x1aac5ee8d6c908b 0x1aac5d586850d12) (w 0x404203850e9757 0x2eac36c862b1d26 0x1fe43fd86790fe2 0x16345d38db8880f)) (q (w 0x1b741dc8e4d172e 0x155c5a986d90c52 0x2f762818b1d0d2a 0x143c31b84491a55) (w 0xe945ee810918ea 0x1a545a986dd0772 0x2a74203855d0aae 0x5406c80d10aae))) (q (q (w 0x19e45ef43a58d2a 0xe944478805114a 0x211400a80d90a06 0x101e3028800874b) (w 0x2fb428048458fea 0x2f7634a86870d72 0x316c3018ecd10a1 0x2ea47268bdd0dba)) (q (w 0x3cbc77c85570d2a 0x21145efc5570d2a 0x34428185690b02 0x98a627c01501b2) (w 0x278c76e821f0202 0x10da4f1c3b910a2 0x1114220801b003a 0x1fcc4f189aa98b7))))) (q (q (q (q (w 0x321e21d850093c7 0x6c00b8bed003a 0x163445a89e29947 0x140c5ef8ef90b2a) (w 0x3cbc00a80d901a2 0x3a024f1c6950aae 0x22141318bdf843e 0x1a544f181090cf2)) (q (w 0x4e474549e38aae 0xbdc76e8e4d0d1a 0x191410f825b0d4e 0x313c4f18844997f) (w 0x278e00a80d906b6 0x223c45286791b25 0x5406c83a513c6 0xb041f343a58d2a))) (q (q (w 0x297c5ef871887cf 0xe9434a8a330ac6 0x2c542548bac874b 0x3a4a4f1c50f12e2) (w 0x273e10c89cf0772 0x217458ac60511b1 0xe943868f44975b 0xd642b18462874b)) (q (w 0x2d4a627c7f91b3a 0x158c2ae86dd153a 0x2cd43fc888f1b3a 0x22d254ec695081a) (w 0x1fd440285571e5e 0xec47934d218d2a 0xe9454e86951a42 0x313c00a80d101b2)))) (q (q (q (w 0x5406c80d1153a 0x2e3434a83a5081a 0x383479c4a9d8a06 0xec40c58d29125a) (w 0x2e3636e86870a02 0xe961d2870f1539 0x2a7643681b90fed 0x2a72627cf2f1d71)) (q (w 0xd6c65f4a9d874a 0x2a741adce81174e 0x21ac34a85030aae 0xe944368679102e) (w 0x2a761d2886d1b36 0x21b454e81c71b51 0x2e346c34a9d874a 0x2e362b183b10e22))) (q (q (w 0x25c4285829d1255 0x155c62749e393c6 0x2eaa32cc6590d2a 0xec42b186dd17be) (w 0x21dc48681bb0fee 0x2a74206870f0cb2 0x177c1d2869510d6 0x15a412d8b96874b)) (q (w 0x143c2ae8e811936 0x50c02488a51b4a 0x177c281822b0e92 0x80418f8007021e) (w 0x2f7232cc5630d2a 0x1b744d5c9ab1c9a 0x206c4528da51e5e 0xdec0a185630d2a)))))))) (q (q (q (q (q (q (q (w 0x214c10285dd05fa 0xf5c45587fb0cb2 0x330c587832707ba 0xc7c003810f1a92) (w 0x8541f3465985c2 0x1c342ae8e811936 0x36c069865887cf 0x5439a80d101b2)) (q (w 0xec47484659874a 0x140421f84651002 0x16fc26487110d2a 0x15a429087110aae) (w 0x10c02484e30a1e 0x140c11587491b8a 0x43c193831f000e 0x35241ee83c305c2))) (q (q (w 0x7740ec80048087 0xec417e880b0fea 0xb8418f800706f6 0xec43888462887f) (w 0x10841618df48e6b 0xf5c21f8424953b 0xd646a483c307ba 0xc7c06885df0086)) (q (w 0x34c06d80d9074a 0x10e32c870f002a 0x43c4fe851d0185 0x1b7410a8b528187) (w 0x1c3c1d88e810aba 0x39445cb443f8aae 0xe7c35c8a13188e 0x39347488db1075e)))) (q (q (q (w 0x12642b483c3102e 0x177c28180c302b2 0x155c387822b0d2a 0x1fda128c2d704a2) (w 0x21dc21f825101ae 0x35e34a80d10286 0x2bbc16781b70f69 0x1fdc23183af073e)) (q (w 0x94638885570e6a 0x15761d885631539 0xf0c2ae81bb0fed 0x24340e28cf50f6a) (w 0x126440b840d01a2 0x157412888768abb 0x35c1ac8499102e 0xc7c32c80430d2a))) (q (q (w 0x10e00a85df074a 0x292206bc3590e69 0x2922128c6b71d1a 0x1adc2b189451db6) (w 0x18a42c58dfe874b 0x1a7c4638ca713b2 0x3d3440888050d6e 0x1a542b1835a8abb)) (q (w 0x1966302886886b7 0x20c41ad835707ce 0x158c28188b1035a 0x10fc06b43e78d2a) (w 0x3441f380d7971a 0x15742b186951e9a 0xf9e021801501b2 0x25f4314858b1945))))) (q (q (q (q (w 0x231c21fcca713b2 0xf9c39ac6b70d3e 0x158c34a8f4d01a2 0x10c00a80d90aba) (w 0x22941708c1c87cf 0x944637888f104a 0x23921d2c8ff074a 0x158c1d283e70e6a)) (q (w 0x36406886950aba 0xe960218f4d002a 0xafc05184050565 0xf9e6fa864f042a) (w 0x39da2aec10f1479 0x6bc418473585c2 0xe967a383a4921b 0x36c24ecc1af1031))) (q (q (w 0x16742d28a3d8abe 0x74c6538c0f19f2 0x1a5434f86b70e02 0x2a761d280431106) (w 0x231c2ab8703087d 0x1adc34a801501a2 0x10c441843f8d3e 0x6bc43b4043874a)) (q (w 0xe9454e88170086 0xe962a78a3c8087 0x142a381c1af102d 0x28f62bc88c789ca) (w 0x28563a787451429 0x18143f289a10fa5 0x155c281835b0c02 0xd6e206870d0086)))) (q (q (q (w 0xbf45ad822d0419 0x1d0c06f838703be 0x3c38b80110e52 0x77e4f883cd05c2) (w 0xdec4c088cf1355 0x9c06e82fd0f9a 0x330c08d811303be 0x177c1ad87d705c2)) (q (w 0x1f542ab801501a2 0x1f4a116c70d0086 0xd6e0218c490c0a 0xf41ac8a130cad) (w 0x196c60f89590852 0x39442808169075e 0x13b429d86dd0db2 0x16fc26c8cef0d72))) (q (q (w 0x155c726870d0d2a 0x2fe43228662807b 0x311c55886bb15e2 0x16342dc8cef0c52) (w 0x1f64726835b007a 0x540688503045a 0x1c3402185570d2a 0x10c3f187ef0fbe)) (q (w 0x5a60078b10807b 0x26040b4802705f9 0x28d435580bf022e 0x69c1e98a751a26) (w 0x35a08bc5810faa 0x2b8206bc5570d2a 0x3cbc75b422d8d2a 0x155c34a8503045a)))))) (q (q (q (q (q (w 0x1f3c38681170fb2 0x8b602180150fde 0x8b43eb811913c5 0x1f3c2c0800f0bbe) (w 0x543e680dd0fde 0x35c3ef80430faa 0x1f3c38681170fb2 0x5406887e3007a)) (q (w 0x35da00ac0430fde 0x18143ef403d89ce 0x5208bc7d301af 0x139c28540159e8e) (w 0x2772116c1690e62 0x24ac37882011cde 0xd6e1e68571138a 0x16e61ee820313c1))) (q (q (w 0xf9a21fc43f0029 0x3ccc79a46578ac6 0x196e34f86950e0a 0x196c3ec889713a1) (w 0x10c21f87e3002a 0x1a5438280448cb7 0x385c4d240458d3e 0x1143ec88cd0f9e)) (q (w 0x1f8c32d87d705c2 0x10c34a87d5087e 0x382200ac0150d3e 0x2092022c34b0246) (w 0x10fe08081291a26 0x5232dc603114d 0x3d442b46d98a3e 0x147c43b473181ca)))) (q (q (q (w 0x260604e80b6912f 0x26862c081191455 0x20124d5c4b70bd9 0x3440788cd1070e) (w 0x47414a87549457 0x44c5b58b4b007a 0xb8441d85dd09ce 0x4764c68cd104e2)) (q (w 0x47454ec11b16b9 0x1aac53a411d85c2 0x2c46302896695c3 0x10fc7878b5390ba) (w 0x2f1a21fc503002a 0x38344444b5d8eaa 0x10fc77788a4971b 0xa04758443f802a))) (q (q (w 0x1f459b824318fa 0x57442b8b531be2 0x61c0c7818b158a 0xdec1c388050ac6) (w 0x209447c8147001e 0x2d2c00a8a2b161e 0x804661811b079a 0xa0621f888f13e2)) (q (w 0x334417e802703bd 0x46c14081df85c2 0x177c1e68cc31696 0x10fc4478015028e) (w 0x1aec3158e388503 0x1c82562c6dd0dbe 0x4745a9c0d501ba 0x158c4028381071e))))) (q (q (q (q (w 0x23e434a837b158a 0xb8454e8b0f104a 0x349447a411d8b72 0x47417e8d4f03ae) (w 0x36944528d1b10ba 0xb8458788250502 0x51c007843f111e 0x1b6447f8695002a)) (q (w 0xe3a08ec015112e 0x1a4c634428196a6 0x81e10389fc8703 0x35821c7c1e11849) (w 0x17fc3fa443f87b6 0x2c3e16b8240912f 0x256c55e854f153d 0x2a7e60586b70d2a))) (q (q (w 0x16a25a9c0d119a1 0x1bec2a786d716ae 0x1b5e25d845c8b53 0x3c125abc64b0565) (w 0x190c32f4b978c46 0x1a542b18ac4974f 0x2f1e2fe88e49757 0x3c62103c119040d)) (q (w 0x140c32485a912fa 0x26241f58af10b5a 0x33ba5eec3af073e 0x2af478c4bdf8376) (w 0x21625eec6b717ba 0x4642878207089a 0x23845ee8846840f 0x2f7c6ff4bdd8d2a)))) (q (q (q (w 0x3345788dd70b3a 0x2f7c5954c0f87ee 0x346c607895b0a9e 0x3346058c6f0d2a) (w 0x6825efc84707ee 0x28c55f8199138e 0x2afe30088a6938f 0x19242d4897d1e15)) (q (w 0xe7c1f58bf904ce 0x1a5447083ab075e 0x2af44708f0a8b53 0x1a542d685a90d6e) (w 0x12bc3e84c0f8a06 0x1adc55e88e1181e 0x1a5428185ad0b52 0xb5c1a68422895f))) (q (q (w 0x204c0d488108b53 0x6a43fd4c0f9106 0x307640d886d1026 0x36c4133859d1bad) (w 0x3341d583af073e 0x17e46e04c4787ee 0x311c4ad8a9f0a9e 0x1a5460588e1019a)) (q (w 0x79c18a48e187ee 0x305c2ed4315869a 0x256434483148bb7 0xb5c1a685a90db6) (w 0x157c76243158756 0x263c75f865f0a9e 0x244458089090c46 0x220c18a83ab178e))))))) (q (q (q (q (q (q (w 0x33236dc69511c2 0x20de41b8b5907fa 0x102e12d825d0815 0x17141dd836b0d21) (w 0x153c276897d128a 0x1adc34a81d31ba2 0x18ac13c866286d7 0x1b74524836a8b8b)) (q (w 0x374451d854f0c92 0x17121b5c6b70d2a 0x7143df45c5896a 0x1adc2028cf88c57) (w 0x1a542b18cba928b 0x36b435c8c5a92b7 0x13643f94a3b9896 0x2bc45fc8e4e953f))) (q (q (w 0x17144e94b01873e 0x171632386a31886 0x24ba60bc58b194d 0x18044b3492f81ee) (w 0x2bc459f4c4391ea 0x311e1fb80cc967f 0x28ec2a7855f19ed 0x37c45a382669893)) (q (w 0x188c34286bb1c8e 0xb5c5a38af08d77 0x96c16b8e34968f 0x1f9430087de989f) (w 0x28ea65dc51f1937 0x1a0428046bb8d76 0x2e2e1a38b8a997f 0x1d4a689c3b516a9)))) (q (q (q (w 0x23842574d2187ae 0x23861d88baa895f 0x1b6e36d8c0f1061 0x2eae12d82c70059) (w 0x303e40481bb0fcd 0x1f4a692c1bb0ff1 0x2f7c5ee4d298376 0x30746fe8bc097bb)) (q (w 0x258e60582f912c6 0x153c6fe8dd7106d 0x302c35b8963183a 0x2f72257c2f9095e) (w 0x4644df48379d4a 0x27b43fc496387be 0x2cac40885a51022 0x345422a49bf8ac6))) (q (q (w 0x27742f482990952 0x24ac3788a350646 0x15c468683cd0236 0x2f060e087f493db) (w 0x263c1d783ab1dc9 0x3076311869517bf 0x1ecc16d84d70ccd 0x1fd460e8f31037e)) (q (w 0x306c31188531966 0x12bc36d88b09a2b 0x3aec4cc46db85f2 0x1b6c24985ff0c0a) (w 0xf41eb8ee68927 0x177236dc2e1153a 0x1b6c17e8a9d1726 0x17765c882e1007a))))) (q (q (q (q (w 0x741a481bb0fb9 0x2cac6dc801b002e 0x158c5788b01159a 0xdec2ee855f0a9e) (w 0x198a36dcca90ae2 0x1aac37586371d7e 0x15c431186db157a 0x2e4142802c8db7)) (q (w 0x26661b68198805b 0xb416983bb1dd2 0xdec2ee88850252 0x2ebc3754a9d85f2) (w 0x2af42e086ab04ce 0x2945d58a9d159b 0x6a43ec87b91036 0x1fec5ac8a33037e))) (q (q (w 0x32a42b886230db6 0x1b6e2af854f0ac6 0x1b6a519c62317bd 0x14f42b885b50992) (w 0xeac782887a8db7 0x2e9c75e4a9d8c46 0x1b6c54e8ebf108e 0x3b0c519854f0abe)) (q (w 0x345424985ff0c0a 0x124e60d86230d2a 0x1a5417c8b97108d 0xc3c28046db931e) (w 0x211a187c6951612 0xc3c62d864b1da2 0x188c427830f9a26 0x1ae434386850cfa)))) (q (q (q (w 0x192e36d898f1896 0x2e5c519c5ff10f5 0x192c36d898f0d2a 0x1a1434386b9061e) (w 0x188c625898f0cfa 0x192e2b18bc0861f 0x20244df8d5f0199 0x158c4088b2b0fe2)) (q (w 0x1a545cb864b0382 0x33618781b505f2 0x3344bb81c11021 0xc3c2b186230d2a) (w 0x3ba40948998819b 0x177416987f90776 0x2b3417c837b005a 0x1f345df80a51756))) (q (q (w 0x7243fa8b2b0fe2 0x32a42da84c90382 0x6d40668571038e 0x14f420686230d8a) (w 0x336187855f0ac6 0x2ac26b82c70059 0x2cac3f88bbf13ae 0x6d40e081c90fee)) (q (w 0xb62af85630d8a 0x2940fa8bab04cd 0x1fc45df85db09ae 0x7040e487f71656) (w 0x17043428689036a 0x157c066802d157a 0x1b14249830f0ac6 0xb660d86230d2a)))))) (q (q (q (q (q (w 0x2eb2066c2c704cd 0xfdc40a402d805a 0xeee01e8168861f 0x316c00e843d1b41) (w 0x157c2a7801b002e 0x1706052819e8927 0x10a22edc5a51655 0x1f3470682c30692)) (q (w 0x6a40d7841f1b3a 0x2bc41d783b1031a 0x192e0948af68bbb 0x1402343c61b0ba5) (w 0x4a471d46db81ee 0xb24ccc0f7068a 0x2ea4dfc5ad1e86 0x23c03c801b09ae))) (q (q (w 0x62c0c7815f0f1e 0x3b6078818701da 0x62a54ec1c70fa5 0x245a566cb6d182a) (w 0xa7431f4af79722 0x19a449586eb8dd6 0x181438788a09603 0x26fe2d6802d137e)) (q (w 0x26fa584c4ed1e11 0x7044004b2b9782 0x2cae5958605137e 0x4bc5cb8ae118f9) (w 0x188c34a89a110a2 0x35c41db80ec825f 0x37d412d80a3058e 0x4bc40a81c90f66)))) (q (q (q (w 0xb438089bf10d2 0x3c442385c30b5a 0x1a543118b2b0ac6 0x154c75e402d9836) (w 0x35c433083b709ae 0x37d412d82c70c8a 0x6d40e488210f7e 0x174c220802d0c0a)) (q (w 0x158c07888470b86 0x306c34a86231656 0x2442016cf47137e 0x20a2076c70f17ba) (w 0x1c3c5ee412f9a36 0x20c2163c0ed178e 0x20622a9c8110352 0x10342ee8d1b166a))) (q (q (w 0x177464a841e8bbb 0x74a2eec3531a36 0x204440487f1128a 0x26860138168928b) (w 0xe1437882991429 0x2e540ef89f1079a 0x17f441441df9722 0x6d440c8409137f)) (q (w 0x2004078894a942b 0x222c1a581290f7e 0x1fc4094894a95c3 0x252a595c7f90f5a) (w 0x1c3c4da494b9082 0x177638785dc936b 0x2db644d8f0f1221 0x1c3c16b89c10bb9))))) (q (q (q (q (w 0x252e4a587c48bbb 0x271a5c9cdf91135 0x21042f882bf055e 0x37a432b80851bea) (w 0x3c440c88930f6e 0x2e9e0b588a68caf 0x2eae439816b1141 0x7040e48ae11041)) (q (w 0x44c48a4ae1836a 0x17ee2fd890a8227 0x37d248ac3c50e95 0x2eb63db87f901e2) (w 0x22a40e08a491011 0x2ebe1a885d09493 0x1c046538dd71491 0x1a142fb4a498d6e))) (q (q (w 0x21cc5d78800977f 0x36c0698722975f 0xc56387831497bb 0x204444180fd12e5) (w 0x17425efc8311162 0x1c3c2d44c158686 0x3c522d4c3ab107e 0x177c163483f8266)) (q (w 0x32562fe888a858f 0x1f9a382c705106d 0x258c4104837802a 0x35562b18e109a2b) (w 0x20442b18c3d18f9 0xbf4068837b070e 0x140c170898d06b6 0x30f601685c31c8e)))) (q (q (q (w 0x1f92257c701095d 0xeac5644ba7974e 0x1de40f78e870fb2 0x2e9e1158975174e) (w 0xb478c87790fbd 0x34526afc5fd0bbe 0x239418a8d158ae2 0x222c01686951142)) (q (w 0x1f7a6b6c5fd095e 0x258c4144bab9756 0x22a448883150ae2 0xb1c68d8d149ae3) (w 0x17f445087df0e1e 0x258c09742c7805a 0x3b441b870f0ae2 0x3b6163802d1152))) (q (q (w 0x2004097c70f1965 0x4bc60742c79142 0x17f4163412f9152 0x3b40a381bb025e) (w 0x35c2076cf190c46 0x1a5407684af1ada 0x325444940ed805a 0x2c72076c0ed025f)) (q (w 0x346c58d8bb912c6 0xb4281870f0e0a 0xb1e0768015186a 0xbe45d386011755) (w 0x335421547058b5a 0x258e16b870f06a6 0xdec0bb8c7d0ff5 0x1944170898d05fa))))))))) (q (q (q (q (q (q (q (q (w 0x75c220896310da 0x170c6348e470ba6 0x140c16385c70c46 0xb438280150d2a) (w 0x177444242c781da 0x1c1400a82c712da 0xb1e076802d0456 0x50c44283151031)) (q (w 0x6bc17c84af17be 0xb1c0a380430376 0x10e016869501da 0x158c4be89ed11c9) (w 0xf40ef40ed9002 0x25f44888571106a 0x202443d856305c2 0x3b20efc02d0456))) (q (q (w 0x3c640e081df0bfa 0x2b82076c043038e 0x71c44987d70bfa 0x357c3bc87e683bf) (w 0xb478c81df01da 0x2512076c043038e 0x1c0452482510bb6 0x2c74170835b1636)) (q (w 0x70420686951646 0x220a0efc5df036a 0x31a40eb8c3d12f6 0x1a540ef8f110c46) (w 0x24ac4ee41df805a 0x195c2b883c30892 0xf9c5d68b6d138e 0x3c4420808505b2)))) (q (q (q (w 0x1fe440c87b70ac6 0x16b4281801503be 0x6d40e481c1005a 0x77e07685df0086) (w 0xd442e88c31175d 0x1f5a128cd2705f2 0x274457f87ef12f6 0x70407681df04a2)) (q (w 0x10e0168043038e 0x22a4076c5fd1141 0x14840218eef03bf 0x30d2128c5ad0a06) (w 0x4b446a89a305ae 0xd2c02282191c26 0x344c1608f36858f 0x1fec0dd87d8862b))) (q (q (w 0xb1c00a8c150b52 0xb402182510a06 0x349c7898014858f 0x140c12882c706b7) (w 0x10ea128c043005a 0x9fc77442c7802e 0x158c1b585c50926 0x1c044be80c712ee)) (q (w 0x31e31186950d46 0x28521b5cbc71221 0x158c07881c91296 0x94418f85fd1012) (w 0x2b84021802d0696 0x31c1b5831f0382 0x10c128840d1e32 0x31e28185ad005a))))) (q (q (q (q (w 0x94643d85fd10e5 0x1f9c1f3c5fd0fbd 0x140c06385208927 0x84412040c78b5a) (w 0x34e41d189d71be2 0x3c64063834303de 0x2c6a063c043005a 0x10c0638e0b0812)) (q (w 0x140c063835b005a 0x2472016c043005a 0x10e53a85810cd2 0xcfa063c4ed144d) (w 0x3fc3ee435b8272 0x434229850e8747 0x17162738aba895f 0x176e2ab86bb1ca1))) (q (q (w 0x17f446c85dd8e1a 0x194678c8847005a 0xb5c4da8c931891 0x195e45286231b4a) (w 0x3c9235dc5fd11b1 0x1654019470585c6 0x211c2ee8f188ef3 0x1946016865111ee)) (q (w 0x17b42f7805f08b9 0x21ee30088d89083 0x147c495c02d1659 0xd6e111835a928b) (w 0x90a4a5c2611a25 0x17c46568d530612 0xc546f8864509a6 0x284c34a86dd1a26)))) (q (q (q (w 0x1c342ab83b51296 0x1a147258b548613 0x252c50983090cfa 0xc263868557076a) (w 0x8641a186a708fd 0x19444a28014862b 0x24ac32885030612 0x2fc0b443099836)) (q (w 0xb4302885c876b 0xc2223fc02d11b2 0x33da32bc02d0cae 0x1bfc36a864d1612) (w 0x18bc2ea8e051616 0x1a7c35b85c30d2a 0x20121fec3fd04c2 0x75c17e83871aaa))) (q (q (w 0xb84466882507fa 0xb418486511456 0xd2c79143fd84c2 0x47475a83fd111e) (w 0x391c016801510ee 0x349c32883090b86 0x1944184847f0cae 0x47636c8650805b)) (q (w 0x394431182ab1e01 0x19444eb870d0b86 0xb408e85570612 0xc240168557119e) (w 0x47676987e2805b 0xaae0e081c90f59 0x1bba184c67d1dad 0xbf21fec6b507ae)))))) (q (q (q (q (q (w 0x1d0c0f1874b06fa 0x46c703820d0e92 0xb844f08b4b064a 0xafc535823e88ff) (w 0x21404481ed1cb2 0x97c13342bf86a2 0x1af435f8bcb0bda 0x19046298d630d0a)) (q (w 0x237a317c3f10e12 0x194659788630c0a 0x240a32bc0ff15bd 0x225448b890b0ca2) (w 0x194430088de8ca3 0x19442fe88de8ca3 0x21f461b88aa8ca3 0x1b6628c88ec8dab))) (q (q (w 0x218a36ec64315e9 0xf0c52e892b8c0a 0x4dc09f878c928b 0x218c693890a9297) (w 0x252a4b1c6050bfa 0x252e1a182eb1a32 0xd0c4a585370bf5 0x258c48188b510c6)) (q (w 0x20aa2fdc8ed05d6 0x2be24a5c13d035e 0x17ec489894b128a 0x23b447c86a90c1a) (w 0x242a2fdc8df0fd2 0x242a4a2c2190bfa 0x202c2b185fd139e 0x19c461b89511226)))) (q (q (q (w 0x2fac16f867b1156 0x183c305894512d6 0x183430886ed0786 0x2bdc2bb882b027a) (w 0x237c47c86e50fd2 0x17ec43e88df1256 0x1944476851b0db2 0x80c3f545fb912a)) (q (w 0x194601388ca8c1f 0xc9a36cc7131b85 0x34c06d860f1682 0x13405647eb85c2) (w 0x5440ce81990986 0x17b402f8224815b 0x1a0c55748cb8bde 0xe6c5fc492b8cfa))) (q (q (w 0xe6e56b8a9915de 0x23aa4a2c02d1145 0x6b43d7494b8bfa 0x6ac3dc49518386) (w 0xcfa4b1c9511036 0x17fc475496d80be 0x162c5e4497790b6 0x2cd41a087fe92f7)) (q (w 0x1ffc00a87d08fff 0x25f63888b350fff 0xeac0fa8e0d0849 0x312a4d1cb890682) (w 0x25f6388897d0aae 0x19d459a86d31461 0x155c38889a30d0a 0x1ffc4be8557119e))))) (q (q (q (q (w 0x2cfa369c711166a 0x155c38885a9189e 0x2f3c42d45a98d2a 0x1b4e36985190fff) (w 0x1b4c38885571839 0x1b4c38885da8da7 0x176c2d486d28bb7 0x61c01a80988b53)) (q (w 0x1cc42c40358312 0x147c2d445db945e 0x1b4e1ef89e08b53 0x1182063c551018d) (w 0x115c65e44618a26 0xe4c38547118c9a 0x233e1d789588e17 0x25f66cc805f0dcd))) (q (q (w 0x2ae24d1c3911dd5 0xeec11649c78be2 0x7dc5658a44845b 0x275e29f846c939f) (w 0x87c44482af1971 0xbc45fc49ed84b6 0x502513c429142b 0x20c46a4a2b818a)) (q (w 0xd2c10c824515a6 0xb443a4045808a 0xe06311838091ab 0x28be27285250a11) (w 0x31da518c48b0e99 0x15944b04a49879a 0x12fc2628d348acb 0x117a4b0c1a10d42)))) (q (q (q (w 0xf5c5d9445f8966 0x2aee29f8c0294eb 0x1c8427285791e59 0x36c06c80d30a8e) (w 0x3a7422e47838f06 0x2b5e0518a8895a7 0x2b8621289a90855 0x832577c08d0305)) (q (w 0x1b6a57bc44b1c6e 0x3c1c65e46db8d3a 0x190434286bd0d7e 0x143257fc707194e) (w 0x85c11f4b098cd2 0x4b44dc4b358686 0x2b9e07b8ae69373 0x2d5603e80830f4d))) (q (q (w 0x2d7a5b6c0d30021 0x31a25c4c4d509b6 0x172c4848ba78d32 0x1b440eb861b06d6) (w 0x2eae2a183931bbe 0x2eb667d8e890079 0x174a36ec4570db9 0x9fc0c54baf8c4a)) (q (w 0x2f3e06987489767 0x18142e18d3f10d1 0x1e92601c8e506d6 0x1814601886903e2) (w 0xdcc4b54c0391ca 0xbcc52c821904ce 0x296635281371796 0x173260ac0eb1805))))))) (q (q (q (q (q (q (w 0x263444d8659068e 0x280c44180d103ae 0xec3d2851911fe 0x344441830105be) (w 0x36322e6c7ef03ae 0x181443481eb068e 0x3a440883871162 0xc1416f85cd018a)) (q (w 0x263444d86a90602 0x23940eb8c151106 0x39460145cd81a2 0xbd44e645cd8b9a) (w 0x2b3c2f68a131d8a 0x1a240674a038d4a 0x210c27a8163159f 0x2044501851108ae))) (q (q (w 0x296444d898d01b2 0x21a40f781eb1106 0x13e41b58c030c0a 0x13ac0eb85cf0882) (w 0x1fbc2e688e50d32 0x154440841638a36 0x115c4c68b5f01b2 0x296450188831136)) (q (w 0x21a4141862503de 0x300c30285c315b2 0x239434c81d706d6 0x58c2e68699173a) (w 0x17ca0b1c51b0fde 0x7bc5c988830e6a 0x58c28985150202 0x19645e389110b86)))) (q (q (q (w 0x154400b416391ca 0x58c58d45138ac2 0x246c2b1818a82c7 0x7fc1bd8391006e) (w 0x20445ef897313b6 0x20c413488b103ae 0x145619283271cf2 0x1e922e6c3c31281)) (q (w 0x21a22e7c995042e 0xdac30285c314fa 0x170c468465991ca 0x3bf41a389ae9087) (w 0x16c027805d1086 0x280e7a9886892e7 0x196658d89730cb1 0x25ce06280c90305))) (q (q (w 0x296606c83930609 0x1b2a5c9c53302dd 0x19623adcddf0eb6 0x129c3ad465982c6) (w 0x24fc06d850d08ea 0xc14335866f05ca 0x6bc5a7447585fa 0xb5c71788ff0842)) (q (w 0x29644088347063e 0x23cc016891b1106 0x390c544475b83ae 0x20441a3875b04fe) (w 0xb448d888314b2 0x1b2a3adc1d711e6 0x34434c8c8d0d0e 0x7ec673853d0cd6))))) (q (q (q (q (w 0x9fc6ef82fd060a 0xb448d888306f6 0x2dc73041fb83ae 0x99c05581a1096a) (w 0x2d7c0d7883102ba 0x14cc2ac856111fe 0xc401d81830316 0x1a1e56e8e0d03f2)) (q (w 0x6bc4188bbb1cc1 0x15642b088ff16be 0x2044494818b0a66 0x75c016891b14b2) (w 0x1c4c213453384ee 0x23fc0d58b4f178f 0x2e242d34bdf838a 0x66405c8535096a))) (q (q (w 0x20c45a7809d0342 0x53c03a88e48a6b 0x2f7c3e585350212 0x34401d80e90f4a) (w 0x7ec34382770a66 0x20443ad886915ba 0x246c0eb888314b2 0xee18f88f3005a)) (q (w 0x7ee5eb81a31021 0xc7c5a78aeb1df9 0xec0fd803b0682 0xcd451085ce83f7) (w 0x79c0f68e0d1362 0xec34e834103f6 0x2c6a01dc1630cb2 0x12437141fb83de)))) (q (q (q (w 0xa543a4839116d2 0x34c6a4832713b6 0x245c389898d11fe 0xb84087840d11a6) (w 0xe441c18c25084e 0xa5406980db06f6 0xc9c4c689db0786 0x246c46989171a92)) (q (w 0xb84115810f005a 0x34cc332453385ae 0x220c0eb85328a6b 0x169e0c9850e8a67) (w 0x58c47981fb0a65 0xee501803b1136 0x220a299c2e119c1 0xec458853303f6))) (q (q (w 0x58c479802d1236 0x7ee7a9886903ae 0x1e1a2e7c5c71635 0x24fc28684a70a4a) (w 0x19bc0e381ad0292 0xe241828ddf0916 0x3d4c43481ef1106 0x246c0eb85cf1212)) (q (w 0x22c40b188f3005a 0x30fc50145cf8076 0x220c408869d01fa 0x1b2c61b837b071a) (w 0xb448d866b0b9e 0xec458816311e6 0x388a2e7c1fb1136 0xd0c0f687db107e)))))) (q (q (q (q (q (w 0x6e441888111406 0x338444182eb035a 0xb448d81d70b9e 0x58c479803b1162) (w 0x23fa01dc1fb1136 0xd2c0a941fb8a3e 0x20c22e7c89b1292 0x147c73988ff11f6)) (q (w 0x14cc441835102a6 0x19662e7802d1236 0x1a1e40881c103f5 0x1a1c07881d70cb1) (w 0x614536818a8eb7 0xdc0f681e90f0f 0x3c4206802d0eb6 0xdc5f141e98d0e))) (q (q (w 0x6d432c87cb1062 0x154447f8b5f0392 0x75c0f485590ac2 0x7ea01bc68701e2) (w 0xdc04287cb0392 0x1fbc0b188f31406 0x2e341b540378076 0xd4c4a48b1b03d6)) (q (w 0x7c458d41e99136 0x147c3f741e983d2 0xe0c21f41fb8076 0x17f44fe88350722) (w 0x2ee417089db1286 0x245c73985cf1062 0x173e08088f30456 0x5160a2831f03d1)))) (q (q (q (w 0x226c170851513b5 0x7c40a2818d0252 0x245c08081510b9e 0x204407888e503ae) (w 0x246c0b588831756 0x22c447f88f3005a 0x276c1bd849a828b 0x2fac0ad889b1252)) (q (w 0x6cc41841e983ae 0x2143d287cb03d2 0x20b40a9823700fa 0x2eac40880f1028a) (w 0x7ec47f816b1106 0x23cc016891b06a6 0x22c401d87ef02c6 0x316a01bca03006e))) (q (q (w 0xd34587403b8b36 0x58e3838b86828b 0x14c425a848f1b61 0x2be15880ae83d3) (w 0x7ee04784dd1819 0x36c2158c4dd1d81 0x109a24dc4d309b2 0x2ccc68744b59512)) (q (w 0x14c632286348a2b 0x36c22e7ca89075a 0xb14544465989ba 0x2492343ca051532) (w 0x2bc475f475b8ae2 0xbd4067482d858a 0x25260b88984907f 0x2b6236ec6a50db9))))) (q (q (q (q (w 0x1c0a4c2cc5b0c4a 0x14ea501c7d5026a 0x316c2cd8167159e 0x59e27584fd09f2) (w 0x150c28080e90fed 0x186c35686c90a7a 0x1a644aa85d31102 0x14ec0b387028a77)) (q (w 0x1b742fe860109d6 0x34fc64188711406 0x170c4398605109e 0x146c3ea8b2304a2) (w 0x14ee50f8eb482cf 0x373429d81671105 0x213c69f8c8310e2 0x181435285c30d32))) (q (q (w 0x13ac43982511646 0x59c28c887682cf 0x2be26280ae82cf 0x94459186a515e9) (w 0xe9446a84b70966 0x131609e819c874b 0x14ee2108ad7033d 0x1c0e6cc897d08b9)) (q (w 0x126a4aac2511646 0xfa40cf4a038a92 0x21c4436881702b6 0x220c10d81c91266) (w 0x17c469587b510d6 0x12e426b8cd71b32 0x36c42b384b70966 0xe94440848f03d2)))) (q (q (q (w 0x1a646e68a0310ee 0x18144278c830b86 0x7a6591825110e6 0x11e44aa8d4d1105) (w 0x21dc29e84c903d2 0x7a60b388751406 0x1bb21d2c709194d 0x24ec37743e9879a)) (q (w 0x20b2083c3df020e 0x15dc08344798e1e 0x12e60528db0820f 0x167c416c6a116f1) (w 0x1bac377493b8c8e 0x280e3808c0a8dd7 0x28162ba84cb0b69 0xcea50fc16710e9))) (q (q (w 0x29b635482f3026e 0x2b3e16d87131b15 0xf8a0b9c0fb02e5 0xa746cb89910716) (w 0x1d9c35686ef180e 0x15445124ad78ee2 0x16242c78db0944b 0x163e2a88e848b13)) (q (w 0x2a22575ca890841 0x5cc047818b181a 0x220438782b082e7 0x2e257ac2db0a86) (w 0x1fdc0478173013a 0x5ce29e82db15ea 0xb0c1678a89142d 0x1a642228b9c8587)))))))) (q (q (q (q (q (q (w 0x2bd63848b9a942f 0x1be467c82af13a5 0x274e34a87010d6e 0x254a587c0db16d9) (w 0x6621b4c36904f2 0x57419f895394de 0x176c0a74a6f85e2 0x1f8406c88028bb7)) (q (w 0x267a5afc8751667 0x24943758d97053a 0x267e35685791882 0x2da622e84bb17ed) (w 0x22e221808b0939 0xbac18b832d0e49 0x34157833e8e4b 0x1172006c6a7043e))) (q (q (w 0xcfc25e8b6d826e 0xdcc00c88d10bde 0x170c17584ef0d22 0x1c925bcc69b0d4e) (w 0xddc1b78b7901d6 0x170c35384ef0d22 0xc6a1bbc69b05d6 0x1754143872581d6)) (q (w 0x170c10f826703ea 0x2de61bb869b05d6 0xcec133830d1909 0x1a6c17580c5001a) (w 0x1a9c2e18b7906ee 0x1754143831a861b 0x325c4c69b03ea 0xc345c4826716da)))) (q (q (q (w 0x2de446885ef097a 0x170c353801906ee 0x1a6c633400d85d6 0x316c5d7801a861b) (w 0xcfc1b9869109da 0xbac2f5845d00ba 0x2f2c18682670d36 0xdce32186a70b86)) (q (w 0x7dc3c986050f1d 0x10da2f5c22306ef 0x17aa5b6c5d9148a 0x17cc1118b6d19d2) (w 0x170c34d800d06e6 0x7dc5b643738d4e 0x17bc2f682230872 0x1a9c006869b0b86))) (q (q (w 0x7bc1bb437386e6 0x1a6c2e1800d16da 0x1a9c22d8d82801b 0x170c1b9800d06ef) (w 0xdce33c87ec801b 0x34121adc6a706b5 0x1fc22f5c69b03ea 0x4b456a4b6d835a)) (q (w 0x2e2609f8ad496f3 0xbac514899d13d1 0x1f0c0d888249737 0x2ebe62d85d29757) (w 0x3a3c37f85bb0ded 0x2ebe34c8bae8b77 0x14944ae46338c66 0x1bbc3768293095a))))) (q (q (q (q (w 0x122c3628b670822 0xe244f986ad186e 0x2f7e17889a88527 0x26621d1c0eb0745) (w 0x201a4ccc69d06ea 0xd7c71e48078c06 0x19a436486cd17c7 0x33d46b2850b052a)) (q (w 0x2bfc4294beb821e 0xa8c4ff4bf7914a 0x31fa601c163194e 0x344144c0b8d32) (w 0xc9470a8326982b 0x30be1a38c2e983b 0xe2c208826f0d95 0xa7614e8c068717))) (q (q (w 0x1c246234c31924a 0x30fe2cb8e04987b 0x2652230c05d08c1 0x3dc1d149958d3a) (w 0x24be34e892e8747 0x25ea4e7c0ff139d 0x13b4512497b8d7a 0x2e5e3498b96944b)) (q (w 0x238259fc70f167d 0x1a8c31748e18e1e 0x25862d289608c5f 0x2f8a262c3ef0989) (w 0x18345ae4be38c16 0xe6e389839a96bb 0x32b25a3c70f168d 0x51c2ed4c4784b6)))) (q (q (q (w 0x2b3607e8acc8bb7 0x238a56bcb9115ad 0x2ecc3c34c499822 0x284c0a2478795ba) (w 0x170c18681ef1a82 0xb5c1a38240828b 0x1b5630586d49767 0x305e38386bd182d)) (q (w 0x312e2a6858d0b7d 0x20a2627c5ff121d 0x279a633c8150bfe 0x314263fc37b0c36) (w 0xa842f74c519366 0x321634f868513fe 0x324e6e085fd1d79 0x325640085fd1011))) (q (q (w 0x32b6471860510cd 0x32ce445800d10e5 0x1814428800d109d 0x15e43754cb39966) (w 0x32f66ca87a308da 0xe444f3827313b5 0x1abc29286cc99ab 0x335e316849c8a4b)) (q (w 0x339e1a08e0d066d 0xc924a6c3931299 0x368a1b0c36106be 0x2340c44ce981e6) (w 0x33e61f989591512 0x34162a485551d79 0x3002558c70d1561 0x129c30a4c0189be)))))) (q (q (q (q (q (w 0x12942518c068c2b 0x111464685d88947 0x99a252c69903e2 0x3c0c4d88d0f9b9a) (w 0x344e09f896a9363 0x343e34682f11a1d 0x28ec2af854f1925 0x26d4387865f096e)) (q (w 0x211c16b8f190c46 0x157e0168866896f 0xbfa4dac59d1d31 0x28ee170832515a2) (w 0x2b4617583431631 0x7bc6a089890481 0x17a44b84b19869a 0x34562fe89e29927))) (q (q (w 0x346e16b83530851 0x2c4c594862707d5 0x3012594c2d70e12 0x2341334c0588ba) (w 0x1af42ce86f89a4f 0x2b440918daa8df3 0x5aa699c31f1c76 0x27545924d358a3e)) (q (w 0xaca4eacd3506a2 0x88611085f100b2 0x32b472b85f51649 0x276c140898c9a6b) (w 0x2e1e3848b868503 0x32b269fc3511959 0x147c47e49d593aa 0xa8e15182dc9aab)))) (q (q (q (w 0x3dc16ecd3502a5 0x1a3c36d4d359a7e 0x20ba347cd190886 0x1a3c16e89ef036a) (w 0x34fc07b8561195a 0xb7607b89d51aaa 0x36fa347c0f713a9 0x1a0c34480c71cd6)) (q (w 0x27bc6868d191236 0x23ec4178d350202 0xb7428d88f11aaa 0x1a7407b8cad1cbe) (w 0x238a16ecd3f0d1e 0x5ac656468f8c0a 0x35542d682dd115e 0x3dc6998cac85bb))) (q (q (w 0x34fc16e88990d3a 0x27bc3538c4893df 0x30424f7c2dd1132 0x1f6c4f789b315d2) (w 0x22641758a2911c6 0x1a7407b8d3f05ba 0x2fea16ec0f713aa 0xbac09549d58cea)) (q (w 0x27be2b88c308257 0x1bec24d89fb1805 0x2fee3838641182e 0xc92601c597102d) (w 0xb4c0664a47948e 0x35ac5f186cc819b 0x8c442742d38d5a 0x12043a3814d041e))))) (q (q (q (q (w 0x9c43b2850f0082 0xf8c30a887104da 0xd7c56b8197072e 0xc7c437887d06f6) (w 0x205c3e3892510da 0x83c118426d8fee 0x1d2c3a3827304de 0x83e1f187610eca)) (q (w 0x8c40eb8ba71d71 0x180c3104231909e 0x1c62137c7570efa 0x9bc15d82310402) (w 0x4340a6820f049e 0x279c30d86150a1e 0x14f429f854104da 0x1ed44f7892505a6))) (q (q (w 0x177c2b881bb038a 0x21f418f81c7035e 0x213c0a380151102 0x14fc2a0895d0812) (w 0x34ec4f7892505a6 0x21f42b881c70376 0x5444085df10de 0x213a0a6c883028e)) (q (w 0x24dc19f420f9e9e 0x40410782190463 0x18541e186370a1e 0x22043538925180e) (w 0x9b62bf8147002a 0x36c44f38a251641 0x359c3b884830c3a 0x15a440b86d910da)))) (q (q (w 0x31d4376826910f2 0x99c6878c071882 0x24dc72586370c86 0x1a2433d868d05e2) (w 0x1ab4353886f10fa 0x54440821904da 0xd6c53e426d828e 0x17bc31b86ed0786)) (w 0x170c10c85030d4e 0x21b433c88171646 0x51c00a88810d5a 0x26f84da)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1182075622925584638699248678375628351238979588),(3,1491011),(5,571985728915503451014106456151),(6,127008962437301),(7,548888),(8,1769950938648330244),(10,1139537711398584407),(11,119860593524869),(13,119860593524871),(14,119860593524883),(15,702641815212294172),(22,2072663),(23,218259904036963),(25,1153045214564843677),(26,66498447197157976588894352),(27,17047003262),(29,8449613206687204286623),(30,51682885427219),(31,59243416400319521383055493),(33,4685936913317500559391),(34,1040432130579267737),(43,1035923583082487951),(48,59847953106111429574983815),(50,391835709247488007),(53,30830818381368988665061396),(55,69820151979125755559075862),(57,83572547723273),(59,178283314408939000453610389508),(69,8707854109071897665669),(84,74357461319992923332534415),(86,57430396614789550138589321),(87,131402243891334),(97,314467601055266492132563820548),(99,140202430685341),(102,12483698833),(107,10200883224),(112,8191345248066774179987),(118,12885745728),(119,73751264213558706180432025),(130,15089828501747556081668),(131,572010482681241625),(137,14647106643980540108804),(139,11275534360),(142,1008892088639291457),(146,689133764974657566),(149,7932928714644005372054),(151,15436529718),(161,8522967772538641768473),(162,1040457420957458601),(165,626473226745166383067178696836),(166,628943362175374956726369812505),(172,8522967767039405907993),(177,1148544913673683120),(178,63475505413779753958277267),(179,14429880372),(180,1033125766064871882756),(181,1008912431551160473),(185,4219248811312966794518191881822260),(199,990895282786115731),(200,391851654649405465),(202,12214255657),(203,990895282651799685),(231,213861857525859),(232,1148557008569901247),(233,140204712976574),(234,990910128676315293),(239,15436611648),(242,10773348923201055662084),(244,121510062096436),(253,923334141549977745),(254,1026918033095172228),(259,6198569931210913931295),(262,10847144907794660253702),(263,12080971828),(272,8781690615065086386311),(278,232759022629158868273273552900),(280,74357719596914759800504470),(294,1148524020469325969),(296,15436513332),(298,1148544913740587177),(300,1806001728584532012),(303,9445804942310728138925),(305,571983915489803958286568579094),(306,6789226069127060463679),(307,12483674284),(310,38386022373590730100970212472947900441),(311,38386022395874557539365256540432269337),(320,262463237633904823839481896966),(324,8744603462786566275220),(325,71333560125763489279221905),(328,30239858483222),(329,38388006918186353922916405),(331,30239925592079),(334,572025878461538351),(337,7084410009151618744464),(341,85771571437633),(342,9408947485158948462749),(344,1153060606586519697),(351,6678482549341814923397),(353,66498041319241612252029068),(355,8043730788922128744582),(359,106115355779217),(361,314474552304838721562902642716),(366,138550613057660),(372,9076667382909313130665),(379,8523224525002509770911),(385,5839020087),(388,1139548709937668268),(390,125909249466541),(391,9408708777334588899358),(392,140200686059701),(393,846777897163456660),(394,1040435979809628329),(398,9445872482560236757140),(408,140200686051497),(409,100617462030469),(410,855785096552431766),(414,828761848849604741),(426,279253417023758361),(429,8523251546600273862791),(432,33539064520726),(436,12819341489),(437,17047535742),(441,76167935017945373946159135),(442,1148518522441425049),(443,1040455773166428295),(447,68726725025851),(448,139103724937380),(453,563017027993190445),(455,9683596973179999703731512337621482112832281657348),(461,1013416031379955871),(465,99515802632216),(466,1148555359436914881),(474,1033125767164584837124),(477,232759023551496071958751133700),(480,1135011022027219100),(499,10201391128),(500,572024230267854903),(501,140200686117036),(510,69825297080375),(515,10469318684),(517,1144019320927789214),(527,86871888756833),(534,80273342496835),(535,9076626847212990808211),(536,262474421489161483201370275844),(538,544749234625593171526932471956),(539,108311694327940),(540,109411205955716),(541,116008275722372),(542,124804368744580),(543,17614339905927684190041041413173665798),(547,9039945028248259469462),(554,12027736546106405347334),(558,117661570228358),(559,126457864577158),(560,15436669079),(561,77380587606836832525320376),(564,12913288357932668919838),(566,15053020595190753755202),(568,112709740839044),(570,2535556242401123408411066957504534),(571,113809252466820),(572,139103590424753),(573,69521425837986203972133014),(574,120406322233476),(575,144296673280162957671179105701973771796520),(580,563017029805252677),(584,140753461944496),(585,15436283928),(586,9408965504507206557855),(587,923346238124040346),(588,69824827285535),(589,1013429776953016372),(593,69827377635407),(594,1031445272289509509),(597,38387453479846891496267846),(599,463922444504342535),(600,9445602263833949700241),(602,9445602264932790157469),(603,16980426945),(604,65893984251314717351600180),(608,8522967772538641825847),(610,8191322748762079879322),(628,1751949738842415122),(634,9224371956933029240979),(635,122601385639958),(649,121509860581509),(650,9445881489759491457181),(654,423386196346060807),(658,68725852823612),(660,441403896880578610),(661,1801492083522560018),(662,32989308690452),(663,572007736318550042),(664,77380550654806286855954604),(665,562985691240636452),(666,77380034145971123476807814),(667,8523224525002509721750),(669,4503172834296600617137367889952913),(681,1144001177240715361),(686,819741999438700567),(687,92367298945064),(690,9408979022451773505693),(701,50033617788953),(707,1139534413736353961),(708,8302039254097393516596),(711,986375740105851020),(723,391851654716317718),(724,139103321989303),(732,571987392802971689),(733,631423777755113833360589635734),(736,8191286718314182819985),(738,51682885181459),(742,105007051874326),(743,633901470964173111270768509085),(744,139100570427549),(747,129757741613220),(749,756683903913345044),(750,139103590686889),(754,4501505510174120886311),(757,8449626711987857039533),(760,130857387475110),(762,1031423831812808851),(765,7181353014),(772,631418941572030871145016451222),(775,2150098843603716459575852614696964),(777,440756830163169145189180882972),(778,69827377619015),(779,572025877991931983),(780,1148541614802854033),(784,1639370194458083372),(789,79171347349529),(791,140203236270263),(793,8449626719135353905325),(794,9445868003702573760684),(799,1648378493358686254),(805,7121271975399778410649),(808,262473513614020486333089488917),(811,1031425481885761669),(812,8043721781721263382580),(813,125357210992681),(828,572004985794191385),(835,1153027619828261021),(839,16912449577),(857,8522967767039607234585),(861,15033229408),(865,1144052860663316666),(873,571987392802897951),(874,864790092891242603),(875,122609909424262),(876,1013416031312748703),(877,990907379897245849),(878,127008962699471),(879,1153060608667254972),(881,436896997308620825),(883,140203236565158),(884,4685972946511357853718),(885,13503588686185123004494),(892,9445881518898898518175),(893,1153061708313116862),(894,572025877991768095),(897,1148544913942167758),(898,247607957531442167461206704134),(901,562980193548083225),(904,1148544913740849359),(907,1751936540138848260),(908,8523220012053610373207),(909,1751958533056086060),(910,1787965337157812228),(911,9408839379524156366998),(912,1823994134176776196),(913,1842008532686258180),(914,9002857884217955877011),(915,2028404386586195586886435954900998),(917,3252501),(918,3318037),(919,8523364128893101547655),(920,1008890439170834528),(921,3252503),(922,91812912341014),(924,3318049),(926,3219749),(927,3252517),(930,3252519),(932,252559716987521837668862312452),(933,1769972931565568044),(934,262472305979671133941301526556),(935,1783483730447679532),(936,144295676237479092629783422816950273032236),(937,1819512527466643500),(938,1842030525603495980),(941,572025878663061566),(942,307041168638452088749129244700),(943,3187007),(948,3350847),(949,68723436593188),(950,3252551),(952,14942340130748496445506),(953,1787978535861379090),(954,14610298737421724516418),(955,1801489334743490578),(956,9445746390018550915229),(957,140203236368577),(959,3252585),(961,67294743390343628106073905321132367893),(963,623988277804270927761212940436),(964,3318111),(965,1148556458747240655),(966,80273342496875),(967,756685010740740136),(968,1026900988382969956),(969,80273342496840),(971,864771401797632064),(975,1134987379439861884),(978,1143994578694602878),(979,963850593599782998),(980,819735405523927094),(984,140750441865397),(989,67),(990,657604719426961424),(995,100615985537171),(1000,15436906664),(1005,828761849185288349),(1006,684627416702812184),(1013,65965089389670053909351535265074847765),(1017,981897982156013608),(1022,8191286718314182787217),(1023,125358688239702),(1027,125354794885148),(1030,990895282651873413),(1033,140754468380829),(1039,711649014467035166),(1046,1148557009174118615),(1049,9445764396169515409577),(1050,423386197420032007),(1051,9334863232799689334808),(1052,5172633490890096238072543470485671),(1053,454893802491289620),(1054,1035908187637710950),(1055,7748474768760792842387),(1056,9076870067985174937806),(1057,1040457421293019302),(1058,11275567132),(1059,1884328),(1060,9445881518349948297423),(1061,454892702778163205),(1062,139101174472881),(1067,1008886589873487968),(1074,1148548761964495038),(1085,15033213024),(1087,1148544913673478303),(1091,609136323133165828765366542398),(1092,8523251547150365327510),(1099,92369446559772),(1103,7084373967159050666048),(1110,563017030409134125),(1114,1867817),(1116,2150098844208105591415719610859524),(1118,2150098844208105591415721020260358),(1119,9408708772936409096342),(1120,1026915284316102793),(1122,604183654732200676539210301577),(1123,51683154124822),(1124,423386198091161631),(1125,74357719596934550942761128),(1126,391848905400533023),(1127,1139516821416157343),(1128,1040455772025577638),(1130,139102583685172),(1136,139101174227101),(1143,105011884302446),(1149,436896996973273119),(1154,118479379190005248588890142),(1158,1144001175227211801),(1162,118780872779649556926545964),(1164,9335065917328211706009),(1166,463922444504809545),(1167,463924093772251215),(1168,9076653869361651949718),(1169,6936804533563372576901),(1170,69827377741886),(1171,572025878461472799),(1172,779213455781740692),(1173,9113547359708362563741),(1174,108313439240333),(1175,869298094323679385),(1176,9002880402216092672153),(1177,572025878662799391),(1178,139103590695108),(1179,130857387319462),(1180,66498963570875804693971084),(1181,140204712845519),(1182,8302039248048467902494),(1183,51682885394454),(1184,34088551882774),(1185,391847256133115935),(1186,139102583783488),(1187,6936791010669057171596),(1188,86321931657268),(1189,126458199195721),(1190,562979093835128857),(1191,292763116192899097),(1192,86871082803225),(1193,62266690225089971408257168),(1194,1148535566549549108),(1195,833250047998459944),(1196,106115691282591),(1197,1153060609606557853),(1198,274854729019115366590001463342),(1199,92369245175848),(1200,9408807865323961442454),(1201,105563720646681),(1202,9445881510652762488991),(1203,10268442696),(1204,9408668240540568117398),(1205,7932955736241568268438),(1206,74356280566225577106915463),(1207,833201119059836952),(1208,572017632124526614),(1209,846763051743076492),(1210,833265441161150488),(1211,126458199867478),(1212,1112492474403037348),(1213,9445881507354026451127),(1214,140203236565127),(1215,1148541614937571473),(1216,7674561686727914750087),(1217,126459139850336),(1218,9003051565392896573645),(1219,1112492474403037332),(1220,106115355779241),(1221,1153027620096876713),(1222,30240126828564),(1223,1153060608197492924),(1224,262470492037476332793191841836),(1225,1153060606787821713),(1226,103366442524819),(1227,109413554888838),(1228,1107986125795090585),(1229,9445881489759491457183),(1230,9408668240540568223894),(1231,2576175536713881254364135654137900),(1232,1365185175439622160390),(1233,562979093835259945),(1234,702645111263600664),(1235,833250047327371304),(1236,105015844151461),(1237,9076838540037863366854),(1238,1071983718196240553),(1239,869295894495019144),(1240,604183957185039030378697138326),(1241,140200551833772),(1242,9408825870374541697174),(1243,69825498669118),(1244,9408663735840825090183),(1245,45943830283361617287807000),(1246,1148544911861473446),(1247,126454440992798),(1248,9445872482560236716189),(1249,563017030140657693),(1250,571992890495352870),(1251,130855172620329),(1252,628941247698974383220349649038),(1253,828761849185206425),(1254,74357940935341591244529842),(1255,125906430894213),(1256,86871619936321),(1257,1148557009710989532),(1258,1130504673687797908),(1259,1010196854899879905402200621122),(1260,819742000110026777),(1261,32989040255012),(1262,572010484829143110),(1263,1139531116677685405),(1264,34088551882790),(1265,314467601055266502029913276420),(1266,68726724976693),(1267,69827377856572),(1268,5152341179578412069757485218709652),(1269,75566866777478066511241399),(1270,1040432681274695830),(1271,572025878663061551),(1272,571992890495377446),(1273,69827377725500),(1274,1153027619828457629),(1275,1153027620231053373),(1276,8301967182756440096913),(1277,140753461969069),(1278,423386197419933718),(1279,140204578291884),(1280,1153052360383717552),(1281,17114833101),(1282,572010485164662857),(1283,103912238432348),(1284,38387896237737305700835372),(1285,130855843790957),(1286,1153052361860325581),(1287,9002857885867559002276),(1288,1148541615004549255),(1289,1040433780048076967),(1290,106115154469041),(1291,1031445275376517253),(1292,130300517498972),(1293,33539064520742),(1294,75566940623001156505264275),(1295,12080300084),(1296,106115557138606),(1297,103915996954781),(1298,1126021967331451037),(1299,9445602264933327102131),(1300,9002839869819446468756),(1301,7895918115861831000198),(1302,8523220018653901873302),(1303,51133398310982),(1304,269902968640626434001976442908),(1305,126455917215785),(1306,69825297104947),(1307,125359358738505),(1308,391843405828882440),(1309,77378373727241290631004180),(1310,69825095983126),(1311,30240126844950),(1312,756690505815097369),(1313,864783493941755929),(1314,125909249327237),(1315,391851654649405462),(1316,572017630178107414),(1317,7674638263315883761806),(1318,68725651243059),(1319,563000534983155732),(1320,8117414164280441471109),(1321,936843839980814476),(1322,1098999269451923477),(1323,9371909852130196578344),(1324,562979092895604761),(1325,6567757048903082606739),(1326,9076653868811761819798),(1327,864791190523265049),(1328,9408947493956987871391),(1329,8523260544995784310824),(1330,7674552683927042113669),(1331,828746454008922135),(1332,8117553784115361456276),(1333,6494042135699504857224),(1334,968375087236694163),(1335,4989982851225372839188888946917520),(1336,67626274054214),(1337,5111771392894879038909064716451988),(1338,69826370822199),(1339,113260906135695),(1340,4685936913317500280857),(1341,9445602264933327085713),(1343,936844940431990920),(1344,1144019871287582878),(1345,963857191877664901),(1346,8117414164280441471121),(1347,79167588868105),(1348,106115557081245),(1349,73752887558569537844977832),(1350,74356280539203979342659716),(1351,4095641094161963606038),(1352,995397782700515474),(1353,572025877991710751),(1354,1153027620231119023),(1355,1153027619761234077),(1356,1153027620096901279),(1357,4990042272347147856988088550359193),(1358,756688306792046632),(1359,8302016732800855900200),(1360,9445602261634590695569),(1361,9445602263833815277713),(1362,71938096822548198350643345),(1363,1153027620096901303),(1364,73751411787513494880100505),(1365,119687567144360528807575596),(1366,9445602263833815474321),(1367,75564874335441879278280861),(1368,139104060448956),(1369,9408708773487305965734),(1370,8117414171977157157012),(1371,15435628585),(1372,1884201),(1373,68726725288027),(1374,1153060609606852796),(1375,125357211066432),(1376,8191210148874180280455),(1377,855771350442295391),(1378,77380587606836832525320351),(1379,77380661366797577248817318),(1380,1022420481855627428),(1381,1022418282630906004),(1382,73752887702685275475214493),(1383,1071986468787331217),(1384,9002835366219214913669),(1385,9445746396616090771590),(1386,8523224525002509566087),(1387,21104029967045927035778136684175474718),(1388,1099008066954502340),(1389,9408668240540769550486),(1390,98967322140813),(1391,8449437547608159715461),(1392,9445602263833949700261),(1393,9076626847213997645974),(1394,1153052360450637933),(1395,846777897163571353),(1396,8523251547150365376687),(1397,7121298997547969659037),(1398,1148553160883183793),(1399,6936754980772325261457),(1400,139101174472878),(1401,9445881518900173586611),(1402,1148544913472233662),(1403,1182078345683406479799258878105598260983160838),(1404,69827377872958),(1405,572025877991792671),(1406,9297978754048064987190),(1407,1148544913673797801),(1408,13503588675189469765710),(1409,391848905400434719),(1410,9297978755151536250903),(1411,9261364533069014925476),(1412,67625804152854),(1413,77380661402821424854696095),(1414,125355601207437),(1415,14499438108649850052614),(1416,10268442665),(1417,1153061708178972848),(1418,15033172009),(1419,391848905400557599),(1420,1031430429688012966),(1421,17047519358),(1422,15302115358),(1423,15302311990),(1425,15302295604),(1426,16913301628),(1427,6752319063033396625460),(1428,1148544913941995689),(1429,3732381837958938151758736755228688),(1430,15302656096),(1431,1148544913941913769),(1432,1153060608666992797),(1433,7895909108658213396501),(1434,55315034761450421757214855),(1435,1130530511204114494),(1436,463918595878494230),(1437,9002857885867424759941),(1438,77076068480927015890034836),(1439,1139544860908855470),(1440,14647012062339038109700),(1441,869298094524989503),(1442,9408654724793481027741),(1443,9335115464621499588777),(1444,968373436358566035),(1445,47832917008403),(1446,34088551653395),(1447,869299739899117598),(1448,9002880406064719110308),(1449,81917643251765),(1450,7895967656007152246870),(1451,7637807827213723418766),(1452,981897982156210240),(1453,69822679752751),(1454,4095636594410358423596),(1455,7896017197252722999317),(1456,1148524020469465247),(1457,69825297080351),(1458,279253416822431769),(1459,16912310332),(1460,77078245480472634096861318),(1461,47832447107091),(1462,711654507393810457),(1463,8389484636),(1464,68725651243067),(1465,810734798707785753),(1466,9002880406064719110292),(1467,1008906376451637273),(1468,8523224525002509590663),(1469,67706598095883976588689504),(1470,1148539963723669685),(1471,9298127387684947132540),(1472,9445881514501254799550),(1473,68725651284027),(1474,8228216236355917185054),(1475,1148544912532709552),(1476,8523364137141049639047),(1477,77380661164111953510400169),(1478,8523265057949247438998),(1479,8264857501485405077600),(1480,8523702366),(1481,995397782834733202),(1482,69825297129531),(1483,9335092958717722132648),(1484,141295700901952),(1485,609140250887782074883392061588),(1486,1098999269787467924),(1487,108312969494662),(1488,74357461157846294518423702),(1489,554652754054306383652457578592),(1490,1148555359436914878),(1491,129757876101284),(1492,1153045214564819101),(1493,1008893187614048321),(1494,2150187987074752483947930261454867),(1495,1062975421309206734),(1496,572024229395554366),(1497,869295344739205284),(1498,247725469846462489),(1499,9408663734191356371094),(1500,1144031963700273247),(1501,932341890560434316),(1502,1040449725315408017),(1503,9261373541367915528358),(1504,756690505815302184),(1505,454899300049461268),(1506,269902968788186869195566759980),(1507,1013416031782666416),(1508,9445881521098123124919),(1509,127008761110703),(1510,981902380337037398),(1511,16948995716527066676862577939511820292),(1512,9408947493957323702462),(1513,76473561164703735578198173),(1514,1148553159809441964),(1515,106115154485405),(1516,1153027620231151761),(1517,572024229798355023),(1518,15089733919008555704326),(1519,860288146155643045),(1520,105011884048467),(1522,1643872141999194156),(1523,1108012515215138985),(1524,8523427204028574392489),(1525,20771337602317833480711281319243644953),(1526,1026940575633998021),(1527,77380661402830224773333190),(1528,122408425186410819356295234),(1529,119688342092277903713206338),(1530,8523224517304988532871),(1531,77077544396099340535857192),(1532,12953534641),(1533,9408879932815751675956),(1534,99515802632220),(1535,4949472500775113761823840569344148),(1536,1013406133157740684),(1537,9408852910115656204318),(1538,609136323133382044984095867014),(1539,69827377872990),(1540,8117490733720443977873),(1541,9224480049372071608498),(1542,936844940431990924),(1543,1035913686403563617),(1545,6493970066010503446663),(1546,8449433044007189790750),(1547,140203236532443),(1548,7895918079571503816727),(1549,1867944),(1550,88859811125191751070040070),(1551,130307430326404),(1552,53332421533776),(1553,463906499438460975),(1554,144296838723706290810476723457673614475268),(1555,4219216619733235869011128433573952),(1556,126458870956128),(1557,936845489248256133),(1558,1148547662855405744),(1559,9076667379610442653865),(1560,69827377741871),(1561,15302098972),(1562,15302393920),(1563,563017030878896181),(1564,981886983952621719),(1565,1747456585514975276),(1566,140201625657503),(1567,1148540514217484384),(1569,125359359205472),(1570,6198822165229935296552),(1571,8523359645636117258409),(1572,16913318012),(1573,9445746396065931976861),(1574,139101174431927),(1575,138553901154345),(1576,77078097640791172657283238),(1577,140203236270257),(1578,9408654726441876037777),(1579,1153047412648550576),(1580,7010591510958125006983),(1581,125908712800453),(1582,7010550965365929853073),(1583,423386198426460181),(1584,15436415016),(1585,8449491592453157101716),(1586,7674638263315883761800),(1587,126455112777758),(1588,1099008066954502308),(1589,6752265023136403062824),(1590,609136019573626447386241253544),(1591,140204712665245),(1592,17614177713508382658974751463701684228),(1593,7121298999747664085137),(1594,572017631654305817),(1595,572017629976780822),(1596,391858252256043033),(1597,139103053660188),(1598,1139548160517439645),(1599,130304812507261),(1600,2576128491667288936085707345477676),(1601,127008962322565),(1602,9408970011955728621740),(1603,73752592446671712483852420),(1604,8301958157414907936913),(1605,1153061707440578750),(1606,124809335308436),(1607,1153061707239112879),(1608,2576128490155799620174094440783916),(1609,38387195225429858958237718),(1610,15436316700),(1611,170161456337575601869779096912309474443270),(1612,571992890830938160),(1613,15302066200),(1614,9408852908469007302810),(1615,1153061706366836926),(1616,1153045214564941969),(1617,73752887702701769827647636),(1618,6198813155830516449320),(1619,1153061709118496990),(1620,69825498636355),(1621,8449437547607555735699),(1622,16912810108),(1623,262463237744553761983627837444),(1624,8523251547150365376678),(1625,1040457419278696500),(1626,1013431976714698945),(1627,633902376256369086662053363742),(1628,8781690611767021191318),(1629,15302664216),(1630,1010197459362812227416389943362),(1631,1112523263144657044),(1632,571992890495352854),(1633,571992890495377430),(1634,572025878461554743),(1635,571987392802840601),(1636,74357461301979076927676551),(1637,139103590695076),(1638,4685864843627626668057),(1639,4686035998007800373303),(1640,32989040254996),(1641,292763116192899092),(1642,572025875844210733),(1643,8117504253867792375948),(1644,140203236311206),(1645,67074706038837),(1646,7121289990348714901663),(1647,114905475432540),(1648,562985691106394148),(1649,923334691171475592),(1650,8412679160296561352741),(1651,74356059173770395689255078),(1652,7121289988698641997957),(1653,86871083065409),(1654,1139540462862344349),(1655,981897982155882520),(1656,99516138307731),(1657,981889732597473426),(1658,423386197889835033),(1659,1008926177124515936),(1660,66498041382292007035289745),(1661,10847144930335655264275),(1662,563017030140600349),(1663,572025878662783005),(1664,563017029805056045),(1665,73751264213560905472090245),(1666,123709890871368),(1667,9335047910074916995096),(1668,563000534513369133),(1669,391858251249369095),(1671,9003042532902256885929),(1672,77076142303916159324823576),(1673,7932955736241568268423),(1674,38386863152503637877637124),(1675,1130537661654139028),(1676,828761849185247365),(1677,1153027620230996121),(1678,572013781216305199),(1679,6789217063577542893701),(1680,122106193731488467680346156),(1681,1013406682913554568),(1682,819740900598399001),(1683,837765198739808397),(1684,756688306791841821),(1685,8781690619463803961513),(1686,9076622342514455814294),(1687,1153051809688305837),(1688,9371756706103030153236),(1691,572004986935435337),(1692,1031427681043259561),(1693,572025879535558743),(1694,77078319199902630703136940),(1696,1031430430090764457),(1697,119687567288493311217205314),(1698,1031424932129742981),(1699,9408965508355497320620),(1700,391847256133115929),(1701,572004986935042073),(1702,572010485164728400),(1703,454896551270432809),(1704,76774685463631068784238654),(1705,117661570228361),(1707,1108016365720846471),(1708,19647332235249081842548777),(1709,126457663250575),(1710,67704494910301063121977368),(1712,262474118076930293647676858374),(1713,9445881521099197178046),(1714,423386197419933721),(1715,14905541226988472623148),(1716,4685909891719534927897),(1717,69827377856604),(1719,3210048751038498021398),(1721,549493036447842323),(1722,9408663735841026416790),(1724,9408708772937214402710),(1725,20771398479259925572409339057071931438),(1726,144296838723706290810587421937615168020501),(1727,100617461989529),(1728,2150098843603716468584700197396484),(1735,9408663735840623763606),(1739,69825297096763),(1740,140203236565190),(1742,9334903781686459678748),(1743,9445872482560639213713),(1745,7121289988698641997972),(1747,238715522013962260),(1751,123708011634869),(1752,981897982156111924),(1753,7010591510957521100935),(1754,54709649410832983379918876),(1755,14905446628856175190060),(1759,1135026966690889852),(1763,1153061705292882089),(1764,9408839382823362355357),(1765,9445881489759759958185),(1766,1099004218327802025),(1767,69519950026403262925840521),(1769,7010591510957722427527),(1770,1153027620096893097),(1771,1153061707238989983),(1772,684626312559845400),(1773,140200551743647),(1774,563009333223759925),(1775,563000534983155748),(1776,16616688747296235092697038377055305734),(1778,702640711069302809),(1779,391858252457369607),(1782,6494042131301458346120),(1783,8264848494286016135264),(1784,12483698857),(1785,783720903834050715),(1786,76472675441731484377055377),(1787,105015642783903),(1789,9335047910077265846336),(1791,981897982155915292),(1792,1148544913941913775),(1793,6678405983748827086872),(1795,454899300049502253),(1798,106115691372716),(1799,1040432131384615062),(1800,76472675441738631336927380),(1804,8523251547150365376681),(1805,9076820505846466666662),(1807,8523220020303169265814),(1808,8264965591174996852832),(1809,6789226074075533926550),(1812,490925348289396781),(1813,1153045214564942031),(1815,1013416031379972253),(1816,141302344679488),(1817,572024227247915055),(1823,9445881489758484668569),(1824,4989928379747691980159077558444063),(1826,328776518169952263),(1828,1076487318897483927),(1829,1108012517094187174),(1832,1139548160047980764),(1834,716156463525953590),(1836,6789217066326187810969),(1841,9445602261634255200415),(1843,1013431426018943123),(1844,572024227046481959),(1846,391853301433532423),(1848,9408915964910768808070),(1850,1035927981732978822),(1853,1405091241687656415246162025162602923925118998),(1854,32947139744644019507281964),(1855,131406002446473),(1856,9445872510600199127197),(1857,824242854582845512),(1858,8117553768172308562060),(1865,8523220015354763010198),(1867,1099004218327990309),(1868,8191340761509711290518),(1871,117661570228367),(1872,9445602263833278513311),(1875,7674638263316420632718),(1878,125359358738473),(1879,125359359328352),(1881,139653278924926),(1883,125355601100824),(1884,125356406538292),(1886,119860593524808),(1889,12885426217),(1895,9003074083391570157741),(1902,8523224525002106986646),(1903,2150098845719558045365482201071620),(1904,1148540514217484360),(1905,77077249176143169047486504),(1910,238718270792957957),(1912,85772108308545),(1913,9445746397716005118097),(1914,15302197320),(1916,125355601149982),(1917,126455112728600),(1924,75566055071195379099197599),(1931,15435866184),(1932,1884388),(1933,65894058146376852752597022),(1934,124809201172684),(1935,1153060608063275196),(1941,2150185501824687082370019671310342),(1947,1153048512159940783),(1953,1157564203729944616),(1954,15033630807),(1955,10201342039)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2728311 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b641a38e41102d 0x1a9c10c826d04de 0x9b60a380151102 0x279a137c08d14a5) (w 0x181442742bb9462 0x534439887704da 0x3ae20a6ca1f1106 0x8ac136c31f1966)) (q (w 0x2c9c0f88b2286bf 0x213c0a687d5008a 0x343c591404586be 0x114223853713da) (w 0x1f541af884f134e 0x2c8a022c31f029a 0x11602282190dce 0x53613389ff13d5))) (q (q (w 0x116128804504d9 0x15042da84850d91 0xd7e084850e84db 0x25721cbc3c90e35) (w 0x50c3ea44098c2a 0x1962223c04510d6 0x14fc50c448189ae 0x34ec31b895d0cc2)) (q (w 0x132c26086ad07ba 0x21bc43e84c9099a 0x17f4667886d05ae 0x59c43a88d51102) (w 0x21cc43b804510d6 0x942242c251041e 0x21d4022886b0982 0x2a22265c87702ce)))) (q (q (q (w 0x8ac4ab8cdd188e 0x1fdc24f844705ae 0x34ec29f854312ba 0xf7440b8d4d04da) (w 0x373424284cb07be 0x9442fe86990b86 0x1ab4667886d1646 0x21d446a85711102)) (q (w 0x21bc43e887302ce 0x83c43b804510d6 0x111e3848d1a87bf 0x12164368dc90fed) (w 0x16c40e381bb17d5 0x21ac43b87d510fa 0x140c46a8881008a 0x71c0dd84848997))) (q (q (w 0x205c26585b50ad2 0xf7c441820f035e 0x36c2242c8770faa 0x1ed461e848102e6) (w 0x21dc0e381c510da 0xf7c44180c70faa 0x150c0d787f7102e 0x235444087d5090a)) (q (w 0x2eb20b9c8770a06 0x44c39184e71672 0x2ec04784b8890b 0x12e616c8085017a) (w 0x12e2265c7091c7d 0x220c10780c70902 0x7043fb448187be 0x205c0e487b50902))))) (q (q (q (q (w 0x12060b98877036a 0x132c65b81a90fed 0xf7c441820f0e12 0x21b20b9c17310ee) (w 0x5ce50f81730902 0x5ca107c2d7170d 0x8044e343df8a3e 0x64431b84490652)) (q (w 0x2354087888115f2 0xf7c3ea816710ea 0x21b4022886b079a 0x33d443a4481909e) (w 0x11443585690b22 0x1f540b98bfb02e6 0x12e6240888307be 0xf0c1e58c030df5))) (q (q (w 0x12e40b9804510d6 0x220c383886d0c82 0x213c51981730902 0x92402882288903) (w 0x8a616681eb0482 0x21ac1e68159143d 0xf7c3ea804510da 0x165c5b944b984a2)) (q (w 0x94425c888315fe 0x21b41ef87d50902 0x2bb4332448182e6 0x120438984d30c8e) (w 0x220c0b3895502e6 0x12e434f82508973 0x139420444b99106 0x133626c8c568813)))) (q (q (q (w 0x162449e849910e9 0x181442782d7099a 0x120438988731646 0x12e4022886b02e6) (w 0x1fdc0688e848a6f 0x26403881b71472 0x16fc26f849b0f6a 0x320c24c8dcd102e)) (q (w 0x11443588750d32 0x9442e185370972 0x181442782d7099a 0x12043898b2310e6) (w 0x3912128c16702e6 0x18dc477449b8216 0xd6416c86668a6f 0x35ac54c87b50c36))) (q (q (w 0x12641bd8817036e 0x22043fb86ad0d9a 0x59c2ab855910ea 0x12e4128853d03d2) (w 0x1c4c022886b028e 0x1f52022c1730902 0x3592022c04507be 0x356a0b3c10f0dd2)) (q (w 0x2a2c5fc4173897e 0xeac48c858708f2 0x1ffa0f4c34f0d2e 0xeac5738689157a) (w 0x7a40b5834f0e1e 0xb5c419863483d3 0x288421482af074e 0xb5c0f4834f1316)))))) (q (q (q (q (q (w 0x7a4389816a83d3 0x9461a7831083d3 0xf0c1fb8b651045 0x9461288044855f) (w 0x2bd21efc5931c55 0x11e66cc897d0dae 0x1a7c32085c31195 0x10a450a8a9a8903)) (q (w 0x288402244b98692 0x152c35c8e508aaf 0x188c2668b47179a 0x235a2a5c39f17f2) (w 0x152c2c3c8e90c02 0x216c5cb8ab88a97 0x152e17c854b0ffe 0x16262a586231561))) (q (q (w 0x16c634a8d1712b5 0x161a2c4c5890ffd 0x235a32cc5890bba 0x350402246618bfa) (w 0x1ba61d580448daf 0x121c244454b8a96 0x1145af8cd0890f 0xdec0a38a211512)) (q (w 0x162c2c98bcc8913 0x1e7c0758caa8ddb 0x273c58c824900a2 0xb40f78d411312) (w 0x1c8e0168b25069a 0xc323a3c51911f9 0x191455247578b86 0xb9c1eb83668ecb)))) (q (q (q (w 0x13ec231477d8d6a 0xc761d5869d063a 0x28c0cf817f1819 0x2d2c1e48aaa8757) (w 0x1d0439f872d01be 0x8b2231c02703ca 0xb0c6f644fb906a 0x154453442c39512)) (q (w 0x1ed616d80ba8e83 0x1f560bf8c5d1511 0x2e23fbc3f31511 0xb446b481799be) (w 0x1a644c28b589067 0x21ae2f48d68909f 0x18aa436c1a91041 0x106c2e7486f97b2))) (q (q (w 0x21c616d862a8b9f 0x2082439c1bb1001 0x2d6c14f4875835e 0xf7414b863b0412) (w 0xf941c18cd0852f 0x10c40d7876701b6 0x1394228826d0ee2 0x142c2e2850f0cd2)) (q (w 0x43c19382091a92 0xa543ae429f85c2 0xd86193832506c2 0x1bfa116c0270459) (w 0xccc022475d977e 0xe4c2a18a4c8667 0x130c0cc4767929a 0x122c61d44c3833a))))) (q (q (q (q (w 0x369c4f381dd0e2e 0xe4c52c80651a62 0x11243bc04501b2 0xb946b943418682) (w 0x2534172887690f3 0x29640ed8877808a 0x22063d8804490fb 0x220e028804f0669)) (q (w 0x29ba465cb7d0089 0x315c78c48d59256 0x1364389884705ae 0xcc43818ef491df) (w 0x11bc38985bf0b56 0x23bc2aa84d908e6 0x1c4c16d86649233 0x2fe420d88d49257))) (q (q (w 0x38bc3c981390cca 0x1efc0db88010f8e 0x239460386371256 0x147c2b485970fbe) (w 0x1c4c48c83ef0b7e 0x136423785a911c6 0x31fc24e49198aaa 0x200407d80950316)) (q (w 0x22cc2cb88e510ee 0x127622180210aaa 0x1afc10f862d04cd 0x314c6b185bb0cc6) (w 0x16ac54183f10c82 0x1364239846f0e26 0x127442c45ab8d4e 0x147c3ef85ab0db2)))) (q (q (q (w 0x238c38987b10b7e 0x155426c88d70b52 0x383224ec8ef1232 0x8642148bb304fe) (w 0x16ae1a382d71baa 0x16ee1f781a31041 0x20042dd8a271961 0x20822ddc7131c5e)) (q (w 0x15640d580d1156a 0x6dc0808801029e 0x1efc03982f1067e 0xb6c20c8bf90836) (w 0x16ac42c86a70fbe 0x2b4c4e340738e26 0x1066353833f00aa 0x1a342fb805915a5))) (q (q (w 0x2a2432282b30832 0x216435388010ab2 0x16ec03984270b56 0x3b3a02cc7130fbe) (w 0xbc413388b5050e 0x234220cc67b0d1a 0x3bd42e185ef1c92 0x5c41e08419067e)) (q (w 0x1ec42d4842700b2 0x1c4c2d588590d4e 0x1663ef85bb00e6 0xfc441086fd11c9) (w 0x2d72039c3c307de 0x24fc28789a30c2a 0x16045b18c751862 0x3ec55a43c18212))))))) (q (q (q (q (q (q (w 0x1f1c213879317f2 0x106638985591512 0x10642ddc87d1001 0x22cc47283c11042) (w 0x87c2d588590bbe 0x1f7c03980590446 0x235c38987b1008a 0x3af202cc5a911c6)) (q (w 0xf06389897b1916 0x34428080390309 0x40409c85db0f26 0x28940af8675033a) (w 0x1efc0db88010f8e 0x1b642c685bf09be 0xe627687df0e26 0x160463a85e10a1d))) (q (q (w 0x134c3bc44198212 0x1c4c2ac80391d7a 0x208436c88590b76 0x239402c88dd0832) (w 0x22cc3ef80730782 0x11446b85a911c6 0x259c389849d0f62 0x281a01cc5190b5a)) (q (w 0xb4421040598d5a 0xd241f781291dba 0x1ce03988d685a3 0x2b5419a868d06ee) (w 0xd2474187930446 0x62c1688b928783 0x97404983ad0306 0x9b4204850a85a3)))) (q (q (q (w 0x2ee44f78d3b0a1e 0x404098812911ae 0x33fc40082d1171a 0x23642ef88df1166) (w 0x238c47286ad0072 0xb4607a8349189a 0x2f5c4cc886d1001 0x23641e082d1008a)) (q (w 0x313447186a70072 0x146c03942d18692 0xd2417981230672 0x238c353870905a2) (w 0x2392039c349189a 0xdec2a1862f13e6 0x1cc4fa8aa71002 0xe446c8c4d11c6))) (q (q (w 0xb4642380738692 0xe742528e831361 0x14f42a1880101e2 0x3c6436686990692) (w 0x1ab416b842106f6 0x3134471833111ca 0x6cc3df439d8692 0x10262bb89248783)) (q (w 0xe741e183ef1042 0x238c168833111ca 0x23641a48073189a 0x2f5c02240738072) (w 0xd261f7887485a3 0x7144008d9f0f7d 0x1f7c1a4870f0376 0xd24437439d91b2))))) (q (q (q (q (w 0x2f2a20cc8d90fbe 0x12764238c1b0b86 0x2a5c42c44a58456 0x150c4008a89094a) (w 0x106446c839d11c6 0x8740508b568833 0x87404f82b28143 0xe40398418813f)) (q (w 0x18841718be48833 0xf8a252c9e705fe 0x1d2c5d88761035e 0x1ab425283831322) (w 0x15d431e8c06894b 0x2b5c04e8ac28aeb 0x22cc3df81af1042 0x15d45e286cb038a))) (q (q (w 0x12944f788d7027e 0x237c459831f081a 0x1ab429f85410692 0x238c20c870911ca) (w 0x1f7c01c88d9073a 0xc122d5c5c700e6 0xe444f385bb84e6 0x1c742ba87748bb7)) (q (w 0xc1417281e31172 0xb5c21042e585fe 0xdec3018859068e 0x1042d588db05ca) (w 0x15041a488df1166 0x239446c85db0a7e 0x238c3ef84190e12 0xb9601c8073073a)))) (q (q (q (w 0x65c3c987c710e9 0x14f41bd81c50f7e 0x238c2a1880105ca 0x236403987df073a) (w 0x15d45e242e58072 0x3c5a252c5db094a 0x77442c83471c32 0xbfc18282df094a)) (q (w 0xc7c20682e513ce 0x15041a488df1166 0x106438488e50a7e 0xe446c839d11c6) (w 0x306a172c0730fbe 0x137475e44a5942e 0x2a24606858f1776 0x15d616d81970112))) (q (q (w 0x2a240ae8d270315 0x4e404e809f0332 0xb6c31b85750f26 0x20843df8c070f8e) (w 0x3440d781c50b5e 0x106438488e505ca 0xd2429e85431002 0xe446c839d11c6)) (q (w 0x2ad204fc0730fbe 0xb961628bf91512 0x1684055813d0341 0x57413380170a42) (w 0x61c3a08093012a 0x127454440938316 0x99c0508ebc812b 0x1efc3c9808d011e)))))) (q (q (q (q (q (w 0x57c0ad81c50126 0x2540c5818702ba 0x23641a4882105ca 0x24e03987df0072) (w 0x24a04ac62f108d 0x1f7c01c88d9035e 0x6bc3ef409380e6 0x5f42b488168143)) (q (w 0x27409c81990342 0x1f1c07d87bf0f26 0x2844108871038a 0x1f7c01c88d90692) (w 0x130a050c09f00e6 0x30ac0c080870272 0x135c0528bbb0176 0x1efc3a085611d7a))) (q (q (w 0xdec3ef8871038a 0x238c1a486ad0d9a 0x1f7c01c88d9073a 0x284049809f00e6) (w 0x158477040879042 0x21c47286a3055a 0x6bc05080931042 0x1cc3ef803911b2)) (q (w 0x1b341bd8420810f 0xb5c19888e50d5a 0x1d9c4008087068e 0x238c3ef8349013e) (w 0xe446c8073073a 0x1145eb8872810f 0x236403987df010e 0x17fc60a40738072)))) (q (q (q (w 0x21e02288151df2 0x2022049c8971011 0x1c8c656409f8bfe 0xb743f640a191e2) (w 0x7ce0f98ce88303 0x239a1a4c02d11d5 0xb4474439d805a 0x1d2c3b083e28833)) (q (w 0x17541438288893b 0x71c3f642899252 0xbfc06987268aeb 0x1af43198b588b57) (w 0x19ac61b45e193fe 0x18f67368f2a8c67 0x2ba236cc63305fd 0xfb457447238802))) (q (q (w 0x1ec61f78db28ef3 0x5a40bcb930305 0x358a436c55b0a9a 0x62a437c6410d0a) (w 0x5446b48719446 0x115c2f8401591c6 0x85472548758c86 0x1c96177872490ef)) (q (w 0x62a43ec56b118d 0x334244bc561012e 0x113c28748b98712 0x33ec06f48c78236) (w 0x11fe147847e91a3 0x158467748ef8822 0x46c01387209233 0xbf417f8e071b6e))))) (q (q (q (q (w 0x1c4f0832716d6 0x2e02495c2e1063e 0xb846ac493d8c9a 0x255e24c881a92ab) (w 0x1124bdccf10089 0xc1c37040f781ee 0x1ae42a784ed1816 0x28c202819e860f)) (q (w 0x2d145118aee833f 0x262635e815f092a 0x26aa4c5c10f1831 0x9ec04d49998966) (w 0x11204dc0bb016e 0x6c163427b81fa 0x4c6418c04858f 0x1ae460549ab8b86))) (q (q (w 0x150c40146b989da 0x271e5a089409363 0x27b61c88e290d95 0x33444fac7eb0e9d) (w 0xb8418f80071346 0x28560dc8de4940f 0x1fca1cbc3c5072d 0x166c7844a1989a6)) (q (w 0xea402244f189e2 0x28862cc87f2943f 0x1bea1b7c36f0d85 0xc3e2b48573061e) (w 0x1c74393861d0ee9 0x1abc06a80dd1a16 0x1b3466886d10cd2 0x35617083931a12)))) (q (q (q (w 0x35436684a114e1 0xc3c66f44a18726 0x1c243208c53170e 0x216c2af8543108e) (w 0xc3c28d8d28861f 0x146c3e9430f90d2 0x1b0e40a81af0d5f 0x1c9e3fa86a1055a)) (q (w 0xc3c39385a30d85 0x81c57b46c390d2 0x9b4431885510b2 0x27f4192866907b6) (w 0x20d4285887d0a1e 0x219c2b98119127e 0x56c261420798de 0x2abc5fc8b608e4f))) (q (q (w 0x375c33e86831512 0xfdc2b48709055a 0x1b0c42d8207102a 0xab618787f510d2) (w 0x2a24368864915c9 0x1c2412682db06f6 0x16d426484d10f66 0x20546378867055a)) (q (w 0x1fd4361885b040e 0xab642c8869061e 0x334417e81470459 0xea4022835905c2) (w 0x1f4a116c31f06f6 0x1ecc17281c501e2 0x1a1c116824d16c2 0x231c10388150e12)))))))) (q (q (q (q (q (q (q (w 0x2164361885b0fea 0x21a418782ad0a7a 0x2142103c2ad0b5e 0x1694771422d812a) (w 0xab659d8044849b 0x8b2187c5a50ff9 0x53a103c869040e 0x11e2036c06d01b6)) (q (w 0x2543738481054e 0x217428c88471836 0x109204ac869040e 0x112103c429109a) (w 0x365c4c8422d92ea 0x216c52b89ef04da 0x9d4372886310aa 0x25435686c90d9a))) (q (q (w 0x24946488ad68753 0x163c1d68098884b 0x1d3223cc4730e82 0x1b7460d44c98afe) (w 0x14c22f467d908e 0x5cc0468a4b016a 0x65c0c7878e88bf 0x110c2c78ca28d87)) (q (w 0x144c0448b9d142e 0x1dd607d8ca48a27 0x24ec4e98a031441 0x146c42d47fd8d42) (w 0x25d65dd87f2909b 0x1124c8c5a10fe5 0x19bc4f642ef85de 0x3f607e88709443)))) (q (q (q (w 0x292c045809d0f1d 0x2a241de8279050e 0x62c6fa815b02ba 0x662045c08f030a) (w 0x3340ae818906d2 0x2744c080b9009e 0x22c07d80e90f1e 0x2c1a045c08f181a)) (q (w 0x1a644c248718cea 0xfbc2c68e989303 0x26160808109102a 0x1c4c65a8ba91431) (w 0x28642b48d149433 0x21642ac809510aa 0xd3e1a78044944f 0x1121d9c3b30089))) (q (q (w 0x24c402241e783ce 0xc6618c80449263 0x11219ec33d0089 0xc5c02249219242) (w 0xe9e1d38044862f 0x11218dc31b0089 0x251c02243138626 0x248e4918044928f)) (q (w 0x11234ec69d0089 0x39c02240f981f2 0x38e071804481cf 0x112075c0eb0089) (w 0x3fc02240f381e6 0x1a5e34b804481ff 0x11234dc69b0089 0xd34022430b8616))))) (q (q (q (q (w 0xd461a88044869b 0x1120f6c1ed0089 0xd1402243438686 0xbae1758044868b) (w 0x112176c2ed0089 0x7bc02243a18742 0x7d60fa804483df 0xd620fbc1f70089)) (q (w 0xbe41ab435985f2 0x7e617c81f886af 0xef20ffc2f903fd 0xedc02243bd85f2) (w 0x283e5078044876f 0x112511ca230089 0x28a4022437586ea 0x28ce53980449453))) (q (q (w 0x1124f4c9e90089 0x2b8c0224a4d95b6 0x29a656f804494a7 0x112537ca7b0089) (w 0x2b2c0224a719592 0x29ee5a4804494e7 0x11253eca8b0089 0x23140224a8b9956)) (q (w 0x7560ea8044918b 0x11254bcb510089 0x1f6c0224aa596ea 0x2a9e5fe80448fb7) (w 0x112550caa10089 0xc440224aab97fe 0x2abe68f80448623 0x112558cd190089)))) (q (q (q (w 0x340c02249cb9396 0x17d62fa8044956b 0x11255ecc550089 0x5ac0224aa99552) (w 0x204e409804482d7 0x1124cbc9970089 0x34b4022497992f2 0x2b266a280449587)) (q (w 0x11252eca5d0089 0x363c0224acb9aea 0xba6174804495a7 0x11256dce030089) (w 0x387c0224adf9c1e 0x2bb6631804495c7 0x112577cb450089 0x371c0224af59a72))) (q (q (w 0x2bfe6d7804495ef 0x11221ac4350089 0x36d40224b07967a 0x261e4c380449643) (w 0x112591ce590089 0x24bc02245d18ba2 0xc5618a8044925f 0x11241bc2f9106d)) (q (w 0xafc0224acd959a 0x273e4e78044857f 0x1121cdc39b0089 0x2b9c0224b279b46) (w 0x1b6e36d804495cf 0x1124dcc9b90089 0x26540224b35966a 0x2b7617c8adc932b)))))) (q (q (q (q (q (w 0x1e1a006c00d0089 0xbe436a478785f2 0x5160a280448dab 0x11259ccb9b0089) (w 0xc3402245eb8bd6 0xe8e1d18044861b 0x11232bc6570089 0x4ac0224b3b99ce)) (q (w 0xb7616e80448257 0x1124eac9d50089 0x2b440224b3d99d2 0x2d166bf804495a3) (w 0x1120c0c1810089 0x7a4022431d863a 0x286050804483d3 0x112077c0ef0089))) (q (q (w 0x7cc02247258e4a 0x5617c801483e7 0x1123abc7570089 0xc1c0224b199632) (w 0x26264c48044860f 0x22a022c0fd0089 0x1204475408b85f2 0xbe65a0814e81fb)) (q (w 0x2d1e09c81330f4d 0xdec20d8ae513cd 0x23a41a38be88837 0x181430088eb10b6) (w 0x23a2572c0390bfa 0x15f4173848b1af6 0x2d943668b190b06 0x1ab466389e7124e)))) (q (q (q (w 0xfcc15388f31046 0x23c4244828d07ea 0x10ac1e1837b0a96 0x1c4c45b88ed0852) (w 0xfce16b8ae5111a 0x1d4c29187890b09 0x325c2698383179a 0x15a42568ba90066)) (q (w 0x2be449288030532 0x23c4134894d0d5a 0x208c085865912b2 0xd544a0832311e6) (w 0x16b41e182af169a 0xb8438988b711da 0x147c3f083f3069a 0x325a291cae5111a))) (q (q (w 0x1ab457c89250c72 0x23cc2cb8dc88afb 0x208c08587490afa 0x23b41aa89410646) (w 0x276c01382e1116e 0xdec66880d31666 0x152c4788489051a 0x2b9444683f3069a)) (q (w 0x148c213851f0fc2 0xd5642d82d70e26 0x23a41ea838f11d5 0x13642668823041e) (w 0x23b464786ed0b2e 0xb8416b8713116e 0x2e9c2e7420f851a 0xf5c30d8c2511d6))))) (q (q (q (q (w 0x83c4798cd513ce 0x34c244828d06aa 0x23c40eb80271666 0xdec2a589db19a2) (w 0x22dc4768523084e 0xd3417082d70e26 0x216c28f87e107e6 0x27d2107cae5111a)) (q (w 0x2d941ea8a3b07b6 0x200c34388231316 0x1624478894d1346 0x22dc47682e106b2) (w 0x8ac572888d0e26 0x235a1aac147041e 0x16e46c0438f8c0a 0x3bb21f9c2e1064e))) (q (q (w 0xf5c1f944cd81b6 0x7660ed81d913c2 0x1a1434588390be1 0x167c388864d135a) (w 0x124478e43f388ae 0x5c78d45238bde 0x150c06a454b8036 0x15bc25085b481ab)) (q (w 0x150c366861101aa 0x3561c9831f000e 0x128635f82ed0d21 0x15f65118a8515dd) (w 0xc6a2c1cb070629 0x2c4a1d0c2ed0742 0x1c040e986df06d2 0x27f4037850e83a7)))) (q (q (q (w 0x1af42cc86f480df 0x213c45345858d42 0x1a0c18c45898c02 0x205c0c545b58ce6) (w 0x81408a83268cb3 0x9246e78240840b 0xb5c3848b8a8dbf 0x37841c28d608ddb)) (q (w 0x122c31047058e0a 0x20e61c7885a902f 0x1c3c10388cf1531 0x213e16f8318840f) (w 0xd9a265c4cb1071 0x23c40aa83830d62 0x33940ed81d10c1e 0x81410181110502))) (q (q (w 0x23b442d89e11282 0xfac13483c3116e 0x55617083f71046 0x200c0aa87091b95) (w 0x1ffa0e8c3110996 0x3f642d85ff01fa 0x155c1d681551005 0x5561f583f503a2)) (q (w 0x9fc0aa8b130dbd 0x74420b8415050e 0x55618f83eb07ea 0x3f20e8c8f3088e) (w 0xc7c3848429058a 0x5560e888f302aa 0x2bb20e8c2ef14b5 0x2fd44a541db888a))))))) (q (q (q (q (q (q (w 0x2d5446b81db0f4e 0x20e407b81ef0bea 0x27940ee881683b7 0x12e20eec24f0ed6) (w 0xfc4351862f0662 0x2f32102c8a30e12 0x1af45c38491193e 0x23ac62986411ac6)) (q (w 0x93e42d87090bfe 0xd4c12783f501f9 0x81444686e502aa 0x17e447540fd9146) (w 0x12243f042058c82 0x1f8438482af084e 0x99a127c88d05c2 0x93c1a686d70452))) (q (q (w 0x1904324820511d2 0x81645182d701fa 0x208a114c70915ed 0x327c5e681af0b3a) (w 0xabc37d86650922 0x83c473822905c2 0x1c2411582d7040a 0x3f43f0888d1146)) (q (w 0x1d9c40142059072 0x8a65788a8911e2 0x814451862f12ed 0x19245798c2e849f) (w 0x93c37682e90452 0x2b941f886a311ce 0x1f844518709040a 0x6ec40140fd81fa)))) (q (q (q (w 0x8a633586ca840b 0x93e27784ed058d 0x30a213fc05d12d9 0x324c06142af801a) (w 0x15c40878d651ad2 0x19fc5e840c381b6 0x37dc6a88036858b 0x1bda163c3c31366)) (q (w 0x15c44b842e99366 0x21745e088528663 0x205220ac5ad02e2 0xd044308a790736) (w 0x111e42c8095001a 0x122600686b310a1 0x2b3225cc5df108d 0xe2424484cb8d3a))) (q (q (w 0x12e4430855f06f6 0x13b60db87b28973 0x137c214841b084d 0x18dc1e184ed05b6) (w 0x2543898c07124a 0x6ec42e81b910a6 0x147c3e9441b8abe 0x267a2cec7f50836)) (q (w 0x1b341d483950bfa 0x167442e8543140a 0x218c42980950d5a 0x21642af85030fea) (w 0x1a9c2e18840872b 0x7044af43a99836 0x1fd420d87d3072a 0x19f44c087f2872b))))) (q (q (q (q (w 0x322a2cec8471836 0x6e43fa45f58e0e 0x183e429851f0fa6 0x2e9c56c84fd0f0d) (w 0xb44f384890c36 0x216c2af851f0fa6 0x183c2ac88530a32 0x122660d8699108e)) (q (w 0x25fc0b189fb0545 0x190425d84b30bea 0x21a43838d990e06 0x14644238c1b0912) (w 0x211a151c60f0ab2 0x2b3438383df0e06 0x1a741bd860f0ab2 0x157c42982a30712))) (q (q (w 0x21a2244c51910b6 0x156415184890972 0x147c3e988530c1e 0x3a82151c51910b6) (w 0x9ec56682e50eae 0x1fd434e87130ab2 0x2a645ec835909da 0x21840ac87130786)) (q (w 0x146442d88510bfa 0x1f4c151809510b2 0x289a244c37b0a3e 0x31ac0ce44b980da) (w 0x16343a0815f01f6 0x165446a8bf889fb 0x1c4c50c8bd9084e 0xb4427e84b90202)))) (q (q (q (w 0x1f4c28c885b0ab2 0xa8c1f788590a3e 0x111c53e8c728973 0x13b41c9869d0682) (w 0x12241f784b90fea 0x216c2af851f0fa6 0xd061bd82a30a32 0xb441c8806d195d)) (q (w 0xd7c22781a30fea 0x21441f083d909ce 0x1bf40848d4b0b02 0x218c1a088151526) (w 0x216428f87d310aa 0x25428c885b0abe 0x112c4ae43418546 0x31d42c083e106be))) (q (q (w 0x111e37e857b14f2 0x1da4285810f07c5 0x12264ae8cbd09ca 0x254223840d180e) (w 0x112c43188550abe 0x137c65a44b9889a 0x15a4292874d09da 0x1b34245853d0972)) (q (w 0x2541a089e70d5a 0x16b42af851f0fa6 0x112c151886310aa 0x12e628c885b10b2) (w 0x14943a6894d15fd 0x122c2d6885510c6 0x13f604a86ad0d9a 0x22043d0878305fd)))))) (q (q (q (q (q (w 0x16b442a86eb0e26 0xd9442884fd012a 0x1ab4366848b07ae 0x1f4c04a834113ce) (w 0x112c151855f0a3e 0x216428c885b089a 0x14943008bc486cb 0xd9425c824b1862)) (q (w 0x1ab4366848b0896 0x216404a834113ce 0x215428c885b0abe 0x13b2125c2a310c6) (w 0x15fc2df874d09be 0x16b442a88630ad2 0xd96389853d012a 0x151c1f1875f0f01))) (q (q (w 0x30c4287841b021e 0x279c245844706ca 0x21542d6851f0fa6 0x92c517840d10c6) (w 0x1ab41a086cd10b2 0x216c2af82a3012a 0x2a7c33143e38a32 0x1d345fc8985093e)) (q (w 0x106c1ae863710a2 0x301c1fe850f072a 0x28bc389836507c6 0x1b34245861b0496) (w 0x2541a089e70d5a 0x216c2af851f0fa6 0x218c42a85ad0a32 0x14941b2424b8546)))) (q (q (q (w 0x1b34245824b124a 0x254356834113ce 0x157c28f87d30546 0x1b32125c51910b6) (w 0x14fc24482d30706 0x2164226895d0af6 0x34ec42a8863081a 0x1ab4136892513de)) (q (w 0x157c30a85710376 0x2174521824b10ba 0x52417f42a38496 0xea443042d395ae) (w 0xb44169849f17b6 0x19bc27281c710a6 0x35a44ee850f10a2 0x6ec3fa82a30dc6))) (q (q (w 0x1ab42b8863704da 0x157c28188551a76 0x290a151c24b10ba 0x92c42e82a3012a) (w 0x1f6c5748c608547 0xb1c20684150fea 0x2d1407b869d1452 0x140c2af824b10ba)) (q (w 0xa8c3e989a705d6 0x270c3fa42c790a2 0x214c04a82d10d5a 0xbac573837b058e) (w 0x21742af8851134e 0xb1e15187d30496 0x2542b881710729 0x1082169c24b10ba))))) (q (q (q (q (w 0x24c450f82ed17f2 0x24941e182d30fea 0x214c11680950ae2 0x1f4c125885d0abe) (w 0x25d2169c69d0546 0x2af42be808d0ac2 0xb4a1a0caef018e 0xd96125885d0392)) (q (w 0x40418781fb0fe5 0x28c159820113fa 0x2af41a084050c92 0x1fd41b287b3018e) (w 0xa8c3e980f7082a 0x157c6678869081a 0xb1c16988fb102a 0x379a0fdc24b10ba))) (q (q (w 0x110c24286db09c6 0x2b021b2c4830042 0x21641b2878f188a 0x15846a1846d01c2) (w 0x15a442a88630906 0x2eea070c56b0ade 0x1eca1b2cabd0112 0x31141b283958392)) (q (w 0x3843f980ab0342 0x2ae2b480c7080a 0x7ec05583410729 0x105443488150fea) (w 0xb4c2068ccf11f6 0x21742af80f7058e 0x2ae15187d30496 0x214c12581c910b9)))) (q (q (q (w 0x22a070c6e5012a 0x292a045c56109ba 0xc3c38f8ddb019a 0x29426b8a65188a) (w 0x1ecc04587f3049a 0xa8c3e980ab01c2 0x2572066c7f5018e 0x111423c40e18bfa)) (q (w 0x306c34c850118b6 0x38424f8d3709c6 0x13446a6853d0a7e 0x2c40e4885310b2) (w 0x1f4c078885510c6 0x9b44f78d3b0546 0x140c52b88690d5a 0x2c62af824b10ba))) (q (q (w 0x1d042c781010fa9 0x127c22587f30a1e 0x216415187d301e2 0x1b341b18b5c83f7) (w 0x14fc297891d1a02 0x22c0fd80e109ca 0x34ec055885510c6 0xf0c356826d13de)) (q (w 0x157c125885d124a 0x295c434885310b2 0x1ecc125885d0a06 0x38442c40b18162) (w 0x27cc29f826d10c6 0x27bc05586ad0712 0x157c125885d1a76 0x2e9c60d40e190aa))))))))) (q (q (q (q (q (q (q (q (w 0x1e1c0708bdb10c2 0x27cc61b853d0c36 0x1ab4058840d0712 0x140c066886914ae) (w 0x92c42e855f005a 0x1f4c3fa80f10156 0x87c57540b18546 0x17f4430800b05b6)) (q (w 0x21444b783c30f66 0x216449986fd0366 0x20540da8853012a 0x21742af87f50162) (w 0x252005c2a30496 0x2ac005841519fe 0x2e125885d0abe 0x214c54e80ab909a))) (q (q (w 0x2c6125885d012a 0x15440af8add0311 0x216c423859d174e 0x186c30e885f0016) (w 0x33fc3fa85411ad6 0x21740d788150162 0xa744db40cd8496 0x1e645e2871b17e2)) (q (w 0x1b1c3108a050f2a 0x6842cd87f281c3 0x4ec04e83c3093e 0x16bc3618925084a) (w 0x2154431853d0a7e 0x2c42d824b10ba 0x3846b5837b102a 0xe4406686010116)))) (q (q (q (w 0x216467f87f506f6 0x205443188550162 0x21740e287b3035e 0x166c4c840cd8496) (w 0x2c2ce885a81c3 0x7ee1ac853a8313 0x3840c4815f098a 0x24941e1808b05b6)) (q (w 0x1ecc06686cd0b5e 0x216c0d781c5102a 0x33fc3fa86ad0016 0x2c40e38853028e) (w 0x7ea066c24b10ba 0x16720fdc4c519f2 0x22c07081fb02be 0x2fe40a3800b10b6))) (q (q (w 0x15dc5b1408b86ba 0x71404587b281c3 0x38440a8cff0fea 0x14f4125885d0162) (w 0x214c06683830d9a 0x1ab4125885d038e 0x2c42d86af0162 0x2c62b08c088117)) (q (w 0x41c40a87410311 0x287c04a82d110a2 0x1f4c0dd87f504f6 0x22c125885d0156) (w 0x217405587d31486 0x158c3fe408b8496 0x2c42d808b10ce 0x158c07d84a4812b))))) (q (q (q (q (w 0x2c42d808b10ce 0x20544ef81888157 0x216c0458867036a 0x336125885d0016) (w 0x1dd41e1821d1a25 0x15dc2d886ef10a2 0x307c34486ab020e 0x33b44c7895b102a)) (q (w 0xec47a188e1167e 0x21a405580cd10a6 0x146c2b187d3012a 0x2c42d824b10ba) (w 0x290404588670d2a 0x216c357824b10ba 0xdf4296400b8016 0x22407c818a8117))) (q (q (w 0x2ae13589da812b 0x11e4f080471281 0x3bca066c66b1a11 0xd4c00540e18b2a) (w 0x7ee28c88d68313 0x177420c421d805a 0x1814300800b0a32 0xd543f0421d843a)) (q (w 0x9360238d608497 0x25043a183c91229 0xb8400480bf183a 0x1c1708de0817f) (w 0xf544a1426b863e 0xf7473489e0853b 0xb1e07d85128547 0xbac3518b07066d)))) (q (q (q (w 0xb4e0068c9a85a3 0x128c31c857f0955 0xb4e169849285b7 0xd062d481a90fc5) (w 0xd043e68563167d 0x1a4c1f787cf07da 0x1cc30087e48683 0x180401c43418682)) (q (w 0x10243f143538fca 0xf0c1f787cf06a6 0xfc43f783410fda 0x1a646e681168683) (w 0x38341a084930b86 0xf9c14982d28683 0xd043ec83c3001e 0xd5657a800a86a7))) (q (q (w 0x2e0c52786511bbd 0x2cbc08b43638712 0xd4c3f784931936 0x5d43be8004822f) (w 0xa8c66889db01ba 0xb8435689f319aa 0xf3414940dd8726 0xd4e170894e82eb)) (q (w 0x42e081810b0e2d 0xe561ee8cd51a41 0x34244f083c906c5 0x39c42f9436385c2) (w 0x130c4a943a98bde 0xb3e167842887ab 0x1ffa1f1c5dd1071 0x146c1a781db03d2)))))) (q (q (q (q (q (w 0x926124800a83d3 0x20f400581450f21 0x5162fe86050c02 0x18040058a8b11e9) (w 0x287c18943e78c0a 0x19dc346831687db 0x7be0f7800a880b 0x38c204c2ef0631)) (q (w 0x7ce1d381f2882b 0x2cf218ec70f0639 0x5143c941f783ee 0xde61768378828b) (w 0x29fc55e8c6515dd 0x79c0fa8c1a8837 0x7f4593834f19ba 0xbb45fc41fd964e))) (q (q (w 0x1a6c0fa831719ba 0x5ac593834f03fa 0x1a7453e8bf883fb 0x7f40f981f719ba) (w 0xc5a0f9c16b069e 0x35420fbc6750d12 0x126444741fd8a06 0xf0c0fe8425904a)) (q (w 0x2a941768bf90842 0x7cc34e892f006e 0xd3c0f4831d05ba 0x23fa0f9c251164e) (w 0x24ba0fec1e9084a 0x7cc3898ae105da 0x1f0a0f9c34f164e 0x107c4128805034a)))) (q (q (q (w 0x2ee44928552834b 0x2a8453781fd0786 0x287c0f48503069e 0x147c0f986e905ba) (w 0x256454a41e984a2 0x7cc1d3834f0aae 0x287c28f81e9034a 0x147c0b541a583e6)) (q (w 0x69638481a483d3 0x2c02c8543080d 0x1ba416e8a1f03d2 0x1754759405983e6) (w 0xdc53986d10c36 0xdec1a78543034a 0x7a40f986e905ba 0x20420d2c69d00b2))) (q (q (w 0x16450f81a504a2 0xb7c4e5405983e6 0x5ac588800a834b 0x211a02cc51f00b2) (w 0x7cc2ab877902d6 0x147c02c82eb069e 0x1f603e800a80b3 0x1620b5c2eb16f1)) (q (w 0x914005405981ee 0x7ce4d7800a83d3 0x19043818c531401 0xe920fec7091b32) (w 0x9162cf87110d0a 0x21ec47a8b290901 0x33da128c3f507e2 0x314c2488b87193e))))) (q (q (q (q (w 0x1a7c12886f70d7a 0x27f2128c7090c82 0xc8428e431d8232 0xb84703892b1ac2) (w 0x1c0c47a434f8792 0x2bbc1c48411069e 0xd743e181bd100a 0xb341608df105b2)) (q (w 0x8ac2ef88f9056a 0x23f412888a511ce 0xd3c47743a5873a 0x33621a7c3891256) (w 0x143c1fac2010892 0x107e08784079aca 0x90c12381ff06a1 0x354c22e805f0026))) (q (q (w 0xdb4090897a80bf 0xd44558840508e2 0xd7410d834f0e62 0x23e402f8d2b19b2) (w 0x1a3411585df1176 0x107c3f1869f1082 0x1c0c47a8641074a 0x944452839d11fa)) (q (w 0xe245a9405f91ce 0x123c24686db191a 0x1a2c02f862d185a 0xe9420f87e31082) (w 0x1694473839d11fa 0x1a7c32085a3187e 0x17e2b48251114a 0x33621a7c8c911cd)))) (q (q (q (w 0xdb619482010a22 0x19dc077851117cd 0x14442f643a586a2 0xa3c3a443a5874a) (w 0x2784135841103c6 0x4541d283890a66 0x1f8c402836d0222 0x177c45d81ad034e)) (q (w 0xf2c115869f0c82 0x15a402f8825069e 0x1972088c251114a 0x1c0431481d3091e) (w 0x167c67b811111fa 0x17c412834f0b32 0x94445286410ad2 0x6b428d87e280bf))) (q (q (w 0xf241e28d808223 0x284c4f0832704d2 0x75c12080270402 0xe24670835719a2) (w 0x338c5f6411585c2 0x3e4040803f1312 0x1cbc42b8c8303da 0x20143e18a7b177a)) (q (w 0x29846f881b90386 0x9444528111104a 0x1f8c320869f00be 0x146c3f181150a36) (w 0x4444128a611be2 0x22ec47c882d11fa 0x944452869f0c82 0x35ba01fc88f00be))))))) (q (q (q (q (q (q (w 0x17b42f784490402 0xfd41944111821e 0x44416283c30322 0x45634f8641021e) (w 0xe241c68aa91009 0x74e346867706f6 0x78e1a881e70481 0x2092135c47f13c1)) (q (w 0x11246ed8a470232 0x78e1e18cd903c6 0x85407780f71465 0x9ac15a835103c6) (w 0xf0c47a81d30822 0x19dc34682c50b86 0x19042ef88bb11f2 0x23f408a87e30456))) (q (q (w 0x3be12888a500be 0xc8c1a881e70349 0x38c21c41a593c2 0xd440f389d5156a) (w 0x24aa0e9c6890cea 0x373447a81d30712 0x6941e18ba50cea 0x2c0c4128a6104ce)) (q (w 0x21dc2f78d570402 0x4543f180ef0bda 0xfc473839d11fa 0x1a7c32088f900be) (w 0xfe12888a5111e 0xfe01f8b2f1659 0xfe01f85c31d5d 0x17e38483eb084d)))) (q (q (q (w 0xfa4077c4ad16b9 0x23a20d2c66b146a 0xed20e9c60107c6 0xa3e02381e3804e) (w 0x844511434f9282 0xdb61a182eb066e 0x207c044807f0169 0xcdc09681230552)) (q (w 0x26cc526836d1536 0x1a8c17583b31446 0xbac573834506ea 0x2c841ba87af068a) (w 0x2e2154c6e5063e 0x11405182a109ba 0x33bc1d2c08f0ac2 0xbac19f89b5061e))) (q (q (w 0x14821dac4030d46 0x3bc41da83eb827a 0x72415489d10f56 0xaa62d681c1036a) (w 0x4cc3ee8333108d 0x11ec19f43b58272 0x165c20183b514ba 0xaa43f186a305d6)) (q (w 0xa9429c8d46876b 0x61449c8a1104b6 0x6405984db008a 0x25fa059c27b0ab2) (w 0x2cc05b808f1422 0x15402785591a46 0x2344b98658809f 0xde202ac25d0766))))) (q (q (q (q (w 0x7dc13387dd0192 0xdb410880551246 0x2b6c58382d11242 0x2ce1a187cd0d46) (w 0x26cc16581e71669 0x2cc10b807b066e 0x6c43d588470686 0xbac1da87cf034e)) (q (w 0x79c4e540b38d46 0x207a05bc34505d6 0x348a152c7f1057e 0x215c23b82d914ee) (w 0xcdc0918333010a 0xbac05b89b3149a 0xd141ba82a90d46 0x207a05bc0b31372))) (q (q (w 0x2ce215fc7bd0362 0xb2e35183450d3a 0xccc15f812301c6 0x2dc4dc8375081a) (w 0x147c41240b78166 0xdd415481a7057f 0xdd415f42d18166 0xde628f80b2857f)) (q (w 0x2a6c19b8a6b18d9 0x22402a807f1366 0x20143e188571292 0xbac096812306f2) (w 0x6c41a283750d46 0x2cc05b82d1057e 0x3dc0a942a98552 0x2b0c569822700a2)))) (q (q (q (w 0x2cc1a280b70552 0x28c02b40b38d46 0x165c20181a114ba 0xc7c50a87f10c26) (w 0x6b435186e505d6 0x319a02bc0b30372 0x11205bc2eb0c12 0x162c2c9854b0ab6)) (q (w 0x6b44d9808d0802 0x6b405b404592a2 0x39c40f40b78166 0x29345838217067a) (w 0xd0c52e89690676 0x1a8c1758057016e 0x33da02bc0b3035a 0x2edc4da830f074a))) (q (q (w 0x20143e188250806 0x71c0e182eb00ae 0x15e05981b9035a 0x186205bc3eb1049) (w 0x5a113c7bd0ab2 0x1c1c2fa8ba90df2 0x4e409982270b2e 0x6b402b80b70d46)) (q (w 0x2cc0a381c3038e 0x118426342278806 0x164c26a80a70ca6 0x61c64e854b1446) (w 0x28ac06480cb1912 0x15640278a83103e 0x2dc11389510a32 0x51c0e381ad00ae)))))) (q (q (q (q (q (w 0x1c1c585404f8166 0x1702053c5970d46 0x15542a48dff02da 0x2a440cf40cb84ba) (w 0x32c053416d84c2 0x1864201859702da 0x13c50a87f10266 0x6b40dc8057016e)) (q (w 0x13e0598147038e 0x974174405790fe 0x2c340c181f71872 0x25243918b231446) (w 0x3435182eb068a 0x25c26c8cd6814f 0x30e450884970ab6 0x26cc1fd86f50766))) (q (q (w 0x1742fb8ac70d0a 0x1c1c053814100b6 0x13c3518641182e 0x2abc568405b80ae) (w 0x95466c8677151a 0x8641a186a305d6 0xc4a02dc04f00b6 0x10044d98a231252)) (q (w 0x2c3418940978656 0xbac3918a2312e6 0x29e0628583001a 0x399c32685930dfd) (w 0x2ce55581870cea 0x1f3a05bc2c50bdd 0x7464489631bb2 0x193c05b858b0b26)))) (q (q (q (w 0x29c19680b31446 0x48c0648583012e 0x1034175805b018a 0x15c027800d0d46) (w 0x6e40d387ce80b7 0x25c5b687cc812f 0x15c02d851f014f 0x193435f86fe80b7)) (q (w 0x2540c1886d1726 0x193c43240b38112 0x45c059c0b31446 0x1f744dd8adb0f56) (w 0x1a8c37281ad0362 0x4dc2c885ad009e 0x4c40538097027e 0x2ca04bc05700b6))) (q (q (w 0x254407c80551366 0x29c04b87cf103e 0x4c42c88137027e 0x13c351805700b6) (w 0x20940d687e280ab 0x71c757405793a2 0x15c2018315001a 0xc5475b804f00aa)) (q (w 0x13c00680570806 0x1c8c3ed405b80aa 0x13c175805b068a 0x7040da87f080b7) (w 0x35740d38804812f 0x51c1ba8097812e 0x16c02a86e5063e 0x2de778811c8167))))) (q (q (q (q (w 0x15602a805b0166 0x13c053887f016d 0x1145d08a2280b7 0x156434e8033159a) (w 0xbac4a8870709be 0x21fc56f800d0d46 0x132a019c04f00aa 0xcfc10f8a230ab2)) (q (w 0x16b401989bb022e 0x3435186e505d6 0x5c4027805515be 0x24642be403380b6) (w 0x2b6c0e487ab061e 0x15c4da81710fc6 0x215c07c80b0808b 0xc3c0468cf7128e))) (q (q (w 0x1140e181c70f86 0x28b44da8aef1446 0xcc02b840306b6 0x13c02a82eb00b6) (w 0xc7c3ed80968067 0xdd40a386e505d6 0x154019834515c6 0x21247334045809e)) (q (w 0x24a42a685bd02de 0x252459184351672 0xd141ba8adf0d46 0x16e565825d15c6) (w 0x103402a82cb0065 0x7c0d3881e812f 0x16c04b80f301c6 0xdd41a28b79008a)))) (q (q (q (w 0xbac02780550066 0x19cc5144033881a 0x220c0288df70676 0x8dc460404585d6) (w 0xcec34d8b231502 0xbac4f48ac31242 0x207a027c949068a 0x2eaa02ac857036a)) (q (w 0xccc757405b99d6 0x48c02a8ac9036a 0x25e28f8129025a 0x20940e082a51df1) (w 0x154564805b012e 0x147c094812d0246 0x1f0c0de880480ab 0x16d45618b230556))) (q (q (w 0x3cc0a9807f0062 0x25e02a851f068a 0xd1402283e710ad 0x25c1a2815311b2) (w 0x209407b851f00aa 0x2cac42240458a3e 0x3dc0e481c1063e 0x211a04bc345008a)) (q (w 0x17f43df40b3810a 0x54c0e480b30f8a 0x25c17587db15c6 0x11407b834500aa) (w 0x23dc02188e6808b 0x13c35386a911b2 0x201447f894902a6 0x1140c681a7036a)))))))) (q (q (q (q (q (q (w 0x10341a2851f00aa 0x6b416940438066 0x174441740458086 0x1561b68846809f) (w 0xbac18b87db15d2 0x132204bc69d04f6 0x25c1e189250af2 0xdec4f989e70916)) (q (w 0x9ec28c83171046 0x16b40b882eb0d3a 0x20c4027881d1056 0x1d3204bc0450066) (w 0x113424582db145e 0xdec41089f313ce 0x20a4411827b130e 0x13c04b86a70d52))) (q (q (w 0xcc418882b103a 0x1162d6804502e2 0xffc5cf813918b1 0x1f6c3e385010b6a) (w 0x19cc175855904f6 0x152027c0450d02 0x1f6c18b82f707fe 0x114175869d04f6)) (q (w 0x71c3e14045809e 0x7243f1404f8f56 0x294c3ed40558386 0x231405a409785d6) (w 0x1f6c19980a30542 0x2246fb83370d3a 0x388407c8a69067a 0x1f4204bc2eb012e)))) (q (q (q (w 0x388407c8a6915a2 0x2ce353867305d6 0x30a47118a2315e9 0x25c35380b31306) (w 0x15402782d3038e 0x116021804500ae 0x25e05180891801 0x1a7405c89a9141d)) (q (w 0x66c2ca8dff0122 0x37dc09c801919e6 0x3a9a00cc09d07f2 0x14419d897904ee) (w 0xbac00c84730136 0x2746fb81390026 0x9e414280b88027 0x285404e84df0026))) (q (q (w 0x29c6fb80b70372 0x10c1698043008a 0xb4c0dc809e8027 0x2b540098dd30016) (w 0x11405382eb0272 0xccc00f40138086 0x5941df40198266 0xccc5148987003e)) (q (w 0x24843398681154e 0x24c00cc2eb0032 0x201a048c40d0d8a 0x2c0488093801a) (w 0x29c20686c50032 0x1140dc80130086 0x24601688028033 0x244354813d1241))))) (q (q (q (q (w 0x1140538019101e 0x28ca00cc1b90086 0x1464048869d154e 0x103417581b90032) (w 0x4c0218045016e 0x2022009c04305a6 0x6e41a1800b0126 0xd0c00585ff0026)) (q (w 0x3475b40198026 0x10c00c82d2808b 0x24e02182d28033 0x26e00c870d1025) (w 0x27e0ad80e7030d 0x6a053c27b030d 0x1402059c13913f2 0x2cc21b843b0d3a))) (q (q (w 0x57c13d818b011e 0x25604f8095014e 0x37dc046827b0315 0xcbc348408d812a) (w 0xdbc0cc801d0876 0x5fc047801b1e3a 0x300404b85950b1a 0x288c6fb83ab0146)) (q (w 0x137c175830b0766 0x2542ac808c812b 0xcc00980190136 0x2c30287be8033) (w 0x24c0e180130686 0xabc75740198032 0xd0c04981c70032 0x11477d40198026)))) (q (q (q (w 0x641a18087035a 0x2232009c0430026 0x17f441e4019805a 0x10e30087928067) (w 0x24d2022c6010f21 0x1e7c0228437087a 0x11c423e84771d7a 0x23634e8724810f)) (q (w 0x2d1a049c6c109e1 0xd140b54095827a 0x13e02a804e812f 0xf7a02ac6110da9) (w 0x137c3da409b8e0e 0x29e2378980813f 0x882059c2eb1675 0x1a8c17440b58c8a))) (q (q (w 0x3263058e7c818b 0x2f12065c60d12b9 0x1fdc3ea40e78c16 0x3e61c486d881e7) (w 0x38ca08ec69f0751 0x1a5c18341418d5a 0x59622882da82bf 0x2a0b5c41d0b9d)) (q (w 0xb34005416d8592 0x61e0f3800a82ff 0x2a0c5c2bd0015 0xb5c005419b85aa) (w 0x69e1a3800a833f 0x2a0f3c34d0015 0x8cc00541f785b2 0x89e160800a8443)))))) (q (q (q (q (q (w 0x2a119c2390015 0x20c0054085810a 0x206040800a8107 0x2a03dc07b0015) (w 0xd2c00541ed83da 0x9561a1800a8473 0x2a108c2110015 0x85400542138426)) (q (w 0x86e10d800a842b 0x2a10cc2190015 0x7c400541eb83d6 0x8ee11d800a83e3) (w 0x2a11ac2350015 0x8f40054237846e 0x85e10b800a847b 0x2a130c3510015))) (q (q (w 0x8fc00542418482 0x91e123800a847f 0x892005c2430015 0x8ac0fc42258456) (w 0x8ae115835883f3 0x1762121c6990bb1 0x263213bc69b03de 0x1ea413cc53d14aa)) (q (w 0x17cc3d282191ad6 0x17f441e8d990d4a 0x17643c9861b03ae 0x10ec21c8699175e) (w 0x9dc043847708fa 0x1e4a150c43d086e 0xa8615082a58c0a 0x17642e9828303f1)))) (q (q (q (w 0xa0e10c85f283f3 0x1b6c17687db0acd 0x21c362851f0a66 0x11c421d81d7086e) (w 0x35aa154c26708fa 0x366430d87a504f2 0x1640ff8699175e 0x10dc04382a90f2e)) (q (w 0x10e421d81d7087a 0x1120ffc47708fa 0x7fa022c79303d6 0xcc0228235042a) (w 0x18cc67040458f26 0x1ea410c803283ff 0x1e42019c793008a 0x62428a404584ee))) (q (q (w 0xaa6368808684f3 0x10840c1837102dd 0x14f4154837b19ba 0x6fc00f80f10a02) (w 0x1ef404c851f10ae 0x6240cf8247010a 0x10ec23e81ff0f2e 0xcc0f5861b0c4a)) (q (w 0x1a6412185d303ae 0xce043843d086e 0xcc04cc0430f21 0x5be15382248067) (w 0x2b9a019c2a50065 0x1120c1c2eb068a 0xa9421e84370c02 0xa0a019c0330f26))))) (q (q (w 0x10e42f640458d4e 0x7fe3d2843d0c82 0xfbc10c81a70669 0x10c1508790844b) (w 0x10841088a888087 0x69c09e83ef066a 0xa0e1c48a4e8487 0x1e940a0863d0191)) (q (w 0x207c3de82e30c32 0xbfc18282730916 0xa0c07c81ad0386 0x21c3c6842d0712) (w 0x10c3d380330fba 0x1f3 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1182075622925584638699248678375628351238979588),(3,1491011),(5,792724804889280552),(6,127008962437172),(7,548888),(8,1769950938648330244),(9,12281454644),(10,8523359615945275932725),(11,119860593524869),(12,139102583701558),(13,119860593524871),(14,119860593524883),(15,702641815212294172),(22,2072663),(23,218259904036963),(25,84122438516868),(26,66498447197157976588894352),(27,17047003262),(28,123708011634760),(29,8449613206687204286623),(30,51682885427219),(31,1148544913808031840),(33,118207298977924),(34,1040455772025577512),(35,34088551882759),(39,123155504037953),(42,105561505751093),(43,123155906756673),(44,12953264180),(45,123155906691137),(47,1148524020469465260),(48,59847953106111429574983815),(50,391835709247488007),(53,30830818381368988665061396),(54,328791911534084101),(55,8522967770889374326806),(57,12953509960),(59,178283314408939000453610389508),(61,79723788034088),(62,84121834545192),(64,79723788017704),(65,84121834528808),(66,84122371432488),(67,80273342496892),(69,35738087759892),(70,103365100068916),(72,139102583488540),(73,990912328974688415),(74,824246153117728854),(75,1040432129505288244),(76,125354124558468),(77,140202833838287),(79,1013416028762390664),(80,1135024766794563636),(83,127008962724045),(84,74357461319992923332534415),(85,270246217769164845),(86,57430396614789550138589321),(87,131402243891334),(88,923341288241266833),(89,9076667379610039926836),(90,1040435979339817095),(91,123155772538945),(95,2150187977402165231815292388286483),(97,314466089639593440526574231573),(98,9445881521099196784812),(99,140202430685341),(100,4021840609816753848364),(101,33551455035463848864268334),(102,563017579560869933),(106,37782510923150869070675997),(107,10200883224),(110,21104029996759510625172651137338417170),(112,9445746396615620681873),(113,84122639949876),(115,32946918338680239438708780),(117,10000425012),(118,12885745728),(119,4095636603756207259692),(121,58337644381824382372290701),(123,10268876852),(124,4564086898569648150570093540450324),(126,140202094542912),(127,10000310324),(130,15089828501747556081668),(131,572010482681241625),(133,14351864157159685283844),(136,74357719596934544566444057),(137,14647106643980540108804),(138,9408879931157423513625),(139,860288144343277592),(142,9408879933364970504326),(146,689133764974657566),(149,7932928714642998607924),(151,15436529718),(160,572025876515356719),(161,8522967772538641768473),(162,869275001425002548),(165,626473226745166383067178696836),(166,631423173033954123608812273836),(170,64684652621341565265821751),(172,8522967767039405907993),(175,626472017524212379006811807796),(177,1148544913673683120),(178,572025879065714767),(179,4685972942113311342617),(180,1033125766064871882756),(181,76170850058410522416980125),(182,106114751766568),(183,860287595594170409),(185,15436669071),(186,38388006918186353922859061),(191,11879686184),(192,138546787024920),(193,103366375186484),(195,95118829191208),(196,106115288473640),(197,106114751782952),(199,990895282786115731),(200,391851654649405465),(202,12214255657),(203,990895282651799685),(205,106114751537192),(207,12953460776),(210,2576118579079108587659262788223020),(211,106115288719400),(231,213861857525859),(232,5866771763054439981108),(233,1139534415144861769),(234,990910128676118580),(236,2576128482901396048662391750434841),(237,8449572657244570042420),(238,13429792686745225437225),(239,15436611648),(241,1365185175439756402694),(242,10773348923201055662084),(243,106115287646248),(244,828753601908244520),(245,125905692565544),(246,90718635196456),(247,125905154768936),(248,125905155432488),(249,869295894293446696),(250,125905692565556),(251,11879456808),(252,73752924623199415415775273),(253,15100198984),(254,1148544913942167745),(255,9076838496052364476542),(258,963856088674517017),(259,139101174431903),(262,10847144907794660253702),(263,1013427576855248936),(264,100617059360808),(265,96218475716648),(266,127005338427432),(267,100616522227752),(268,127005875298344),(269,127004801294376),(270,2072801),(272,97317987590184),(274,8523265057397880832040),(275,11879702568),(276,68726724984883),(277,833265996822650921),(278,833201118925619224),(280,74357719596914759800504470),(281,101716705206312),(282,101716034101288),(283,91820295004200),(284,101717107744808),(285,101716033871912),(286,101715899654184),(287,6789194543930004275240),(288,828759099600830504),(289,64986884071754269531021352),(290,1148544913002586305),(291,828759099600601128),(292,828759099466383400),(293,8301998709602628845621),(294,17614339903451804111510816558892253223),(295,14161658060),(296,1148544913606451296),(298,101717106917416),(300,1806001728584532012),(303,9445804942310728138925),(304,101715093651496),(305,571983915489803958286568579094),(306,6789226069127060463679),(307,12483674284),(309,144296673280162957671179105701973771821096),(310,563017030140936269),(311,936843840786145422),(315,1031448572635545640),(316,77380661164105354695614504),(317,10537312308),(319,9076694405056833142919),(320,262463237633904823839481896966),(321,563000535318700052),(324,73752924623186772710604948),(325,71333560125763489279221905),(327,153521189556928375632842383381),(328,30239858483222),(329,38388006918186353922916405),(331,572013781216280623),(334,391845606865674271),(335,1405117106305249999676573964665131479547158553),(337,572024226576769071),(338,80273342496809),(342,9002857885867223064628),(344,1153060606586519697),(349,21104029996758301920822064428991610908),(353,544751954929949145337651363976),(354,1148548762098712766),(355,73752408024273019714281605),(359,9445602264933461328017),(366,138548733771828),(370,8117436684477735870612),(373,12282388532),(374,12550823988),(375,12013690932),(380,119988322814681399993368580),(385,5839020087),(388,1139548709937668268),(390,125909249400884),(392,140200686059572),(393,846777896022474804),(396,9002839868169239298100),(397,9002857882567748780084),(398,423386197419933727),(408,572017632325853206),(410,855785096552431766),(416,869299743725125656),(420,139103657705574),(423,18740379584585983353618453),(425,292764215905853465),(426,1031427681042202664),(427,864792845495762997),(431,423386198426509337),(432,2515281253486199497524266913726486),(433,2535563673971327287651192856182822),(434,77076658668637787788451892),(436,12819341489),(437,17047535742),(441,76167935017945373946159135),(443,1040455773166428295),(447,68726725025851),(448,139103724937380),(453,563017027993190445),(455,14362001449),(458,122106193817080500637327413),(459,14352044306644888641580),(461,1013416031379775540),(462,139103255052384),(464,9002853371271070253108),(465,81922609283096),(467,106115557072948),(475,139100905775156),(477,232759023551496071958751133700),(478,9298023808194401632309),(480,79171347349535),(490,7010514936568910889104),(497,1139536614907363414),(500,572024230267854903),(502,7121271964953813876788),(505,1148544913002586295),(510,69825297080375),(515,77077543819580861120192534),(516,9002839860471584153652),(517,1144019320927789214),(522,9002839860471919697972),(524,139103523487844),(525,77076695562125935207579700),(535,9076626847212990808211),(536,262474421489161483201370275844),(539,108311694327940),(540,109411205955716),(542,124804368744580),(543,17614339905927684190041041413173665798),(554,12027736546106405347334),(558,117661570228358),(559,8486398587000874836113),(561,144296340689155804304038070802436505927701),(564,12913288357932668919838),(566,15053020595190753755202),(570,2535556242401123408411066957504534),(572,66195809783272061550067844),(579,68727664648261),(580,778590804504510143203671435431559478238015438962227920921),(584,140753461944496),(585,15436283928),(586,9408965504507206557855),(588,69824827285535),(589,328793011045695495),(590,262462633466165444101101944862),(592,77078097897519442973646900),(593,69827377635407),(599,463922444504342535),(600,9445602263833949700241),(602,9445602264932790157469),(603,16980426945),(608,8522967772538641825847),(614,238718270792998917),(628,1751949738842415122),(634,9224371956933029240979),(635,122601385639958),(637,1906761920934667505250779770560516),(657,633899657833711630902858481830),(658,68725852823612),(660,441403896880578610),(661,1801492083522560018),(662,32989308690452),(664,77380550654806286855954604),(665,562985691240636452),(666,77380034145971123476807814),(667,131404458352765),(683,106115557081140),(686,819741999438700567),(690,9408979022451773505693),(698,1134990677303369793),(701,50033617788953),(706,1153061708313092311),(707,15302574166),(708,8523377660035162775616),(711,986375740105851020),(723,391851654716317718),(725,2028404386586195586886435954958342),(730,1112490274037334068),(732,571987392802971689),(733,490925348289355796),(738,51682885181459),(742,105007051874326),(747,129757741613220),(749,572025875709927444),(752,631425288580351470716610527296),(754,4501505510174120886311),(757,8449626711987856973876),(760,130857387475110),(762,140202833731774),(765,7181353014),(778,69827377619015),(779,572025877991931983),(789,79171347349529),(791,140203236270263),(794,9445868003702573760684),(799,1648378493358686254),(805,7121271975399778410649),(811,1031425481684066356),(813,125357210992681),(816,14362140758),(828,572004985794191385),(835,1153027619828261021),(839,16912449577),(845,16443547700),(846,2007092),(857,8522967767039607234585),(860,9335160513814328991922),(861,15033229408),(873,571987392802897951),(878,127008962699471),(881,436896997308620825),(883,140203236565158),(884,139101174472756),(885,13503588686185123004494),(892,9445881518898898518175),(894,572025877991768095),(897,1148544913942167758),(898,9683585821446271112730386102020535652054009528326),(901,562980193548083225),(904,1148544913740849359),(908,8523220012053610373207),(910,1787965337157812228),(912,1823994134176776196),(915,7637807817866666492051),(917,3252501),(918,3318037),(921,3252503),(922,91812912341014),(924,3318049),(926,3219749),(927,3252517),(928,986391683158745236),(930,3252519),(931,138552894521440),(932,252559716987521837668862312452),(933,1769972931565568044),(935,1783483730447679532),(936,144295676237479092629783422816950273032236),(937,1819512527466643500),(938,1842030525603495980),(939,127008962355252),(941,572025878663061566),(942,631423777755140872551546732710),(946,69822476638222597294907537),(947,563003283292266521),(949,68723436593188),(950,3252551),(952,14942340130748496445506),(953,1787978535861379090),(955,1801489334743490578),(957,140203236368577),(959,3252585),(961,67294743390343628106073905321132367893),(964,3318111),(965,1148556458747240655),(968,1026900988382969956),(969,80273342496840),(971,864771401797632064),(978,1143994578694602878),(979,963850593599782998),(980,819735405523927094),(984,7121271975399778410631),(989,67),(990,657604719426961424),(995,100615985537171),(1005,828760199649271860),(1006,684627416702812184),(1013,65965089389670053909351535265074847765),(1019,869299744127836317),(1030,990895282651873413),(1039,711649014467035166),(1049,16980295752),(1050,423386197420032007),(1051,9334737104521325355032),(1053,454893802491289620),(1055,7748474768760792842387),(1056,9076870067985174937806),(1057,1040457421293019302),(1061,454892702778163205),(1063,9002839860471583375411),(1067,1008886589873487968),(1077,314470321470447071964445335577),(1079,1153061707843395774),(1080,1130533264211607716),(1081,85768417116185),(1082,127008023109798),(1084,549493036447866899),(1086,53332421566486),(1089,855785096552194183),(1091,609136323133165828765366542398),(1092,8523251547150365327510),(1099,923341289315082388),(1103,7084373967159050666048),(1110,563017030409134125),(1114,1867817),(1116,562985691240636436),(1118,2150098844208105591415721020260358),(1119,9408708772936409096342),(1123,423386198628032519),(1125,1148539963723669556),(1126,391848905400533023),(1128,48854727042712330370368120658547875844),(1136,139101174227101),(1149,436896996973273119),(1154,118479379190005248588890142),(1158,1144001175227211801),(1167,463924093772251215),(1170,69827377741886),(1173,262473816915472123455556984870),(1174,108313439240333),(1177,572025878662799391),(1179,130857387319462),(1181,140204712845519),(1182,9445881510652964102334),(1183,51682885394454),(1184,34088551882774),(1185,391847256133115935),(1186,139102583783488),(1188,86321931657268),(1190,562979093835128857),(1194,2398355985748178935849),(1195,7084261362870419718199),(1196,106115691282591),(1200,9408807865323961442454),(1201,105563720646681),(1202,9445881510652762488991),(1203,10268442696),(1204,9408668240540568117398),(1205,7932955736241568268438),(1207,833201119059836952),(1214,140203236565127),(1215,1148541614937571473),(1217,126459139850336),(1222,30240126828564),(1225,1153060606787821713),(1226,103366442246196),(1227,109411407282228),(1228,1108012517094465743),(1229,9445881489759491457183),(1230,9408668240540568223894),(1232,1365185175439622160390),(1233,562979093835259945),(1234,702645111263600664),(1235,833250047327371304),(1237,74357461333503724295209093),(1240,7895909093815544946774),(1241,140200551833772),(1246,1148544911861473446),(1247,126454440992798),(1248,9445872482560236716189),(1250,571992890495352870),(1251,119988322846223092274110468),(1252,628941247698974383220349649038),(1253,828760198978150452),(1254,74357940935341591244529842),(1255,125906430500916),(1257,1148557009710989532),(1259,1010196854899879905402200621122),(1260,819742000110026777),(1261,32989040255012),(1262,572010484829143110),(1263,1139531116677685405),(1264,34088551882790),(1265,314467601055266502029913276420),(1266,68726724976693),(1267,69827377856572),(1269,75566866777478066511241399),(1270,563017027187785773),(1271,572025878663061551),(1272,571992890495377446),(1273,69827377725500),(1275,1153027620231053373),(1277,140753461969069),(1278,423386197419933718),(1279,140204578291884),(1281,17114833101),(1283,2535563661880814667870792604524569),(1284,38387896237737305700835372),(1285,130855843790957),(1286,1153052361860325581),(1291,1031445275376517253),(1293,33539064520742),(1294,75566940623001156505264275),(1295,106115556941876),(1296,563017029201076269),(1297,103915527053364),(1298,1126021967331451037),(1300,9002839868169843277876),(1304,269902968640626434001976442908),(1305,5111771392894879038907413972549684),(1307,125359358738505),(1308,391843405828882440),(1310,69825095983126),(1311,30240126844950),(1314,125909249327237),(1315,391851654649405462),(1316,572017630178107414),(1319,563000534983155732),(1320,8117414164280441471109),(1324,562979092895604761),(1327,864791190523265049),(1328,9408947493956987871391),(1329,8523260544995784310824),(1331,828746454008922135),(1334,968375087236694163),(1336,1022420481855488052),(1337,1022418281489924148),(1338,69826370822199),(1341,968361341596360756),(1347,79167588868105),(1348,106115557081245),(1351,4095641094161963606038),(1355,9002880406064718970932),(1361,9445602263833815277713),(1366,9445602263833815474321),(1369,9408708773487305965734),(1371,15435628585),(1372,1884201),(1373,68726725288027),(1374,9408636702147627589684),(1375,125357211066432),(1378,77380587606836832525320351),(1383,1071986468787331217),(1388,1099008066954502340),(1393,8523220017003157962804),(1395,846777896962039860),(1397,7121298997547969659037),(1399,9408623198495705374772),(1400,139101174472878),(1404,69827377872958),(1405,572025877991792671),(1406,9297978754048064987190),(1407,123708011634740),(1408,13503588675189469765710),(1409,391848905400434719),(1410,9297978755151536250903),(1412,67625804152854),(1415,14499438108649850052614),(1418,15033172009),(1419,391848905400557599),(1421,17047519358),(1422,15302115358),(1423,15302311990),(1425,6789185535630768283700),(1426,16913301628),(1430,15302656096),(1432,1153060608666992797),(1435,1130530511204114494),(1436,609140250887782074881311670324),(1439,1139544860908855470),(1440,14647012062339038109700),(1441,869298094524989503),(1442,100616321048628),(1445,47832917008403),(1446,34088551653395),(1447,869299739899117598),(1454,4095636594410358423596),(1456,1148524020469465247),(1457,69825297080351),(1459,16912310332),(1460,77078245480472634096861318),(1463,8389484636),(1464,68725651243067),(1467,1008906376451637273),(1469,67706598095883976588689504),(1471,9298127387684947132540),(1474,8228216236355917185054),(1475,1148544912532709552),(1476,8523364137141049639047),(1478,8523265057949247438998),(1479,8264857501485405077600),(1480,8523702366),(1482,69825297129531),(1484,141295700901952),(1486,1098999269787467924),(1487,108312969494662),(1489,554652754054306383652457578592),(1490,1148555359436914878),(1491,129757876101284),(1492,1153045214564819101),(1495,1062975421309206734),(1498,247725469846462489),(1500,1144031963700273247),(1502,1040449725315408017),(1505,454899300049461268),(1507,1013416031782666416),(1508,9445881521098123124919),(1509,127008761110703),(1511,16948995716527066676862577939511820292),(1513,76473561164703735578198173),(1514,1148553159809441964),(1516,1153027620231151761),(1517,572024229798355023),(1518,15089733919008555704326),(1519,860288146155643045),(1520,105011884048467),(1527,77380661402830224773333190),(1529,119688342092277903713206338),(1531,77077544396099340535857192),(1539,69827377872990),(1541,9224480049372071608498),(1543,1035913686403563617),(1545,6493970066010503446663),(1547,140203236532443),(1550,88859811125191751070040070),(1552,53332421533776),(1553,463906499438460975),(1554,144296838723706290810476723457673614475268),(1555,4219216619733235869011128433573952),(1560,69827377741871),(1561,15302098972),(1562,15302393920),(1563,563017030878896181),(1569,125359359205472),(1572,16913318012),(1573,9445746396065931976861),(1575,138553901154345),(1576,77078097640791172657283238),(1577,140203236270257),(1581,125908712800453),(1583,423386198426460181),(1588,1099008066954502308),(1592,17614177713508382658974751463701684228),(1594,572017631654305817),(1595,572017629976780822),(1596,391858252256043033),(1597,139103053660188),(1598,1139548160517439645),(1600,2576128491667288936085707345477676),(1602,9408970011955728621740),(1603,73752592446671712483852420),(1607,1153061707239112879),(1610,15436316700),(1612,571992890830938160),(1613,15302066200),(1616,1153045214564941969),(1619,1153061709118496990),(1620,69825498636355),(1624,8523251547150365376678),(1628,8781690611767021191318),(1629,15302664216),(1631,1112523263144657044),(1632,571992890495352854),(1633,571992890495377430),(1634,572025878461554743),(1635,571987392802840601),(1636,74357461301979076927676551),(1637,139103590695076),(1638,4685864843627626668057),(1639,4686035998007800373303),(1640,32989040254996),(1641,292763116192899092),(1642,572025875844210733),(1644,140203236311206),(1645,67074706038837),(1646,7121289990348714901663),(1649,923334691171475592),(1661,10847144930335655264275),(1662,563017030140600349),(1663,572025878662783005),(1664,563017029805056045),(1666,123709890871368),(1667,9335047910074916995096),(1668,563000534513369133),(1672,77076142303916159324823576),(1678,572013781216305199),(1682,819740900598399001),(1687,1153051809688305837),(1691,572004986935435337),(1693,572025879535558743),(1694,77078319199902630703136940),(1697,119687567288493311217205314),(1699,9408965508355497320620),(1700,391847256133115929),(1701,572004986935042073),(1702,572010485164728400),(1703,454896551270432809),(1705,117661570228361),(1707,1108016365720846471),(1712,262474118076930293647676858374),(1715,14905541226988472623148),(1716,4685909891719534927897),(1717,69827377856604),(1724,9408708772937214402710),(1726,144296838723706290810587421937615168020501),(1740,140203236565190),(1742,9334903781686459678748),(1755,14905446628856175190060),(1759,1135026966690889852),(1771,1153061707238989983),(1773,140200551743647),(1774,563009333223759925),(1776,16616688747296235092697038377055305734),(1783,8264848494286016135264),(1785,783720903834050715),(1786,76472675441731484377055377),(1787,105015642783903),(1789,9335047910077265846336),(1792,1148544913941913775),(1795,454899300049502253),(1798,106115691372716),(1800,76472675441738631336927380),(1805,9076820505846466666662),(1808,8264965591174996852832),(1815,1013416031379972253),(1816,141302344679488),(1829,1108012517094187174),(1834,716156463525953590),(1841,9445602261634255200415),(1850,1035927981732978822),(1853,1405091241687656415246162025162602923925118998),(1855,131406002446473),(1856,9445872510600199127197),(1857,824242854582845512),(1865,8523220015354763010198),(1867,1099004218327990309),(1871,117661570228367),(1878,125359358738473),(1889,12885426217),(1903,2150098845719558045365482201071620),(1932,1884388),(1935,1153060608063275196),(1947,1153048512159940783),(1954,15033630807),(1955,10201342039)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2728311 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf0c1f78d490f51 0x10c3d380330fba 0xa860fc819e84e7 0x109c1bd8e970609) (w 0x18043c886990542 0x1c4c21e843704e6 0x9ce3c980f90f2e 0x27c150c0af0cc9)) (q (w 0x1d43de819f09be 0x4240a781ab00c6 0x1e5c3898273103e 0x1e4c02187a701f2) (w 0x321a03ac0330fba 0x34421b80990d32 0x186c438407580ea 0x18045e486cf0f22))) (q (q (w 0x29643d4866b03ae 0x1e5c3d2870b129a 0x3641c9828313e6 0x15642de85b7003e) (w 0x10dc3c980750a7a 0x148404380330fba 0x2d8200fc0330086 0x176c24e4075833e)) (q (w 0x3e634f81fe810f 0xca417382990349 0x3e43d241a5864a 0x10f421c804481f3) (w 0x67c0f3842883ff 0xf0c42b87970e26 0x1ea40ac81430d66 0x1e9c00f80f903fe)))) (q (q (q (w 0x3e601987dd0086 0x9b41fe84a90911 0x1d6c4f78d3b1ad2 0x12643568571199e) (w 0xfa445681a48287 0x9da0d2c6ad079a 0x10f400f8099054a 0x1b43a44099886e)) (q (w 0xc020ffc049089a 0x9ce06d814f004a 0xa0e0fb82190015 0xa9659288431891) (w 0x88e10b8223189d 0xa9e0bf81eb0015 0x383411c8373115d 0x20bc178827f0676))) (q (q (w 0x23c41538e9304ce 0x174029891b1c96 0x1a9c37385c308b6 0x2c9462482a50c0a) (w 0x1fb2029c22311c6 0x69c11c88af035a 0xbc4749833b105e 0x170c72582a704ce)) (q (w 0x67c4b142238d4e 0x1fb40f8800b0506 0x88c098813d16fe 0x2040d587c88447) (w 0x4f45bf87ed105e 0x7ac12042a78262 0xaa60d3819f171a 0xc411e8a6d0085))))) (q (q (q (q (w 0x10e0da87468063 0x3a4c11ec627174d 0x22bc0188043105e 0x117411182a70552) (w 0x1a9c2e185ef097a 0x2c9462482a50c0a 0x69c0f9404391c6 0x88e34e831a83e7)) (q (w 0x864021c0530085 0xa960f3842280a7 0xa9e0bf822704cd 0x2aca154c219048d) (w 0x175a155c219034e 0x2e2157c6250882 0xfb2026c0bd009a 0x179c51f40bd84f6))) (q (q (w 0xaf6336810f18f2 0x221a15fc2df0445 0xcd419d83c30d1a 0x1a9c10c82630202) (w 0xb0603e809884c7 0x1dac17f802703c9 0x1cf43a5838305c6 0xb2e1e982928593)) (q (w 0x262166c2511149 0x20fa168c1270242 0x7b45a2416182c2 0x4b410b88be85a7) (w 0x170c0f88a4485ab 0x260c10c81f285af 0x201216cc8f50c06 0xa646b042db99a6)))) (q (q (q (w 0x3446f782da85c7 0x92473a81e885b7 0xcec5ef824685d3 0x84413342f7866a) (w 0x26744d982f1066a 0xc2e0bf8248860f 0x7a2187c1f10131 0x48c42b82d903e2)) (q (w 0x23dc10c8239025a 0x99441242d98d76 0x8e445d82cb0526 0x215a132c8f70432) (w 0x25c19d812305a6 0x86411c86a705d6 0x91a165c6bb11ee 0x8e416c8b8d02da))) (q (q (w 0x99445288f70432 0xe7447e86bb0596 0x48c21742658a06 0xb2e03e80830132) (w 0x1a9c11c821904ca 0x99658a86bb11ee 0x256413380a90331 0x58406782890d06)) (q (w 0x1f442b84ef02b6 0x37440280f102a6 0x6245c7874319f6 0x229430282d70592) (w 0x22ec66a82a302ea 0x126441286ad11f2 0xe7447e8265111e 0x23dc2e185c70a06)))))) (q (q (q (q (q (w 0x2a646c86990d76 0x10542da8d57086d 0xb5c13081ef04ee 0x181407b86990b86) (w 0x16445283e90c6e 0x23dc35688d90152 0x23f4132888f0d76 0x2a66218503073a)) (q (w 0x98410182bf0645 0x7d475640dd8626 0x98457341f5830e 0x20941768b030406) (w 0x3740fa8aef04ce 0xa3405488ff0792 0x7d6042815281bb 0xadc3e1810104c2))) (q (q (w 0x80e20881bd0522 0xf2406e8805071a 0xe7447e8183111e 0xf2410140dd8a06) (w 0x288c4028013111e 0xa3407b80dd06f6 0x308c1358de081bb 0x255402384111696)) (q (w 0xc1a0c1c3c905c2 0x7ac0f8821716f6 0x17e447a8249048e 0x1f0c04282a911ee) (w 0x80e11c82b50572 0xb6c04c808302a5 0x25a410b82df05e6 0xf3c4128129066a)))) (q (q (q (w 0x8e410184110786 0x60c4478b150712 0x22ec45280dd0712 0x140c1ce88fd11f2) (w 0x23da06ec0a911fe 0x23fc12881838d76 0x37606e82038152 0x2632128c2f31af1)) (q (w 0x2412014c02b0052 0xe0c296402b8e96 0x1434253850a84cb 0x946091825084d7) (w 0x91a148c2190305 0x1a8c11c82910596 0x23d2148c0a911fe 0x17f430088f70dce))) (q (q (w 0xade05488ff11b2 0x8dc04c869d0829 0x2e8a11bc07d0106 0x75c29980f703da) (w 0x80458188250492 0x2294281839d11fa 0x56c1ea42b98406 0x27841e181bd100a)) (q (w 0x8dc04c8b8f0f86 0xae403e8083010a 0x22941008b03104a 0x5e40f142378406) (w 0x28fc495811b06c6 0x9841c485331172 0x223c15b8201046e 0x22940a388f90522))))) (q (q (q (q (w 0x140c1ce88fd0406 0x28fc08083d4846f 0x2094591815d1bb6 0x23fc0de8b03100a) (w 0x1f0c10188a50152 0x4a402d42918402 0x884148888f060e 0x229405488ff0466)) (q (w 0x1a8c62842218406 0x376c05681e88467 0x2bbc0ae853303ae 0x223c0de880500b6) (w 0x229405488ff0466 0x140c1ce88fd0406 0x7dc11382210f86 0x16e11b817f054e))) (q (q (w 0x1494234826b0ea1 0x2a445d803d09ce 0x140c1ce88fd01ba 0x229447c8db70f12) (w 0xc8439680df0406 0x23e40f0892b1b6e 0x14cc0138389028e 0x2294281839d11fa)) (q (w 0x1b9c0c140ad8406 0xbfc20880ad11ea 0x223c0d881bd05c2 0x16c13082390712) (w 0x7dc11387c30442 0x8dc15a817f054e 0x80c45280a911fe 0x2c54281839d11fa)))) (q (q (q (w 0x2b624580c880b7 0x304a06ec2191085 0xbdc0f4415d80f6 0xf4431d8af88363) (w 0x80e2b884ae837b 0x170c36e815f175d 0x57e35286230702 0x8860cf81891381)) (q (w 0xe9c2ab82110165 0x99c0c382488167 0x36fa109c21300a2 0x8ce320877b0b0a) (w 0x199a11bc2151c95 0x175a135c62702fe 0x316c312829183de 0x58c4fd8c84856b))) (q (q (w 0x5b413341638c82 0xae610d8240856f 0x243c3f3870b1011 0x20a40d587c4857f) (w 0x84c12042cb8fce 0x6c00b80988427 0x12442698017803a 0x190460b819f170e)) (q (w 0x2a5c0c38e0c803b 0xb660cf80b3054a 0x191410a80b50a69 0x7ac11e42db8b86) (w 0x67c16d84b4847b 0x18c40f585d485b7 0x20c00f42f78d26 0xc1e179807d80fa))))))) (q (q (q (q (q (q (w 0x38e09180e31671 0x4aa18ac1ed0631 0x4ae12a8217027e 0x376a09fc05b11cd) (w 0x338c00b431788be 0xc8602a89128637 0xcae0e380130fad 0x262196c5270a51)) (q (w 0x89c10982490106 0x10544a48b230742 0x84e0f782610d36 0x5a0edc26103b5) (w 0xcbe38385f50df2 0x20a2199c0a5002d 0x804120433d835a 0xd0e2d78d08867f))) (q (q (w 0x13ea1a2c61d1bb9 0x9c17084630686 0xc2a1a1c8b90a66 0x6bc3f6430b830e) (w 0x4fc3f14347905e 0x1f415382a88697 0x32e4658812307f6 0x190410c89370472)) (q (w 0x1c4426c8016869b 0x1644653868502c6 0x1121a8cc170e0e 0x4721acc2ab0d1a) (w 0xfc419a835900ba 0xaac34681a70432 0x161412280168557 0x2fba122c6410e12)))) (q (q (q (w 0x1a1424a43358d3e 0x91a1acc69f046e 0x9121adc227042a 0x67c38486410922) (w 0x1ec09d8060848b 0x1ca2030c45b0436 0x9c06f834f072e 0xd8e0f080df817e)) (q (w 0xf6c463803d0e91 0xf64a18573063a 0xc763a28cfb0e39 0x80451f80f114cd) (w 0xcd4153825e86db 0x1a7c2cb8a6112ca 0x97e3838c170c82 0x99a19ac22f1319))) (q (q (w 0x6bc3ec436f8942 0xbb44e64371970a 0x1b9c4be816e86e7 0xdd617089a282df) (w 0x9d636682750d91 0x1d3a1bcc38316e1 0xe2450342f985f2 0xc6a1cbc3c9078a)) (q (w 0x255203fc36500fe 0x283400b431b8712 0xe963208707182e 0xd3e45c834f0a65) (w 0x24ec4e9854f002d 0x7a1d4c6a11406 0x1ec040818502b6 0x7dc6718561011e))))) (q (q (q (q (w 0xeae28d8492803f 0xacc37f826f13fd 0x80432384d7014a 0x250451f80170786) (w 0x13c0a481f7003e 0x209440280d1018e 0x23f40d683531172 0x1a841d481c7111e)) (q (w 0xeaa027c3ab028e 0x17921a9c183038e 0x1d9c3fc43b38a56 0x7c412443b5911e) (w 0x175413e82408793 0x302c17a826703d6 0x193c379835701f2 0x145c2f7851b08b6))) (q (q (w 0x25044f081010402 0x1a6416b84eb0d42 0x1d7207cc3c30b86 0x250451f83c30402) (w 0x193422b85170202 0x208213ec4eb0d42 0xed43eb42f5835a 0x70406f88b8876b)) (q (w 0x1fea06fc7d90a66 0x28fa1e7c0c7038e 0x8dc4ff43d59682 0xb163208ba5058a) (w 0x1c441efc897002d 0x31c51182230d1a 0x13c0ef43e784f6 0x3254544828a809f)))) (q (q (q (w 0x146c27084930ece 0x9ac32f82af0c8e 0x312478c862703d6 0x1c240cf81830752) (w 0x96e3508bd504b6 0x29c4186404f809e 0x9ae5ea81e7074e 0x7bc135835303bd)) (q (w 0x13e350804f1e32 0x2e92135c51b00ad 0x1b7407c82150bc2 0x180445386e70b86) (w 0x91413588851142 0x162445040f9809e 0x37c3b383cf038e 0x9142ef827d0642))) (q (q (w 0xea459282690a36 0x2984133823d163e 0x3e41ac86410d42 0x99c11e8b2d009e) (w 0x1a8407c835914c2 0xdba07cc04f0c82 0x1b9c2e18757042a 0x2c740d68c9a84d7)) (q (w 0x1a741358c350a36 0x9f612286a109d6 0xf9c61981c11659 0xd645308267030e) (w 0x1a741358c3504fa 0x13c320824501f2 0x285a027c4eb0d42 0x71c0ef40f981f6)))))) (q (q (q (q (q (w 0x146c0c1825b0926 0x326c0e3803e84b7 0x86437385ef186a 0x1a8412d8641048a) (w 0x145a01fc04f0a36 0x1a742758b39132e 0x26407f831484b7 0x954095825b026e)) (q (w 0xfc465869d05d6 0xfe28c86a1009e 0xfa027c3970635 0xfa07fc3a90d1e) (w 0x146c3ef41378c0a 0x2282145c13704b7 0x4dc46f888b009e 0x12c4315404f807e))) (q (q (w 0x97409b8801075a 0x8ac027870917aa 0x3fc14581470ece 0x13d2027c03f0d42) (w 0x2ebc5cf86bd0aa2 0x5343138ad918d2 0x380434c85c312fa 0xfc27588b507e6)) (q (w 0x1f7c3b388011572 0xfc027851b026e 0x4dc46c404f81fe 0xdba027c04f01ff) (w 0x316c00b85c30bd6 0x6844b081730146 0x1a7427586a10a2e 0x1a741b282c6829b)))) (q (q (q (w 0x145c18b814c82e7 0x5cc04c8cc90276 0x29ec27586a1157a 0x7243df414d818e) (w 0x704400814d02e7 0x1f7c45a88a105ea 0xfc09b804f0a36 0x2f543ab8ab8826f)) (q (w 0xfc35088b5026e 0x2ae2027c0ff009e 0xfe027803f06a2 0x5c28d8a030fd9) (w 0x13e01f859f0b32 0x23f2019c0f50065 0x13c0a38a03068e 0x166400b85a30b22))) (q (q (w 0x1f62027c03f0b3e 0x16442d1851b00ae 0x51c02b40f5807e 0x15c1b888a480af) (w 0x164437280f5028e 0x2e202bc03f0b46 0x23e047804d0542 0x1f3c0d987ab09ba)) (q (w 0x3d6384819f04f2 0x3d40d4851b0f99 0x167c2d18599002e 0x91401f85a3137e) (w 0x16440c140f580ae 0x67c04740ff807e 0x1fc43d784dd0e12 0x3d43b381c5035e))))) (q (q (q (q (w 0x168c02b824501fe 0xfc2cf8599002e 0xddc249404f809e 0x168c13e8f18811f) (w 0x167c2cc8017056a 0x13e02780f5807e 0x4de12d80ff8c0a 0x53655c80a71169)) (q (w 0xfc2cf8599002e 0x167c1198c488343 0x3362119c709007e 0x7ac02f425b8432) (w 0x192415788011512 0x8cc2488f190ece 0x280c384819f048a 0xfc2cf8599002e))) (q (q (w 0x68402b813701fe 0x166400b814d01ea 0x3fc46c803f0b3e 0x88201fc03f0b22) (w 0xccc05d40578e1e 0x624103405f99c6 0x3d626b80168177 0x17e0fb8ce300be)) (q (w 0x184430683e90bf5 0x4de09e87ce81ff 0x188c0a6c2f717a5 0x3b7a0d0cdfb0d26) (w 0x16e41e68955008e 0x268c6a780c883d7 0x4c60988136840f 0x4de31185c30299)))) (q (q (q (w 0x37dc13382f10671 0x202407887e6829b 0xee2d0803a8443 0x5a119c07b0131) (w 0x26e04d87071752 0x56c0c787f70339 0xb5c04c419d826a 0x109c5288958848b)) (q (w 0xb0a12ec68702d6 0x2260cb80890102 0x56c0c780f30309 0x1a9466440f381d2) (w 0x4f40b68888832f 0x9f60d3824307de 0x532145c1a71c5d 0x90c09e816d0316))) (q (q (w 0x2620a6c1a70d52 0x154400b40f381e6 0x37cc01a42438ac2 0xe0c1c8874e806b) (w 0x2e40578ace8543 0x38341428287009a 0x137c556842907de 0x1c2413c404d8e26)) (q (w 0x2e61bc802a815f 0x236213cc9ff1a8d 0x146447f42878a32 0x2494618849c855f) (w 0x39ea15ac5790af6 0x17ba161c10f05c2 0x3092163c5c30432 0x386c022431590f2)))))))) (q (q (q (q (q (q (q (w 0x11635381a70432 0x9760cf82d704b9 0xc5e3898f370969 0xc6e0d382190481) (w 0x24dc13f868516d1 0x31c04d427f8bde 0xa141de409b8ab2 0x28942c787410d82)) (q (w 0x100c5d4832e850b 0x1b2a197c7070d46 0xcce35689f31462 0x3a7a19cc2191d25) (w 0x2cfa1a3c9c9097e 0xeb4496435189f2 0x13bc0c78501030a 0x67c057418582b6))) (q (q (w 0xd4e03e8152815f 0x1a642228cbf1355 0x7e423c8c5a86b3 0xd662e1869906b2) (w 0x6c21b2c23904c5 0x1a9c10c833b060e 0x39401941b18472 0x4a43e383528067)) (q (w 0x1422072c0f10472 0xc1e224834717c2 0x1f219dc5631be9 0x58c65343538246) (w 0xcba0b1c59309a6 0x85c3d8432f8b2e 0xde21b7c7c70132 0x21f421843718a7e)))) (q (q (q (w 0xb840878d6904e6 0x2621cbc5710b8a 0x171421843a98272 0x27f21d6c5410b5e) (w 0xcc62b8833110d6 0x18c038805f0f71 0x8ce0408232877b 0x26ca1e7c1411179)) (q (w 0xf9e2fa864713f6 0xb8417f89a113b5 0x30e061806a87d7 0x1d0c129820d1435) (w 0x40c3ac80110732 0xc7c00383610216 0x35841ea401184e2 0xe0c15182a10217))) (q (q (w 0x9c40dd80110d5a 0xb8424d83011096 0x1d3a106c31f000e 0x42e18f80070216) (w 0x25040ab8b410e6d 0xff41eb83670ada 0x41c18f80070d6a 0x34c06c89db004e)) (q (w 0x13a20abc2e105fe 0x1cec0e786711842 0x4f411241cf83ca 0xebc4ac82ce844b) (w 0x281a129caa3073e 0x27b405c427182ae 0x231c58485af038e 0xa543a4803d03fe))))) (q (q (q (q (w 0x352419380db01a6 0x2e6170806b021e 0x203a167c349121d 0xac4e340918122) (w 0xb841bc8d090e9e 0x330c08181ea8057 0x126c1c8810a8207 0x8943f841eb99a2)) (q (w 0x20a2112c8090ff2 0xbe2180c893029a 0x87447842f984ca 0xbc40c582b68693) (w 0x69c1f783370842 0x1fe40db87b68317 0x20240db87c4856f 0x224c5d3889085e3))) (q (q (w 0x8a611482fe86c3 0x11921b3c1970131 0x73624381cd099e 0x1e0c3cc43998e72) (w 0x7764f281dd0916 0x212c47e838111e9 0xb840db8011038a 0x26340eb849b19a2)) (q (w 0x6ec47087ac873f 0xebe3e187c90f5e 0x25642a780f51325 0x1c3c34a8bd9158a) (w 0x2094106882687ab 0xe0438782b107aa 0x8361bd819f081a 0x90c010818f0131)))) (q (q (q (w 0x2ef40308011101e 0x23f4478882f0376 0x75c1cf83af041a 0x33444c6849b06f6) (w 0x462068cc705c2 0x2bc420982150ec9 0x1c3c15883d504a6 0x3c7c11b4061833e)) (q (w 0x1a942b183b11d02 0x1c3c03088230fe2 0x1844ec418f8d2a 0x8360e287b714be) (w 0x23ca129c1f70481 0xfc44d40fd81fa 0x1a345c442b1911a 0x7cc120803106ee))) (q (q (w 0xc610c819f034e 0xe7e4ef83b907bd 0xec6488803f11d5 0x23dc25b81c71151) (w 0xee662488eb0a32 0x44106c20d111d 0x201447088248023 0x331c0c783af038a)) (q (w 0x1fe43118b30831f 0x3640c78b1f1b3a 0x461dc870f0022 0x170c3fd82370341) (w 0x229461a81bb0dba 0x461dc86a50022 0xa3447a8563026d 0x2d3438281c7016e)))))) (q (q (q (q (q (w 0xb841e689f10936 0x63e003820d0d2a 0x4da0d0c1491985 0x1fe42e18563046e) (w 0x6e40c781a1163e 0x1a9430086950022 0x29c00b40118772 0x90c1338093014f)) (q (w 0x20bc4078093846e 0x6ec36e85c3047a 0x23f444c8b25198e 0x461dc86a50022) (w 0xbcc1bb8b9f15b1 0x1ae42e186230702 0x1a543528589186a 0x170c5e58136831f))) (q (q (w 0x31ec0e388f5100a 0x21d434a818f0372 0x4410c80310086 0x228a008c3b90c02) (w 0x208c40181a111c2 0x10e66381bb131a 0x190c133824f13d5 0x1a9c1638bcb0612)) (q (w 0x75c2208043111a 0x188c1c0823d15b2 0x23c447486950b86 0xee4300801111ce) (w 0x10e28c81d28023 0x23c2029c0531131 0x4600880430a32 0x4de58d80370701)))) (q (q (q (w 0x329c38184bb1b31 0xfc35b870111d2 0x13c4784137826e 0x13e30081371236) (w 0x4de48d803f11e1 0x2b62027c04f0761 0x188c455823706a2 0xfa435285c30d26)) (q (w 0x17ec47689131206 0x44308860d1216 0x1c62008c601009e 0x30c44c804f8432) (w 0x2420c7c503059e 0x38c445783c305b6 0x1ac6668d4901b2 0x20ba0d0c503059e))) (q (q (w 0x117463a805d0672 0xb1c06e86370c86 0x8f40d088990d4e 0x140c167818f11fa) (w 0x3760b5842680bb 0x44016805d1649 0xb1c088889880bb 0x1a7c3208b250b86)) (q (w 0x17428182cf1236 0x463028011005a 0x29a02ec06d13c5 0x137c2ac80e11896) (w 0x34c2d981ce81c3 0x33444ed89f301b6 0x63e66a82e10d5a 0x1dcc295846b1601))))) (q (q (q (q (w 0xc06981ea8343 0x96401786710342 0x1e6c0c783830542 0xa8c66a82e10592) (w 0x128c375418f8d5a 0x224c300818e839f 0x2620e9c90b11ee 0x15a466481eb833a)) (q (w 0x1a94275853d05ae 0x240c5c8880b1056 0x63c476805516de 0x74c3008cc70e16) (w 0x170c11e8092831f 0x28dc049c6a50dba 0x1c2c40288e703a6 0x44663818f104a))) (q (q (w 0xe4430f89e6831f 0x1e745f986ea841b 0x20640498b1e849f 0xed4447888d035e) (w 0x63e00881d3031e 0x23ac40483011151 0x1fec04988a683a7 0xdba179c0311036)) (q (w 0x208c47481a705ae 0x180417988031146 0xc7c0e381af03a6 0x180406441d399fe) (w 0x4f419c826905e7 0x30dc4f988250916 0xa4c1e983d1078e 0x239c01888a50712)))) (q (q (q (w 0x63c0e988bb11ee 0x7aa09ec0110d5a 0x3e40fc803b032e 0x1b742e186990486) (w 0x181409e40f989d6 0x146412588a2827b 0x4f40088175031f 0x199429b8316832f)) (q (w 0x146444641d38e26 0x65e09e8007032e 0xbca0c7c18f0279 0x30dc24581410bb6) (w 0x7ae1c489f30d5a 0x8f416b80950671 0x11ac2928a08812b 0x22b43aa87850a8e))) (q (q (w 0x6e41e3809511d2 0x22dc47588230526 0x5040d6848b0a32 0x63c1c48c3713e6) (w 0x1ab40cb831f0bf6 0x25609e85ad0022 0x25209ec7130d0d 0x19c0e640958c0a)) (q (w 0x7fc2bf87510e72 0x28fc02e83950e42 0x23e406d80d3147a 0x33540878d490546) (w 0x1ab4061870b00d6 0x154404480f2831f 0x854575823b00be 0x4041a385f10436))))))) (q (q (q (q (q (q (w 0x17431b87b70786 0x34ec0cf81c5124a 0x223c44288190ae2 0x440c78893076a) (w 0x1c04a85030dca 0x4242c0805c81e7 0xe541cc8750831f 0x27da0cbccd50d5a)) (q (w 0x1545b38713033e 0x7fc2bf8067032e 0x28fc02e83c30e92 0xa8c06d80d3147a) (w 0x1c2c035810f1a92 0x16b40c786ad0d8a 0x2be4077892480cf 0x34e2ed8265093a))) (q (q (w 0x134c26c8479002d 0x15640e9825d09be 0x1b1406880d90ff2 0x3282077c19f0e26) (w 0xe4c15b89f30a7a 0x8f458f417182e2 0x2a245d48ca1006a 0x15a40b887f90ab2)) (q (w 0x3bc069828d1862 0x225444288190e26 0x63c07980671126 0xd604a8011000e) (w 0x19e3068d3b11f1 0x3be6a58433031d 0x1fc2079cf450129 0x9040eb8e6314b2)))) (q (q (q (w 0x69c02682f10432 0x136389819f0516 0x279c2a2860101cd 0xad444e839313e6) (w 0x176c18f805504ca 0xce411e8c3482e3 0x7dc613418f8202 0x18c03887b909be)) (q (w 0x1fec3e3818f029e 0x34c618857f02e2 0x206c4548055063e 0xde2038c0ef009a) (w 0x2be2069c9e51462 0x9d20a7c49d16ba 0x34c0a783910576 0x53e35685790afe))) (q (q (w 0x18dc1e181010461 0x1a9c603892500ba 0x113c082804a80bb 0xa6c241846d17ba) (w 0x190c57c8017052a 0x30d2025c0db0c6e 0xa141de804b058e 0x15a42bc857f029e)) (q (w 0x34406c87fb00ba 0x227440d86a700e2 0x13402a88a914c6 0xd418f80f30b5a) (w 0x25407780110d8a 0x9940f540358c0a 0x23d416b8e208097 0x86413488ad1d26))))) (q (q (q (q (w 0x1e0c47b88251ace 0x103402a8293038e 0x30dc1c489f30916 0x1766668b770d5a) (w 0x174038cca91175 0xcca025c0ef0096 0x5243378a3d1a6e 0x7ac3c18d6713da)) (q (w 0x15414981b9078e 0xe244f9848b081a 0x16b43dd86ad186e 0x25401a86050096) (w 0xfc41840358022 0xfc451404b9046 0xc4479405d9162 0x24c58d40958c5e))) (q (q (w 0xfc486803f1022 0x254158870b01fa 0x3f401f82af00ba 0xd41d880110c0a) (w 0x239c01f88fe81df 0x23ca082c1c701e7 0xec4082825f0a32 0x4140d6804a820b)) (q (w 0x3be01a80ef0c0a 0x2e444d80370635 0x41648b88d31222 0x37616d80dd0851) (w 0x352438583c31022 0x23fc389804d1136 0x2444458819f020a 0x9fc12d414f8d8a)))) (q (q (q (w 0x63e7a280ee82e3 0x13425a82bf1125 0x22a46eb819f07ee 0x63c12f85970e0e) (w 0xd400886c5029e 0x2e4412404d81de 0x1c24155801d1032 0x206c418882b103a)) (q (w 0xd4008804d1052 0x5aa026c0ef0a06 0xf0c06e40b985b6 0x1c4c145889b1a92) (w 0x20440cf810511fe 0x37636289111162 0x41616681af11ed 0x171428783db03fd))) (q (q (w 0x15a41708d49176a 0xa2c2ac897f1126 0x230c45488090596 0x6bc0828109031a) (w 0x13401a81a301ba 0x31c20a7c01101de 0x143c00b844b0906 0x22745fb85690b26)) (q (w 0x53c60b801d1156 0x3740d781050e0e 0x68c2bd810900da 0x3bc01a8011009a) (w 0x165c04d8808809b 0x1b648888290372 0x70c10082530f95 0xc7c0878a3f06ae)))))) (q (q (q (q (q (w 0x13420680ef006a 0x416119828281bb 0x1f1c08281c30f95 0x6e440880dd1136) (w 0x63c0368831006e 0x21ba06ec035009a 0x1a7c6a481110786 0x5fc06241118c82)) (q (w 0x17bc3c586850a46 0x44440c8219058e 0x1904383825f182e 0x63c03680dd0d3e) (w 0x3bc02680350d8a 0x181402681ad0022 0x5c09a87268023 0x1ec04087410132))) (q (q (w 0x2e120800b083a 0x35f201ac38302ad 0x6444c404d85c2 0x1b64a288ae8033) (w 0x1ee1c885bb0451 0x47a008c5fd0021 0x460e8d610da6 0x1cfc3a281e50006)) (q (w 0x1ab415182a10e66 0xe0466887ed04ca 0x1f9c3f4898d03ae 0xb843f0803f0fde) (w 0x1804001c0110fae 0x1f843ec80311936 0x1fb2040c0110fce 0x3354062c1d70702)))) (q (q (q (w 0x20464d8011131a 0x1f9c3ec80310fae 0x443f0803f0fde 0xb7c098896a8103) (w 0xa4c08b82ff07a6 0xfc3f7800f0712 0x26427989ea81bb 0xbdc0f8830904ce)) (q (w 0x3743f683810d26 0x18040018219011e 0x20464d85c3046e 0x443f387e10d4a) (w 0x176c06287e48007 0xe140088bc3060a 0x1fbc3f380810006 0xe00887e1007e))) (q (q (w 0x8dc5d7854f167d 0x1a9436e85c30c46 0x3040d040818d2a 0x1d3c12c802f0ce2) (w 0x1e6c11e826706ba 0xc3f482a30592 0x8dc01887d705c2 0x1fb435686a50b86)) (q (w 0xfc3f787e70102 0x326c30080110fc2 0x1fb2047c0110fb2 0x23c64d808119aa) (w 0x1f9c3ec80310fae 0x443f0803f0fde 0xdec0a58b9c811f 0x2cdc68380930042))))) (q (q (q (q (w 0x1f340b483eb10ea 0x2fc0e080470402 0x1a543f383cd13e2 0x1fbc3f181b50f9e) (w 0x1f8428c87e9007e 0x44047800301a2 0xce41cf89a48043 0x1f5c10c813110ea)) (q (w 0x1f8c0da87cf0042 0x443f087e70a32 0xe047800301a2 0x861c280ab1931) (w 0x2ae3e781310671 0xf441e380ad186d 0x1ab41c489f30526 0x180400780030fda))) (q (q (w 0x1f8401f87ef011e 0x10c3f640038022 0xf4c0da82930fc6 0x9a401087d70156) (w 0xfc3f7808f0006 0x443f3800f0fc2 0x11473f89368007 0x8641a082a91962)) (q (w 0x1f640cf87d712de 0x14140e78464808b 0x943388c1d0a0e 0x1401780010052) (w 0xb844c682650e9e 0xb243a18cfb0f36 0x1192002c6ad0546 0x185425180290046)))) (q (q (q (w 0x1bc375874f0226 0x8e35682a307fa 0x1f341bd854513e5 0x1c4c0cf82db084e) (w 0x29d457c8c810786 0x15fc2b8863f0fc6 0xb243cd80050046 0x1ab464d86010546)) (q (w 0x20dc3f687e9001e 0x1f9c28180450fb2 0x34f2002c0030022 0x1c24688865f1a5e) (w 0x67c41b864103fa 0x443f385030fb2 0x335400240238006 0x1f9c02280230fde))) (q (q (w 0xc41b87ed0a06 0x4cc12240058022 0x83419c87e50272 0x122c3e782f304d2) (w 0x2bec0a087d7078e 0x5d414989f313ce 0x1fb41c487e7001e 0xc0028011106e)) (q (w 0x1f3c12f87e28047 0x1f9c3f48b1701be 0x1420688370fda 0x4401187ef0006) (w 0x86408b8170804b 0x1c0a017c6410d3e 0x1f946ed82c50b4a 0x943e781e104d2))))))))) (q (q (q (q (q (q (q (q (w 0xbc3eb8b170a66 0x1401187ef0d3e 0xc28188370fda 0xc92001c0110fce) (w 0xb841eb876b051e 0x1ab451089dc800b 0xe2fe80028023 0x134c49e83e702dd)) (q (w 0xa011c7070e06 0xd2447340038c0a 0xf3412689f0804b 0x242401f88e8805f) (w 0x2284018888a808b 0x1be00188dc8063 0x23843df81b71865 0x2046638b1d00c2))) (q (q (w 0xc45088e30062 0xc14381c700de 0x1be01f88e480c3 0x235a030c0610006) (w 0xb3a030c0610006 0x1842818015802a 0x8943fd40618006 0x23e0eb83808103)) (q (w 0x2ae41d898d11b6 0x2ac06c88e11001 0x87446c81071042 0x237401f88e51142) (w 0x40a055c00300c2 0xc7c00382e1099a 0xfc46f88e50156 0x222a030c00300c2)))) (q (q (q (w 0x186001806100e6 0x22840e38003050d 0xc471800300c2 0x28e200ac003002a) (w 0x1860878a3f066a 0x542ef84b71141 0x92055c1c70006 0x14640c14025805a)) (q (w 0x2b600a80ab0bbe 0xe7420c802d07c5 0x5405585f9015a 0x5400188e2802b) (w 0x2ae0d3836e802b 0x2aec08580090eed 0x17242e5884b0ce2 0xa8412c877f0c0e))) (q (q (w 0xb844c68cd10546 0x2004410827d1116 0x235c46e88df1142 0x176c13286ad0ece) (w 0x200a004c003002a 0x6743c940818102 0x90c00b80890b36 0x7143df801f177a)) (q (w 0x2004410810b0082 0x235c46e88df1142 0xa8c01a8cd50ece 0x2406880db0d5a) (w 0x222a004c003002a 0x235c4508821029a 0xc00480810083 0x260d780150ece))))) (q (q (q (q (w 0x317a040c265010d 0x1222043c5710c2a 0x20404380cb06e2 0x27bc69d892504da) (w 0x19c0d780c30ae2 0x1ab42d680091952 0x235a004c1c7002a 0xfc401408980de)) (q (w 0xc04440ad9022 0x267a38009017f 0x57404e817d0331 0x3a407d80990276) (w 0x17c11d800a813b 0x108404e8741003e 0x2782005c19f084e 0x2be44928b4d0766))) (q (q (w 0x7143df800b0786 0x33444c6837b03ae 0x2004410804d04b2 0x1d9c46b88df1142) (w 0x24cc356831f000e 0xd466a82e1052e 0x2c03780fc8017 0x20040d780408017)) (q (w 0x54004800b0ece 0x27ca005c1c70006 0x1c7423682a10a7e 0xe5c04080db17ba) (w 0x6bc2e2892504da 0x19c4f78571038e 0x1ab41018ca917b6 0x1c743b1401f8b5a)))) (q (q (q (w 0x184412b887907ca 0xa7c2d7802a8083 0xaf46a483030082 0x82410582e104e6) (w 0x1b8a020c10f147e 0x43c51f80410bc6 0x15044eb4041803e 0x16bc1d6850e80bf)) (q (w 0x1d4410406f90fa 0x8a41bd80759142 0x30649f8272813b 0x27647280e70139) (w 0x27203ac07511c9 0x19bc2a0853f123e 0x1d41bd82ff149e 0x27600f807b0bf2))) (q (q (w 0xbec58484530b55 0x1d41bd84750d9a 0x30e0668d0080eb 0x1bc06185f900e9) (w 0x7c04e80db0292 0x2c00180151166 0x5b46f9406f8012 0x2ac2108211101a)) (q (w 0x14f41bd86a30316 0x20ac4058b4f034e 0x2dbc5b38895122e 0x1d9c362806f00aa) (w 0x240058041003e 0x260e381af002a 0x2e46b803111b9 0xc6473820f1145)))))) (q (q (q (q (q (w 0xc020c1fb11b1 0x67c5e3406f8012 0x228401c888a80eb 0x1ac055c8d9013b) (w 0x1d405c813c8187 0x228441088010e26 0x35241e188d911ba 0x2ac06180d90d8a)) (q (w 0x1bc00480150006 0xf5c139831480eb 0x43c15e8d1d19aa 0x1ab417083031a92) (w 0x30e04e86ba8173 0xb0c66840b98172 0x119c06940c580f6 0x1d843c283e50a8e))) (q (q (w 0xcb40628b0f17ba 0x28fc10582090056 0x43c15e870b04e6 0x30c17083031a92) (w 0xc03780750172 0xc46f8009002a 0xc663800a8057 0x7ec35d400b8056)) (q (w 0x2fc00480030016 0x1c8422986ea8017 0x1d543a986150f46 0x2e441af80c113da) (w 0x10cc27383d907c2 0x352c37e85810cde 0x169a03ac1090d5a 0x1aa024c1090092)))) (q (q (q (w 0x1da035c303179e 0x28e40c981ab0b8a 0x19a427b8c8e80ef 0x1340cf89ed096a) (w 0x228447287131002 0xf0c18182e111be 0x1dc2ef81831a92 0x9cc1ed804900d6)) (q (w 0xc0c6a4829d176a 0x68c03a80ab05c2 0xc015800b0212 0x1152005c009002a) (w 0x139451e8509021a 0x151c015c46b0af2 0x236c0f883a88093 0x9a410681050672))) (q (q (w 0x1f1c0e18d670f7e 0x200444582930f06 0x15446e88b31042 0x122c66681ad081a) (w 0x1361c489f313ce 0x1d543b787850091 0x154026808b00f6 0x279c2458141081a)) (q (w 0x1260dc838913e6 0x2044404825f0fe1 0x239412f8820809b 0x12446c81ad11ba) (w 0xc00a80090016 0xccc0a48a3c8093 0x103402a80d91166 0x32202ac38902ca))))) (q (q (q (q (w 0x6f4045807b0bf2 0xe244f989e70916 0x165c04d405580aa 0x2394410880100d7) (w 0x222a03ac0d9035a 0x23944108801065e 0x1d445c81ad0372 0x1242ef80550306)) (q (w 0x5400580090006 0xc0fd400980de 0x1263f582a08017 0x15617c822f03b1) (w 0xd613880350091 0x1ab466d80551319 0xb842668cd50b72 0x236c07c8ab88093))) (q (q (w 0x235c41088a10c06 0x23640e387671002 0x335401a804880ab 0x6bc02a40358b72) (w 0x54001800b11b2 0xe241e7400b8012 0xcca024c06500f6 0x5243378a3d0c2e)) (q (w 0x12404e4055840e 0x12645988df00c2 0x5040ee848b00a9 0x1ab41c489f3186e) (w 0x8ac09e405581b2 0x200402a88a10072 0x237c2d6804901b2 0x54004800b1166)))) (q (q (q (w 0x12600188210006 0x12433c84990155 0x12600580030b5a 0x93c065876d0055) (w 0x15c400f808704da 0x20435689ef1a76 0x71c01a81af124a 0x1c446c89ef0ae2)) (q (w 0xc005804900ce 0x2200ac009002a 0x8c55b401f8c06 0xc472801f11b6) (w 0x5400585030012 0xc3ef800b1e8a 0x2609f851f0007 0x146c001400b8006))) (q (q (w 0x7a2005c00b002b 0x6c401b812300fa 0xc11c8219069a 0x1c1c0b183a4803f) (w 0x208c09481b08057 0x146c001888d036a 0x99a01ac00b0006 0x56c10a81610512)) (q (w 0x1a6404c811d09de 0x2872024c5c305ae 0x10e413389ff09de 0x36644be8237047a) (w 0x1a6400f889b0d3e 0x175202ac5c305ae 0x3c40a985f1046a 0x18dc04283070c36))))))) (q (q (q (q (q (q (w 0x34ec3db89e70ff2 0x39540e4838919fe 0x6d402788190032 0x170c02a86e50ae2) (w 0x16b4001869905ae 0x13e01a800b0a06 0x2c7a02ac01f163e 0x13c02a857106ca)) (q (w 0xd601a800b0006 0xc0a380d50685 0x376c162404f91f6 0x3664381823d0976) (w 0x246c41780558d3e 0x23ec28185c7009e 0xb40058321006a 0xd8c0274061881a))) (q (q (w 0x51c29980d51172 0x2c94027c00b0006 0x177c016832100c2 0x23ca030c035081a) (w 0xf2c025809300aa 0x51c0e080ad069e 0xd400580610006 0xb8404782fc80cb)) (q (w 0x6c22c89bc80df 0x38442b287410436 0x3c42b188f30092 0xdec1c380ad0a36) (w 0xd400182d100de 0x4dc17b82d70d32 0x6e2e1806100ca 0x112024c1b50015)))) (q (q (q (w 0x124025801b0c02 0xbfa00dc0610112 0xc0a382fd03c6 0x1f04078833a808b) (w 0x23c45dc80030122 0xa6437881c90a36 0x1141be802f051a 0x844e2804701fe)) (q (w 0x2c00189410382 0xf3437282e10bbe 0x3c149801b006a 0xf342ef8003028e) (w 0xf3426080350036 0x6e01a800b0036 0x62428d81550005 0x86001801b00ba))) (q (q (w 0x624042819b0491 0x8fc0808734805f 0x624042819b02a6 0x6fc3e440358006) (w 0xbfc0eb80d1006a 0xd600582e105fa 0x266c2118b050b99 0xd41bd8b9918a6)) (q (w 0x22bc0c4891b063e 0x2bc04840358006 0xc48d88af006a 0x8401685030036) (w 0x1cac3a288d0806b 0xb8408d8044808f 0x51c41a83ba808b 0xbfc17e80270006))))) (q (q (q (q (w 0x15041bc404985c2 0x1242b98d4307ca 0x1144a08a3f052a 0x2d9c01380470ec6) (w 0x51c00782fd05fe 0x2c06a82e10006 0x206c02a8c34804f 0x51c007803d008f)) (q (w 0x22c400585030006 0x6c2ef80211142 0x250c21f8a3e807b 0xf400080470232) (w 0xe4428188ab1162 0x8401680270706 0x601a85df0036 0xf0c01b833f0645))) (q (q (w 0x67c21584210e12 0xb4013837b05c2 0xd42ef801b0042 0x600180010312) (w 0x4458834d1109 0x2c7a010c0030036 0x140c00f889b03fa 0x17200fc0010042)) (q (w 0x400f82b1012a 0x185402f40018036 0x13440348d4d08ca 0xc0a3800f0396) (w 0x1d4c39c87550932 0xff466a8b9113de 0xc7445080290ae2 0x3544f780490542)))) (q (q (q (w 0xc0a3800f115e 0x2e441708835005a 0x108200fc00b0ae2 0xf0c010c37b033e) (w 0x15c406a89250092 0x1302013c0030312 0x1241bd819f1686 0xc00581890ae2)) (q (w 0x177c00d8001003e 0x75c1ee82808053 0x51c007802f0982 0x2e4417088350006) (w 0x6fc3e4800b0ae2 0x7c01380290016 0x177c00580010036 0x227c0d8401f805a))) (q (q (w 0x22140018c3505ae 0x2492014c01f0036 0x42b884210786 0x51c00d896f0016) (w 0xa4001801f033e 0xacc20b8664805f 0x17c46a984bf0966 0x2a241ad8645042a)) (q (w 0x25bc28187f9005e 0xc0a3801b003e 0xaa2017c029033e 0x67c01781b106a6) (w 0x51c00d801f12de 0x467f80290006 0xb400f80530016 0xa628d88a2803f)))))) (q (q (q (q (q (w 0xbe00f801b0006 0x35ac32189991415 0x1a340c2853d0486 0x56c06786830cf6) (w 0x494277851b1046 0x4041807d010a 0xc078819f003e 0xd41b68246806b)) (q (w 0xbc0cf80030312 0xd428d8802806b 0x7c000800b1266 0x1ab40058cfd0006) (w 0x146c47840018002 0x24201ac00300ae 0x7c00180350a36 0x208a01ac02f0002))) (q (q (w 0xc47880bb0352 0xbc01a80150016 0x7ca000c01f0002 0x86400181b102a2) (w 0x7c0008029111a 0xc28d80030036 0x402788a88003 0x1dc402f83448037)) (q (w 0x36dc2b7856b0eaa 0xe241a78049078a 0x3c61183431c0e 0x3541708003028e) (w 0xc8400d800103be 0x2334076401f805a 0xc84170801b003e 0xb40008c49005a)))) (q (q (q (w 0x202200dc0030012 0x243c48880d5015e 0xb42fe80010006 0x23940578800803f) (w 0x312400180d5003e 0x2400d802d0002 0x17f404440098006 0x2600080090762)) (q (w 0x20a200dc00103bd 0x70440480e5036a 0x400188930016 0x3940da8820803f) (w 0x70409785fd192a 0x6c00f80010006 0x147c09f401b8012 0x6e001801b0053))) (q (q (w 0x260048001025d 0x94403e83c90131 0x3c641b5819f05aa 0x6c0c480010012) (w 0x333c09740098006 0x2c004800103be 0x6e01680011892 0x2c0008027025d)) (q (w 0x4624801b0012 0x7c4544009805a 0x2e004831f0002 0x70441080e51001) (w 0xc2fe88a1036a 0xc004800b0052 0xcc0fa87c48017 0x192c4048217037e))))) (q (q (q (q (w 0x8e4000812901ca 0x6cc3e2401b8006 0x7e0018001010a 0x924091812d061d) (w 0x6a4110801f02a6 0x3c640cf801b1052 0xc11c8001028e 0xcc0fa87be8037)) (q (w 0x192c4008217037e 0xc11c812901ca 0x208404283c0803f 0xc00d85fd003e) (w 0x9240f88e82804f 0x2004078802702a6 0x3c6400f88210352 0x400d85fd033e))) (q (q (w 0x147c09f80030472 0x2600180090016 0x24000866111d5 0xb44174001802a) (w 0x51c00282648013 0x2c400b40058006 0x9bc13c400b8e82 0x135c10f84bb097e)) (q (w 0x190438186e71b32 0x24245d38910802f 0x181400a88328037 0x5446b401f8002) (w 0x2d72013c0010c0a 0x2104224849f0022 0x2d8c44586a70bda 0x170c2ff80151266)))) (q (q (q (w 0x18dc4f785711572 0x7c47180271a76 0xd62008c0010c0a 0x35ac24f853d0016) (w 0x22840648b5d06f6 0x5d41ba80050092 0x17fc00a800f1116 0x9b44f78d3b1572)) (q (w 0x208407886ad0ae2 0x9c67f88010022 0x51c301801f11c6 0x1600180010c0a) (w 0x1a9c09483470bd9 0xf0c0088821000a 0x15c469d89250c6e 0x9c2d680150dca))) (q (q (w 0x170c302801f11c6 0x1600080031572 0x5c4458045147d 0x7040e488010f7e) (w 0x1b9c45082010712 0x2ae400288e503fa 0x7c4718027002a 0x445a80010c0a)) (q (w 0x600180150052 0xe00083b718f9 0xb4419860503b5 0x16000851b05ba) (w 0x316c133800106e5 0x1d5c36e823704ee 0x434d86a50b86 0x18144788c490017)))))))) (q (q (q (q (q (w 0x34624400f91c6 0x142ba40118032 0x9ac2778438802b 0x366434f869b05ae) (w 0xb3a00bc00112fa 0x140c47185fd02b2 0x143f6800f079a 0x23f40158c48803f)) (q (w 0x4400f891b002a 0x46000800f0a06 0x109a00ac4090131 0x42ac8a1f05ca) (w 0x22bc28180a0803f 0x3e000800f0022 0x437084ff0445 0x146405b81de8023))) (q (q (w 0x4437480030016 0xa4466586850d1a 0x434d81ef0c46 0x20cc001c00f000a) (w 0x17f41674005801e 0x3c00181ef0702 0x57a001c001000a 0xd9a002cab90002)) (q (w 0x4627584450076 0x160018005001d 0x3c41986050005 0x29ec0084003800a) (w 0x3e00583aa800b 0x3c00081db0fc1 0x84c18683be801f 0xc64008c2ed0002)))) (q (q (q (w 0x3dc1308a730626 0x7bc00186c50d36 0x1f62014c001004f 0x3c0018029199e) (w 0x9ec1d082668053 0xe345ae87cd051a 0x8f430d89e706fe 0x17f42bf87e7174e)) (q (w 0x1f7c57c838b124a 0xc0f786ad0d36 0x147c3ec8001079a 0x3c28180290696) (w 0x186c53885d48053 0x150c4f98d6b06f6 0x1f3a017c0010d36 0x402c839b0932))) (q (q (w 0x2f43e6802f0696 0x140c014805903ce 0x400181ef001e 0x3c28d838e801f) (w 0xbe00081d08053 0xce7618ccf0005 0xa4019851f0151 0xa600780d7001e)) (q (w 0xce000805901ad 0x4389827b003d 0x16542c680a6803f 0x3c0198028806b) (w 0x1441d18014801f 0x67c4e782410492 0x5600081ef0d36 0x272c53980110625))))) (q (q (q (q (w 0x402c80268023 0x106c67180f4804f 0xce30280888053 0xbc04c80790051) (w 0x3dc55e807f05a2 0x20040b98001018e 0x228447d88210382 0xcc472800100b2)) (q (w 0x9c302800f004e 0x23940118ab88053 0x16c30280330a06 0x9c00780330052) (w 0xfc02a84928047 0x1f843f188fb0f9e 0x8c00787ef007e 0x1f641168014804f))) (q (q (w 0x560008023004e 0x543f7802b0925 0x1f7a007c023001e 0x3e00786050046) (w 0x7bc0f380bd10e5 0x71c45040158002 0xc6200ac8d9002a 0x2f2011c2ef01d6)) (q (w 0x2c47b402783ce 0x2f44d88d6a8053 0x2e9c451861b03ce 0x79c05e8c0e8067) (w 0x51c00581c703be 0xa400085fd03de 0x71c01940298bfa 0x17f401488e711d6)))) (q (q (q (w 0x3c00a800303de 0x5c47940298002 0xa42fe83b10016 0x9a00ac00f002a) (w 0xcc40a140278002 0xa6087831f000e 0x25644f381e70041 0x1acc11e861b114a)) (q (w 0x23642fe88f7174e 0x12640338029104a 0x86000800303de 0x71c458801703bd) (w 0x34442740338042 0x18c1008a39064e 0x1a6c0cf82490482 0x40f3810f03de))) (q (q (w 0x3c00a8033006f 0x23fc00b81828067 0x5400780210066 0x12c03588f2802b) (w 0x5e05681ad0a32 0x99c1bf828d16b9 0x23ac5d3823d0c36 0x1a6c28c827b0742)) (q (w 0x8600081ef0006 0x84401800b1929 0xfa41c584ad0bfa 0x5c35683cd198a) (w 0x2e0dc800303f6 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,53),(1,1876092),(2,69823915659912826265509940),(3,1491011),(4,86869740806174),(5,69219304595115995323236377),(6,127008962437172),(7,15368380440),(8,5111734254693442132996398084685864),(9,12281454644),(10,125909114216488),(12,117659959001142),(13,9372008929124921688164),(14,9445881510652963987496),(15,1013416031782428829),(17,1098979475155214388),(18,139102583226464),(19,106113879220264),(20,38388006936217796338966553),(21,140203236565217),(22,2072663),(23,716158662482231443),(24,963823102587306024),(26,1040457423105286303),(27,8449478028319504269337),(28,123708011634760),(31,2089175),(32,6443155528),(33,139103321112649),(38,68007833304983519283626012),(44,12953264180),(45,123155570753623),(51,1008876143908839511),(53,140202833338525),(54,117660630089792),(57,12953509960),(65,84121834528808),(68,8456421448),(70,103365100068916),(75,1040432129505288244),(76,9798992004),(79,1013416028762390664),(80,1135024766794563636),(89,9076667382909312073768),(90,1040435979339817095),(112,77379775882546341391605905),(113,609140250887782074881512988724),(118,12885745728),(121,123153758814294),(123,10268876852),(131,572010482681241625),(138,9408879931157423513625),(139,860288144343277592),(149,968374534258720808),(151,15436529718),(161,2576175536713881281385732613005337),(162,869275001425002548),(172,8522967767039405907993),(179,4685972942113311342617),(192,138546787024920),(195,95118829191208),(200,391851654649405465),(202,12214255657),(207,12953460776),(210,38388006918205595376345110),(234,990910128676118580),(239,15436611648),(243,106115287646248),(244,828753601908244520),(246,90718635196456),(247,125905154768936),(254,1148544913942167745),(258,963856088674517017),(266,127005338427432),(267,100616522227752),(268,127005875298344),(273,846774597487591476),(275,11879702568),(286,127008962355240),(288,828759099600830504),(289,14832746653),(298,101717106917416),(304,101715093651496),(305,69822255308792517060386856),(307,12483674284),(310,563017030140936269),(317,10537312308),(323,14429192264),(338,77378373754336014173110312),(339,12483698728),(342,9002857885867223064628),(348,8523224521153279221800),(352,689131016531509288),(359,126458199507046),(360,87421443301508),(361,824242853374230568),(363,127008962027560),(364,77380329352404956512419880),(369,274854729018971232707811794950),(372,69520023849405603923410984),(373,12282388532),(374,12550823988),(377,4021732521776429514796),(378,86866250965017),(389,828757448319205416),(392,140200686059572),(405,684600474036781108),(414,1035914782559445017),(426,1031427681042202664),(429,1040432680737505320),(432,8707682948089889194038),(436,12819341489),(453,563017027993190445),(461,1013416031379775540),(464,9002853371271070253108),(467,106115557072948),(500,572024230267854903),(515,77077543819580861120192534),(517,1144019320927789214),(524,139103523487844),(585,15436283928),(588,69824827285535),(664,77380550654806286855954604),(683,106115557081140),(686,819741999438700567),(707,15302574166),(760,130857387475110),(794,9445868003702573760684),(811,1031425481684066356),(813,125357210992681),(828,572004985794191385),(845,16443547700),(846,2007092),(857,8522967767039607234585),(878,127008962699471),(939,127008962355252),(1005,828760199649271860),(1089,855785096552194183),(1110,563017030409134125),(1114,1867817),(1149,436896996973273119),(1170,69827377741886),(1179,130857387319462),(1188,86321931657268),(1195,7084261362870419718199),(1196,106115691282591),(1203,10268442696),(1226,103366442246196),(1235,833250047327371304),(1267,69827377856572),(1271,572025878663061551),(1273,69827377725500),(1295,106115556941876),(1300,9002839868169843277876),(1305,5111771392894879038907413972549684),(1307,125359358738505),(1308,391843405828882440),(1315,391851654649405462),(1316,572017630178107414),(1327,864791190523265049),(1347,79167588868105),(1351,4095641094161963606038),(1372,1884201),(1375,125357211066432),(1393,8523220017003157962804),(1404,69827377872958),(1405,572025877991792671),(1406,9297978754048064987190),(1407,123708011634740),(1421,17047519358),(1422,15302115358),(1423,15302311990),(1430,15302656096),(1454,4095636594410358423596),(1482,69825297129531),(1491,129757876101284),(1561,15302098972),(1562,15302393920),(1572,16913318012),(1594,572017631654305817),(1595,572017629976780822),(1613,15302066200),(1616,1153045214564941969),(1624,8523251547150365376678),(1629,15302664216),(1632,571992890495352854),(1634,572025878461554743),(1639,4686035998007800373303),(1646,7121289990348714901663),(1666,123709890871368),(1682,819740900598399001),(1717,69827377856604),(1857,824242854582845512),(1932,1884388),(1954,15033630807)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2728311 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x16b400585190061 0x2372005c00f002a 0x1acc52383290bd2 0x43c35683cd07d2) (w 0x1ac0dc8800802f 0x228417a801711ca 0xb8a010c003006e 0xca430682e7089e)) (q (w 0xfa46608a470716 0x43c35685fd079a 0x20c4015833c8063 0x11241e181908067) (w 0x85405185f10566 0x384313865504ce 0xa9c3e5801b1222 0x171c13d83a100d6))) (q (q (w 0x6e00081ef0d36 0xcc00d81b90099 0x8401885fd0386 0x99a00dc1ad0006) (w 0x1fea018c2a7016a 0xbb4111827b02f6 0xdec04680990062 0x186c1e18d6b13ce)) (q (w 0x2e9c16b823d02b2 0x7bc00185fd1152 0xac0ef40318002 0xdc00d80311162) (w 0x54007800b0042 0x5600080228017 0x2c30281c70081 0x5c472401b801e)))) (q (q (q (w 0x2364410880100d6 0x6e40d681c70006 0x2c007801b0c0a 0x208400281d4802f) (w 0x10440081070486 0x16000808911ae 0x1b7400281bb050d 0x3c30288d71572)) (q (w 0x29468240058016 0x18c543809f1942 0x5dc4f9401b8e26 0x200400d8a3902f2) (w 0x23644ac8035003e 0x237441081430eae 0xc7c00388df1142 0x424c85ff0006))) (q (q (w 0x16b40338028800f 0x2c30280068037 0x1e0078005002e 0x239445081fd1571) (w 0x5c00586050a06 0x42002c007000a 0x1b1407b8059134e 0x1e00081ef0006)) (q (w 0x1c3eb800d0925 0x140ca80078002 0x40068ab88017 0x1e002800b000e) (w 0x51c013832b1109 0x1c00281ef111e 0x223c0038d250002 0x1e0028195000a))))) (q (q (q (q (w 0x19141bd89370445 0x186c13389e7042a 0x171c4498361047a 0x9ec34d83a10006) (w 0xae2005c00103de 0x22140a281e7033e 0x2c1bd8afd011a 0xac30d889b13ce)) (q (w 0x17f4097836105ae 0x1b142e381ef1116 0x40038003000a 0x220a001c005032a) (w 0x95412081e906d2 0x195c04c8001042e 0x7bc12a8355002a 0x2ae400082eb0d36))) (q (q (w 0xe0008003001a 0xba2002c00115fd 0x228a003c0990106 0x2e00087e100b2) (w 0x9ea006c001074d 0x434e400f8002 0x5600082ea8023 0x155a00bc00105d9)) (q (w 0x4514401f8002 0x8e0008a328043 0xc42014c0010fb5 0x4156402b8002) (w 0xce0008ae28063 0x60201ac0011329 0x405040378002 0xf600080f68077)))) (q (q (q (w 0x287a020c0011291 0x41cd40458002 0x1260008058808f 0x79a025c00104c1) (w 0x404b404d8002 0x14600081ec809f 0x952009c0010025 0x40c340538002)) (q (w 0x15e00082a480ab 0xc2a02cc00101c5 0x416c405d8002 0x186000812a80bf) (w 0xb4a031c0010165 0x5c13340018002 0x1f8c02d80f2802f 0x2234083882280b7))) (q (q (w 0xc28d8c9a80cb 0x19c001858680cf 0xc61a4067838e 0xc596406780ce) (w 0x262033c06700d3 0xc600880350062 0xd60a980830581 0x326a022c04519b9)) (q (w 0xc2037c0030092 0x54354806100c6 0x67c0224031809a 0x2c72013c02700aa) (w 0xc458f8003020e 0x13401340318006 0xc0188c33004f 0xc6033806f0376)))))) (q (q (q (q (q (w 0x2cb2022c003146d 0x22d2018c0030062 0x812018c0310006 0xc7c03288b5004e) (w 0x1034018800b11ce 0x1ca005c00300ce 0x223400188e90c02 0x2e03380310016)) (q (w 0xa2013c037005a 0x5e1ad805d002e 0x2c0018ccf1869 0x71c0364031804e) (w 0xc400d80378a06 0x17f446d401b8016 0x262018c5f90006 0x13c353800100b2))) (q (q (w 0x4402589011122 0xc58f404f8006 0x3a0c01988dc80ab 0x5400080290c02) (w 0x32c2000c04b00aa 0x202400a82190046 0xf402780010ff2 0x12c0e086c50022)) (q (w 0x14c08b83368003 0x1f5c10c86a7002a 0x30d401880010fce 0x600d80270006) (w 0x8e2ef802d1891 0x14c0118263059d 0x6c2b885030032 0x89c29840238016)))) (q (q (q (w 0x1fec00780290042 0x4407688a90376 0xc02980150d8a 0x400d8a5f038e) (w 0x1b9401186c50e2a 0x3e01688ae8003 0x560058037004d 0x279c45682f31115)) (q (w 0x9b4009840f1122 0x333c4f78925172a 0xc356800b0ae2 0xc00a80010cb6) (w 0x40248f448003 0x106448340018016 0x2a3c0d2400b8006 0x43c1e68a49148e))) (q (q (w 0x60008068802b 0xc000804311b5 0x2a00dc003120e 0x23a2005c01b0a06) (w 0x6e00180010a32 0x2010c5190001 0x8e00187e50a3e 0xa642f482e716b9)) (q (w 0xe2c1948cc10afe 0x43c662819107d2 0x6c01186ad079a 0x4c448400b8016) (w 0x132005c0030016 0x12644138047116a 0x400588a70036 0x14448401b8006))))) (q (q (q (q (w 0x400588a70036 0x102c02b40058006 0x842c3400b801a 0x2bec00c400d8006) (w 0x326a00dc5031032 0x16b430089670006 0x642010c0050002 0xf340b381a50bd2)) (q (w 0x1574002801b1492 0x255c442401b801a 0x19e400d80088047 0xb3a004c00d0046) (w 0xca40c885e90d66 0x6408783cd18ee 0x5400640198a06 0x3400c8b1f000a))) (q (q (w 0x13461a80158006 0x66001802100a6 0x3a00ac0130029 0x140c2d680250076) (w 0x191400f8422801f 0x31d457c88290786 0x2c2fc86350c6e 0x1b940048713033e)) (q (w 0x1b14002800d0002 0x1a9c02f40098006 0x2e40d88290e26 0xe42c082631151) (w 0x242fc86010016 0x54002800d0002 0x240238c348013 0xc00a80010022)))) (q (q (q (w 0x400c8015001e 0x143018021001a 0x10401780348003 0xc0008b1a800b) (w 0x2401f85868013 0x144003400b8006 0x1416881270242 0x2c72003c04b1052)) (q (w 0x12c00b8151000a 0x23ec01880070006 0x160018c330016 0x4002851f00b5) (w 0xc58f80031936 0x70465d805a800b 0x60008003000a 0x43c08a8569080d))) (q (q (w 0x71c03588f6800b 0xc40028809067a 0x6e4000800b0012 0x4c0018b1f0002) (w 0xaa002c8a10003 0x160048005009a 0x60018001157d 0xfc00080490a41)) (q (w 0x1e00285ad0012 0x1c24022801d1e31 0x1400080030012 0x188b5000e) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h44 h52 h58 h59 h60 h64 h81 h100 h106 h108 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u131 := (R Z3340 u205 205)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2728311 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3949 u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,Z936,Z1597,(R u60 (R u52 Z2661 52) 60)⟩,⟨⟨Z179,Z4048,Z179,Z179⟩,(R u85 Z1108 85),(R u101 (R Z1904 u69 69) 101),(R u121 Z2937 121)⟩,⟨⟨Z512,Z4141,Z512,Z512⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u106 Z2168 106),(R u120 Z3292 120)⟩,⟨Z706,Z1506,Z2401,Z3742⟩⟩,⟨⟨⟨Z35,(R Z3969 u100 100),Z35,Z35⟩,Z981,(R Z1653 u80 80),(R Z2776 u56 56)⟩,⟨⟨Z333,(R Z4067 u100 100),Z333,Z333⟩,(R u85 Z1156 85),(R u37 Z1959 37),(R u121 Z3037 121)⟩,⟨Z539,Z1358,(R (R u108 (R Z2274 u100 100) 108) u124 124),Z3325⟩,⟨(R Z775 u80 80),Z1532,Z2426,Z3824⟩⟩,⟨⟨⟨Z88,Z3997,Z88,Z88⟩,(R Z1037 u116 116),(R u106 Z1755 106),(R u120 Z2837 120)⟩,⟨⟨(R u1 Z415 1),Z4088,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u120 Z1215 120),(R u101 Z1998 101),(R u121 Z3150 121)⟩,⟨Z560,Z1421,Z2343,Z3495⟩,⟨(R u16 Z793 16),Z1551,Z2511,Z3908⟩⟩,⟨⟨⟨Z139,Z4027,Z139,Z139⟩,(R u85 Z1066 85),(R Z1815 u100 100),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z486,(R Z4109 u100 100),Z486,Z486⟩,(R u57 Z1239 57),(R Z2059 u100 100),Z3209⟩,⟨Z650,(R u21 Z1452 21),(R u106 Z2373 106),Z3608⟩,⟨Z901,Z1573,(R u52 Z2600 52),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3954,(R u1 Z9 1),(R u1 Z9 1)⟩,Z954,Z1603,Z2700⟩,⟨⟨Z284,Z4052,Z284,Z284⟩,(R u85 Z1112 85),(R u37 Z1911 37),(R u121 Z2941 121)⟩,⟨⟨Z519,Z4147,Z519,Z519⟩,Z1325,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u120 Z3299 120)⟩,⟨(R Z721 u80 80),Z1513,Z2409,Z3755⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3974,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z988 u81 81),(R Z1657 u80 80),(R u120 Z2793 120)⟩,⟨⟨Z343,Z4072,Z343,Z343⟩,(R u85 Z1167 85),(R u37 Z1970 37),(R u121 Z3041 121)⟩,⟨Z544,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u37 Z2284 37),Z3412⟩,⟨(R u16 Z781 16),Z1538,Z2430,Z3868⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4006,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1041 u116 116),Z1765,(R u120 Z2841 120)⟩,⟨⟨(R u65 Z443 65),Z4092,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1219,Z2011,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u16 Z566 16),Z1426,(R u106 Z2356 106),Z3505⟩,⟨(R u16 Z797 16),Z1558,(R u52 Z2545 52),Z3916⟩⟩,⟨⟨⟨Z154,Z4033,Z154,Z154⟩,Z1076,(R u37 Z1875 37),(R u57 Z2924 57)⟩,⟨⟨(R u106 Z492 106),Z4125,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u57 Z1251 57),(R Z2086 u42 42),Z3231⟩,⟨Z660,(R u85 Z1475 85),Z2382,Z3612⟩,⟨Z921,Z1582,Z2613,Z3934⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3960,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z967,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z289,Z4057,Z289,Z289⟩,(R u21 Z1131 21),(R u101 Z1934 101),(R u121 Z2945 121)⟩,⟨⟨Z524,Z4153,Z524,Z524⟩,Z1334,(R u108 Z2201 108),Z3306⟩,⟨(R u16 Z731 16),Z1518,Z2414,Z3774⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3980,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z1010 u28 28) u148 148),(R u37 (R u1 Z1672 1) 37),Z2797⟩,⟨⟨Z353,Z4078,Z353,Z353⟩,(R u85 Z1171 85),(R Z1983 u167 167),(R u57 Z3112 57)⟩,⟨Z548,Z1384,(R u101 Z2304 101),Z3424⟩,⟨(R u16 Z785 16),Z1542,(R u16 Z2444 16),Z3898⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4018,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1049 21),Z1782,Z2851⟩,⟨⟨Z459,Z4100,Z459,Z459⟩,(R u120 Z1223 120),Z2029,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u108 Z600 108),Z1434,(R u106 Z2362 106),Z3522⟩,⟨(R u21 (R u1 Z842 1) 21),Z1562,Z2586,Z3920⟩⟩,⟨⟨⟨Z159,Z4037,Z159,Z159⟩,(R u21 Z1081 21),(R u101 Z1890 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u106 Z498 106),Z4131,(R u106 Z498 106),(R u106 Z498 106)⟩,(R u121 Z1274 121),(R u121 Z2102 121),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z671,(R u85 Z1487 85),Z2388,Z3661⟩,⟨Z925,Z1586,(R Z2643 u116 116),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3965,(R u65 Z25 65),(R u65 Z25 65)⟩,Z971,Z1637,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z296 u69 69),Z4063,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1142 21),(R u101 Z1939 101),(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨Z531,Z4161,Z531,Z531⟩,Z1338,(R u108 (R u106 Z2250 106) 108),Z3318⟩,⟨(R Z771 u80 80),Z1524,Z2420,Z3816⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3987,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1020,(R u101 (R u65 Z1698 65) 101),Z2823⟩,⟨⟨(R Z403 u80 80),Z4084,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1190,(R u101 Z1988 101),(R u121 Z3137 121)⟩,⟨Z555,Z1390,(R u101 Z2322 101),Z3473⟩,⟨(R u16 Z789 16),Z1546,(R u108 Z2466 108),Z3903⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4022 u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 (R Z1059 u5 5) 21),Z1810,(R u120 Z2895 120)⟩,⟨⟨Z471,(R Z4105 u100 100),Z471,Z471⟩,(R u120 Z1227 120),(R u120 Z2051 120),Z3205⟩,⟨(R Z642 u5 5),(R Z1444 u124 124),(R u106 Z2368 106),Z3598⟩,⟨Z894,Z1569,(R Z2591 u116 116),Z3925⟩⟩,⟨⟨⟨Z172,Z4042,Z172,Z172⟩,(R u85 Z1104 85),(R u101 Z1895 101),(R u121 Z2933 121)⟩,⟨⟨Z502,Z4135,Z502,Z502⟩,Z1288,(R u108 (R u106 Z2154 106) 108),Z3260⟩,⟨(R u16 Z684 16),Z1496,Z2394,Z3670⟩,⟨(R Z930 u81 81),Z1591,(R u60 (R u52 Z2649 52) 60),Z3945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3951,(R u1 Z5 1),(R u1 Z5 1)⟩,Z941,Z1598,(R u60 (R u52 Z2662 52) 60)⟩,⟨⟨Z181,Z4049,Z181,Z181⟩,(R u85 Z1109 85),Z1905,(R u121 Z2938 121)⟩,⟨⟨Z515,Z4142,Z515,Z515⟩,(R (R Z1313 u58 58) u154 154),Z2170,Z3293⟩,⟨(R Z718 u80 80),Z1507,Z2402,Z3747⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3971,(R u1 Z37 1),(R u1 Z37 1)⟩,Z982,Z1654,(R u120 Z2790 120)⟩,⟨⟨Z334,Z4069,Z334,Z334⟩,(R u85 Z1157 85),(R u37 Z1960 37),(R u121 Z3038 121)⟩,⟨Z541,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2276,Z3327⟩,⟨(R u16 Z778 16),Z1533,Z2427,Z3825⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3999,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1038 u116 116),(R u106 Z1756 106),(R u120 Z2838 120)⟩,⟨⟨(R Z429 u137 137),Z4089,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1216,(R u101 Z1999 101),Z3155⟩,⟨Z562,Z1422,Z2345,Z3500⟩,⟨(R u16 Z794 16),Z1553,(R u121 Z2516 121),Z3909⟩⟩,⟨⟨⟨Z141,Z4028,Z141,Z141⟩,(R u85 Z1068 85),(R u52 Z1828 52),(R u120 Z2909 120)⟩,⟨⟨Z488,(R Z4112 u100 100),Z488,Z488⟩,(R u57 Z1242 57),Z2064,Z3210⟩,⟨Z651,(R u21 Z1455 21),(R u106 Z2374 106),Z3609⟩,⟨Z903,Z1574,(R u52 Z2604 52),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3955,(R u1 Z10 1),(R u1 Z10 1)⟩,Z956,Z1605,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z286,(R Z4053 u100 100),Z286,Z286⟩,Z1128,(R u37 Z1913 37),(R u121 Z2942 121)⟩,⟨⟨Z520,Z4148,Z520,Z520⟩,Z1327,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3300⟩,⟨(R Z723 u80 80),Z1515,Z2411,Z3756⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3975,(R u1 Z45 1),(R u1 Z45 1)⟩,Z989,(R Z1658 u80 80),(R u120 Z2794 120)⟩,⟨⟨Z346,Z4073,Z346,Z346⟩,(R u85 Z1168 85),(R u37 Z1971 37),Z3105⟩,⟨Z545,Z1373,(R u37 Z2287 37),Z3415⟩,⟨(R u16 Z782 16),Z1539,Z2434,Z3895⟩⟩,⟨⟨⟨(R Z113 u131 131),Z4013,(R Z113 u131 131),(R Z113 u131 131)⟩,(R u21 Z1044 21),Z1770,(R u120 Z2842 120)⟩,⟨⟨(R u65 Z447 65),Z4093,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1220,Z2016,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z567,Z1428,Z2358,Z3517⟩,⟨(R u16 Z798 16),Z1559,(R u52 Z2554 52),Z3917⟩⟩,⟨⟨⟨Z155,Z4034,Z155,Z155⟩,(R u21 Z1077 21),(R u37 Z1879 37),(R u57 Z2925 57)⟩,⟨⟨(R u106 Z495 106),Z4126,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u121 Z1265 121),(R u121 (R u106 Z2093 106) 121),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z668 u69 69),(R u85 Z1478 85),Z2383,Z3613⟩,⟨Z922,Z1583,Z2639,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3961,(R u65 Z19 65),(R u65 Z19 65)⟩,Z968,Z1633,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z290,Z4058,Z290,Z290⟩,(R u21 Z1133 21),(R u101 Z1936 101),(R u121 Z2977 121)⟩,⟨⟨Z528,Z4158,Z528,Z528⟩,Z1335,(R u108 Z2205 108),(R u120 Z3310 120)⟩,⟨(R u16 Z734 16),Z1519,Z2416,Z3795⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3981,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1016,(R u37 (R u1 Z1677 1) 37),Z2798⟩,⟨⟨Z395,(R Z4079 u100 100),Z395,Z395⟩,Z1180,(R u101 Z1985 101),(R u57 Z3117 57)⟩,⟨Z550,Z1387,(R u101 Z2311 101),Z3425⟩,⟨(R u16 Z786 16),Z1543,(R u16 Z2450 16),Z3900⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4019,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1050 21),Z1785,Z2852⟩,⟨⟨Z462,Z4101,Z462,Z462⟩,(R u120 Z1224 120),(R u120 Z2045 120),Z3193⟩,⟨(R Z612 u80 80),Z1437,Z2365,Z3524⟩,⟨(R u21 (R u1 Z847 1) 21),Z1563,(R Z2588 u116 116),Z3922⟩⟩,⟨⟨⟨Z160,(R Z4038 u100 100),Z160,Z160⟩,(R u21 Z1083 21),(R u101 Z1891 101),(R u121 Z2930 121)⟩,⟨⟨Z499,Z4132,Z499,Z499⟩,(R u121 Z1277 121),(R u121 Z2106 121),Z3252⟩,⟨(R u16 Z674 16),(R u85 Z1488 85),Z2389,Z3663⟩,⟨Z926,Z1587,(R Z2644 u116 116),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3966,(R u65 Z27 65),(R u65 Z27 65)⟩,Z972,Z1643,Z2753⟩,⟨⟨(R Z298 u69 69),Z4064,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1143 21),(R u101 Z1940 101),(R u121 Z2981 121)⟩,⟨⟨Z532,Z4167,Z532,Z532⟩,Z1339,(R u108 (R u106 Z2253 106) 108),Z3319⟩,⟨(R Z772 u80 80),Z1527,Z2421,Z3820⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3989,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1023,(R u101 (R u65 Z1703 65) 101),Z2824⟩,⟨⟨(R Z404 u80 80),Z4085,(R Z404 u80 80),(R Z404 u80 80)⟩,(R Z1206 u56 56),(R u101 Z1995 101),(R u121 Z3138 121)⟩,⟨Z556,Z1391,Z2325,Z3488⟩,⟨(R u16 Z790 16),Z1547,(R u108 Z2467 108),Z3904⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4024,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1060 85),Z1811,(R u120 Z2901 120)⟩,⟨⟨Z473,(R Z4106 u100 100),Z473,Z473⟩,(R u120 Z1228 120),Z2052,Z3206⟩,⟨Z645,(R Z1446 u124 124),Z2370,Z3601⟩,⟨Z897,Z1570,Z2592,Z3926⟩⟩,⟨⟨⟨Z173,Z4043,Z173,Z173⟩,(R u85 Z1105 85),(R u101 Z1896 101),(R u121 Z2934 121)⟩,⟨⟨(R u106 Z503 106),Z4136,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1296,(R u108 (R u106 Z2156 106) 108),Z3261⟩,⟨(R u16 Z687 16),Z1500,Z2395,Z3697⟩,⟨(R Z931 u81 81),Z1592,(R u52 Z2650 52),Z3946⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3952,(R u1 Z6 1),(R u1 Z6 1)⟩,Z944,Z1599,(R u60 (R u52 Z2667 52) 60)⟩,⟨⟨Z184,Z4050,Z184,Z184⟩,(R u85 Z1110 85),(R u37 Z1908 37),(R u121 Z2939 121)⟩,⟨⟨Z516,Z4143,Z516,Z516⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2183,Z3294⟩,⟨(R Z719 u80 80),Z1511,Z2404,Z3749⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3972,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z983 u81 81),(R Z1655 u80 80),(R u120 Z2791 120)⟩,⟨⟨Z335,Z4070,Z335,Z335⟩,(R u85 Z1159 85),(R u37 Z1961 37),(R u121 Z3039 121)⟩,⟨Z542,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u37 Z2278 37),Z3328⟩,⟨(R u16 Z779 16),Z1536,Z2428,Z3854⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4001,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1039 u116 116),(R u106 Z1758 106),(R u120 Z2839 120)⟩,⟨⟨(R u65 Z434 65),Z4090,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u120 Z1217 120),(R u101 Z2000 101),Z3158⟩,⟨Z564,Z1423,Z2349,Z3501⟩,⟨(R u16 Z795 16),Z1554,(R Z2537 u81 81),Z3911⟩⟩,⟨⟨⟨Z149,Z4029,Z149,Z149⟩,(R u85 Z1073 85),(R (R Z1840 u44 44) u164 164),(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨(R u106 Z489 106),(R Z4113 u100 100),(R u106 Z489 106),(R u106 Z489 106)⟩,(R u57 Z1245 57),(R u57 Z2076 57),Z3211⟩,⟨Z656,(R u21 Z1458 21),Z2375,Z3610⟩,⟨Z906,Z1577,Z2607,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3956,(R u1 Z15 1),(R u1 Z15 1)⟩,Z959,Z1606,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z287,Z4055,Z287,Z287⟩,Z1129,(R u101 Z1932 101),(R u121 Z2943 121)⟩,⟨⟨Z521,Z4149,Z521,Z521⟩,Z1328,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u120 Z3304 120)⟩,⟨Z724,Z1516,Z2412,Z3765⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3976,(R u65 Z62 65),(R u65 Z62 65)⟩,Z990,Z1659,(R u120 Z2795 120)⟩,⟨⟨(R Z349 u69 69),Z4074,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1169 85),(R u37 Z1972 37),(R u57 Z3106 57)⟩,⟨Z546,Z1375,(R u37 Z2291 37),Z3418⟩,⟨(R u16 Z783 16),Z1540,Z2435,Z3896⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4015,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1045 21),Z1773,Z2849⟩,⟨⟨(R u65 Z449 65),Z4094,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u120 Z1221 120),Z2022,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u16 Z570 16),Z1431,Z2359,Z3519⟩,⟨(R u16 Z801 16),Z1560,(R (R Z2566 u58 58) u178 178),Z3918⟩⟩,⟨⟨⟨Z156,Z4035,Z156,Z156⟩,(R u21 Z1078 21),(R u37 (R Z1888 u5 5) 37),(R u57 Z2926 57)⟩,⟨⟨Z496,Z4127,Z496,Z496⟩,(R u121 Z1268 121),(R u121 (R u106 Z2096 106) 121),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z669 u69 69),(R u85 Z1481 85),Z2385,Z3645⟩,⟨Z923,Z1584,(R Z2641 u116 116),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3963,(R u65 Z21 65),(R u65 Z21 65)⟩,Z969,Z1634,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z291,Z4059,Z291,Z291⟩,(R u21 Z1140 21),(R u101 Z1937 101),(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨Z529,Z4159,Z529,Z529⟩,Z1336,(R u108 Z2206 108),(R Z3313 u124 124)⟩,⟨Z761,Z1520,Z2417,Z3810⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3983,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1017,(R u37 (R u1 Z1678 1) 37),Z2804⟩,⟨⟨(R Z400 u80 80),(R Z4080 u100 100),(R Z400 u80 80),(R Z400 u80 80)⟩,Z1182,(R u101 Z1986 101),(R u57 Z3118 57)⟩,⟨Z551,Z1388,(R u101 Z2317 101),Z3443⟩,⟨(R u16 Z787 16),Z1544,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3901⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4020,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1053 21),Z1788,(R u120 Z2887 120)⟩,⟨⟨Z465,Z4102,Z465,Z465⟩,Z1225,Z2046,Z3198⟩,⟨Z621,(R Z1442 u124 124),(R u106 Z2366 106),Z3525⟩,⟨(R u21 (R u1 Z849 1) 21),Z1565,(R Z2589 u116 116),Z3923⟩⟩,⟨⟨⟨Z161,Z4040,Z161,Z161⟩,(R u21 Z1085 21),(R u101 Z1892 101),(R u121 Z2931 121)⟩,⟨⟨(R u106 Z500 106),Z4133,(R u106 Z500 106),(R u106 Z500 106)⟩,(R u121 Z1280 121),(R u121 Z2109 121),Z3258⟩,⟨Z678,(R u85 Z1490 85),Z2390,Z3665⟩,⟨Z927,Z1588,(R Z2645 u116 116),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3967,(R u65 Z32 65),(R u65 Z32 65)⟩,Z979,Z1645,Z2770⟩,⟨⟨Z331,Z4065,Z331,Z331⟩,(R u21 Z1144 21),Z1957,(R u121 (R u106 Z2982 106) 121)⟩,⟨Z533,Z1340,(R u108 Z2256 108),Z3321⟩,⟨(R Z773 u80 80),Z1529,Z2424,Z3821⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3990,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1029,(R u101 (R u65 Z1704 65) 101),Z2826⟩,⟨⟨(R Z405 u80 80),Z4086,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1213,(R u101 Z1996 101),(R u121 Z3143 121)⟩,⟨Z557,Z1392,Z2329,Z3489⟩,⟨(R u16 Z791 16),Z1548,(R u108 Z2473 108),Z3905⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4025,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1062 85),(R Z1813 u100 100),(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨Z476,(R Z4107 u100 100),Z476,Z476⟩,Z1229,(R u120 Z2053 120),Z3207⟩,⟨Z647,Z1447,Z2371,Z3602⟩,⟨Z898,Z1571,(R Z2593 u116 116),Z3927⟩⟩,⟨⟨⟨Z175,Z4044,Z175,Z175⟩,(R u85 Z1106 85),(R u101 Z1898 101),(R u121 Z2935 121)⟩,⟨⟨(R u106 Z504 106),Z4139,(R u106 Z504 106),(R u106 Z504 106)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u108 (R u106 Z2158 106) 108),Z3262⟩,⟨Z702,Z1501,Z2398,Z3701⟩,⟨(R Z932 u81 81),Z1595,(R u60 (R u52 Z2655 52) 60),Z3947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3953,(R u1 Z7 1),(R u1 Z7 1)⟩,Z945,Z1601,(R (R u52 Z2670 52) u56 56)⟩,⟨⟨(R Z191 u100 100),Z4051,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u85 Z1111 85),(R u37 Z1910 37),(R u121 Z2940 121)⟩,⟨⟨Z518,Z4146,Z518,Z518⟩,Z1319,Z2185,(R u120 Z3298 120)⟩,⟨(R Z720 u80 80),Z1512,Z2406,Z3752⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3973,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z985 u81 81),(R Z1656 u80 80),(R u120 Z2792 120)⟩,⟨⟨Z336,Z4071,Z336,Z336⟩,(R u85 Z1166 85),(R u37 Z1969 37),(R u121 Z3040 121)⟩,⟨Z543,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u37 Z2281 37),Z3351⟩,⟨(R u16 Z780 16),Z1537,Z2429,Z3866⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4003,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1040 u116 116),(R Z1761 u100 100),(R u120 Z2840 120)⟩,⟨⟨(R u65 Z437 65),Z4091,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u120 Z1218 120),Z2009,Z3178⟩,⟨Z565,Z1425,(R Z2351 u42 42),Z3503⟩,⟨(R u16 Z796 16),Z1557,Z2541,Z3913⟩⟩,⟨⟨⟨Z150,Z4032,Z150,Z150⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1873 37),(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨Z491,Z4124,Z491,Z491⟩,(R u57 Z1248 57),(R u57 Z2080 57),Z3227⟩,⟨Z657,(R Z1470 u157 157),Z2379,Z3611⟩,⟨Z920,Z1580,Z2610,Z3933⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3959,(R u1 Z16 1),(R u1 Z16 1)⟩,Z962,(R u16 Z1609 16),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z288,Z4056,Z288,Z288⟩,(R u21 Z1130 21),(R u101 Z1933 101),(R u121 Z2944 121)⟩,⟨⟨Z522,Z4152,Z522,Z522⟩,Z1331,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u120 Z3305 120)⟩,⟨(R u16 Z727 16),Z1517,Z2413,Z3769⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3979,(R u65 Z63 65),(R u65 Z63 65)⟩,Z992,(R u37 (R u1 Z1666 1) 37),Z2796⟩,⟨⟨(R Z352 u69 69),Z4077,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1170 85),(R u37 Z1974 37),(R u57 Z3111 57)⟩,⟨Z547,Z1377,(R Z2299 u173 173),Z3422⟩,⟨(R u16 Z784 16),Z1541,(R u16 Z2439 16),Z3897⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4017,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1046 21),Z1774,Z2850⟩,⟨⟨Z455,Z4099,Z455,Z455⟩,Z1222,Z2024,(R (R Z3183 u58 58) u190 190)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1432,(R u106 Z2361 106),Z3521⟩,⟨(R u21 (R u1 Z836 1) 21),Z1561,Z2577,Z3919⟩⟩,⟨⟨⟨Z158,Z4036,Z158,Z158⟩,(R u21 Z1080 21),(R u101 Z1889 101),(R u57 Z2928 57)⟩,⟨⟨Z497,Z4128,Z497,Z497⟩,(R u121 Z1271 121),(R u121 (R u106 Z2100 106) 121),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R Z670 u69 69),(R u85 Z1482 85),Z2387,Z3651⟩,⟨Z924,Z1585,(R Z2642 u116 116),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3964,(R u65 Z23 65),(R u65 Z23 65)⟩,Z970,Z1636,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z293,Z4060,Z293,Z293⟩,(R u21 Z1141 21),(R u101 Z1938 101),(R u121 Z2979 121)⟩,⟨⟨Z530,Z4160,Z530,Z530⟩,Z1337,Z2222,Z3317⟩,⟨Z764,Z1521,Z2418,Z3811⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3985,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1018,(R u101 (R u65 Z1692 65) 101),Z2806⟩,⟨⟨(R Z401 u80 80),Z4083,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1187,(R u101 Z1987 101),(R u121 Z3132 121)⟩,⟨Z554,Z1389,(R u101 Z2320 101),Z3445⟩,⟨(R u16 Z788 16),Z1545,(R u108 Z2462 108),Z3902⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4021,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1057 21),Z1808,(R u120 Z2888 120)⟩,⟨⟨Z470,(R Z4104 u100 100),Z470,Z470⟩,(R u120 Z1226 120),(R u120 Z2047 120),Z3204⟩,⟨(R Z640 u5 5),(R Z1443 u124 124),(R u106 Z2367 106),Z3546⟩,⟨Z883,Z1566,(R Z2590 u116 116),Z3924⟩⟩,⟨⟨⟨Z164,Z4041,Z164,Z164⟩,(R u85 Z1103 85),(R u101 Z1894 101),(R u121 Z2932 121)⟩,⟨⟨(R u106 Z501 106),Z4134,(R u106 Z501 106),(R u106 Z501 106)⟩,(R Z1282 u81 81),(R u108 (R u106 Z2144 106) 108),Z3259⟩,⟨(R u16 Z683 16),(R u85 Z1493 85),Z2392,Z3668⟩,⟨Z929,Z1589,Z2646,Z3944⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3968,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z980,Z1647,Z2771⟩,⟨⟨Z332,Z4066,Z332,Z332⟩,(R Z1154 u151 151),Z1958,(R u121 Z3036 121)⟩,⟨Z534,Z1341,(R u108 (R u106 Z2262 106) 108),Z3322⟩,⟨(R Z774 u80 80),Z1530,Z2425,Z3823⟩⟩,⟨⟨⟨Z87,(R Z3993 u100 100),Z87,Z87⟩,Z1036,Z1712,(R Z2829 u56 56)⟩,⟨⟨(R u1 Z408 1),Z4087,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1214,(R u101 Z1997 101),(R u121 Z3144 121)⟩,⟨Z558,Z1393,Z2332,Z3491⟩,⟨(R u16 Z792 16),Z1550,(R Z2485 u80 80),(R Z3906 u100 100)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4026,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1064 85),(R Z1814 u100 100),(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨(R Z481 u42 42),(R Z4108 u100 100),(R Z481 u42 42),(R Z481 u42 42)⟩,Z1235,(R u120 Z2057 120),Z3208⟩,⟨Z648,(R u21 Z1449 21),(R u106 Z2372 106),Z3606⟩,⟨Z900,Z1572,Z2594,(R Z3928 u100 100)⟩⟩,⟨⟨⟨Z178,Z4045,Z178,Z178⟩,(R u85 Z1107 85),(R u101 Z1901 101),(R u121 Z2936 121)⟩,⟨⟨(R u106 Z505 106),Z4140,(R u106 Z505 106),(R u106 Z505 106)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u106 Z2161 106),Z3263⟩,⟨Z705,Z1504,Z2399,Z3703⟩,⟨(R Z934 u81 81),Z1596,(R u60 (R u52 Z2656 52) 60),Z3948⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
