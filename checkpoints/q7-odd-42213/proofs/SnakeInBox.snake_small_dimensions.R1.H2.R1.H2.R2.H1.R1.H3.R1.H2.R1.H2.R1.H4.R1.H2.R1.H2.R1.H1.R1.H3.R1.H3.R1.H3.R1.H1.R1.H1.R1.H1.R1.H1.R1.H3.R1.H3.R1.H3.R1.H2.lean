import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2711031 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15436374118) (lf 57349) (lf 57349)) (lf 385069) (lf 6375989263) (lf 8892402629997261095088)) (node (node (lf 13892722831) (lf 139650862661696) (lf 13892722831) (lf 13892722831)) (lf 132503030833297) (lf 122060287959190) (lf 141303956250849)) (node (node (lf 100615582834823) (lf 16644923512) (lf 100615582834823) (lf 100615582834823)) (lf 35738356244535) (lf 17114587355) (lf 3195187)) (node (lf 53330676293649) (lf 954875284410613892) (lf 132506789404841) (lf 11275468816))) (node (node (node (lf 4630585349) (lf 15302197348) (lf 4630585349) (lf 4630585349)) (lf 7315267629) (lf 53331750412305) (lf 2072789)) (node (node (lf 5570224147) (lf 16644595832) (lf 5570224147) (lf 5570224147)) (lf 33538661720085) (lf 6241869907) (lf 3293443)) (node (lf 13745371906056) (lf 140200686117039) (lf 9445746397716005191840) (lf 3227975)) (node (lf 417827) (lf 4765294601) (lf 13429734148749317144652) (lf 10939990040))) (node (node (node (lf 4764803079) (lf 126455917625396) (lf 4764803079) (lf 4764803079)) (lf 7449468967) (lf 132505178579089) (lf 2089087)) (node (node (lf 46730922074117) (lf 125358687682646) (lf 46730922074117) (lf 46730922074117)) (lf 12752183462) (lf 12839352759550854397980) (lf 3293463)) (node (lf 1270064576834265106) (lf 35738289143840) (lf 1892455) (lf 3244381)) (node (lf 8412526040113556504708) (lf 1794253) (lf 69826572574799) (lf 139648178307096))) (node (node (node (lf 1140924421) (lf 131953610063926) (lf 1140924421) (lf 1140924421)) (lf 35737416605713) (lf 50583239802900) (lf 141304359002361)) (node (node (lf 30238247673875) (lf 126459138850916) (lf 30238247673875) (lf 30238247673875)) (lf 35738222026781) (lf 69825364451415) (lf 3211559)) (node (lf 12819112087) (lf 565315) (lf 127558852591782) (lf 3342701)) (node (lf 8486285992611741450374) (lf 3984911095072614285324) (lf 9372026984762365821102) (lf 16107044892)))) (node (node (node (node (lf 1106053) (lf 16644333688) (lf 1106053) (lf 1106053)) (lf 1433773) (lf 14966989007) (lf 1007715)) (node (node (lf 44533509398537) (lf 14362894422) (lf 44533509398537) (lf 44533509398537)) (lf 132504104607889) (lf 119311441764505) (lf 9482770506747171700960)) (node (node (lf 14429642899) (lf 17047576702) (lf 14429642899) (lf 14429642899)) (lf 69823350956079) (lf 1843297) (lf 3309885)) (node (lf 10805780625) (lf 6912925767) (lf 1117020816129425576) (lf 13087408144))) (node (node (node (lf 4630683653) (lf 16107503728) (lf 4630683653) (lf 4630683653)) (lf 7315365933) (lf 62128917192781) (lf 1745077)) (node (node (lf 84672462880915) (lf 17047249022) (lf 84672462880915) (lf 84672462880915)) (lf 32988905898004) (lf 6376087579) (lf 3178761)) (node (lf 119307817394327) (lf 17114325179) (lf 6913040483) (lf 3195211)) (node (lf 1351717) (lf 7046995977) (lf 139104396091621) (lf 105563317338136))) (node (node (node (lf 10134560903) (lf 136351522422836) (lf 10134560903) (lf 10134560903)) (lf 11879702695) (lf 1080978823360118928) (lf 69826438225983)) (node (node (lf 46732801187861) (lf 131955757547606) (lf 46732801187861) (lf 46732801187861)) (lf 1531963) (lf 123709890928845) (lf 3277083)) (node (lf 18143888236565) (lf 106115691421873) (lf 56631493189671) (lf 3211615)) (node (lf 10846928735012479320070) (lf 1925327) (lf 110620845065368920025317422) (lf 12080021532))) (node (node (node (lf 92919001325703) (lf 12885450816) (lf 92919001325703) (lf 92919001325703)) (lf 11216124835161333678124) (lf 1761367) (lf 141304358969585)) (node (node (lf 47832447000599) (lf 136354743648356) (lf 47832447000599) (lf 47832447000599)) (lf 35738221912093) (lf 12913288357382577635406) (lf 3162411)) (node (lf 999903581619536014) (lf 1614019) (lf 66527500755045) (lf 3285391)) (node (lf 128104447402149) (lf 14027432077) (lf 62129856946225) (lf 1376419)))) (node (node (node (node (lf 1335431) (lf 12080971828) (lf 1335431) (lf 1335431)) (lf 1925295) (lf 13893165199) (lf 811059)) (node (node (lf 6493974569610265067656) (lf 15435874371) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3959857203) (lf 136904298930389) (lf 9482761497348356702400)) (node (node (lf 14429905047) (lf 16913465464) (lf 14429905047) (lf 14429905047)) (lf 11732696719620923932718) (lf 53332555735073) (lf 3277119)) (node (lf 15100813457) (lf 56630687883271) (lf 909419) (lf 125353990062096))) (node (node (node (lf 13221568645) (lf 100067638165556) (lf 13221568645) (lf 13221568645)) (lf 15906349229) (lf 7583965201) (lf 16712016089)) (node (node (lf 46730922074131) (lf 126458065109076) (lf 46730922074131) (lf 46730922074131)) (lf 30239992635415) (lf 53332555817045) (lf 3244301)) (node (lf 7969714099905612644488) (lf 17114325167) (lf 55531981545509) (lf 3342667)) (node (lf 10773132750418740527108) (lf 57179973926920) (lf 139104396091565) (lf 123155503644696))) (node (node (node (lf 13355835527) (lf 13087719478) (lf 13355835527) (lf 13355835527)) (lf 11745419407) (lf 6107619411) (lf 69826371108926)) (node (node (lf 99516071190675) (lf 125359358771296) (lf 99516071190675) (lf 99516071190675)) (lf 8254890043) (lf 1008927827197329612) (lf 3244321)) (node (lf 51129505521685) (lf 141300197630113) (lf 468430992672604198) (lf 3318163)) (node (lf 127005338443943) (lf 1679437) (lf 132507192058063) (lf 1597468))) (node (node (node (lf 756683911430455428) (lf 123158187999296) (lf 756683911430455428) (lf 756683911430455428)) (lf 132503030849705) (lf 51682885648406) (lf 141304358904001)) (node (node (lf 10256777027746147745798) (lf 15772467302) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 106115557187765) (lf 123710025162959) (lf 3309867)) (node (lf 35736342732825) (lf 6778626117) (lf 8121032807) (lf 3187075)) (node (lf 128104984289445) (lf 1695823) (lf 508967238281003056) (lf 12886237248)))) (node (node (node (node (lf 873787397950718084) (lf 1597608) (lf 873787397950718084) (lf 873787397950718084)) (lf 1417261) (lf 6510223439) (lf 2040037)) (node (node (lf 1543675923) (lf 1597547) (lf 1543675923) (lf 1543675923)) (lf 92484965266054652776169490) (lf 1117012018962530456) (lf 3227907)) (node (lf 13745439023113) (lf 106115691372719) (lf 53332488618016) (lf 3293509)) (node (lf 123708011454617) (lf 963883583311200390) (lf 1958123) (lf 136349106503696))) (node (node (node (lf 13221798021) (lf 116560312827956) (lf 13221798021) (lf 13221798021)) (lf 4228259887) (lf 123709085573265) (lf 8255135803)) (node (node (lf 15944596496389) (lf 136353669906516) (lf 15944596496389) (lf 15944596496389)) (lf 30239925518358) (lf 53332555767837) (lf 3162391)) (node (lf 972865490711117960) (lf 35738356260897) (lf 486445941139456036) (lf 3227987)) (node (lf 125905692598437) (lf 745551) (lf 9298226494919463764140) (lf 15771828248))) (node (node (node (lf 1122313) (lf 125356540198966) (lf 1122313) (lf 1122313)) (lf 16040452239) (lf 1744981) (lf 140754603065534)) (node (node (lf 117110136316053) (lf 131956428636256) (lf 117110136316053) (lf 117110136316053)) (lf 12819325083) (lf 69825498701915) (lf 3227941)) (node (lf 2213753419977885646860) (lf 9445602264933595480224) (lf 131407143297191) (lf 3342691)) (node (lf 127005875364007) (lf 6241755205) (lf 140203773452495) (lf 15301640220))) (node (node (node (lf 112161729912964) (lf 15772155968) (lf 112161729912964) (lf 112161729912964)) (lf 97318390276241) (lf 119311441649815) (lf 141304224751809)) (node (node (lf 118207768879251) (lf 139653412798566) (lf 118207768879251) (lf 118207768879251)) (lf 139101174472885) (lf 15101321423) (lf 3244337)) (node (lf 53330676293661) (lf 55531042086981) (lf 8121098345) (lf 3342715)) (node (lf 8560081976655523119240) (lf 6375989319) (lf 132507057660081) (lf 14228414548))))) (node (node (node (node (node (lf 155653) (lf 1335403) (lf 155653) (lf 155653)) (lf 483373) (lf 7449731087) (lf 9445818464107209818288)) (node (node (lf 927837190414786694) (lf 14227767363) (lf 927837190414786694) (lf 927837190414786694)) (lf 106114751733905) (lf 118761685827734) (lf 141303956250817)) (node (node (lf 118207768879239) (lf 2064491) (lf 118207768879239) (lf 118207768879239)) (lf 69823350956091) (lf 140202699579599) (lf 3309875)) (node (lf 10625756950164750401552) (lf 1630279) (lf 136904835915945) (lf 98965710602256))) (node (node (node (lf 2483134469) (lf 15436415078) (lf 2483134469) (lf 2483134469)) (lf 4094009381) (lf 6510223437) (lf 2072757)) (node (node (lf 3025491222364862709779) (lf 2064451) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 32988906012708) (lf 8255152219) (lf 3318163)) (node (lf 17593863946248) (lf 17114341567) (lf 9445746397716005126304) (lf 3293511)) (node (lf 811043) (lf 5436399625) (lf 13429734148749317144620) (lf 11275534360))) (node (node (node (lf 2617434119) (lf 12080472116) (lf 2617434119) (lf 2617434119)) (lf 4228243471) (lf 132506252353681) (lf 69827243663455)) (node (node (lf 46732801155093) (lf 126458199326806) (lf 46732801155093) (lf 46732801155093)) (lf 12752183446) (lf 123709890978005) (lf 3326231)) (node (lf 14698111123) (lf 292768064666468384) (lf 61029942616103) (lf 3277149)) (node (lf 1368103) (lf 1925325) (lf 69826572574767) (lf 286748))) (node (node (node (lf 1677795333) (lf 136351656640566) (lf 1677795333) (lf 1677795333)) (lf 62126769446957) (lf 46734747664404) (lf 141304359002353)) (node (node (lf 47830433718291) (lf 15301697636) (lf 47830433718291) (lf 47830433718291)) (lf 33539064504349) (lf 69825364418639) (lf 3227943)) (node (lf 14966841505) (lf 581699) (lf 130857387475110) (lf 3211631)) (node (lf 8486322024707295297670) (lf 14027432133) (lf 9372022478413690945710) (lf 16643981340)))) (node (node (node (node (lf 1335429) (lf 2064419) (lf 1335429) (lf 1335429)) (lf 1417379) (lf 16040730831) (lf 1007699)) (node (node (lf 2951695233922430500872) (lf 15033172035) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 8855301943827497320616) (lf 136904298930391) (lf 9482770506747171700928)) (node (node (lf 118209782145171) (lf 136355548954736) (lf 118209782145171) (lf 118209782145171)) (lf 69823216705591) (lf 53332690051153) (lf 3326269)) (node (lf 12953329817) (lf 5839052807) (lf 1117024664621449384) (lf 116557896908816))) (node (node (node (lf 4630814725) (lf 16644374648) (lf 4630814725) (lf 4630814725)) (lf 11879686309) (lf 53331750395921) (lf 2039929)) (node (node (lf 1220629) (lf 117661971955796) (lf 1220629) (lf 1220629)) (lf 103366241058964) (lf 14967087323) (lf 3211529)) (node (lf 119307817394325) (lf 12819292335) (lf 106993846205060452603936802) (lf 3244363)) (node (lf 29140078338053) (lf 57179973926980) (lf 132507057823949) (lf 13087473688))) (node (node (node (lf 11208302727) (lf 16912908340) (lf 11208302727) (lf 11208302727)) (lf 12819243183) (lf 5839167571) (lf 69827176546398)) (node (node (lf 46732801122309) (lf 136353804124246) (lf 46732801122309) (lf 46732801122309)) (lf 4228358203) (lf 139103322218709) (lf 3326235)) (node (lf 33537319477275) (lf 141300197744817) (lf 61029808136231) (lf 3244383)) (node (lf 10847144907794593103878) (lf 1794243) (lf 110621361578709332567638062) (lf 12214255644))) (node (node (node (lf 92918464454789) (lf 13087801408) (lf 92918464454789) (lf 92918464454789)) (lf 11216124826914795126800) (lf 52232641470487) (lf 141304358969569)) (node (node (lf 47832446984211) (lf 16913301604) (lf 47832446984211) (lf 47832446984211)) (lf 33538661785629) (lf 123710025195735) (lf 3195179)) (node (lf 999903581216882830) (lf 1630403) (lf 7047274597) (lf 3309935)) (node (lf 97318121824393) (lf 15906480325) (lf 62129856716849) (lf 12080021539)))) (node (node (node (node (lf 1597575) (lf 12215189558) (lf 1597575) (lf 1597575)) (lf 1532067) (lf 16040845519) (lf 679987)) (node (node (lf 7674638256168252850312) (lf 15436636262) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3557187603) (lf 123709622493337) (lf 3162371)) (node (node (lf 118209782145159) (lf 139654620758136) (lf 118209782145159) (lf 118209782145159)) (lf 106115691405495) (lf 53332622934096) (lf 3350935)) (node (lf 15101075617) (lf 98531217821735768159698950) (lf 876643) (lf 126453501706256))) (node (node (node (lf 10000375941) (lf 105565196386356) (lf 10000375941) (lf 10000375941)) (lf 8707709976289488437388) (lf 62128917192721) (lf 140754200363224)) (node (node (lf 29139004465171) (lf 14227955796) (lf 29139004465171) (lf 29139004465171)) (lf 34638307581975) (lf 53332555816989) (lf 3244303)) (node (lf 972865490711134356) (lf 9371810785588751548590) (lf 57731139018789) (lf 3211601)) (node (lf 10773348923200854310916) (lf 57179973910536) (lf 132507057627309) (lf 125354526933016))) (node (node (node (lf 11208417415) (lf 116560447045686) (lf 11208417415) (lf 11208417415)) (lf 16040452263) (lf 5839151123) (lf 141304358887647)) (node (node (lf 117108257235091) (lf 126458870415456) (lf 117108257235091) (lf 117108257235091)) (lf 4228341787) (lf 1135030266232520908) (lf 3326241)) (node (lf 33537319477261) (lf 869299194305052832) (lf 495453140528185382) (lf 3342687)) (node (lf 100616656707719) (lf 5436448837) (lf 132507192058031) (lf 14227767324))) (node (node (node (lf 9887652997286160605188) (lf 125357211287616) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 106114751783057) (lf 47834259308566) (lf 141304358772929)) (node (node (lf 10256777044238822162438) (lf 131956831289446) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 139101174472891) (lf 140202833862871) (lf 3326251)) (node (lf 53328528777241) (lf 6778691653) (lf 66528037642341) (lf 3219847)) (node (lf 128104984289417) (lf 5436465223) (lf 508967238012370992) (lf 1335363)))) (node (node (node (node (lf 1089541) (lf 14228455508) (lf 1089541) (lf 1089541)) (lf 3288703013) (lf 7583965263) (lf 2040021)) (node (node (lf 1812111379) (lf 1925315) (lf 1812111379) (lf 1812111379)) (lf 1482805) (lf 1117015867454554264) (lf 3252619)) (node (lf 18143619768329) (lf 12953575607) (lf 123709890961617) (lf 3342661)) (node (lf 123708011454609) (lf 1035941177349128326) (lf 1941613) (lf 16912613392))) (node (node (node (lf 1105927) (lf 117659824472116) (lf 1105927) (lf 1105927)) (lf 7449485359) (lf 132505178595473) (lf 13946306040904549089338)) (node (node (lf 29139004497941) (lf 16913170516) (lf 29139004497941) (lf 29139004497941)) (lf 34088551759894) (lf 53332555702301) (lf 3211543)) (node (lf 1269787) (lf 35738356162593) (lf 468429893160960036) (lf 3277139)) (node (lf 99517145063557) (lf 12175328519692063703106) (lf 1957999) (lf 131951596797976))) (node (node (node (lf 1140924423) (lf 126456051843126) (lf 1140924423) (lf 1140924423)) (lf 1450033) (lf 51132995625029) (lf 140754602934462)) (node (node (lf 7822230218758660702340) (lf 136354475212896) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 104466222637210) (lf 53332690001999) (lf 3309861)) (node (lf 3394471143134332141580) (lf 1153027620231053472) (lf 130857454854342) (lf 3178861)) (node (lf 127005875298439) (lf 7315497029) (lf 140203773452463) (lf 15435874332))) (node (node (node (lf 1216014783430647814) (lf 131954281152576) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 132503030833321) (lf 122609976533143) (lf 141304224686305)) (node (node (lf 10268893319) (lf 16107044971) (lf 10268893319) (lf 10268893319)) (lf 139101174472877) (lf 17114603743) (lf 3260721)) (node (lf 35736342700049) (lf 46734412128261) (lf 132506789404901) (lf 83572547584016)) (node (lf 1044928033423917192) (lf 7449731143) (lf 141303419314353) (lf 14362632278))))) (node (node (node (node (node (lf 155655) (lf 1925283) (lf 155655) (lf 155655)) (lf 483375) (lf 4058707078566841466894) (lf 9445818464106941382832)) (node (node (lf 1187857) (lf 14228676692) (lf 1187857) (lf 1187857)) (lf 132504104607913) (lf 122060220711062) (lf 141303956119745)) (node (node (lf 118209782161559) (lf 2064619) (lf 118209782161559) (lf 118209782161559)) (lf 35738356211759) (lf 14967038159) (lf 3178813)) (node (lf 10625756967207516209176) (lf 5839118407) (lf 132506789388457) (lf 100065222246416))) (node (node (node (lf 4630618117) (lf 1376363) (lf 4630618117) (lf 4630618117)) (lf 3020201997) (lf 7583965261) (lf 1876181)) (node (node (lf 10134659219) (lf 2064579) (lf 10134659219) (lf 10134659219)) (lf 32988906012692) (lf 6376087635) (lf 3326211)) (node (lf 17593863929864) (lf 12819325111) (lf 9445746397715736690848) (lf 3342663)) (node (lf 1351843) (lf 7047012361) (lf 13429734148749316948012) (lf 98966247473176))) (node (node (node (lf 4764917767) (lf 15772057652) (lf 4764917767) (lf 4764917767)) (lf 7449600047) (lf 1080987069898670284) (lf 69827243663423)) (node (node (lf 29139004465157) (lf 14362173526) (lf 29139004465157) (lf 29139004465157)) (lf 12282282134) (lf 139103322218715) (lf 3195163)) (node (lf 14698373275) (lf 35738289045536) (lf 57731273252903) (lf 3293533)) (node (lf 56628540203047) (lf 1695939) (lf 69826438291535) (lf 1335324))) (node (node (node (lf 1677860873) (lf 16912924726) (lf 1677860873) (lf 1677860873)) (lf 62126769446929) (lf 50583239688212) (lf 141304359002337)) (node (node (lf 30238247673863) (lf 15772450916) (lf 30238247673863) (lf 30238247673863)) (lf 35738221977645) (lf 12913153249393756520526) (lf 3309863)) (node (lf 999887088542466190) (lf 680003) (lf 1908841) (lf 3244399)) (node (lf 97318121824421) (lf 14832771277) (lf 1974385) (lf 2064412)))) (node (node (node (node (lf 1597573) (lf 2064547) (lf 1597573) (lf 1597573)) (lf 1925293) (lf 14966972615) (lf 1007667)) (node (node (lf 2951695242168969052172) (lf 15033983072) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 8855234388183685070992) (lf 123709622509721) (lf 9482770506747171569856)) (node (node (lf 12282159239) (lf 16913399920) (lf 12282159239) (lf 12282159239)) (lf 69823216672815) (lf 53332690051105) (lf 3211583)) (node (lf 15100813465) (lf 6912794631) (lf 1925227) (lf 117657408552976))) (node (node (node (lf 10000343173) (lf 2064552) (lf 10000343173) (lf 10000343173)) (lf 15906250925) (lf 7584096337) (lf 17249018089)) (node (node (lf 15944596496403) (lf 123159530176596) (lf 15944596496403) (lf 15944596496403)) (lf 1499191) (lf 122060556427418) (lf 3326217)) (node (lf 119307280490633) (lf 140200551833775) (lf 1876069) (lf 3260747)) (node (lf 55528894341157) (lf 43985163288584) (lf 132507057823917) (lf 116558433779736))) (node (node (node (lf 13355786375) (lf 139650057355316) (lf 13355786375) (lf 13355786375)) (lf 16040468655) (lf 6107603027) (lf 69827176546366)) (node (node (lf 83417800140907063963435012) (lf 16913186902) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 4094124083) (lf 139103322218701) (lf 3178785)) (node (lf 51131384569883) (lf 106115557105825) (lf 495453140528414790) (lf 3277151)) (node (lf 10847144912192639614982) (lf 1925339) (lf 110621361574202983892762670) (lf 12885426204))) (node (node (node (lf 92919001325701) (lf 116561118134336) (lf 92919001325701) (lf 92919001325701)) (lf 106114751783081) (lf 52232641372183) (lf 141304358969537)) (node (node (lf 47832446984199) (lf 139653278580836) (lf 47832446984199) (lf 47832446984199)) (lf 11658630518499585654812) (lf 140202833862875) (lf 3244331)) (node (lf 1318945) (lf 1613893) (lf 66528037642343) (lf 3342703)) (node (lf 128104984289447) (lf 13758931085) (lf 62129722499121) (lf 12080930868)))) (node (node (node (node (lf 1335443) (lf 12886278208) (lf 1335443) (lf 1335443)) (lf 1925307) (lf 16040714383) (lf 67076786634802)) (node (node (lf 7674638256168252833928) (lf 876611) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3959873587) (lf 136904298930329) (lf 3187075)) (node (node (lf 1253401) (lf 17047715966) (lf 1253401) (lf 1253401)) (lf 12953575611) (lf 53332622934048) (lf 3178821)) (node (lf 106113677861009) (lf 127008023109831) (lf 1007723) (lf 15771762704))) (node (node (node (lf 13221601413) (lf 12080144436) (lf 13221601413) (lf 13221601413)) (lf 1433647) (lf 101553901350691461298487312) (lf 8523833435)) (node (node (lf 46731190509587) (lf 15772319828) (lf 46731190509587) (lf 46731190509587)) (lf 34088551858214) (lf 51133398294557) (lf 3260687)) (node (lf 972861642219094152) (lf 1581121) (lf 59930162274341) (lf 3293521)) (node (lf 99517413531813) (lf 647245) (lf 139104127590573) (lf 126454038577176))) (node (node (node (lf 13355901063) (lf 117659958689846) (lf 13355901063) (lf 13355901063)) (lf 12819226767) (lf 6107586579) (lf 141304358887615)) (node (node (lf 99516071190661) (lf 15033262176) (lf 99516071190661) (lf 99516071190661)) (lf 8254906427) (lf 1826911) (lf 3178789)) (node (lf 51131384602653) (lf 1153027620231151792) (lf 131407277777095) (lf 3162467)) (node (lf 127005875314855) (lf 6241787981) (lf 140203907735759) (lf 14362001436))) (node (node (node (lf 9887797121270329483268) (lf 126456722931776) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 132504104607919) (lf 51682885550102) (lf 141304224751857)) (node (node (lf 10268893331) (lf 136354877866086) (lf 10268893331) (lf 10268893331)) (lf 139100906021045) (lf 15101321431) (lf 3178801)) (node (lf 35736342732817) (lf 5704818693) (lf 7584161893) (lf 3277179)) (node (lf 792726454291169416) (lf 6376005711) (lf 508966138500743216) (lf 1597603)))) (node (node (node (node (lf 1409359877) (lf 14362673238) (lf 1409359877) (lf 1409359877)) (lf 4094042157) (lf 5436465169) (lf 2039989)) (node (node (lf 5570207763) (lf 16107044931) (lf 5570207763) (lf 5570207763)) (lf 33538661834773) (lf 1794139) (lf 3260675)) (node (lf 18143619751945) (lf 140200686117047) (lf 9445746397716005191888) (lf 3162439)) (node (lf 303139) (lf 5436399685) (lf 62129722662989) (lf 139647641436176))) (node (node (node (lf 1543577607) (lf 123157382692916) (lf 1543577607) (lf 1543577607)) (lf 4228243495) (lf 132506252353741) (lf 17249050813)) (node (node (lf 46731190542357) (lf 139652204838996) (lf 46731190542357) (lf 46731190542357)) (lf 105015642742935) (lf 51132995575837) (lf 3227927)) (node (lf 1270064574820999186) (lf 35738221944865) (lf 486445941139210276) (lf 3342675)) (node (lf 125906229469349) (lf 1695949) (lf 69826572574823) (lf 136349643374616))) (node (node (node (lf 1677795335) (lf 12214689846) (lf 1677795335) (lf 1677795335)) (lf 35737416622097) (lf 51132995510293) (lf 1153061708313116862)) (node (node (lf 954862087049461892) (lf 16913268832) (lf 954862087049461892) (lf 954862087049461892)) (lf 1548349) (lf 69825498701911) (lf 3326245)) (node (lf 10805797015) (lf 1153027620096835744) (lf 130857454854310) (lf 3244397)) (node (lf 6715398561535624495238) (lf 7315628109) (lf 131407143362735) (lf 876572))) (node (node (node (lf 9731956871) (lf 136352327729216) (lf 9731956871) (lf 9731956871)) (lf 106114751766673) (lf 122060287959238) (lf 141304224686273)) (node (node (lf 12282175639) (lf 16108052592) (lf 12282175639) (lf 12282175639)) (lf 139100905971885) (lf 140202699612375) (lf 3309873)) (node (lf 53328528744465) (lf 55531042021381) (lf 128108608659625) (lf 9663905808)) (node (lf 1044931881915957384) (lf 5302181903) (lf 9445818464107210014928) (lf 15033720928))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16107462768) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10994736881380318609442) (lf 14027448519) (lf 9445818463007429755056)) (node (node (lf 26940249612297) (lf 14362001475) (lf 26940249612297) (lf 26940249612297)) (lf 132503030800529) (lf 123709622509781) (lf 141303419248833)) (node (node (lf 12282159251) (lf 17046683755) (lf 12282159251) (lf 12282159251)) (lf 69823350956087) (lf 17114587351) (lf 3277117)) (node (lf 10625756967207516209168) (lf 6912860231) (lf 136905372803241) (lf 105562780467216))) (node (node (node (lf 2483200005) (lf 1925288) (lf 2483200005) (lf 2483200005)) (lf 7315234853) (lf 5436448785) (lf 1876149)) (node (node (lf 10403094675) (lf 17046683715) (lf 10403094675) (lf 10403094675)) (lf 29140413874196) (lf 8255168603) (lf 3350935)) (node (lf 84122774184073) (lf 140200551866551) (lf 9445746396616225063072) (lf 3162443)) (node (lf 1368227) (lf 5436383241) (lf 13429720636300764741676) (lf 100065759117336))) (node (node (node (lf 4765048839) (lf 131953475846196) (lf 4765048839) (lf 4765048839)) (lf 4058562945784431820814) (lf 1008921229322190992) (lf 69827243532351)) (node (node (lf 46731190509573) (lf 15772336214) (lf 46731190509573) (lf 46731190509573)) (lf 104465886920854) (lf 139103053766869) (lf 3244315)) (node (lf 119859250946194) (lf 35738154827808) (lf 61029808365607) (lf 3342685)) (node (lf 56628540137479) (lf 1794255) (lf 69826438291503) (lf 1376284))) (node (node (node (lf 9739988966106397196292) (lf 139650191573046) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 11215908654132681342992) (lf 990910679573102740) (lf 141304359002305)) (node (node (lf 47830433718279) (lf 131956697071716) (lf 47830433718279) (lf 47830433718279)) (lf 35738221977629) (lf 12913288357932669026382) (lf 3326247)) (node (lf 999903581619568790) (lf 811075) (lf 62129454243941) (lf 3260783)) (node (lf 92919941079177) (lf 15906513101) (lf 62129856946257) (lf 17046683676)))) (node (node (node (node (lf 1204359) (lf 17046986878) (lf 1204359) (lf 1204359)) (lf 1433763) (lf 16040714439) (lf 811091)) (node (node (lf 97316511015049) (lf 15302418532) (lf 97316511015049) (lf 97316511015049)) (lf 3691421747) (lf 136903762043033) (lf 9482770504547611443392)) (node (node (lf 14429642887) (lf 139654083887216) (lf 14429642887) (lf 14429642887)) (lf 11732417495893935570990) (lf 53332689952801) (lf 3244351)) (node (lf 12953329809) (lf 56630687948871) (lf 893035) (lf 123154966773776))) (node (node (node (lf 11074084997) (lf 17047027838) (lf 11074084997) (lf 11074084997)) (lf 15906218149) (lf 6510223377) (lf 17249018073)) (node (node (lf 29138736029715) (lf 125358553464916) (lf 29138736029715) (lf 29138736029715)) (lf 34638307680295) (lf 1810525) (lf 3178765)) (node (lf 720660063086346376) (lf 17114325175) (lf 59930162520133) (lf 3293515)) (node (lf 55528894275589) (lf 57179302821896) (lf 139104396091597) (lf 117657945423896))) (node (node (node (lf 11208351879) (lf 105565330604086) (lf 11208351879) (lf 11208351879)) (lf 12819226791) (lf 5704933395) (lf 69827176415294)) (node (node (lf 83418980732527781374738436) (lf 139652339056726) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 4094124059) (lf 139103053717709) (lf 3211553)) (node (lf 33537319477269) (lf 141300197728433) (lf 495453140528414758) (lf 3293535)) (node (lf 100617059377319) (lf 1053962173398220994) (lf 140203907735783) (lf 548892))) (node (node (node (lf 92919001391241) (lf 117660629778496) (lf 92919001391241) (lf 92919001391241)) (lf 97318524493969) (lf 51682885648454) (lf 141304358904033)) (node (node (lf 10256632912558071889926) (lf 15435915366) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 11658617006051033448476) (lf 15101321435) (lf 3260715)) (node (lf 18143888220177) (lf 5704884293) (lf 7584161895) (lf 3252619)) (node (lf 97318121808009) (lf 14832738445) (lf 508967238281003088) (lf 12215148598)))) (node (node (node (node (lf 1597587) (lf 1376323) (lf 1597587) (lf 1597587)) (lf 1053944579064430754) (lf 1712209) (lf 2072825)) (node (node (lf 1204243) (lf 1925187) (lf 1204243) (lf 1204243)) (lf 3691405331) (lf 1117015867454570708) (lf 3195139)) (node (lf 18143619768341) (lf 140200686117051) (lf 53332622835744) (lf 3227973)) (node (lf 123705863905425) (lf 127008023044231) (lf 1941739) (lf 131951059927056))) (node (node (node (lf 11074183301) (lf 13087703092) (lf 11074183301) (lf 11074183301)) (lf 3288719399) (lf 132506252353743) (lf 8523833403)) (node (node (lf 46732801122323) (lf 131955623329876) (lf 46732801122323) (lf 46732801122323)) (lf 34088551858198) (lf 53332555767885) (lf 3178773)) (node (lf 972865490711134344) (lf 35738356260913) (lf 486445941139456068) (lf 3162451)) (node (lf 95119098552453) (lf 745549) (lf 8855504637150434525356) (lf 10201423896))) (node (node (node (lf 13356032135) (lf 123157516910646) (lf 13356032135) (lf 13356032135)) (lf 16040583343) (lf 102157552558725185994768402) (lf 140754603065566)) (node (node (lf 117108257235077) (lf 15772418144) (lf 117108257235077) (lf 117108257235077)) (lf 4501284810151336230938) (lf 53332690034775) (lf 3195173)) (node (lf 51131384569877) (lf 1153027620231151776) (lf 128108608413863) (lf 3309923)) (node (lf 127004935774343) (lf 7315529805) (lf 140203907735727) (lf 15033171996))) (node (node (node (lf 112711552868493) (lf 12885778496) (lf 112711552868493) (lf 112711552868493)) (lf 106114751766697) (lf 122610110881991) (lf 141304224751841)) (node (node (lf 100615582834835) (lf 16913317990) (lf 100615582834835) (lf 100615582834835)) (lf 106115557138605) (lf 140202833862863) (lf 3211569)) (node (lf 53328528777233) (lf 6778560517) (lf 8121032805) (lf 3309947)) (node (lf 1044931881915957412) (lf 7449747535) (lf 141303419363505) (lf 14227767331)))) (node (node (node (node (lf 2483101701) (lf 15033761888) (lf 2483101701) (lf 2483101701)) (lf 3288702989) (lf 62128917192783) (lf 2072805)) (node (node (lf 1812127763) (lf 16107724912) (lf 1812127763) (lf 1812127763)) (lf 29140480991253) (lf 6376104027) (lf 3285391)) (node (lf 17593863946260) (lf 12953575599) (lf 8302034753247350751392) (lf 3211591)) (node (lf 319523) (lf 7047012421) (lf 62129722662957) (lf 10200776728))) (node (node (node (lf 2617319431) (lf 125356405981236) (lf 2617319431) (lf 2617319431)) (lf 3154436111) (lf 123709085556881) (lf 1153060608667254972)) (node (node (lf 29138736029701) (lf 123159664394326) (lf 29138736029701) (lf 29138736029701)) (lf 104465886920854) (lf 12839366271999406604316) (lf 3277079)) (node (lf 1270064576834273307) (lf 35738289143856) (lf 1062977070777794724) (lf 3178845)) (node (lf 125905424130181) (lf 1679555) (lf 62129856897103) (lf 16912678936))) (node (node (node (lf 13745036271621) (lf 15772074038) (lf 13745036271621) (lf 13745036271621)) (lf 62126769446959) (lf 50583239802948) (lf 140203706269886)) (node (node (lf 1237015) (lf 139653010145376) (lf 1237015) (lf 1237015)) (lf 35738222026805) (lf 69825498701903) (lf 3162407)) (node (lf 14966595739) (lf 1597507) (lf 1071984270166769830) (lf 3309933)) (node (lf 8486322024707362447522) (lf 6241755149) (lf 8855513644349823500462) (lf 1925148))) (node (node (node (lf 11745239183) (lf 16913006656) (lf 11745239183) (lf 11745239183)) (lf 132504104607917) (lf 999917878962077846) (lf 141304224555201)) (node (node (lf 14429659287) (lf 16643981419) (lf 14429659287) (lf 14429659287)) (lf 1564735) (lf 14967070935) (lf 3326257)) (node (lf 53330676293657) (lf 97926681115943859833552900) (lf 136905372803303) (lf 10939924496)) (node (lf 1044931881915941000) (lf 7449862223) (lf 9445818464107210014896) (lf 15302156388))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11ba31dc5950c75 0x136c23749178712 0x30c08f4919871e 0x247622584709237) (w 0xc5e18b8321042d 0xa9248fc60b0c9d 0x248e14789218186 0x6ca492c50308f9)) (q (w 0x1c34986950daa 0x24a6074811e924f 0x48a495c5bd0c99 0x183415b492d80ca) (w 0x13e427783ce925f 0x24ce30984709263 0x118249ac28f056d 0x3fc24049378896))) (q (q (w 0x3d407d80189273 0xb9c05d82a49277 0x212c2d4883e927b 0x188c488493f908e) (w 0x19dc43849418c3a 0x1a1443f49438cf2 0x21fa4a1c94311ba 0x4da4a2c8dd0326)) (q (w 0xc7c10b4947831a 0x62c09b4315862a 0x2526294854c863f 0x252e46d819310f9) (w 0x19b6336866110fd 0x19b448a86791101 0x2536310882c8cf3 0x1dcc394494f9036)))) (q (q (q (w 0x206c249881e92a3 0x2556225846e92a7 0x12024abc6730a41 0x15b42f949598a0e) (w 0x63418f887092b7 0xc8c32d495d826e 0x2586307846e92bf 0x2444489866710f9)) (q (w 0xc6c43349638cf2 0xcbc15f49658646 0x25a6307853a92cf 0x12024b5c32f0585) (w 0x182c325496d89ea 0x118a4b8c46f12df 0x239410b49738896 0x25d60d281b5037a))) (q (q (w 0x1ad24bbc3070c9d 0x15a4468469f8d3e 0x1b163b986c48d6b 0x3c24bcc6bb01dd) (w 0x9dc10b497b8d76 0x25fe14782a692fb 0x8fe121823f0569 0x212a4c0c2ff0689)) (q (w 0x261630e89838c2e 0x22e2351c6a30d81 0x261e30b86c18c42 0x262631186211071) (w 0xeec37887510e5d 0x185c424498b840e 0x74c162498d8c46 0xff42018970931f))))) (q (q (q (q (w 0x100e17f82c287fb 0x25c60c5832306b5 0x1bce10386a70de5 0x264618d81d3057d) (w 0x24e24c9c32302d1 0x1dbc35e49398a0e 0x26562de86508d7b 0x3bc361c6a70d85)) (q (w 0x26661158216932f 0x228640488a10031 0xafa4cdc5af0c7d 0xc9c10b499d839e) (w 0x268618d82c2933f 0x268e41e81991065 0x26960d281a703f5 0xd124d3c59b0c7d))) (q (q (w 0x13d423f49a9860e 0x26b631a864e9357 0x14724d7c18b025d 0x184c23149b1899a) (w 0x1bc637882069367 0x26d60c684fb0a49 0x19424dbc40f0bc5 0xa141ad49b98b76)) (q (w 0x64c27d89929377 0x1fec444893a9327 0xb143f7493b81fe 0xc1c15a49bd834e) (w 0x270630982a4937f 0x270e1dd89510ec5 0x18344bb49c58b92 0x1a624e4c9bf138f)))) (q (q (q (w 0x1c37689cb8ede 0xbd417e8216939b 0x1c4e5872a85eb 0x70c15c42fd8776) (w 0x273e14782a29397 0x117a4e8c4dd08dd 0x185c3df49d386e6 0x275e25c879e93ab)) (q (w 0x184415a49d98a32 0x277614782b493b7 0x1a924efc5750755 0x183c29b46a58d4e) (w 0xeaa4f0c45f0d4f 0xc1c4ee49e386e6 0x12e4064846093cb 0x27a60d482a693cf))) (q (q (w 0x1e7a4f5c42d0a2d 0x141c32b49ed8192 0x27c61b9887293df 0xe624f9c2ff13b9) (w 0x141c20689f586d6 0x10b428c49f780ae 0xf3a4fdc17f13f3 0x18142ff84070b66)) (q (w 0x27dc32b49fd86d6 0x8b42fe49f78ab2 0x11dc32b49ff8c0a 0x10341cc4a018c66) (w 0x11d2502c6571407 0x48a503c4dd01d2 0xdcc2324a0981be 0x283605e87c89417)))))) (q (q (q (q (q (w 0x282a507ca0b10b1 0x1a640034a118186 0x184c23046998d36 0x5f428c469b854e) (w 0x18141f385b89427 0xdcc41f45b98bfe 0x1d8c3b98696942b 0x137c2c885c9000e)) (q (w 0x25dc32681a101ca 0x216250bc2b50576 0x8ec1a24a1986e6 0x28760e882169437) (w 0x1f2250fc0c312fd 0x137c3274a2182e6 0x27364e682069447 0x284a512c9f108c9))) (q (q (w 0x10bc28c4a13885a 0x28a630682a4944f 0xeaa515c9f9108d 0x1bb41034a2d885a) (w 0x1cae39583ba8ddb 0x85a517c1730a31 0x10b44f14a3185e2 0xdcc4ef4a338aea)) (q (w 0x23ac33088ec93bf 0x1984334890c946b 0x245433a890e8cd3 0x5fc4fc8a378cd2) (w 0x185c48a46798cf2 0x19e633c8a011473 0x280451dc4b90fcd 0x28ca51ec5590aae)))) (q (q (q (w 0x28d451b8a3f8706 0x15642ab8679147a 0x28d625c84648cf3 0x119233cc6190cf1) (w 0x290625c8a3d817a 0xd12521c4b913f1 0x30c1534a4584ca 0x5fc0b987cc948f)) (q (w 0x28360618a0c9493 0x492525c60d0c9d 0x293e0608a4d80c6 0x285a528c4b708bd) (w 0xa5c3268a4f1436 0x70c2a089bf0c1a 0x2194183817f1146 0x1a543498006942f))) (q (q (w 0x19e650b86788d27 0x19e434ac1d51059 0xd740c784468cf3 0x18142dc82310b66) (w 0x186441682850bfe 0x155c34189050a12 0x19e443f83950ab2 0x277c47545b3921a)) (q (w 0x16cc21683830c32 0x16e618d83528b67 0x16ce4ea86170b65 0x1f9433cc4b908c1) (w 0x286e0748472942f 0x1a54225838310ca 0x16ce2d988cd13aa 0x145234ac2dd06a5))))) (q (q (q (q (w 0x13744aa4a4f8972 0x295606f847494a7 0x20ba52bc18f06a5 0x2ac08f4a5983aa) (w 0xe9c28c4a5b81be 0x1f2a52ec12508ca 0x12e43ea4a5f8972 0x16ce30b85b294c3)) (q (w 0x27aa531c28f0571 0x17ac28b4a6582fe 0x29a6309847294cf 0x492535c32f0cbd) (w 0x16cc45d4a6d817e 0x15c4fa45b38c2e 0x29c6132834694df 0x16ca539c4dd0a25))) (q (q (w 0x5e452145b38c36 0x32425c893694eb 0x29e630b882c94ef 0xfa42224a7b83aa) (w 0x2452222c0930122 0x103432b8a5394a6 0x15c1b583830732 0x186c45d88cd0ab2)) (q (w 0x123c31943998c2e 0xe662d985570732 0x243434189e510fd 0x279253ec1c3085a) (w 0x277c4864a7f8386 0x29f453f887f0d06 0x23ac30d88bb0706 0x29f630b88650c32)))) (q (q (q (w 0x16cc53e89391229 0x18bc4c28a7b0c2e 0x28fc33445b38732 0xe642d988cd14a6) (w 0x186430d88eb1176 0x5921ccc3830c2e 0x32423245b3814e 0xdac23d8a028c5f)) (q (w 0x19a602c812e88f7 0x25461dd89510e91 0x37c2394a0389d2 0x294e0bc87d2947f) (w 0x1f2253dc0fd12d5 0xbdc5184a7d82f2 0x2a0624a86329463 0x28045024a8391be))) (q (q (w 0x280602b8a8306d6 0x22f4502c44b1435 0x18cc2458491119e 0x1f0446f88670706) (w 0x15641cc8a0113ee 0x12464fb8a590aae 0x11ca4fbc60b08c5 0x3243f34a018896)) (q (w 0x237c33b891494b3 0x119a33bc4910732 0x101c28f4a8386da 0x2a1e05d87d6950b) (w 0x19dc330866b11b9 0x17fa248c3990922 0x153233bc60507ce 0x2a2e2398a898c1e))))))) (q (q (q (q (q (q (w 0xd6c1ab82731461 0x2a3e05e87ca951b 0xd5c1ae827d062d 0x2a4e21883b09523) (w 0x192a54ac07f0125 0x176c10b4a978b7a 0x2a6e278847c9533 0x118a54ec4eb08f9)) (q (w 0xaaa54fc37312d2 0x28c2550c35d0456 0x196a551c2f9120a 0x27c42314aa589f6) (w 0x2aa6294854e954f 0x2aae02a80570589 0x262a556c40f0bc1 0x1542557c5c50b8e))) (q (q (w 0x12bc28e4ab18c1e 0x2ad613a835a9567 0x24c255bc6090a99 0xc52498c837108a) (w 0x2ae61ab835d04fe 0x26f255dc4f50a49 0x13c42924abd820a 0xe0c2b14abf886e)) (q (w 0x120c2ab82c49583 0x2b0e06f82c48aaf 0x2b1609b802d0265 0xd6a563c57f0c65) (w 0x9f418a4ac98492 0xb0a565c35706ba 0x9fc10b4acd81be 0xd5c1ae83130632)))) (q (q (q (w 0x2b465588472959f 0x85a569c38908e9 0xc741604ad58626 0x2b66243848095af) (w 0x2b6e016802f0555 0x22c256ec48d026d 0x11ca56fc8b70b7a 0x92c4cc4ae18712)) (q (w 0x266621883b28497 0x1a1f3c3e70a4d 0x13cc23f46a58d4a 0x2b962bd856095c7) (w 0x267a573c3890aa5 0x93c162432d865a 0x10dc302499f8586 0x10c42de85f295d3))) (q (q (w 0x2bb6279848095d7 0x70c577c2ff057d 0x2bce2de85f095e3 0xcac15f825102d1) (w 0x2bd612482be84a3 0x154257bc32d0585 0x2bee1c48af98a52 0x24257ec31d0585)) (q (w 0xd6a57fc04b009e 0x2802580c193062a 0xab455e4b038712 0xbec1798216957b) (w 0x2c141268658960b 0xc6457a835a960f 0x2c262dd856295eb 0xd72585c31b057d))))) (q (q (q (q (w 0x196a586c2f704fe 0x23aa587c2170652 0x69c0ef4b1186e6 0x178e2cc85e283bf) (w 0xe6a2efc5990bbd 0xda41c0439b86d6 0x7760d381dc86d3 0x7820f1c1a703c5)) (q (w 0x16642f041e1834e 0x16de2cb85b68703 0x26da0e0c1a50381 0x69412545e18b32) (w 0x26de2cc8aac8497 0x169a2d0c58f0b41 0x163c2d245a78b1e 0x168e2c785a28b4b))) (q (q (w 0x7220e6c19f0399 0x67c0e541c9833e 0x72e0d08298833f 0xdfa14cc36508ad) (w 0xd8c1c9437f86c2 0x6c60ce81b08727 0x173222bc5910b95 0x16442e445cb8b22)) (q (w 0x14ae2c9852a8b93 0x26420d9c19d0365 0x15ac57d45cd821a 0x27f610689fc9323) (w 0xff2556c18f1595 0xd3c58343fd89c6 0x2abe2c88aae869f 0x249a565c56f15d5)))) (q (q (q (w 0x1a840034927833a 0x1a5e34b80068d43 0x81a003c69d000d 0x1bac103469d8dd2) (w 0x81e37782068dd3 0x72a375c7010395 0x1c9c1dd41cb8e06 0x1c0639483ba8ddf)) (q (w 0xeea381c72d0775 0x1cc41dd47278e5e 0x1ca639c82988777 0xa62396c73b0531) (w 0x1cdc14c472f8e7a 0x1cc63ac852a8533 0x14aa39bc7570a55 0x1dd431d452b8eaa))) (q (q (w 0x1cee3bc863a8e73 0x1ae231dc7770c75 0x1dc436f46b98ee2 0x1c763b8871c8dbf) (w 0x1bba34ec7710d39 0x1dc414c46ef8ee2 0x14ae3b8852a8533 0x1a5a36bc7730dad)) (q (w 0x1dcc37446978ee6 0x1bae3b986ea8dd3 0x1b62380c7730e01 0x1dbc37146d98ede) (w 0x1c5e3b787168dc7 0x1ca2390c76f0e41 0x1da43b347298ede 0x1bee3b486fa8e7b)))))) (q (q (q (q (q (w 0x81a003c769000d 0x1da438142078ed2 0x1c663a887188e07 0x1cd2391c7510e45) (w 0x1d443a247358ea2 0x1d3e3a8874e8e8b 0x1c9a350c7510d41 0x1c4c36e47278ea2)) (q (w 0x1b2e38986ca8dbb 0x1ab2373c7130dcd 0x1c4c38546ad8e26 0x1b4e38986d28e17) (w 0x6237fc7130dfd 0xf1400c47139136 0x1d4644c8018878b 0x621afc35f0031))) (q (q (w 0xefc00c436b86d6 0xf2e1e58018877f 0x623aac8190031 0x221400c4757911e) (w 0x1d9e43580188eb3 0x623b4c8a50031 0x227c00c476f9152 0x1dce44480188ee3)) (q (w 0x623bac8510031 0x1eac00c47779126 0x1eae44680188ef3 0x6240cc8370031) (w 0x1f4400c47898f12 0x5e00b83ce8033 0xf3a3e8c7f5079d 0x4c1e7400d801a)))) (q (q (q (w 0xf3e40287d08027 0x1d42389c8050e25 0x1fcc1af47519006 0x1cc60d1873086bf) (w 0x14aa39bc1a30e6d 0x1fa43aa41a38346 0x1d563ff87568a57 0x1d9a3abc7f90eb1)) (q (w 0x20343b447598fe2 0x1da6407876e8ecf 0x1dca3b7c8070ee1 0x1fbc3ba47718ff6) (w 0x1dd640087768ee7 0x1eaa3bbc7a10ef1 0x1fb440c47798ffa 0x1dfe3bf87888f57))) (q (q (w 0xd3a00cc7c50031 0x1844153434f8692 0x1f4617387e48f13 0x1fd614982911399) (w 0x3400980171141 0x7542b048199202 0x214614782a4906f 0x118a435c2e7068d)) (q (w 0xe2442048858192 0x114c1c586989113 0x2102446c47108ea 0x23b2447c8470b7a) (w 0x15cc430489386e6 0x15dc476489990b2 0x227e2bb88589137 0x2432452c577115d))))) (q (q (q (q (w 0x22da454c8eb0ae6 0x1472575c8af0ae6 0x15dc41f4afb886e 0x2c4e2bb88ea960f) (w 0x7ec16083270495 0x92e0ea858103fa 0x157258ac5cf0cb1 0x141c4af4b1783aa)) (q (w 0xd3c190835a9633 0x9f456a4321960a 0xd3e1ae835704e6 0x9cc56ac31906b5) (w 0xd5a58dc34f160a 0x16ec32643218642 0x113c22682fc963b 0x2c7e21683b285fb))) (q (q (w 0x183c15581a90a75 0x2c86232845f0156 0xa92591c4d50909 0x9cc10b4b259366) (w 0x38434c427384fa 0x2c9e17f835284fb 0xeea4d6c4d91359 0x185220fc41f0852)) (q (w 0x16742f746458c8a 0x2cae32485169653 0x2cb62c785910be1 0x2cbe07980070d7d) (w 0x169a598c117056d 0xada599c7270ebe 0x2cde0708b35852e 0x117a59cc1111341)))) (q (q (q (w 0x136428a4b3b8962 0x196a59fc4b1167b 0x14c430a4b418a0e 0x2d1630982b69687) (w 0xbbe17782070e0d 0x2cf25a3c6671631 0x2b43504b3d8966 0x2d2e2de854c9693)) (q (w 0x5c3ac4b4d8a52 0x17d25a7c00d0026 0x183415a4b518a6a 0x2d5606f848096a7) (w 0x242400680130ed1 0x2d66333865a96af 0x14625adc4af08c1 0x39413e4b5d8852))) (q (q (w 0x2d7e333895e84fb 0xb2c18882070e21 0x1c4614a86148623 0x2d8611c823b0c99) (w 0x2d8e1b2836108bd 0x2d9611c823b0ca1 0x2d9e377875b0b49 0x2da62c7822107ae)) (q (w 0xec25b3c58f16cd 0x2d4c5b04b6b8706 0x16925a9c239046e 0x198c32b4b6d8442) (w 0x2dc6197865a96df 0x1d9a5b9c6630cb5 0xeea5bac1130216 0x8dc15d4b778dfe)))))))) (q (q (q (q (q (q (q (w 0xde44f04b798472 0x2df6283888096f7 0x2aa25bfc0450aa1 0x14e25c0c23b046e) (w 0xde417e4b838a52 0x2d8e5b1846108ca 0x2e161fc83ff0a99 0x2dfa5c3c2f90fc9)) (q (w 0xcbc5a04b7f8086 0x2e2e28389149713 0x14da5c6c5cf0c09 0x10643954b8f8a52) (w 0x2e4e18e83549723 0x2194427867d10c1 0x2e5e1ee8b66972b 0x2e661ec83dd0a79))) (q (q (w 0x1d0c05880ad0981 0x2e6e39587030d32 0x163c5b686f30ec1 0x16542c8864a96db) (w 0xc0c31b864e973b 0x198c333887a973f 0x220433e890e9743 0x19c448a4ba19742)) (q (w 0x2e865d0890d10fe 0x19725d1c3dd0a6d 0x18a445d4ba58b9e 0x2ea62948b7e974f) (w 0x137c28b83f70c95 0x4f6362813c9757 0x11825d6c42f0765 0x1d525d7c0b10142)))) (q (q (q (w 0x2ec600680170026 0x2e9a5d9c3d308bd 0x20345514ba78c46 0xbfc3274bb585f2) (w 0x2ee608882c6976f 0x2d3a5ddc4d508fd 0xf5c4f04b4f90f2 0xe0c5dd4bbd87a6)) (q (w 0x24545c5895e9777 0x163c2c9853692bf 0x2f0631b864c977f 0x195a0adc14102b5) (w 0x1db42e44bc38baa 0x197c15e8484978b 0x7660ec855c978f 0x5c00680130ee1))) (q (q (w 0x2e7c4c54bc9918e 0x2f36226845e9797 0x19624e3c9c7056d 0x2f3e338827f062e) (w 0xd625e8c377075d 0x134a144c289031e 0xfd428a44d3878e 0x2f56198865a97a7)) (q (w 0x2f5e26f84d90e4d 0x2f6626f84d90e55 0x2d5a59dc44d1675 0x22f25abc909002e) (w 0x4444b54bdb8a0e 0x9fc13a821697bb 0x2f86217851697bf 0x37c5f1c3830909))))) (q (q (q (q (w 0x271e18389c697cb 0x177a5f3c4d50a2d 0x2fa632d865704ae 0x145a5d6c0651759) (w 0x2fae20c83ab07f2 0x5aa5f6c3f51405 0x2e041a2416b828e 0x2fc6283865e97df)) (q (w 0xeaa5f9cb850a2d 0xe0c1d64bf5870e 0x2f4e5e98518875b 0xad25fbc05903f1) (w 0xae25fcc305038a 0x1a8413e8bfb838e 0x15325fec6f10dda 0x2fcc5ffc3f707e6))) (q (q (w 0x30063b1845697e7 0xb02601c38d0391 0x296c1614c05839e 0x301e27e847c94b7) (w 0x1192604c2270361 0x1572605c37d0182 0x3036320855b0922 0x15562aa840f0735)) (q (w 0x144a23dc05508f5 0x1afc0774c0f885a 0x5f45f04c11800e 0x30560bc8a4e9827) (w 0x2a8260bc0df057d 0x2a86339831705ee 0x4dc06e800f00e1 0xa36116828c80e3)))) (q (q (q (w 0x18fa190c31d0641 0x2b52146c35d051a 0x2b3c1798b0517be 0x2f3e2e78bce959f) (w 0xe6a60cc373075d 0x120c2788c1b809a 0x3fc4b64c1d8902 0x3243e34c1f891a)) (q (w 0x308e08284809843 0x309641085731051 0x1962190c6670641 0x19f45674c278cce) (w 0x30a60828482959f 0x120c240840d0735 0x16fc1c3854c9857 0x2c3418b8356985b))) (q (q (w 0x30c62b88822985f 0x30ce09980490271 0x245a61ac08302d1 0xafc0e18ab19562) (w 0x30de56982ff01be 0x157261cc5791051 0x180a1ccc55b0732 0x28f261dc59b082e)) (q (w 0x10b42fa4a3d86e6 0x30fe2e0864a987b 0x1a92620c22716cd 0xeec44680e301ce) (w 0xff42024c438e56 0x1caa1fec5c1070a 0xdcc29d44058db2 0x311e311882c988b)))))) (q (q (q (q (q (w 0x118a624c0651331 0x1945494c4b86e6 0x2c6e0cd8b1a9527 0x118a626c1130905) (w 0x135c28a4c4f8d4e 0x127c252846098a3 0x31560b9811e98a7 0x47a62bc0bb023d)) (q (w 0x5e44fc4c5982fe 0x3176147861498b7 0x5a262fc4dd1829 0x118a630c65d04b2) (w 0x1f3a631c36106ca 0x20d4631cc630192 0x228c31086231106 0x319e31088a298cb))) (q (q (w 0xd841b185791459 0x319e633888298d3 0x19ec635c4430a45 0x31be0de82aa98db) (w 0x1c42638c5cf0cad 0x122449c471185a2 0x2a162788a8498e7 0xa9263ac1e50ab9)) (q (w 0x31e60648c7785ce 0x62c0994c7b851e 0x31fe27d865c98fb 0x25b2640c6d90365) (w 0xa3c49e4c8381be 0x32161738340927b 0x492643c307067d 0x322e05e8c8980ca)))) (q (q (q (w 0x120a646c18b06ad 0x25b2647c481081a 0x1bc097496d8916 0x196a649c1891923) (w 0xc1c1a04c958cc2 0x326616c865a992f 0x326e24a86850c65 0x327623e80550901)) (q (w 0x11ba64fc0530905 0xa92650c36506c6 0xc541a94ca38156 0xf9e1f3863e994b) (w 0x4ba653c1710681 0x13ec2914ca981f6 0x32b614286069957 0x32be07c80d10151))) (q (q (w 0x220a658c4eb0959 0x102c32e4cb398c6 0x6342924cb58812 0x32e60cc8524996f) (w 0xa3c65dc307056d 0x17ca65fc0e9197b 0x330e1328cc18862 0xd02662c1a90a7d)) (q (w 0x3fc0984cc782f2 0x332e1cd847c9993 0x17d2666c1d50589 0x90422b4ccf8b36) (w 0x2ede5db82be99a3 0xb0a14fc29f0c29 0x6340994cd3820a 0x335e082894699ab))))) (q (q (q (q (w 0x4ba66cc04d1851 0x13cc32b4cdb81fa 0x2f0e27b8bc299bb 0x2d2e1b383631695) (w 0x169266fc5710a99 0x24cc15c4ce1844e 0x3400b875699c7 0x2732672c8b50026)) (q (w 0x2fe415c83010132 0x9341c049cd856a 0x25f6136897c99cf 0x33a61ee849f0775) (w 0x33ae185830d1315 0x15342a882410391 0x81c38382ec99db 0x145a677c2450596))) (q (q (w 0x30b2678c3b10236 0x32c3524c2d8ade 0x5c3bb4cf3816e 0x33d63dc800d0026) (w 0x32c22d9c0a50b65 0x19945524cb1898a 0x15c42bc88f299ef 0x3a449982b699f3)) (q (w 0x33ee05d87e09267 0xa9267ec0fd057d 0x125c09947f58fea 0x11bc1ce851299ff) (w 0xa4c0158c109a03 0x117415282a9051e 0x414246847e9823 0x34162be88369a07)))) (q (q (q (w 0x1cea640cc810dd9 0x10542ef4d07894e 0x11c239441584b2 0xb02684c0ed0572) (w 0xe0c23a4d0b83aa 0x301618c8c049a1b 0xb124c7c113131d 0x188c4054d0f8222)) (q (w 0x344e0b8811e9a23 0x73c68ac32b057d 0x25be4b784709a2f 0x1cb25a0c2ff1681) (w 0x62c6524d198e06 0x346e0b78124994b 0x2c3451883171569 0x270c22b4a31985e))) (q (q (w 0x157420789f49387 0x3032617c837156b 0x3243e14d1d8b9e 0x1fac0ce81a1054e) (w 0xb744d3419d9a22 0x1f0e25b8b5c8343 0x2c123f5c0c308c1 0x9bc54a4b5d8bae)) (q (w 0x2a56204852684df 0x6743fb86211015 0x1fde31a8614833b 0x3472405c31d184d) (w 0x5fc1a34d118afe 0x347e24586329a3b 0x178a690c1051999 0x348e2ff86070816))))))) (q (q (q (q (q (q (w 0x34962d7843d0c0d 0xd721f3c4cd07cd 0x1641d94d2785ba 0x34ae26a89ea9a53) (w 0x1cc239bc3670e6d 0xd9c0d1473186ce 0xd9e3318b148347 0x2aa257cc56915f1)) (q (w 0x15a45d44d2d8ad2 0x33a62c78ce89a5f 0x2e0a5a6c5671699 0x17b45b44b838ad2) (w 0x2da60078c2a8bdb 0x28c2599c58f1665 0x19fc58d4a318ce2 0x134e1de84d29637))) (q (q (w 0x293a1fec4e307f9 0xf545de4d3182e6 0xff620d83fc977b 0x34ce25884b70775) (w 0x2d260ce80b91691 0x118a69ac111109d 0x2d9c17e8635053e 0xf5c113801f007e)) (q (w 0x2d3457c83ab075e 0x15a429485370a76 0x1cc430a429f833a 0x34e60d782a69a6f) (w 0x195a69dc44b13a5 0x19bc6354d3d8cca 0x34fe074891c98d7 0x274c2318cf31a65)))) (q (q (q (w 0x38c2394d41833a 0x35161c48d4388a6 0xad26a3c4990a41 0x153a6a4c2cb059a) (w 0x276e11d823913b6 0x14a46a5c3890a99 0x353e07481209a9b 0x154a5d8c8e51761)) (q (w 0xe2c2de84730086 0xeec39386a50e6e 0x35460ce860f07fa 0x24526a9c60f08c1) (w 0x35563df886514f6 0x355e007800901b9 0x3566380874909cd 0x14da6adc4af0a31))) (q (q (w 0x183c1b88d5d8b3a 0x3ac14b82b89abf 0x358e12085ca9ac3 0x67434986b70199) (w 0x25541fa83b09acb 0x3440994d67870a 0x66409c4d6981f2 0x5dc28c4d6b8926)) (q (w 0x15e42bb88e69adb 0x26be06c89ae9adf 0x1e5e216842f0f2d 0x35c607d80f50ef1) (w 0x2a662b185991531 0x183c29d8ce10a6d 0x3400b877e99c3 0x14826b9c7950026))))) (q (q (q (q (w 0x3b46b24a95952a 0x12126bac0e901d6 0x12942894d7789e6 0x9042f94d798942) (w 0x182c61f4d7b846e 0x35f61918aa4987f 0x2cca6bfc1d515ad 0x36062f785f30442)) (q (w 0x3c2396c4a50e59 0x360e15b82b50086 0x14e029805708fd 0x14e41ed859f1315) (w 0x192a6c2c19d0a76 0x19326c3c63509c2 0x138c4c54d89925e 0xeaa6c5c19d09c2))) (q (q (w 0xa444904d8d8aee 0x363e3328b709243 0x364628b83d50a29 0x1a4a557c19d155d) (w 0x6740034693833a 0x1a5e0ce8696800f 0x1a9217ec19d05f9 0x67434c46a5833a)) (q (w 0x1a860ce86a08d33 0x1bca378c19d0de1 0x67437646f3833a 0x1a760ce869c8ddb) (w 0x81a374c19d0dd1 0x6744464207833a 0x2d8e0ce8b62911b 0x2f2a597c19d165d)))) (q (q (q (w 0x6744c54bcb833a 0xbbe0ce82ee9317 0x2db25cdc19d1735 0x6741884b6d833a) (w 0x9f60ce827c8623 0x310a5fec19d17f9 0x6744e64c43833a 0x33be0ce8cee939b)) (q (w 0x3042675c19d19d5 0x6743fa4c11833a 0x33ce0ce8cf28feb 0x14da0cec19d1901) (w 0x1bc3c94c8186e2 0x1b940cf4d938f6a 0x1c0c3a14d958d42 0x366635086f09b2f))) (q (q (w 0x15726cdc6d50365 0x7d26cec1d50afa 0x10bc3cd4d9f80de 0x178e2f186009b43) (w 0x7226d1c6a10db5 0x17ca6d2c6ed0dc6 0x4c3bc4da7885a 0x36a646b8017001a)) (q (w 0x309a6d5c6a50775 0xbc0fb4b5d96ba 0x2ec3e94dad83fa 0x69c50e4daf8186) (w 0xa940138926943b 0x8b41ac4db18546 0xa8429e422d8462 0x8c61b9857708c6)))))) (q (q (q (q (q (w 0x36ce271838508dd 0xe241c58cf30e61 0x25e634b89789b6b 0x39c00f821b0fe9) (w 0x36de08f81250552 0x15826dcc1ad0545 0x35920ebc1d7072e 0x106417e4d658132)) (q (w 0xdbc1ba851908c2 0x136c26b872a9b77 0x36fe11d85c89b7b 0x209a6e0c36f1b55) (w 0x3a415b4dc38b06 0x7542b14dc5851e 0x18be31787de9b8f 0x23f46e4c285104d))) (q (q (w 0x373614188269b97 0x24126e5c5791b95 0x373e2cb84af0c7e 0x18ba6e8c04d13e9) (w 0x12bc45a8bb106e6 0x241431f86210c3e 0x165c1e683c90786 0x15721a4c34b0692)) (q (w 0x1884482434b8af6 0x16640f88c748c5f 0x157402b855a83e3 0x2aac2b14c758b32) (w 0x209a6e9c59903b6 0x375e2b18dd583da 0x21146ecc6231209 0x67a1a4c3491bb7)))) (q (q (q (w 0x4141624ddd8482 0x4dc03488269bbf 0x378e49a885e9bc3 0x379609b80a50271) (w 0x379e07b81010e25 0x24126e6cdcd0f29 0x37ae4808de98c2e 0x4826f6c4b90a31)) (q (w 0x166463f4def8186 0x35ae06b8d6a9be3 0x37ce15280bb0fbd 0x24142cc8349184d) (w 0x37de06b81389beb 0xa0c6b9825b1595 0x24241e183cd0792 0x209c14288fd1bea))) (q (q (w 0x37d61c483aa9597 0x23c26fcc19b0a4d 0x347a6e1cacb1b86 0xe644fa88d70d0a) (w 0x16646e1855b18ea 0x1a1656588f10792 0x338a68fc3830abd 0x16642ad4dc381d2)) (q (w 0x19414187949bf7 0x24046e583b1104e 0xe0c2ad46858d0a 0x23c26ffc6851bfb) (w 0x38062cc8acb0ab6 0x373647e84311b99 0x165c34284170bfa 0x33d470083830b32))))) (q (q (q (q (w 0x38061e183c9079a 0x380e091816f0fbd 0x16645658dd711e1 0x37246e64dd79c02) (w 0x33d46eb83830d0a 0x37361e183c9079a 0x2956163838314a9 0xa0c6b984310d09)) (q (w 0x2b041e683c90786 0x17ec47e882703da 0xf3467a8dcd0b32 0x2b2c47883c30792) (w 0x23f42188dfe8bf7 0x166414182851ae6 0x33d456588f10bf6 0x209c1e183c9079a))) (q (q (w 0xae43098a1a8bf7 0x326c1cc8da88d0b 0x165c0f8853e9937 0x326c6e589009b9b) (w 0xf3456588f10bf6 0x326e2cc83c30792 0xdb42188dfd0755 0x2b2c47885991b9a)) (q (w 0xf341e482831ae6 0x188445a4dcb8786 0x375e1c189df1b9b 0x166456588f10ab6) (w 0xa0c6b98431120a 0x23f464d8dcb1762 0xf241e183cd1b92 0x379c1614c9b904e)))) (q (q (q (w 0x33bc0ab85129b93 0x19fc15b8da90c92 0xb74097835701be 0xcd44bf82a30156) (w 0x3ac2384cef851e 0x14d45608d8c9b97 0xf241e1859919de 0x10c4478858d079a)) (q (w 0x18fa677c9050b3e 0xd441a68da91ab6 0x165c677816d0332 0x24040f981ed0bf6) (w 0x309c48485f30b06 0x35cc21885f5120a 0x23f412d85650506 0x209c2be8bb1050a))) (q (q (w 0xf241e183cd1936 0x16641a48acb11e2 0xd3608089f483e7 0x217c15f8563020a) (w 0x326c41381ed03e6 0x23c41a483c90b32 0x1c4a0f9c5fb1596 0x5aa64dc0d101aa)) (q (w 0x3e007805500a2 0x23c09780d1028d 0x8440b381690106 0xd241e683c9042a) (w 0xdaa041c5fb0316 0x20c23b8ac51ad2 0x17ec0c5880501fe 0x2112041c3c913ea))))))))) (q (q (q (q (q (q (q (q (w 0x3a041c08303e6 0xf3410a895509aa 0xe5c46383830692 0x23e56588f10106) (w 0x17ec0f989af1089 0x22d40418055009a 0x37542ad4083811e 0x18a4422408f8ac6)) (q (w 0x7ce1b988e482d7 0x23c4047c599011d 0x4d2041c0831596 0x4da1a4c0f901a6) (w 0x135453545fb820a 0xf3400749af8b32 0x3e10882150666 0x2b2e26e80e9138d))) (q (q (w 0x27d2677c3f51b55 0x5e43ef4d5b98ea 0x7544d4885e9ae7 0x1664413825b0aba) (w 0x197a6eac08310f2 0x96c6ea89091302 0x35cc04188790b32 0x277a6eac08310f2)) (q (w 0x10b42cc85630706 0x16040f688e511fa 0x18bc45a8dd50afa 0x2c5a6eac8d7104e) (w 0x292c15a4de78b32 0x166469e89049bfb 0x29c0a34dff9baa 0x5b406f82ab02ce)))) (q (q (q (w 0x321c1a282bb05ba 0x37fc4848333060e 0x85410881c303ca 0xab4413825b079a) (w 0x286a199c08310f2 0x15726ffc0e9168a 0x1f7a199c5990666 0x381619f8e0185ce)) (q (w 0x381e041887904b6 0xbfc183865f1211 0x381c4224e098b32 0x20c43c8e090666) (w 0x34f4007836a8667 0x1ee448280d501a2 0x211415587df02e2 0x16640f885631c02))) (q (q (w 0x7b41568dd5100a 0xccc19f82dd068a 0x21e4704825b104e 0x3804422400f8106) (w 0x3c088885e83e3 0x209c007885f199a 0xccc6e989f48667 0x3c42f81d50ac6)) (q (w 0x3e41383c90b32 0x112c199c62f1169 0x3c1c184d508de 0x1ba2317c397118e) (w 0x36146e9c6e10446 0x170c3048635033e 0x19444bb80430b82 0x37f44e38c87173e))))) (q (q (q (q (w 0x96c44b858d060e 0x159400784d50a82 0x160447e857d11ca 0x3756413808310f2) (w 0x3c6ea85071211 0x382e283800e9bab 0x21e470589c91211 0x70c00784d50106)) (q (w 0x27266ea85990aba 0x272442f85571bcd 0x11ec31789f508ee 0x3e00788270792) (w 0x23a23bc5991b8d 0x2fe44c5400f801e 0x18d41eb822917fe 0x17cc5e0860d0c12))) (q (q (w 0x15b42de892b15e6 0x23c412d88970b1a 0x20c43c8307001e 0x1e540ba87de811f) (w 0xd1404788fd050e 0x21e412d8307190e 0xe24545408f8106 0x3c47885bd0ada)) (q (w 0x155e0b887de88f7 0x129c39c462f8f72 0x1a6422984710c2a 0x14a444b82b9038e) (w 0x1ce62c682070dda 0x1ce407682b31399 0xa9418081ad035e 0x225c2c6833f0546)))) (q (q (q (w 0x23c41478bf904b6 0x1ce60418879001e 0x21e24e4c61f1209 0x24226e3c0831c02) (w 0x217c5f8c30717e2 0x16640bf87b919fa 0x13cc32f4dd585fe 0x1f41cd4e0b8b32)) (q (w 0x383e5dc885e9c1b 0x235c7058909190e 0xcfc1a382ff1baa 0x20c43c825b1b8e) (w 0x2aa42cf8da49bab 0x11ec2de8af301ce 0x5ec3ca828711fa 0x33f43dc8e01068e))) (q (q (w 0xc0c183830910be 0x20c43c825b0b1a 0xbfc00788f10ad2 0x384627d865e88f7) (w 0x166417f847b1212 0x20c43c825b1c0a 0x384e0658d389c0b 0x5fc42f8cfd0f71)) (q (w 0x11ec6e383470e72 0x381446b8e0705fe 0x27244728dd5118e 0x11ee041887904b6) (w 0x376a39cc0270361 0xbfc5f8447b88f6 0x8a429c4bf18b32 0x2b7446b4dd58446)))))) (q (q (q (q (q (w 0x5b40b881790f72 0x381607f812e95bb 0x5c456e80ff0f71 0xd1404188790fbe) (w 0x381e08282be95bb 0x37aa66ec59919b9 0xcbc67e447b88f6 0x385e0bf83449c2b)) (q (w 0x386616f82e50de5 0xb1270dc91f122d 0x1a5c4bd4e1d81fa 0x305e17f8c1692f7) (w 0x2b42558c3891561 0x209a568c39101da 0x1b64376447b88f6 0x2a92710c1b11c3f))) (q (q (w 0xbfc63f4e23865e 0xc1c7074e258b32 0x4442424e0f85fe 0x38a607f847e9c4f) (w 0x782715c585104d 0x3132025c04b03d6 0x7860f081df00ae 0x78a0f5c057193d)) (q (w 0x2bb415ec053057a 0x8442798e0b090e 0x2f1a626c47b001e 0x7ac0f1839b0a0e) (w 0x11ec1e482110b32 0x38040b54bc7801e 0x12243dc817f068e 0x96c62688d7178e)))) (q (q (q (w 0x23920b5c08310f2 0x11ec0e189910c4a 0x231c5e3c00f11e2 0x13d423e416b82d6) (w 0xf240e9839b189b 0x3c23d848703c2 0x23c42f4c9f8422 0x84424381e1193e)) (q (w 0x3c0b5890908f6 0x77a0f0cbc7118e 0x3c23d885f011e 0x1884346408f8422) (w 0x23f414384470bfa 0x18944728aa90b7a 0xf241e1859903da 0x18ac23d81c30b2e))) (q (q (w 0x23c42b8808303c2 0x209c0b58909001e 0x77e02b839a82d7 0x7860f681e50a7d) (w 0x11fa5e3c9c911c9 0x13d40bd80651412 0x1ee264fc08310f2 0xa1c3ca8c9f19ae)) (q (w 0x844007847b0096 0x2644463808f104e 0x23c41e481df178e 0x23e23d81c3001e) (w 0x13543458ab308bd 0x78454b861f06da 0x2394304860f082e 0x16f4554854f0be6))))) (q (q (q (q (w 0x83404788fd0516 0x70c12d85970422 0x3c478862b08f6 0x20c320816b116a) (w 0x23e00788f10ae2 0x786007857111e1 0x21e412d886b0fbd 0xe24463428b8106)) (q (w 0x296c42f4ab3891a 0xbfc18388450556 0xd1c1a2828b05ba 0x1ee40bd81e504b6) (w 0x1e540478af91566 0x2aa42de88fd050e 0x78423d81c3178e 0x3c478808310f2))) (q (q (w 0x340c0f1408f904e 0xe2446384f300a6 0x2f1c57c83831566 0x23c423d81c30422) (w 0x14e0478909001e 0x126470582ff15b9 0x84423d804b04b6 0x24240b5800f0c56)) (q (w 0x20c43c8053011e 0xaf4571404b91ae 0xe2446384f31c16 0xf241088af903be) (w 0x3c478847b0386 0x12c46b808f1212 0x5fc033404b978e 0xd1c1d986ab0302)))) (q (q (q (w 0x113c6e384230d2e 0x14ec6a081af05fa 0x225c2c68373071a 0x14a40b588b504b6) (w 0x15a457c8aa907f6 0x239404188790096 0x70c00788f11392 0x3e6f58ddb08f6)) (q (w 0x25ca025c0c31895 0x33c423a405386e6 0x20e21683890ade 0x1b92047c1a903ed) (w 0x2d320b5cced0d42 0xdcc29b41e18712 0xa2e0b987de83cb 0xaf648b860f1a95))) (q (q (w 0x29ca23dc31b1771 0x30c5924a5b885a 0x2b76037879494e7 0x2b8e2cf859d1315) (w 0x37ca64fc0510735 0x18842684cd785ba 0x165c1e683c30c7e 0x12bc50888b499e3)) (q (w 0x284666b863f0c42 0x340e2cc83230cb1 0x121c23f4dc78ce2 0x37c07488c709ea) (w 0x17fc2c088269bd7 0x3c2cb88fd0b32 0x38b666b8cf09be7 0x9f2508c5971421))))))) (q (q (q (q (q (q (w 0x2bc5fe4e2f80c6 0xa3c50889049c63 0x16144728dd9108a 0x3c2cb85990bfe) (w 0x2cba508c8fd104e 0xaa426e8d2f035e 0x5cc05d8517023e 0x38b416e82930fbe)) (q (w 0x240446b889719e2 0xc6c1ad4cf19bd2 0x211467889049c5b 0x105c2c28dd911ca) (w 0x180c6e389090bfe 0x209c00785970b32 0x23c447e88791422 0xdcc6f588b49423))) (q (q (w 0xecc2c288e51c06 0x19420b83b10706 0x159430184430f2a 0x165c2cc800f0bfe) (w 0x9f43764cf1904e 0xdcc71588e49b8f 0x15941d98629116a 0x1e5403284170bfe)) (q (w 0x165c2cc86030886 0xcca6f5c8fd001e 0x17fc2c288e506e6 0x380e00785970b32) (w 0xa4c1ac82dd0549 0x4940b68b2f0636 0x22d406183750242 0xe2470185890c4a)))) (q (q (q (w 0x21141d883b3071a 0x194678885f1bd6 0x23c450884430f2a 0x180c2b284171be6) (w 0x225c2cb85990bfe 0x1ee447e8879001e 0x88c37645899bd2 0x46413e897f054a)) (q (w 0xa3c44b858d00c6 0x33c6070811e9423 0x21e46f5c67d1209 0x302429b4df391fa) (w 0x17143254c098a76 0x37cc2c44e0389be 0x30c1b98b248b13 0x13d4243851e9be7))) (q (q (w 0x38ce36d81b09c57 0xe2422884e108dd 0x38de1498b2e9c6b 0x34bc23680e919d9) (w 0x138c1dd4e398a52 0x235c22187949c77 0x146271ec17f02f6 0x38fe21183b307b2)) (q (w 0x1a641bb80270a75 0x48c0928d2f0132 0x14a46f48901112e 0x9f45f18cec86ef) (w 0x3906371889701be 0x390408f80ad0fbd 0xddc031805d0d32 0x14a444b858d17b2))))) (q (q (q (q (w 0x390626e88c709aa 0x108c1b88ba30a31 0x391659f8dcc9c87 0x33b4723c27d023d) (w 0x18c02e83a31736 0x1c9c39586e506ee 0x390428b85151c8a 0x16342948bf31c86)) (q (w 0xdde0bf8905112e 0x1bda720c61f11c9 0x18c02e8e458d2e 0x8741d88e4984d6) (w 0xd0459b838316a6 0xc1c6fd8085068a 0x180442f8417088e 0xddc47885811bce))) (q (q (w 0xf241e185991c82 0x242400788970b2e 0x19ec46b817f0cc6 0x3902223c8fd120a) (w 0x37a448084470aee 0xdcc6e64447920a 0x110c3ca80650766 0x135432b4dfb882e)) (q (w 0x235c1bb85171212 0x38f447888e51bf6 0x15942c08585082e 0x209c22385ff0c06) (w 0x166447e8589120a 0xdde3dc800f0b2e 0x11ba223c3031781 0x2cba2c4c3f3187e)))) (q (q (q (w 0x12e43ef4baf975e 0x217c1978e109bf7 0x38462cc891d01d2 0x38f607180e70d49) (w 0x3906478838308ed 0x114454b8e4b88de 0x393641383770c6a 0x23c42ce8d9d11c9)) (q (w 0x8a42de85c11316 0x16342cc85f50be6 0x393e4138377112e 0x262a728c2e90fbd) (w 0x393c2c48e51084a 0x1634726862f068e 0xc0c1848377112e 0x23c22c4c30710be))) (q (q (w 0x379e2b2856d1bce 0x2404183885f0b12 0x162641383771bd2 0x2424712c6651c49) (w 0x392a2c4c8d70b12 0x194448f885f0b7a 0x1ee441383771266 0x188470888b49ca7)) (q (w 0x16247298e119212 0x217a2c4c7b911ae 0x247406f80e91342 0x394e43c8621116a) (w 0x162648287b90b12 0x23c42d38dd708ed 0x17cc72785bd076e 0x241441383770bea)))))) (q (q (q (q (q (w 0x375e2c686f30ec2 0xbfc7058e0f1211 0x34b41eb85a69c1f 0x75447885bd15e6) (w 0x1d846eb8e0f0386 0x18bc1a38e510de6 0xc2441383770b1a 0x217c70589090606)) (q (w 0x37a448082ff17e2 0x37a46f389009baf 0x375c6f3c82706ee 0x47a6ebcbf110be) (w 0x3c1ad816d159a 0x64c1ac4e0b8f72 0x382c42f892305ba 0x211445a80c31c1f))) (q (q (w 0x21e433f8dd90c42 0x1ee400782ff1bae 0x155c1a24dd7920a 0xb7431f45578f72) (w 0x118415284af1c9f 0x30c48f8a4b1cab 0x18844848845116a 0x21e433f8cdd1bb2)) (q (w 0x16244638dd70aae 0x241446b87b90b2e 0x39c6d2854e8aaf 0x16f454b896f0c12) (w 0xff46af898a8b13 0x36741c188e508de 0x39342c488f108ee 0x225c2c685990606)))) (q (q (q (w 0xab43dc882706ee 0x2424183885f1bce 0x16247254dd79c4a 0xddc2c68b9f123e) (w 0x209c499885f1bce 0x97c6eb8e110f72 0x394c3dc837704c6 0xb0a2c4c9050f72)) (q (w 0x2fc442f8dd78222 0x32044724e1185fe 0x17a4478898b1b3a 0x182431a85bd0b82) (w 0x16643278651173e 0x98c41388970b1a 0x17a66f3837704be 0x67a640c66519b9))) (q (q (w 0x217c6fe892f0086 0x16f437486e10bd2 0x16343278651173e 0x38441bb825f04c6) (w 0x383a2f4cc811212 0x22d4061800f05fe 0x24be3dc867f0c42 0x17041ec821d1315)) (q (w 0x118431a8637054a 0x193c525865108c6 0x30c5b2892f123e 0x37643108845116a) (w 0x320448485e910f2 0x16342ab8589118e 0x235c1bb87b9112e 0x1544fa4557920a))))) (q (q (q (q (w 0x75423b82bf0b13 0x2b4c47845e98792 0x3376131833e925f 0x155c3dc828b13d5) (w 0x8842f7455786ee 0x2112707c5f31bcf 0x98c1a382e50c46 0x389625b898a9c23)) (q (w 0x2392725c599184d 0x11dc6ce83831466 0x28ce1bb88270b32 0x392e48483231c95) (w 0x39366f485791201 0xd6a729c0bd0fbd 0x5b40b888790cfe 0x1a9272bc7b9001e))) (q (q (w 0x49407180e70042 0x1d0c25f8e57023e 0x138c27087030776 0x24142ab88970b1a) (w 0x395e1ec87b911ae 0x395c48486651be1 0x1ee448288d71ca6 0x362e12f8d8a9be3)) (q (w 0xd041a28e5105c2 0xc6c25f887902e2 0x163427187030e86 0x155c1bb87b9112e) (w 0x166469e4e5785fe 0xf6472b8df09cb3 0x1ee47298973126e 0x235c72c890909c2)))) (q (q (q (w 0x37c62ab84d5120a 0x373272bc3710755 0x25ca6f8c9051be2 0x394c5008d4f0742) (w 0x1ee46f8885f01d2 0x38b26f8c9051b9a 0x5b431788790cfe 0x396646b8905001e)) (q (w 0x100c1a0862303e1 0x2414729811f01be 0xc6c70541f18f72 0x39640f888790cfe) (w 0x1ee446b89051ca6 0x12bc50588e483e3 0xa3c66b863f0c3e 0x21e433f8dd9108a))) (q (q (w 0x394c2cb862f19af 0x217c3dc88d7120a 0xb7c508462f83e2 0xd145a98623108a) (w 0x47c09283070682 0x1ee442f89091ca6 0x7c442f862f19ae 0x32043dc85971ca6)) (q (w 0x235c4828df1118e 0x24220f8c9051b9a 0x1bc2317c4dd135e 0x2f5c16e825f1242) (w 0x12dc6e78e110be6 0x155c44b858d0a16 0x190434787b902fe 0xcd41bb85e51bd2)))))))) (q (q (q (q (q (q (q (w 0xac17e49af8a12 0x1184232869b0852 0x137c2de89af0a32 0x28cc47888970b1a) (w 0x47c092803d0aae 0x5fc31188450186 0x14624d7c7b906ee 0x29ac4844a33896e)) (q (w 0x155c26a8599135e 0x3040208698935f 0x24a450d81230162 0x16342258dbd01d2) (w 0x32063dc8557112e 0x246c16f8a110249 0x97c31188450186 0x231c5f88341068a))) (q (q (w 0x1f0c4d7885f1902 0x26be1bb87b902fe 0x155c3178b39118d 0xada317c9af10f2) (w 0x16345ec8ceb04fa 0x155c26f87b9112e 0x7c414587b89423 0x7c5088e4a8517)) (q (w 0xa3c62981250446 0x2114061892312fe 0x217c14587c31bb2 0x155c4d788790c5e) (w 0xddc0f887b9120a 0x24042bc89051b9a 0x4fa0f8c3771bd2 0x1ba4370428b85a6)))) (q (q (q (w 0xdde19d85f285a7 0xeaa2abc3d50be9 0x2b62317c3f507f2 0xb4c0cf47b98222) (w 0xc2418186f085a7 0x284655b892a935f 0x2ade4638c1f03e1 0x18240e18aef1255)) (q (w 0x16f45598d4b0aa6 0x11dc4134ab383e2 0xf244fa8ab311e2 0x362c525447788d2) (w 0x239417f81ad067e 0xa4430f84bd1b92 0xb9c63c89370552 0x2ac06987df116a))) (q (q (w 0x11dc56281330e26 0x21e40f888970b1a 0xa7a23bcdd9108a 0xdcc6a589910a96) (w 0x112c47885291b66 0x161445a858111ca 0x19ec2ff8621104e 0x225c2cb858d0b32)) (q (w 0x24046ec8845001e 0x7d214fc9051bd2 0x31d42be80690382 0x2acc478882703b6) (w 0x37640f8800f041a 0x7c423b8de10012 0x23f448281f101fa 0x7c223bc8d7053e))))) (q (q (q (q (w 0x10c46bd48e5831a 0x394416f81830dda 0x4542c68c87068a 0x22d463c89e5060e) (w 0x211414781f10926 0x24aa559c8d71bb2 0x98c0cf86ed0c6e 0x1b343708ab304be)) (q (w 0x163434986970d32 0x21144f28307112e 0xdd44b946cd9bb2 0x124c45a86cd0196) (w 0xadc07580ed03e2 0x3764422828f060e 0x2b7409846cd91ae 0x214464380ab04ca))) (q (q (w 0xc1c15b80df03e2 0x23943668e01051e 0x3764422829f11fa 0x11dc42f882711ae) (w 0x2adc46b887911ca 0xfec1dd429f91ae 0x6640078e2c88ef 0x3952366c67f03e2)) (q (w 0x239614785970896 0x3244728c1f118d 0x22d4366885f0fbe 0x3764422867f0c42) (w 0x235c14f890503e2 0x4dc0348c9a853f 0x154a366c1f10266 0xaea472c2bf0386)))) (q (q (q (w 0x13ec69e4ab38386 0x235c4828599156f 0x1f7a14fc29f1212 0x86c1514add8192) (w 0x31d6726829e95df 0x23f42ff867b1209 0x3c2cb859918ea 0xa7e14f856511ae)) (q (w 0x153a46bc42f0f29 0x16f454b8c758c12 0x70c55888f09903 0x7c42348cfd0bd2) (w 0x274448b8e408bd3 0x13742f482ff123e 0x6ac1514cd7853e 0x1b84374869705ca))) (q (q (w 0x2744120854b033e 0x3ac076891f0ca2 0xa3c4e389e5060e 0x13745cf88970b1a) (w 0x335c42f49c7853e 0x21144848827138e 0xc6c2f449c79bb2 0x1a222f4c29f09ba)) (q (w 0x3c1a9835b0c7a 0x271c43c81f10316 0x17946f4829f0a12 0x274456088f08c7b) (w 0x277448f89950386 0x217c2cc863d05fe 0x271c43c88270bd2 0x242426e8dd9108a)))))) (q (q (q (q (q (w 0x37ac1ad45e9853e 0x18f647e800f05fe 0x19f447885810bfd 0x18f448f8905122e) (w 0x16640c585e911fa 0x242426e800f0b2e 0x21e40f88827053e 0x356c2ad45e9938e)) (q (w 0x17a453d81f08c7b 0xacc6868a988d13 0x854402820d0386 0x24266b9829e900b) (w 0x1a624e3c2450be5 0x35846718a9981da 0xacc402892e9583 0x2016344885f0bd2))) (q (q (w 0x1bb413182271879 0xc0418288051582 0xa8c01388970b1a 0x217c147829f054a) (w 0xf82402cddb0d12 0x34cc20f859d06f2 0x185448c86390e56 0x1cc06785290896)) (q (w 0x1abc35b86f1033e 0x1a9435086990dc2 0x3ac6d886970d26 0x99412f817901da) (w 0xd044ee82b704c6 0x225c2c68805067e 0xa8c01381f1022a 0x217c147829f054a)))) (q (q (q (w 0x18f2039cddb0d12 0xf261e485990b02 0x1bdc10d818104d5 0xacc34b833f0682) (w 0x2ac40e38ad301d6 0x23f41e488f117f2 0xa94151802700e6 0x217c1478469112e)) (q (w 0xa7c4138ddb0d12 0xf2624b813680e7 0x1ce6ed8e0100e5 0x340c31cc6671209) (w 0x1ce2f4807310f2 0x89c1a3850f0be9 0x71c568463d84c6 0x21e426a8e088d5f))) (q (q (w 0x2016344885f00e6 0x1adc2ce8b7b019d 0x1a643498db11b7a 0x5e428680ed01d6) (w 0x18f44028341056e 0x45444b858d11fa 0x9c43c807303e2 0xa3c14f82a50546)) (q (w 0x18f66ed868910be 0xbfc32e86631209 0x9aa402c4d50b32 0x60407680eb1c8a) (w 0x277415b82370436 0x1794402833f0682 0xa9415180270c7a 0x217c14785e9112e))))) (q (q (q (q (w 0x21e40398ddb0d12 0x376c43c8e01053e 0x8f4122854e8c7b 0xc8c31c865c8d13) (w 0x17a403984d50c7a 0x24241a040738b32 0x41416182ff0bd3 0x18e603988c703e2)) (q (w 0x1cc4638cd303e1 0x35c09a463d85fe 0x18e631c8878900b 0x23c66c180070d7d) (w 0xa8c0218099004e 0xa3c428893513ba 0x231c5f885e8920b 0x21e431c885f00e6))) (q (q (w 0xa7c0bb87de8bd3 0x23f46f586028c73 0x18e428b84170866 0xa7c00785970b32) (w 0x6545da83528b2f 0x3c10885970f2a 0x165e2f481f105fe 0x4cc2448add1169)) (q (w 0x166605581f102da 0x10bc3ca81951921 0x7c414f85990a2e 0x1b40fa45998156) (w 0x3e415c87130386 0x7c400780df0206 0x214415181a90b32 0x231c31e885f051e)))) (q (q (q (w 0x21142f4882700e6 0x282c4ba45978b2e 0x4b43ef81f50972 0x3c10a82110156) (w 0x1f7a096c29f03e2 0x84614f816d149e 0x10bc31381f30765 0x7c402c806f0f2a)) (q (w 0x5dc3ca4599853e 0x1f7c03c8a4f15fe 0x4bc06a8c9b025a 0xf0c10686cd0b32) (w 0x18a445a8211001e 0x209c07f81f1053e 0x1e603988c703e2 0x225c4d0890510bd))) (q (q (w 0x21142cb8073022a 0x8362f481f100f2 0x83406f81051bc5 0x165c03988c703e2) (w 0x3804106c079108a 0x17d21e1c8791bb6 0x8442dc45978452 0xf0c10682dd001e)) (q (w 0x10bc6fd85128b73 0x7d42f4c06f0f2a 0x3c055897f0352 0x4ba31cc29f03e2) (w 0x27740e186390bd2 0x3c108835305fe 0x16e442f829f03e2 0x1e4422820d05ba))))))) (q (q (q (q (q (q (w 0x16e619983c3104e 0xadc17f821106a5 0xf0c10682dd001e 0x41442f828f01be) (w 0x1cc46381f10b72 0x3e1998079108a 0x279a03cc37312d1 0x1462106cc790c26)) (q (w 0x7c40b6819511ae 0xa8429d4211853e 0xcce4e98a0b0c1e 0x326c232803b1b75) (w 0x7c444b858d0156 0x324c3ca43c3853e 0x7c428c83c3085e 0x12e443c8179104e))) (q (q (w 0x21121e1c29f0fbe 0x21e43ef83c3041a 0x70c4ee43c3853e 0x4b402781648b1b) (w 0x209c00784d50d9a 0x7c406881471936 0x7c40c583cd042a 0x1664097404f8786)) (q (w 0x7c41e1804f0422 0xa7c3ef84b9104e 0x11944e481f2809f 0x2114064829f0972) (w 0x1202027c7df009e 0x13c45a812d8912 0x135403988c703e2 0x1cc46380ff001e)))) (q (q (q (w 0x32c34c400f83e2 0x3c2bb8bc6809f 0x17ca007cde91202 0x363a039c3ff07ea) (w 0x53c19f416589f6 0x199432d41f1868a 0xde45d1845e83e7 0x85625186148423)) (q (w 0xa7e3818743097d 0x38f46298747097d 0xf641b0847308de 0xf0e225846108c6) (w 0x31aa1dcc3b9097d 0x2f43e343cd89f6 0x213c0b288808b33 0xfe437745b990e2))) (q (q (w 0x314c25f83c30e7e 0x112c230846307b2 0x47c71e8d328787 0x112c230850d09b6) (w 0x18e62f788fa8bd3 0x185231ec3070c99 0x5c43e3463b8c76 0x118c23783a1024a)) (q (w 0xe8409046cd8896 0x84092471388e6 0x118c23085e90a1a 0x38ec41745e98896) (w 0x20b401081651c7a 0x207c3e38171024a 0x1c4c07488130bd2 0x209440b86cd18a6))))) (q (q (q (q (w 0x112c230846307b2 0x112c38984628d9b 0x3a44d088128e27 0x1b3440a871301be) (w 0x34cc5d985188d9b 0x1e5613285f48e87 0x1f7e1dd838b0d49 0x1b323a1c7430775)) (q (w 0x59442646cd8b32 0x209e418884b107a 0x1c1a422c2e70551 0xaa2383c2ed040e) (w 0xe141dd485f82aa 0x72e35081ca90f3 0x21e61b18e3d10f1 0x225e17281ad0551))) (q (q (w 0x193c32884a308ed 0x208223bc6a1135e 0x5943d348b58c3e 0x235e3378d46918f) (w 0x20fa47eca7b10ad 0x241642589018c3e 0x24261ba83851b55 0x11da48cc5a70bdd)) (q (w 0xb4430a44778d4a 0x25a631187be925f 0x2bc44ca49758f4a 0x76c2b049c99902) (w 0xc640d3821683b7 0x3c16182c50626 0x12d425e8daa9583 0xb144324ad1818e)))) (q (q (q (w 0xfcc1fd85ee95bb 0x2bfe1b783ba95e3 0xfec5bdc6350775 0xa7a5d9c6510c9e) (w 0x193c328863507f6 0x24246da87f6978f 0x2dc225837306de 0x1ffc56788e697e3)) (q (w 0x194261ec00f10b2 0xb2c3274c6b8b86 0x187c50c4c818c6e 0x15ec2e7855a9923) (w 0x23440b288ec9937 0xe143774cd790b2 0x340e1ec84bf0e7e 0xe141c487270e6d))) (q (q (w 0x3434393863a9a1b 0x1cdc30a463b870a 0x35ce1ee85a69ab7 0x1cea1dcc3b50771) (w 0x117a6c5c4a305a2 0x90c03d4aff95fe 0x363e31188dc8487 0x24bc1524db5907a)) (q (w 0x343448482930c76 0x34cc67984630896 0xe1422584b1096e 0x24be61e88728c77) (w 0x236261ec61f1095 0x2422686c6650cc6 0x215a6ddc36f0716 0x19f44384dc996e2)))))) (q (q (q (q (q (w 0x1a643ae4dcd8cf6 0x373e1ed85f48ebb 0x155e14f83dd0aad 0x155a6e4cdc911bd) (w 0xeea2abc073093e 0x2cca6e7c41f1b9e 0xc745ac4dd987b6 0x378642c88731bb7)) (q (w 0x21c26f1c67f11bd 0x22026f4c6670cca 0x28a6f1cde91bc6 0x3ac2394de981d6) (w 0xd2e2e7834a9bd7 0x1afc1fc80ef08e5 0x112c67980070776 0x1e05b80cb18ca))) (q (q (w 0x138c46e8de31b91 0x211a6f8c4d509b6 0x356a6fdc83d0cf6 0x23aa6adc6430b7a) (w 0x38264258e018c4e 0x382e42b867b10c1 0x2cd2708c0b515a1 0x741d94b3581d6)) (q (w 0x66455083569c77 0x5441a04e41801e 0x3c18b4e4582ae 0x85e0078216862f) (w 0x2ae218ac00f0629 0x3c1964ab9801e 0x2ab60078aac865b 0x2c12580c00f1601)))) (q (q (q (w 0x3c17a4b05801e 0x2c3e0078b0e85eb 0x2a3257bc00f15ed 0x3c1254a8d801e) (w 0x36007800c8497 0x2a421a7c00f069d 0x3c1394a91801e 0x4e007801284e7)) (q (w 0x2a8200bc00f002d 0x3c5ef4aa1801e 0x28c60078a3097bf 0x2b3a5e7c00f179d) (w 0x3c1904acf801e 0x2c6e0078b1a8643 0x32924bec00f12f9 0x3c50e4ca5801e))) (q (q (w 0x3e0078b5c943b 0x2d764198b5f1099 0x392e632809912f1 0x203c403834b1001) (w 0xaaa726c1a70ffe 0x3d43b34e519546 0xd6c1268aa29ca7 0x390633981991c82)) (q (w 0x39560c581930f61 0x2a865508e410cb9 0x1eaa720c25b06a5 0xfe46ac4e59801a) (w 0x397618286f09cb7 0x356272fcad70ee5 0x2d744254e6199d6 0x398e708846296bb))))) (q (q (q (q (w 0x196a463c8c70f81 0x5c3b34e65865a 0x5c00987749ccf 0x1b343d14e69801a) (w 0x1f340c7877c9cd7 0x39be1428e2c9cdb 0xd6c1ab82f112f9 0x3422738c3230ce6)) (q (w 0x39d66798e73851e 0x1a1c1428b0d1601 0xbde17b83169cef 0xd5a73cc35b06ba) (w 0x9b413b8aa3062e 0xe0c51f4e799cf2 0x28344f687a4947f 0x5c0098e589cf7))) (q (q (w 0xd7413b83169cb3 0x16c1d84e7d86ae 0x19cc0cc8aa09cff 0x3a0606f81329543) (w 0x212c741c0c90fc9 0x14fa69dcd3b1c02 0x38062c281b90b5a 0x397a742ca591099)) (q (w 0x540058011034e 0x34ee69d89369cbf 0x3a1e1b4806d03fd 0x3a261da83b709cd) (w 0x14aa4f6c0c313d9 0xd6a745c00d002e 0xbcc18b8e8d92fa 0x3a3e3338e7d05f6)))) (q (q (q (w 0x4400c4e918332 0x62c74780150016 0xd5c189897c9d27 0x25f456a4e9586ba) (w 0x2b5674a82f3160a 0x85a74bc0bd0f99 0x30c3d34e998662 0x57416d4e9b9062)) (q (w 0x39d216dcaf7042e 0x2dfc6764e758896 0x3a7e10687e49d3b 0x63409780591acd) (w 0x112c1fc847301be 0x3a8e3138b109d43 0x399e00680131ccd 0xa8c6d8821b067d))) (q (q (w 0x3a9e2a4819e9d4b 0x3aa616f82e50de1 0x3aae3d880c31079 0x14fa756c17b0ef9) (w 0x34ea757c5850b52 0xe2c2394eb18c46 0x316c3e54eb381da 0x3ad6294853a98b7)) (q (w 0x318275bc41502d1 0x30c42343318662 0x8343e54c618f76 0x3aee06487ca9d73) (w 0x285406489d30fb1 0x112c758846108be 0x359c13280669d7b 0x16ec32e4d6780e6)))))))))) (q (q (q (q (q (w 0x3af430f8d3a9d7f 0x3af60c687d69a77 0x1df2760ce7b126d 0x29143be4ec38312) (w 0x1f92762c16d032e 0x3b2625c8ec78c46 0x396c5024ecb9a76 0x1f9425e88650f7e)) (q (w 0x188c6328d3b093e 0x188c4324a059d96 0x7fc2fc853e9cb7 0x3b3633785850a46) (w 0x21fc3b380151541 0x4bc03680690c46 0x311c225847301be 0x19cc0088e789543))) (q (q (w 0x354311887f0ece 0x2a866238aa101a2 0x1aac6b38ecd1219 0x2c441ba81bd0d2e) (w 0x3b408a876700d2 0xfe42398c4701d6 0xdb406a80d109aa 0x112c75080ab08c6)) (q (w 0x36d40c68aa10c46 0x3b1c25e8d5907f2 0x127c25784d51cb6 0x28146328ecb1a76) (w 0x188c4068e70837b 0x7542a988d2940b 0xfe41ff82c10386 0x12f44458d59065e)))) (q (q (q (w 0x6f469d849f0fae 0x25aa550cecb103e 0x5b46b3c11f01be 0x21fc0b88d669ce3) (w 0x2f40b28e71140a 0x281662389751d8e 0x281408a86231aa9 0x6f60de82ad1542)) (q (w 0x20f4502c4b90f91 0x3562550c1bd1a76 0x359e25e8d55893e 0x18bc738c3731201) (w 0x142441a87c91ace 0x6f45508d3b1096 0x2a860ea8414837b 0x359e1c18d051111))) (q (q (w 0x118c1d5838b1c21 0x9ec10b4e798896 0x17a43d34ea184e2 0x37a2765c29b1d36) (w 0xac34c8b350516 0xa3c73a82a708c6 0xa2e365844b1ce6 0x97c15382911b09)) (q (w 0x17bc2f985350a5e 0x16ec3d487bb1b02 0xcbc32f86670cc6 0x118c2f487bf16e2) (w 0x318c26d84d50896 0x34cc1458ecb1cf6 0x142c25b8c631b7a 0x34ec24f84db0972))))) (q (q (w 0x1c4a2f4c1bd0536 0x187c46846cb81d2 0x23741e1837d1b0b 0x3b2e445844b08c6) (w 0xb9c435825f1b6d 0x37246f88d0d02e2 0x237444584d51ab2 0x118c1ec86cb1d96)) (q (w 0x112c2f487b11d56 0x6f414d8d3b093e 0xc8672f83208bd3 0x12dc395828b0f95) (w 0x12e463284db1a66 0x343669d849f037a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,144295509982560145972425375716587975385094),(6,119860593524869),(7,77078356138407532741238946),(9,119860593524871),(11,119860593524883),(12,80273342496796),(37,454910297111961625),(39,119989023840511190087385094),(41,55531176370196),(56,35893456202737897653340617637281005700),(57,508963938873499696),(60,468429892288667684),(65,4169428084752600719385),(71,1044931881915957285),(150,999917329071677590),(158,1769964133459124242),(173,5719867316400044381368080398434316),(178,140204712927415),(181,2109625644049131934423140899274756),(206,32040223829836485148057604),(207,1324114368627269638),(208,1153060607592603709),(209,213861857525859),(216,1315079681447600132),(217,1315106069726666756),(222,631387505110039971237869559860),(224,1026919682631049348),(228,1324087980348203014),(229,163425616602537183589726994436),(230,1324114369164140550),(235,1044962121572753543),(236,1071984270166646959),(237,1044962120432017543),(238,819750800968704134),(239,126457663250599),(240,572019281996062807),(241,1035927981531652230),(242,486445941139456085),(245,118761685573767),(248,292768063861006357),(249,1148557008301703358),(259,1806001728584532012),(262,436895897461628957),(264,3837377684775725842509),(266,441403896880578610),(267,102266259734690),(278,9445800424966601416864),(280,36573990994972750910038069),(287,30239925592079),(289,1216014784571498502),(293,9408924972107942928520),(296,999899734335553686),(311,7674633757517434462344),(313,869296994543485073),(318,14647012062339038109700),(324,9445818439365111021713),(325,8296488479488766852972933475115036),(326,42540427909024748703890405990354649232),(332,14351972260597132320786),(335,262472305979671133941301526556),(350,495453140528382039),(361,32040297616812779986280454),(365,631406850948775661200007774369),(375,32038784983802034472189980),(378,1139514621721690274),(379,9408708777335999340706),(382,262468981064678267941168398340),(392,38085074315869460290191404),(394,106115691282594),(395,1148524020670759074),(399,972883632652992648),(400,9408978994412750372918),(406,1148522920622260386),(408,9445881505701805949078),(409,31435797966661147397955637),(420,7969961830870668173448),(421,1148550411634647206),(422,7896134314484615553175),(423,77378373745326065200660625),(431,80273342496835),(435,1148557009375518910),(436,116561924366468),(437,896305396087570564),(443,34156213156227836361039905),(447,11953940565911115702276),(448,1144046262788145326),(457,12027736550504854511622),(460,1121527164670107745),(461,126457663250566),(470,109406776229896),(476,1567305453124837404),(477,15053020595190753755202),(479,923326993851793540),(481,17614218290706990613378758401092386820),(482,932334193106534532),(484,614085967227608350223638904968),(485,986377388634980484),(486,9408924968811890999441),(487,119860593524899),(499,77380587521266241387331744),(510,69826572378191),(513,12282150975),(514,10810269458237556883522),(522,131957436235919),(527,123314603042287727034376258),(546,594278926303732231058777817224),(547,69826370871355),(555,13503584177088541343790),(571,1416241615450584450150274533054819426436694020),(573,118210453495974),(584,1121523314164293758),(617,138553499295951),(661,92368775725188),(682,131407277514886),(683,2292174759936580771259925106393116),(708,117661570228375),(710,91813382119477),(715,4169432579004164341805),(716,92364681191445),(720,1639371844329701452),(721,1639371844329701420),(722,1639371844329504812),(723,1639370194458083372),(729,999887088206897294),(731,1080994217999302828),(732,9334917261701163778102),(740,13503521126143398363182),(741,13503584176538181550126),(742,106115154387079),(751,1080995317645164718),(752,1144045712428294318),(753,5152328797761643523430703074508974),(756,5172569092012606010770928813400149),(758,4021795576570601553969),(765,7969961814378463568008),(791,57180980633668),(796,8854932610720404930640),(797,171519927227578284564380606111174644637702),(798,572024230267854903),(802,4685972948162437439538),(820,720660063086346249),(822,141304358969408),(827,9445818464106941358256),(828,436895898602283028),(834,3210048751038498021398),(836,468430992672546863),(841,1751936540138848260),(842,869299193499615293),(843,1769950938648330244),(844,1787965337157812228),(845,414377898519330836),(846,1751958533056086060),(847,3285263),(848,1823994134176776196),(849,3318039),(850,1842008532686258180),(851,486445941139333188),(854,3350793),(855,468430991934283783),(858,8412724170455587283040),(860,3186967),(862,3252503),(864,139104864895060),(865,3350807),(866,3219739),(869,391859900516605972),(870,92364815900697),(873,3350817),(875,3219749),(876,3252517),(878,3350821),(879,3186983),(881,3252519),(883,3350823),(884,1769972931565568044),(885,14499402080404399087634),(886,1783483730447679532),(887,14352044320389790793794),(888,1819512527466643500),(889,1842030525603495980),(893,3285297),(895,3350833),(896,14499618272979467206722),(897,14794766178158820032578),(899,32038895677780574146494492),(901,3350845),(904,441397847553171511),(905,391859898503315476),(907,3252549),(908,3318085),(910,3187015),(912,3252551),(913,3318087),(915,14942340130748496445506),(916,14647120165776485146642),(917,14610298737421724516418),(918,14757823148216879308818),(919,15052948535398095282194),(920,224307217989731),(922,3318097),(923,222108194734179),(924,1315079681447600149),(925,1837537925454839866),(926,3285359),(929,8275485590897981956027835883208736),(930,3318109),(935,3318111),(936,80273342496875),(938,1026900988382969956),(939,954843394345042004),(940,864771401797632064),(942,1643850149081956356),(947,138548264091780),(948,1143994578694602878),(951,1080944183911415920),(952,963850593599782998),(953,819735405523927094),(954,1035908187637710950),(955,684627416702812184),(956,1008886589873487968),(959,657604719426961424),(964,54429382639636),(970,4169450606598088564753),(971,131951059804241),(981,810728206269186100),(988,1013431976379195575),(993,508960089911697440),(1000,138542827675701),(1007,2150158273491163044394182490865668),(1013,414377900465627161),(1018,2150098844208105591415719610859524),(1019,572011034853392434),(1026,7969952790685863182469),(1029,1148557009173881015),(1036,1117012568181407864),(1043,810717208602132532),(1051,1044962120432017577),(1058,292763115253374996),(1064,32989040254996),(1071,3431333108283651366932),(1077,292763116058705949),(1084,262470492369517728866528059396),(1090,382851052867067933),(1092,1035926876180766772),(1094,14647138180723541983236),(1095,8855473082259450224692),(1097,1144039658134085701),(1099,454899300049461268),(1100,8855464076159304409142),(1101,1144039658134380649),(1103,1026920778719633462),(1104,1116972980930379896),(1106,1026937271394050132),(1108,1135039062794510441),(1114,16979918948),(1123,9335065894784531349528),(1131,42374172999981008267325882664245002392),(1138,57430728615626287719702598),(1144,1744450652739608897723787269685252),(1150,1148541060550230070),(1152,139100301328436),(1154,12080414772),(1156,17614096576441723279861470218716069894),(1163,56631157776466),(1164,901254504812913078959046492204),(1165,382835107532316694),(1166,51682885672982),(1167,69825297276990),(1168,382838957635182617),(1169,382838957366747161),(1170,1148536666665377990),(1171,30225580658762184805892100),(1172,391843406298685460),(1173,572024230469492798),(1174,17593863946257),(1175,76472970526560426597548086),(1176,1013432525396541492),(1177,423386197889835033),(1178,34088551882774),(1179,50583374045204),(1180,140202229817497),(1181,84122774044758),(1182,292764215905853465),(1183,1067452075250319412),(1184,1482872),(1185,141303955062848),(1186,138549270413376),(1187,1013428673683046536),(1188,495453140528439366),(1189,1116981226327769152),(1190,1745064),(1191,1376340),(1192,12950091770787864870978),(1193,977373488384573524),(1194,51682885673030),(1195,77077323035185857238147232),(1196,140202229817494),(1197,4464621033075656753200),(1198,7969682573058013659200),(1199,1153060057501933694),(1200,54432134520902),(1201,141295700869184),(1202,106115690905654),(1203,140200014823574),(1204,12147949592),(1205,17114259606),(1206,136904298913942),(1207,572017632124526614),(1208,1153061705292841113),(1209,47834460618772),(1210,10200973336),(1211,572024229194113079),(1212,19949268380100378662846468),(1213,25994340200031293565616132),(1214,869296994543542434),(1215,30240126828564),(1216,105007722922016),(1217,16711581748),(1218,2039860),(1219,16979525716),(1220,16979230772),(1221,262470492037476332793191841836),(1222,16979525684),(1223,118209782292615),(1224,56631627538470),(1225,1148541612990840974),(1226,572019281996005438),(1227,15089679859869974413318),(1228,508963937061052424),(1229,9445872508950931939516),(1230,855784546259771542),(1231,12282355862),(1232,12953510038),(1233,6641553030194527731764),(1234,127554691555464),(1235,1153060607593250925),(1236,571992890495336480),(1237,1013428677844189334),(1238,69825498669118),(1239,14905541226988472623148),(1240,77380587521269540660576461),(1241,46733808001044),(1242,9445881507353825247385),(1243,1144046262788087982),(1244,131400163115070),(1245,9445818439365110866080),(1246,10939973686),(1247,571992890495352870),(1248,45633759518740),(1249,2555860942180513008015369606545454),(1250,2271904730338006202848682145497134),(1251,4169432579004298559535),(1252,55313890842610679671480414),(1253,91812912316438),(1254,144296838723723621971026709771024144056324),(1255,32989040255012),(1256,572010484829143110),(1257,55531511914578),(1258,16711352344),(1259,684600475916083224),(1260,5608247094306171781144),(1261,3837386668333064380454),(1262,34088551882790),(1263,508962288934977606),(1264,3984965149814021595204),(1265,468429892288643142),(1266,571992890495377446),(1267,436895898602479645),(1268,90713266470932),(1269,62128917299232),(1270,83568588398613),(1271,140754603065559),(1272,1026926273861558336),(1273,105007051874342),(1274,117661570228358),(1275,67625669918740),(1276,62128917282848),(1277,508960090381361177),(1278,633898146676441616215547707565),(1279,9445818464106941382829),(1280,47834460635158),(1281,311992929939422362203222278210),(1282,810701265482457140),(1283,4685909891719534927897),(1284,83015275585544),(1285,55531511914516),(1286,98961750958101),(1287,8412535003326976540692),(1288,38387564232378275183771710),(1289,508960090381033489),(1290,1026919676791791668),(1291,1134960438116237332),(1292,1026920776303419446),(1293,391858252256043033),(1294,1040433780048076967),(1295,382836208453320729),(1296,810701262730567705),(1297,572024229395554366),(1298,8412580039323250327572),(1299,53332488224785),(1300,67623992074260),(1301,8855247856645999853600),(1302,508963939007643716),(1303,436899746758762521),(1304,9408924951217087725728),(1305,436895898468458528),(1306,436895897662758932),(1307,141303955308656),(1308,17047691390),(1309,1143983581094977621),(1310,454914145603788825),(1311,109411541114962),(1312,436895897662758937),(1313,508960089911328797),(1314,508942496181780497),(1315,382835108740366361),(1316,105559626096665),(1317,69825297104947),(1318,17593863929861),(1319,436900846605959197),(1320,436895898602676292),(1321,954816452954169377),(1322,7342659925882056720471),(1323,869299194305052817),(1324,1143983580289343509),(1325,572019281593335895),(1326,3579082728196762968084),(1327,819708464737198134),(1328,963823652813062229),(1329,30240126844950),(1330,508960090515578905),(1331,4169464113549619372064),(1332,47833453846550),(1333,140203706269879),(1334,238708374114467845),(1335,117661570228391),(1336,508942496047562769),(1337,382843355748802585),(1338,508960089911599133),(1339,436896998315434013),(1340,2039976),(1341,17114259609),(1342,810701263603138593),(1343,752170961121763381),(1344,1153058409375604889),(1345,990910679572709445),(1346,68010194893611054185111712),(1347,1008859096646098965),(1348,495453140528291910),(1349,4058752127208035762198),(1350,77378373754332164943773841),(1351,819701865049694229),(1352,77380661164111952100982929),(1353,508963937195335697),(1354,9445746396616225054880),(1355,572024230469492830),(1356,119989097627488584571437060),(1357,1013428677844263110),(1358,1013430327178879174),(1359,468429892288282644),(1360,8855513616308183031951),(1361,869298644079460514),(1362,140754602959038),(1363,8412580035474758303764),(1364,495453140528439334),(1365,13356163207),(1366,1153027620096721041),(1367,314470321470415540720478142508),(1368,468430992404308006),(1369,91813382119446),(1370,8560329699376254730374),(1371,140204713033953),(1372,9445818439364976591008),(1373,9445746394417134698656),(1374,118209782243481),(1375,77380144799408473029337248),(1376,106115154411670),(1377,12282282007),(1378,972865490711134341),(1379,1153058409979633880),(1380,9445602264932722991264),(1381,4685909891719199383577),(1382,12752183319),(1383,9335137974922383736992),(1384,2150165700526935801809428260470790),(1385,56631157776406),(1386,77380587377132908953485472),(1387,140200686051494),(1388,1013431976379195542),(1389,103366240837765),(1390,138549606400054),(1391,8855473099851636269140),(1392,56630687973398),(1393,2292182188181463838263381710028846),(1394,1085494519158849702),(1395,495453140528324646),(1396,77380144857964064949264560),(1397,8855464092651978825812),(1398,1148541614534877334),(1399,270245118056210477),(1400,508966138500735047),(1401,4685981960860727042096),(1402,9445602261084432236694),(1403,1148518521837469846),(1404,544992186539229222),(1405,77380144799411771899838671),(1406,140200686051478),(1407,1010191111985696372254583668802),(1408,9445746381770133438626),(1409,56630687997974),(1410,1139516821281816738),(1411,1026919679208005684),(1412,127006881923183),(1413,106115154362518),(1414,9445818439364506919072),(1415,9445881505701738938530),(1416,138553766617157),(1417,138553766912105),(1418,1153061708514517182),(1419,1071984270166646953),(1420,140754602877121),(1421,9335065917328345809041),(1422,131400163344446),(1423,508963939007627272),(1424,56826191711672146827321412),(1425,118210788769887),(1426,382843355748802580),(1427,869298093987987519),(1428,4169459613798752714829),(1429,4685972947612547407904),(1430,62129588469808),(1431,25994340335139282386731012),(1432,2287643990609495269397),(1433,32946918338680239438708780),(1434,47832917008403),(1435,34088551653395),(1436,14429986999),(1437,53332421550148),(1438,572010485097168925),(1439,572010485097603104),(1440,140754602876991),(1441,4501460462632102674469),(1442,45633893752854),(1443,140204712845505),(1444,14942159953224739758086),(1445,572019282063188035),(1446,572019281996062790),(1447,981897982156210240),(1448,34155991781788153232621605),(1449,69822679752751),(1450,122060287959063),(1451,1144034165945630846),(1452,1148557008100139198),(1453,121501739794452),(1454,999898081778991156),(1455,140204712902849),(1456,69827176046639),(1457,262473817100029646078455365636),(1458,69825296998447),(1459,33853944744784538091667500),(1460,1035946675980648595),(1461,109408386940936),(1462,33853944681723146380099628),(1463,1148557009375576286),(1464,140754602934455),(1465,1148557009375445182),(1466,1135025315879510148),(1467,11252991316006586122306),(1468,30239858483222),(1469,123315119627687931564097602),(1470,1004420927289540672),(1471,468430992672219143),(1472,468430992873758767),(1473,544994935452770340),(1474,468430992672809039),(1475,106115557138460),(1476,140754602877111),(1477,138553432137854),(1478,77380661380308928101482672),(1479,486445941273698372),(1480,119687567288490562035482690),(1481,9445881489759759950000),(1482,1157525167309062198),(1483,33853944758301934177763372),(1484,468429892825489444),(1485,17614157431096058850378155918396276740),(1486,8523702366),(1487,69825297129531),(1488,141295700803648),(1489,3837377684776262672452),(1490,9445881516150925017278),(1491,1482836),(1492,468430992873545735),(1493,572024229395554336),(1494,468427692124086289),(1495,1866194634914819644647154707906564),(1496,1026940575633997924),(1497,1010197459362776192571587182654),(1498,106115557138606),(1499,6752256010987735302238),(1500,118210252169382),(1501,972895727079120967),(1502,468429892288651341),(1503,58830852235332),(1504,69826370846779),(1505,1153061708514468047),(1506,15053047628335000698926),(1507,21103644606216427290403542375573471260),(1508,981902380337037398),(1509,21103644601263457654040081686669410348),(1510,50583642480708),(1511,9408924972108614082722),(1512,468429891281420293),(1513,53332488609824),(1514,140754602934447),(1515,122408425186410819356295234),(1516,119688342092277903713206338),(1517,1004420928631717972),(1518,17114521783),(1519,1085473625552068770),(1520,53332622442513),(1521,122060220317767),(1522,122060219670551),(1523,122602056712224),(1524,9445881515601102094542),(1525,468427692862636064),(1526,311992929939422362203423604802),(1527,31435871794158843363450912),(1528,172881056431560996360063363657586268348422),(1529,3837386691975785865248),(1530,468430991464718404),(1531,8560081976655523119113),(1532,463906499438460975),(1533,463901001544548359),(1534,144296838723706290810476723457673614475268),(1535,468430992672694351),(1536,14462814868921438027822),(1537,10847149425139122552871),(1538,106115154436265),(1539,1148538315999994054),(1540,88255422209552704338296836),(1541,454914145603756037),(1542,1148554810150944999),(1543,62128917299292),(1544,1886474563802689492889026456379398),(1545,53332622385169),(1546,436900846606229533),(1547,100616454529047),(1548,468429892288561160),(1549,126457663250569),(1550,8486515702584237539465),(1551,15101255833),(1552,92364681420821),(1553,999917878961954969),(1554,1080989266169765993),(1555,1148557009173881022),(1556,972895730301067417),(1557,1035946675980648582),(1558,62129319985231),(1559,70126220897281482859790470),(1560,126455112474729),(1561,972865490711117959),(1562,549707644132965457773498335366),(1563,55312193634059060834254911),(1564,131952670613609),(1565,9445818464103182475345),(1566,15369404468),(1567,572019281391935567),(1568,33853944744784538091667493),(1569,2150168177918503742550628370685956),(1570,468429893161099300),(1571,1482920),(1572,508963937061117969),(1573,55531042127892),(1574,123709555400902),(1575,3984965149813551693844),(1576,436899747497435168),(1577,52232909922324),(1578,436865108451442708),(1579,238708374383042582),(1580,436884899660742676),(1581,6715123802920658149430),(1582,549493036112338997),(1583,4685909891720541642781),(1584,8855247886883912065045),(1585,5704802357),(1586,67),(1587,688195),(1588,66528037576771),(1589,572019281391763503),(1590,76473450434700800018350225),(1591,1031427680908943508),(1592,1153061708514517214),(1593,140202162692249),(1594,554003234286264358),(1595,292763116192899092),(1596,382841706011574301),(1597,382841706145816605),(1598,972883632652992660),(1599,1153061708313141438),(1600,69825297096763),(1601,123709555400727),(1602,292768064196575261),(1603,571992890830938160),(1604,17593863929873),(1605,382823562458898449),(1606,1153027620231151769),(1607,118761685901462),(1608,1139510766987681846),(1609,761192459732680849),(1610,1148557009912316094),(1611,571992890830938144),(1612,1153061707239088283),(1613,1148550411634647238),(1614,122060287959175),(1615,126457663250575),(1616,6308945987),(1617,81917643235378),(1618,7121289985950399873177),(1619,292768064666312729),(1620,720660062952030343),(1621,9445881507354093682848),(1622,77380144848956864553558185),(1623,968373436022988947),(1624,1139534415481462938),(1625,14227628085),(1626,1153061706366836926),(1627,9445746397715736690841),(1628,77379554490087314971697305),(1629,571992890495352854),(1630,571992890495377430),(1631,4685864843627626668057),(1632,508967238012108817),(1633,508967238012248081),(1634,1062977070777794597),(1635,436884902144081949),(1636,7969961801733610045576),(1637,8486502191785355886726),(1638,127005875314838),(1639,1067415241073754160),(1640,13503584177088541343783),(1641,118210252169369),(1642,1013428673683046548),(1643,9335079391288017813558),(1644,7969961814377993674887),(1645,824246703007891592),(1646,508942496182009901),(1647,544996034964373574),(1648,110016382124033657992216644),(1649,423386197419933718),(1650,981901280825409620),(1651,1144046262788145329),(1652,15053034108739421585474),(1653,2576128490155799620174094440783916),(1654,88859885128367218314625030),(1655,2150170653798360943369593620054020),(1656,247715573369307155),(1657,15089819494550180372486),(1658,981897982155882520),(1659,140204712927422),(1660,131956831363177),(1661,1080925486777049109),(1662,104465886920857),(1663,614085967227608350223638904980),(1664,3579091739247999860805),(1665,2150173130585465969776790174449692),(1666,1040457421293019305),(1667,1837537925454880826),(1668,391858251249369095),(1669,127006345191593),(1670,5172465097190550332558751723872341),(1671,14429905062),(1672,140204444623079),(1673,292749920375586836),(1674,100617059352726),(1675,100617059377302),(1676,2150158273189152981948456065581074),(1677,130618134431408136),(1678,436884902009765913),(1679,1071984270166507591),(1680,1040449723704877209),(1681,633902075796053850299794063534),(1682,77380587593332632860598448),(1683,1153027619291398205),(1684,75323526479940),(1685,122603130593312),(1686,544996034964398118),(1687,544992186538844167),(1688,436900846605934617),(1689,123314344747336099095494722),(1690,968379483134885942),(1691,15053092659383337893938),(1692,454892702778163205),(1693,6174728277),(1694,1148557009174143198),(1695,423386199433338905),(1696,17614319707706164455336192668613386246),(1697,47833453633555),(1698,56630687506451),(1699,5192910944804581875748044407046296),(1700,33539064520742),(1701,495453140528414807),(1702,495453140528439383),(1703,391843405828882440),(1704,1416251145350923396039850737252569450780180484),(1705,54432000286740),(1706,311992929976338372197068931138),(1707,116560313360519),(1708,311992929976338370547801489474),(1709,1000293939306824141793743487026),(1710,4169432590551519699012),(1711,508963939276185677),(1712,47832447107091),(1713,13503584176538181550119),(1714,163423802254450953630540414980),(1715,69217755492009345446109236),(1716,7969961813278951940243),(1717,8301994206003068993669),(1718,436899746758762513),(1719,131956697145449),(1720,1008890439305035872),(1721,1639370194458222636),(1722,215421516141055859897210675204),(1723,1148541614467629206),(1724,53332421533776),(1725,508963937866604583),(1726,140754602959041),(1727,1148544911525994665),(1728,2292184663457042605729569818902594),(1729,84023517582450822507331602),(1730,139103254118496),(1731,69826371084375),(1732,572017629976780822),(1733,1837537925454864445),(1734,544991085618315332),(1735,15033868384),(1736,53332622811168),(1737,8486263457566811160592),(1738,30830043577577798159613956),(1739,12876304794493026664514),(1740,262463237744553761983627837444),(1741,1747451633954234372),(1742,1071983720276615337),(1743,6494015113553259995281),(1744,138548129570897),(1745,1319590975911280644),(1746,32038674285319895036256262),(1747,508967238012510256),(1748,1008926177124515936),(1749,262470492037476332790507159556),(1750,1044931881915957381),(1751,116551789518869),(1752,247607957346947703477347958790),(1753,69824827506767),(1754,15033172020),(1756,454896551270432813),(1757,262470492369558261266127536146),(1758,119687567288493311217205314),(1759,13503521126143398363185),(1760,2150158272886700103058918511525892),(1761,423386197419933721),(1762,391847256133115929),(1763,2150098843603716468584700197396484),(1765,423386199232012307),(1766,1157564208629153856),(1767,67792919959790646135736381902550482992),(1768,117661570228361),(1769,10884056418588134064165),(1770,468429893160902701),(1771,14429962423),(1772,32946918338680238968946732),(1773,1148557008100139191),(1774,1324119320187691014),(1775,118209782268057),(1776,77078356079876674463203382),(1777,1157564200911634496),(1778,972865490711109768),(1779,4169459613797343174701),(1780,26297162090371741957390355),(1781,391858252256043027),(1782,436895898468089885),(1783,382835107062530056),(1785,454910295635566617),(1786,468430991934488644),(1787,7969952794534355206277),(1788,77379554481080115716956305),(1789,9482765963555997745204),(1790,572008833883758630),(1791,391851654649405465),(1792,1085493417432424617),(1793,572024229798355023),(1794,968361891083747464),(1795,968378385771577497),(1796,16912252980),(1797,9482765964655509372982),(1798,1035941177348726927),(1799,508967238012370989),(1800,262471398990104467994314973190),(1801,454910295165779973),(1802,140200014823577),(1803,436884902143983641),(1804,15089914069593136472110),(1805,572013783833829438),(1806,12282282137),(1807,1319612968828518444),(1808,32038674276312695781498884),(1809,140754602959031),(1810,17614238568165740802326436309092384812),(1811,122060220711095),(1812,999917878962077849),(1813,8302025743299115614368),(1814,1153027619761291424),(1815,14647012062339038109705),(1816,1182079702824601934320332160512943456423944196),(1817,1819482839713095684),(1818,69825901322327),(1819,212945636025596127444004290564),(1820,5963328036398969960842355181559831),(1821,468418346275217413),(1822,15089828501747556081668),(1823,468427692728123400),(1824,869299194304921649),(1825,3837377684776531107872),(1826,418870503634346005),(1827,119988322814685248619708420),(1828,2271793298505211346584496205070345),(1829,1992356458997481521156),(1830,734156016010969188),(1831,1153060608667254845),(1832,7121258459652959781012),(1833,1134991228871426180),(1834,106113677393944),(1835,468429891953074246),(1836,981897982156111924),(1837,12215296054),(1838,122105418783589787358388268),(1840,17614218290707897049534109230584750124),(1841,2150165700527083429826656962060294),(1842,9445881505702342918306),(1843,138553096519884),(1844,1035947774888738918),(1845,92369177993301),(1846,88514981232656),(1847,9445818439364641104032),(1848,1139509667476054068),(1849,391858251249393671),(1850,123615875171906914477318165),(1851,72846082535908822301819040),(1852,17614380545032059669663706764966117405),(1853,98966247743509),(1854,77380661164111952570761376),(1855,468418346409402375),(1856,972865490711117847),(1857,138544169787413),(1858,1144013269855019029),(1859,574468258824014910867908100249),(1860,1576329145255452749),(1861,981897982156013702),(1862,77378373754334914192621728),(1863,9408978994411810865312),(1864,77078356066349937293803673),(1865,9408978994411810791452),(1866,77378373745326065670439072),(1867,864737861994487829),(1868,1148522920823586978),(1869,6715425574331791884309),(1870,88859885128367218314625047),(1871,1134960438116098101),(1872,1085469776657326242),(1873,138550612500549),(1874,2028404388097684947838993942331398),(1875,10847131410740076142598),(1876,14905446628856040955950),(1877,8264952076524132671509),(1878,648554082684076057),(1879,9335137994714465509540),(1880,99511977042005),(1881,47834259185671),(1882,468430992873914404),(1883,72544367756494956485935254),(1884,6715051738727738425397),(1885,819701865049923605),(1886,88520954478620),(1887,1153061707239112815),(1888,810731501985128533),(1889,88520953921552),(1890,68008017894027495310082076),(1891,1482780),(1892,99512312635477)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2711031,get4 s2711031 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2711031 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20b443f85cd0ecd 0x1f9474987cc8b9b 0x1f6c5548d809b6f 0x1f840e181d50b76) (w 0xcbc33189670cbe 0x1f1c3f28b7101fa 0x12e428584b71a1a 0x34ec24f84d509b6)) (q (w 0x17a25b8c5e918ca 0x118a686cb7111fa 0x139c1ec875319e6 0x1d02273c49f1ab2) (w 0x139c1dc87470516 0x37262258e73093e 0x62c7474df198ca 0x37c463c88711cbf))) (q (q (w 0x1ff446e8d0d051e 0x34ec2f48b71103e 0x87417645e9837a 0x1b4c0c382910116) (w 0x49415382a90e16 0x8401580250e8e 0x118c1fa84010772 0x30c1e1800109ce)) (q (w 0x14240de8d3b0896 0x231c3df40258bd2 0x1a740e68246918f 0xcf419c82e50dbe) (w 0xffc39f82910a9a 0x1e2415483f90802 0xa7c25f8125054e 0xf64010802b0002)))) (q (q (q (w 0x318c23180250786 0x127c22588c70186 0x17a428481bd1a76 0x25140c985b8804b) (w 0x2d7c42741cd8a12 0x2a8432e43c390ca 0xcbc3398b0b1326 0x376c2dc440190fe)) (q (w 0x73446b83c30802 0x97443541cd8a12 0x56411287f500ea 0x1a6435886c70282) (w 0x5c449082a90056 0x39c07181cd05ce 0x35641fc847301be 0x11644638c6308c6))) (q (q (w 0x1354315844b08d2 0x17a4284849f095e 0x12f40de80c91cd6 0x21d2012cd3b004a) (w 0x10427340759a0a 0xf0e31783b30756 0x17a43e581650fc9 0x20b40b288128803)) (q (w 0x213c747886489cf 0x324443245b98fde 0x10044428a7b0d63 0x960de844b004a) (w 0x34ea200cea70c29 0x31942f485091b92 0x6ca2f4c1bd004a 0x1cec36a86150a62))))) (q (q (q (q (w 0xbac6f486a50d26 0x118c01582e3029a 0x17a4064897f054a 0x94739828f18ca) (w 0x34ec24f844b037a 0xcac1928216804b 0x6f62948cec829b 0xf222f4c61f11d9)) (q (w 0x9451d43c980d2 0x229c6aa46c79a76 0x34ec3f384bd0d8e 0x188c48a473b804a) (w 0x224a3c4c0250e7f 0x1b1c45383c30c3e 0x1e24426873b07ea 0x112c69d8025122a))) (q (q (w 0x12e476487c8804b 0x9b413b82da8787 0x392a16dc31d06aa 0xdcc31d46c78196) (w 0x1e2637081bc8e77 0x33fa46bc40f0cad 0x2ac28a8aa182da 0x18ac2348459126e)) (q (w 0x2d7e48e80df0a12 0x2dc62258d0108bd 0x1a942988d8b0c29 0xe1439d8d409923) (w 0x324231dc44b0c76 0x118c15382a51a72 0x5c00980188e77 0x188c3e44c91801a)))) (q (q (q (w 0xf0c5b84d018fca 0x11436343c3804a 0xf0a69dc46f1a1b 0x11bc0228b710c76) (w 0x942258c65123a 0x20f431388d08787 0x2a3e54787a68c77 0x25a26a0c62310fd)) (q (w 0x25ac72d4d55817a 0x25ae012891d01be 0x11bc4b381d51111 0x25ac418891d01be) (w 0x25ae73580250896 0x944b58d3f12e9 0xecc20b8caa92d7 0x4bc02c87e10cde))) (q (q (w 0x96c4c04cab81be 0x35663118ea29303 0x39c422f4d8b88be 0x3ac4425844b1b93) (w 0x7544c888f69bb7 0x21947048add0386 0x247406f8c470c46 0x38446554add804a)) (q (w 0x118c02c83851332 0x324c751812f0f36 0x37c6238c650896 0x2422655c18d095e) (w 0x118c3f283d9096a 0x31942258cab0156 0x3ac076846f0c46 0x112c6c78add123a)))))) (q (q (q (q (q (w 0x376c01283c312d6 0xe146dd8e629213 0x209a4b5c4b50896 0x1f2256ec3c31212) (w 0x3ac076846f12d6 0x376c484891d15ba 0x2426012844b18ca 0x2b764698d0511a1)) (q (w 0x11bc1c1838906e6 0x3aac69f885708c6 0xa6c012844b0f62 0x32ae1e1881f1212) (w 0x21c40c58e8f11b9 0x32aa6c7c7fd103e 0x36e247ec3c311fa 0x31e43eb4ddb85ca))) (q (q (w 0x363c47e8df1851e 0x23f648483c31956 0x37c23484fb0399 0x112c22c8461095e) (w 0x27b4012891d0c56 0x73648488fd1cd6 0x1e7c73d896b08c1 0x319448e80eb08de)) (q (w 0x112c0e68d3f1ce6 0x736484829b004a 0x11bc02280c30d8d 0x2424012891d0896) (w 0x231e46388fc9957 0x114631896b0f95 0x38c225846108de 0x341447b4d8f923a)))) (q (q (q (w 0xe0c1c48e099622 0x39ac0b2844b08c6 0x231c6c7844b08de 0x9448488fd1956) (w 0xa3c63c879e918f 0x34fc48481cd1957 0x1f1a0e6c025118e 0x73448480c91b6e)) (q (w 0xc7413b835a918f 0x6641904d8f8ce6 0xc8640a8813105a 0x363c43f861f154d) (w 0x247406f89bd15ee 0x112c190818d0b72 0x88c39d89268643 0xa9423084630056))) (q (q (w 0x39cc48e80eb12fe 0x112c4638321051e 0x319447e8909004a 0x4546864321839a) (w 0x358c18289dc8b73 0x10fc73345cb8b96 0x1bc418089dc887f 0x8dc1a248c7833e)) (q (w 0x330c4ee88c70306 0x2c3c3f082ff0432 0x1f6c2e58c71154a 0x13ec1c483850662) (w 0x3af43f287c50cca 0x1db436786e10b72 0x32c67986970d42 0x45463280b70192))))) (q (q (q (q (w 0x112c237804501be 0x7341908025123a 0x60e1e1890911fa 0x3a2a0e6c2e71821) (w 0x139c47e43318026 0x16e6704886489cf 0xdcc2dc861f19ad 0x112c23183830712)) (q (w 0xf0c012846f09ce 0x249a1e1c44b0306 0xa9439d802b05ca 0xf0c14780eb12fe) (w 0x1140c1846108c6 0x3194190891d08de 0x96012844b1212 0x2c120c1c313042d))) (q (q (w 0x1cfa189ce9515ea 0x97c1a24321804a 0xc8474243c3860a 0x187c48a4321804a) (w 0x9419084631126 0x8f40cf40258896 0x139e6b08b350643 0xeea2e5cc471021)) (q (w 0x2cfc6c88e3d07e6 0x137408b80c10a2e 0x24744ba86cf86c6 0x112c01289d109ba) (w 0xdd4621879e8e77 0x27441b184dd1b66 0x12e4258846307b2 0x94225873b08c2)))) (q (q (q (w 0x1cfe6aa8ec68e77 0x1732449c19310ad 0x188c4328ac1020e 0x231e15581b50376) (w 0xbe45da8c0510c9 0x312c47548c7918e 0x23f6313844b0c46 0x23f2484c6231019)) (q (w 0x29c0b3473f8e7e 0x23f650687a4814f 0x23f43658ad51061 0x1e94425867f0326) (w 0x1cfc3f6883d1066 0x100239dc73b0b96 0xadc15c8647061a 0x19fc0c98ad48803))) (q (q (w 0x23f66b88cfe8e7f 0x1e6c2188e791641 0x329448682830fca 0x188c58888eb1cee) (w 0x6940da81bb11fa 0x11a422c82ab18de 0x62c2718c650c56 0x2bfa47ec02509ba)) (q (w 0x3acc57fce110d4a 0x23f45c380c7016a 0x319422580ab118e 0x231e01284e309c2) (w 0x23f417c8ea308c5 0x173247ec8c70896 0x25722e6ce5b0c46 0x1de403480fb092e))))))) (q (q (q (q (q (q (w 0x1374315846908b2 0x23f406a80d1004a 0x356c1ce8d80970f 0x1a94075829708e6) (w 0xeec231837506e6 0x243449b84bd0e4e 0x1f943b38e770076 0x1384632844b0c46)) (q (w 0x231c012818b09c6 0x2e1c47e80d501a2 0x34406a85cd1212 0x173639d85cb11fa) (w 0x2bfa463c0691951 0x350205ac0c7016a 0x9dc18a45cd8b9a 0x2bfe646835d11fb))) (q (q (w 0xbec179897d1601 0x2ed633f8aff170f 0x20f44d188331096 0x9426e85cd0fda) (w 0x60a2e6c73b0b96 0x62c39d41838632 0x3541e4801898df 0x12e406f8cff01a2)) (q (w 0x11642848b5f123a 0xd4a1e4c62b08d2 0x4bc18a82ab03de 0xaac0da81a501be) (w 0x3a8c4cc41ef923a 0x324c02c890d0f36 0x247406f812f1cee 0x7bc17c88dd101a)))) (q (q (q (w 0x1cec2e68c6f0792 0x3ac2dc41ef8b96 0x1f9425a8dbb0712 0x118c237838318ca) (w 0x188c225891d126e 0x17342e581ef0156 0xf2625c8b5e83df 0x1f220f7c1ef1a81)) (q (w 0x268e4d183c98792 0x20fc49f85850bfd 0xf2441e4b5f908e 0x2ed40f785cd0e76) (w 0x1fb441989a31096 0x172c39d85cd03de 0x25ac131855683df 0x1db41bd85c908be))) (q (q (w 0x1b9c38086970dd2 0xa54023819f0dc2 0xadc15d854b0482 0xf2622584731b12) (w 0xdd4231801d075d 0x17361ba8dc08aaf 0xeac05a83d5053d 0x109471d473b88be)) (q (w 0x1db41bd85c908c6 0x1b8437387010d2e 0xfec2a58241033e 0x3ac3288dfd0c6a) (w 0x11bc022830712ee 0xdee012891d0896 0x25de05880c10d49 0xd1a4d1cccd0fb5))))) (q (q (q (q (w 0x4741118c6f8436 0xf545cc83b30362 0x1a4c22f83bb0daa 0xe2c6dd87d912ee) (w 0x112c05880c1017a 0x189c1b184e309c2 0x1c4c0f7802512d2 0x2e66225847312d2)) (q (w 0x2a3c646c5cd08c5 0x31943d380e301ce 0x9427184e10896 0xb343754ca99732) (w 0x192432186150682 0x38e44a485290dc2 0x45c05e87d90fb6 0x335e071846d0896))) (q (q (w 0x118c686c3610b99 0x25a407180e719ae 0x37c6548627199a 0x311c0f7844b1732) (w 0x25a601284e309c2 0x138c27084dd0791 0x941838b3518ca 0x2e661ea83aa8793)) (q (w 0x137422585cd0e75 0x2cd463284e309c2 0x94076846d060e 0x32344b481ef0792) (w 0x319459a83c901da 0x7bc2258969060e 0x1cee01284e309c2 0x25a63da8d050f65)))) (q (q (q (w 0x1f2a646c5c30c99 0xecc02c812f01fa 0x319475e829f07aa 0x11cc01e83ae9953) (w 0x32a47088cd78716 0x138426e844b08ba 0x1cec632802509c6 0x33f239dc44b1b16)) (q (w 0x35642314d41829a 0x1cee225873b1aab 0x355622580ab1aa9 0x2d46ba473b8e76) (w 0x112c2e6855708c6 0x7bc0128307166a 0xf261e4846d01da 0x13842718c650e76))) (q (q (w 0x14f239dc02503de 0x91439b85c90bce 0x128c6c386151766 0xecc375873d076e) (w 0x1b0c351845f1952 0x7401386bb0d7e 0x25e40778375018e 0xe240228363173e)) (q (w 0x36cc48e809908de 0x1cec08a80250896 0x265c69940ef83de 0xd8c04c80ef16e2) (w 0x1cec48e846f008a 0x942258db3022a 0x1b4313875481df 0x25c0c6812f118e)))))) (q (q (q (q (q (w 0x18ec08a80df12f2 0x145a251c04506c6 0xe7425185091542 0x3bc231837506e6) (w 0x11bc315846908b2 0x1cec48e80df0896 0x1f2a077cd55188e 0x1ed2251c0df1346)) (q (w 0x128a31dc7a7199a 0x118c22f809915a2 0xd8c48e8389008a 0x942258db308de) (w 0x1bae39887f68947 0xdcc6dd8e3d0396 0x18ec25180e306ea 0x37c5cf8c470712))) (q (q (w 0x112c237804506c6 0x940f7873b123a 0x11bc1b1837b01de 0x3be0f7844b0e76) (w 0x20d466b80b50f91 0x118c07784e309c2 0x285205ac44b004a 0x2d605a80ef187a)) (q (w 0x72e68289b71b39 0x14ec17f86090c9d 0x75441f8027057e 0x25ac4448d671aca) (w 0x3bc4188811106a 0x117c237804501be 0x247422584630132 0xd8e08a8025016a)))) (q (q (q (w 0x7546218b091b0d 0x20d41d9888907aa 0x1d1c1dc846f0706 0x30405e811912ee) (w 0x117c1b187a50d9e 0x20c4408883508c6 0x112c237804501de 0xd8e01280b5123a)) (q (w 0x11bc1b18d671429 0x20442258831016a 0x138c1e440b581de 0x20d405a837b09c2) (w 0x2d601281ef01de 0xf541d9805919b5 0x2ac06480071d7a 0x2d42258cd708c6))) (q (q (w 0x45401284e109ba 0x3be49788ea800f 0x21d447b88010e7d 0x112c73d846283df) (w 0x213a1b1c0b50536 0x3aec23143c9976a 0xd8c00380b50896 0xe2466681ee800f)) (q (w 0x128e0c68bb486c7 0x1e225800708bd 0x2ac0648ebd025d 0x1efc39f87a88a77) (w 0x19ec21b85228c77 0x19a633483b28d9f 0x1cde18d86871375 0x19241d885f10869))))) (q (q (q (q (w 0x56419f803d02ea 0x89c10d822508e6 0x6cc2e68dbb0282 0x31e415482930522) (w 0x137405a844b05ce 0x1b24380873308ba 0xf641dd86dd0e06 0xd8401284e309c2)) (q (w 0x21fa0a0c37306ea 0x30d2399c6870cf6 0x4bc4d28d57029a 0x10dc22183b100b2) (w 0x38043998523082e 0x63407e82510b0a 0x201c39f887a8e77 0xd8c077873b121a))) (q (q (w 0x7ba077c0fd031a 0xd8e1c183891a0a 0x10c0e4823d0c99 0x16f46a585530c12) (w 0xd8c23981cb03de 0x1cfa0f7c5e50c82 0xd8e4f88b110ffe 0xd8c0f784d501dd)) (q (w 0x11641b9829f0282 0x137405a829b0896 0x1c0437084af06da 0x9427184e107b2) (w 0x3f4128800706c2 0x2392077c4d5031a 0x79c6a041ef85fe 0x1f643f08e011d5e)))) (q (q (q (w 0x79e1b687c50fca 0x2dfc3c881cb1b25 0x79c2f28d510862 0x36ec02c84730762) (w 0x32429d8cf31926 0x112c49b80ab016e 0xd8405a80250c82 0x63407e8251022a)) (q (w 0xeec1b9836f06ea 0xd8426e84d506de 0x1384271800701de 0x29c06e40ef804a) (w 0x31f40c5831b00da 0x50424b887112ba 0xa6c315846908b2 0x137407e84d5016a))) (q (q (w 0x13841ec829f004a 0x9426e836109c6 0x32475e8cfe814f 0x3f405389370156) (w 0x18ac234845901de 0x1c01284dd016a 0x3be0a0829e814f 0xd8427083d909c6)) (q (w 0x79e01284dd000e 0xd8e0c687ef0791 0x79c49b8ebb0169 0x137442b886506c6) (w 0x17c2053c0a7004a 0x1e8431d41e78b86 0xac42f8a6c8793 0x2d43898e3d0042)))))))) (q (q (q (q (q (q (q (w 0x13841ec83bb08ba 0x14ee1b0802509c6 0x50429d83c90f61 0x138426e83d9053e) (w 0x1c1b0802509c6 0xa6c7604141814e 0x50605380b50282 0x1e9c3f5853b0f95)) (q (w 0x2d422580a70282 0x2c141ab40a7800e 0x2054128831b0cfe 0x204c07e818d0fd2) (w 0x13741ec80ee8283 0xd8401284e309c2 0x3bc610846081df 0x39ac40f882d0282))) (q (q (w 0x135426e8007014e 0x1e05a80250896 0x2002053c1d50fb5 0x1144bc40ef999a) (w 0x11bc06180b70196 0x112c631891d08c6 0x34da0a0c007016a 0x25e417282930de6)) (q (w 0x340c18486351822 0xf641b0844b178e 0xdcc1ba8b9f008a 0xd840e642518712) (w 0x29c31a8bb6839b 0x29e28483611a06 0xc2471e8bc51b0d 0xd845e382511a06)))) (q (q (q (w 0xf261c4837507b2 0xf6425a88790399 0x17d20e6c375008a 0x18ee154853b844e) (w 0x49423b83390676 0x2f1c12883c901c6 0xe746d983a1039a 0x11741b0802506ea)) (q (w 0x112c237804507b2 0x73605a8007123a 0x1d455342518a12 0xc4c6218e5480eb) (w 0x19fc05380ef096a 0x36cc1c485b900ea 0xf6422e836106ea 0x11bc1c180df0a12))) (q (q (w 0x1ccc73740a78896 0x3be284890d128a 0xc4e374870d061d 0x9448e8251014d) (w 0x7da053c141000e 0xa9a0e0cdad0382 0x1b7417282930366 0x7346998c1112f2)) (q (w 0x11422e8361016a 0x36cc1b98375123a 0x1c225846f004a 0x1d546828774839b) (w 0x25c562813700d2 0x37c08a89790316 0xe2424b81cd00ea 0x11a422c837506e6))))) (q (q (q (q (w 0x50422e83610c56 0x1141c18115014e 0x1c48e844b08de 0xf26557865080eb) (w 0x2b742588c4312d1 0x11bc6d983830712 0xd841ba83730896 0x504053807507b2)) (q (w 0xd8a03ac025000e 0x21940a08115039a 0x297c42b40a780ea 0xc3a053c075014e) (w 0x1c3c30a82450522 0x18d46c38bb30e62 0x36ec1c48e3d0d32 0xd84225837506e6))) (q (q (w 0x9412880e701c6 0x11bc48e814107b2 0x2d403a80a70f4e 0x36ea128c0070896) (w 0x11bc12888570962 0x29c3d3891d01c6 0x112c0a0836100ea 0x34ec48e4075800e)) (q (w 0x112c23087eb000e 0x118a03ac0b500ea 0x1b3405a81cd0d8e 0x2474225846f008a) (w 0xa32053c00700ea 0x2b3c57a81cd960a 0x6644168b1b0cfe 0x39ac3f480a7102a)))) (q (q (q (w 0x1d448e80df1026 0x1182053c4af000e 0x2d405382518d8e 0x112c23780450d9a) (w 0x29e0038075123a 0xa94146c2230365 0xa4c36e830f854e 0xdd41b98dbb1a66)) (q (w 0x1174258844b1b66 0x11bc40b80250282 0x112c053881f000e 0x2d41288075016a) (w 0x112c23780450d9a 0x1e0038075123a 0x185439882311b71 0x191c18586e919d2))) (q (q (w 0xadc37086e7047a 0x11b41c484010572 0x138c632828f0896 0x17345cc83ba80eb) (w 0x11cc2ab80eb0d4a 0x31942258e7300ea 0x138c27080b5000e 0x6b429e4075804a)) (q (w 0x172437687310b3e 0x361c186830b0c2a 0xa3c14f8bb30c6a 0x1942053c76d18ca) (w 0x2bba0a0c9dd1bba 0x90c376808d043a 0x19c0a0830d0616 0x29c1ea83df0766)))))) (q (q (q (q (q (w 0x1b4435486e1030a 0x1a6434986970d66 0xa3c23180cb1cea 0x941c48db306f6) (w 0x112c739895512d6 0x319405a891d01d6 0x1a94375408d800e 0x29e1ba83730b9a)) (q (w 0x946d98389011a 0x31942258e73051e 0x2d448e80eb12aa 0xa2c395408d800e) (w 0x23469984b70962 0x112c7398db312d6 0x255469f802518ca 0x1c05a891d01d6))) (q (q (w 0x138c2e6407580ea 0x39cc22f802509c2 0x1d423080b718ca 0x23605a80070896) (w 0x11840468bf112a9 0x39cc147807508be 0x2d40128c650896 0x153c4774007800e)) (q (w 0x164c2c881c303aa 0x1d60f288e2804b 0x163c6a588ef1a0a 0x1c41285930b22) (w 0x2d631388e2811b 0x2d20a0c00706e6 0x1c4218141177e 0x23451f82c4816b)))) (q (q (q (w 0x1854147885d004a 0x2d42c9844b0b2a 0x3352003c007104a 0x2ad42b0402581fa) (w 0x26dc2ae408d8b06 0x1f8c05e87bc816b 0x1ec405e87d68283 0x7964c18848830b)) (q (w 0x2a8a118c0071282 0x37440fe4243980a 0xa2e2e9855c84a3 0x149a1b1c181144d) (w 0x19e21bdc67b0886 0x3d43b943df8156 0x1a407d89468803 0x161c340863288db))) (q (q (w 0x1b4034876688e7 0x138e50c846288ef 0x4822abc5bd1a95 0x65c3c145b980b2) (w 0x174e6bd8d948b9b 0x2c3a354c17b1259 0x125423946b397aa 0x1b362ec8d3c8d8f)) (q (w 0x1e0a368c4ab09a1 0x287414546eb80ca 0x133472c470d842e 0x3f4666470f898a) (w 0x1cf600389108e77 0x394a3f5c05d0241 0x16ec2af47f781f6 0x217e2ec89f490bb))))) (q (q (q (q (w 0x21e60b484150cbd 0x2c92444c1d50119 0x53416148c78056 0x24be63d87e491cb) (w 0x1542200c0fb0801 0x78a49bc3af007e 0x78e0ff81fb0492 0x92622589e70fc9)) (q (w 0x2c9a4aac53108c5 0x29dc3f1496985ba 0xae411e831092d7 0x268e0bd8a70932f) (w 0x26960ea8d150395 0x149a51fc18b1c59 0x4344444a71887a 0x22262c18632821b))) (q (q (w 0x28fa550c6e31b79 0x69c0fb4a3f850a 0x22143f24ab5834a 0x221622586191622) (w 0xae411e82230621 0x2b466e28923143e 0x1cf611888850e79 0x1f8a442c1c71b31)) (q (w 0x112c2318add8192 0x2172577c00706e6 0x2bbc118485d8706 0xa3c06f82b68463) (w 0x2f8257ac30715df 0x25ac46d4b0f8302 0x2dc600f83ae964f 0x1cf45d9c61f11d1)))) (q (q (q (w 0x2912118c231000e 0xdbc14f4a458302 0x6ca5dac46308c2 0x2ede15282a705ca) (w 0x39725e2c265190d 0xc547464bc78602 0x62c57f82fb05e6 0xb1e0a682c695ff)) (q (w 0x351a5eac01f0551 0x135408a846908b2 0x112c5ad88db0326 0x88c3834bf18186) (w 0x2b5261ac2cb1823 0x19e43f142db85b6 0x311e30b82309887 0x109414f473d8e7a))) (q (q (w 0x335624a85249953 0x2e1c1ae88fd06ad 0x374c0cf48fd8326 0x1964209865a970f) (w 0x336e111819c99af 0xd3c1ad82f304e5 0xc5a1a7c31b031e 0x2bfc4154d038b62)) (q (w 0x345630b88090f7a 0x173c1b38d030bfd 0x19fc59345ff979e 0x26364c686171a2a) (w 0x309a681c2fb0629 0x15cc4684c278bb6 0x176c2ae4d1591b2 0x187c57f87b28bb7))))))) (q (q (q (q (q (q (w 0x34de2b28285156a 0x34dc3dd880715fd 0x34ee30f889a9a6f 0x22d26a0c5650bfe) (w 0x311c2bc85771a6e 0x187c6b74d37931a 0x311c4c68d370cfa 0x311e30f88e2931b)) (q (w 0x15820ecc24d03b1 0x13745f840b5816a 0x2b52126c0e9123a 0x310c5f84d379296) (w 0xbec18b8c2697e3 0x25ac69b4c27960a 0x2fc469f496b90c6 0x248a5f8c44b0186))) (q (q (w 0x2262621ca1f051a 0x30c36548998c3e 0xa3c0748ad09a6f 0x263426a8c4716ba) (w 0x2d7618d8d0a95a3 0x1b2c69f84dd1d55 0x185c12646cb822a 0x2124415896b131a)) (q (w 0x2c1a126c6171012 0x187c42c496b8c3e 0x333430f88e0988f 0x2b540b6811f01be) (w 0x187c3ff4d51988e 0x35542b88d509aab 0x34dc0038577116a 0x934003896b0186)))) (q (q (q (w 0x2c9c424424d931a 0x2c9e126867f0c2e 0x7540ec85dd04a1 0x2e5441b81cb1b3a) (w 0x35bc36585651052 0x2c9c003857919f2 0x11a4126867d0cfe 0x7663118641131a)) (q (w 0x242a126cbf110c5 0x309c00788f50ade 0x8c412682db063a 0x188c40488491056) (w 0x263430b89631226 0x2b4469f423183b2 0x76411880070aee 0xb6c47c424d931a))) (q (q (w 0x243a128cd41188e 0x934128889905b6 0x15dc45a85711c9a 0x1c2bc81d91742) (w 0x73c047424d8462 0x25f44918c470552 0x93416e82f3160a 0x15944c6896b0186)) (q (w 0x15dc45a85711c9a 0x8c4003857903b2 0x187c439408f8c46 0x176a118c57703b3) (w 0x1a126c217143a 0x185c047887d0462 0x8c62bb8006811f 0x1f5a128c57110e9))))) (q (q (q (q (w 0x70c42e42db82e2 0x176e1948e9885e7 0x4da365c5df0cb1 0x1a84754485d81fa) (w 0x258e148898a916b 0x2992365ccd70d95 0x97c754497d89ba 0x3f475b8a6a931b)) (q (w 0x13f42424a1d865e 0x2c9e2448c2295a3 0x2f0a200c0fd0801 0x15d46af4b958cca) (w 0x2fc63398d7c9787 0xd22623c67b1a49 0x6441e643498912 0xbf61b282fc879b))) (q (q (w 0x2bca5b6c22116d9 0x31944bc4af38ada 0x335e14b8de892f3 0x3ba2ffc6710bfd) (w 0x163c57140ef866a 0x276e0e289da95c7 0x2f02273c00509cd 0xd846e74d258616)) (q (w 0x29e1b080a69a6f 0x335a1b0c56b1a99 0x19fc47e4cd788a6 0x34de5968d3691fb) (w 0x119269fc42316cd 0x368c0d84d4182aa 0x354663d87d89a9b 0x1cf26acc5750e79)))) (q (q (q (w 0x5ec6444d5b8ad6 0x358e30b8bb29abf 0x2ece30b80531765 0x3414666840f0b11) (w 0x5c43f145899b3a 0x8a42f84d058f7a 0x5e40bf879e9acb 0x35c605e87c49acf)) (q (w 0x1d22ccc5990f45 0x1bca03ac58f0b26 0x21226bac26304be 0x188c30b8bb315ba) (w 0x2ece2bb882095bb 0x28a26becadd000e 0xbcc3284a298672 0xbce26e89d11bfa))) (q (q (w 0x187c6be4d8b860e 0x363e44d80069afb 0x140475089fd0499 0x173c63883290ab6) (w 0x1572126c66306ce 0x363c2e7824d034e 0x35f456e80070aca 0xca60a284ac849b)) (q (w 0x23824fec23115b9 0x364e4fe8d8f8ae2 0x93656e8007049a 0x158235ac6b511a5) (w 0x36de4e88da38706 0x112c0ea823111a2 0x21626dcc0070aca 0x112c11888d11b16)))))) (q (q (q (q (q (w 0x35f46dc80070aca 0x8c656e808f049a 0x1e44257819106f5 0x30c24c8d5f08c2) (w 0x1eca126c459022a 0x112c234824d0e76 0x20fc1188d7d0c56 0x8c656e808f13fa)) (q (w 0x2162126cc790fb1 0x27f441f82311aa2 0x2b740038d93011e 0xea4092408f8c3e) (w 0x15c4420423192e6 0xea62b8885a86f7 0x2342047c623011d 0x15dc6c744998aee))) (q (q (w 0x216e2bb87b28e77 0x1a4fec5770ffd 0x23e0478add1ade 0x2b76423856d1081) (w 0x211a6a8c57910c1 0xb7c6d84d7d8af2 0x187c0474d8b8406 0xa9a6c7c987011f)) (q (w 0x31ac3784d938526 0x6bc3fa4db9935e 0x206a6ddc8970552 0x373e0478dc18c42) (w 0x119a083c1070f55 0x100c1a04467806e 0xd044c683449ba3 0x5a26e9c9af131b)))) (q (q (q (w 0x37a627c8ddd8102 0x2040b484090125 0x89c10d85f49bfb 0x30be0ea8c2e9c13) (w 0x5c46898c170681 0x384613189ae982f 0x305a71cc2e70fcd 0x29542af4c1785ce)) (q (w 0x247c32582ff0b76 0x295626e8db70c16 0x1f4a6dbc4cb0fa5 0x18844c4886d182e) (w 0x38ee6e781d5011e 0x1bc2725cea91b75 0xd1a729c2e105d2 0xf82708c3411c22))) (q (q (w 0xf862ce8371084a 0x395617182eb0de1 0x22342288bc30e55 0x12ec6d54e5b88e2) (w 0x38c07384db09ae 0xb0272ec9eb13f2 0x2d7471d4e638636 0x5cc3e54b5d9b9e)) (q (w 0x39ae31088529c77 0x5c43e54e6f811e 0x38441008ea89ce7 0x2d747374dd39ba6) (w 0x12a4362813e96bb 0x1b16173879e827f 0xa92708c2910549 0xe0c58446c58d8a))))) (q (q (q (q (w 0x39de23a896f1cdf 0x2d7473cc6210f59 0x347c6ff4b5d811e 0x2acc0748d890b76) (w 0x52c09f4ab381d2 0x114c66b86e108e2 0x18c1658d95033e 0x47c428823d00ba)) (q (w 0xa3c6e282b91a9e 0x365209fc0e918ca 0x4fc4c4414b88a6 0x2d765ae8541011e) (w 0x338c238830d0295 0x52e0748c651266 0x24ce1728c6f0551 0xbca637c08f1cf1))) (q (q (w 0x11d2179c4dd123e 0x3b415c8cd7808e 0x23c5ae8e789a3f 0x353e2bc85ee96bb) (w 0x31b2742c61f0fb1 0x18843e94e8b8322 0x2d7405d808f1d1b 0x3a4e0ea8a5496bb)) (q (w 0x3a4a74ac17f0681 0xdc43ef4e938b02 0xeba3efc3b30762 0x2d744c44e9987a6) (w 0x335c0a54b5d811e 0x272a0a5c0e919c6 0x2ec3f349cb851e 0x131c2678e5899af)))) (q (q (q (w 0x133e5ae8c6e898f 0x11c2637c4311cfd 0x2d4c0cf447188a2 0x1adc37080cf03e2) (w 0xc1c63286930d2e 0x1adc06741f193ca 0xa8a671cc650d26 0x372a73fcce3004e)) (q (w 0x2cf45c84dcb88a6 0x262a5c8cd910a2e 0x60c1614ea38976 0xa8c01381f09d4f) (w 0x1a820f8c28f10a2 0x1f4a757c0b3018a 0x333440d4eb185ce 0x23c267862101fa))) (q (q (w 0x3b475881f09d6f 0x214c1838cbd166a 0x133c08a85411d6e 0x23c31088bd1072) (w 0x3abe7578e5483e3 0x206c04787f90945 0x22b426781f110da 0xc420f8c08f0c42)) (q (w 0x2ec4944eb785d6 0x315605d8c549d83 0x395a763c18b159d 0xc5c0074e578846) (w 0x13b4638400f85f6 0x13b60b7892c862f 0x3afa764ccd70549 0x3a46ff8a8b05fe))))))))) (q (q (q (q (q (q (q (q (w 0x3b2e0cc8ace9d7f 0x11d227bc4f70d99 0x1b360748ebf09aa 0xd8213ac2751609) (w 0xacc48f4ebf8b76 0x3b365588ad3122e 0x69c3f88e630fdd 0x3b4625d85189d9f)) (q (w 0x5cc3e24ed38846 0x8b42db4ed58f42 0x1e7c0bb877a845b 0x1dee07e8b0a8b6f) (w 0x3b5e54b860b122d 0xd1c1a08263178d 0x3b462148ed09db3 0x241a6cbcd970981))) (q (q (w 0x9142e44edb973a 0x19f441445c98c96 0x3a7423a4edd902a 0x3a7648b83890c1e) (w 0x2bfa76fc16d06b5 0x5444284ee18cfa 0x2d4c0f3415182aa 0x95612a8b049dc7)) (q (w 0x394a73fce7f10a1 0x3b963938ed90786 0x32b272dc3851cb5 0x367c3bf4cad8cfa) (w 0x2c00881a5034e 0x3ac54c4d9f802a 0x16441b088ee9533 0xc1418082d291df)))) (q (q (q (w 0x18e2773c9350572 0x300231cc58f0b22 0xd844c887010482 0x394c76c48ef91de) (w 0xeac010837e9803 0x1c5c6de4ee98762 0x114c6f54eeb9dd2 0x8403386ab0d2e)) (q (w 0xe2435783ab0762 0x3aa476c4deb98ca 0x3b447724ed98e4e 0x3bbe1c486cc9ddb) (w 0x3bc605f80af0d49 0xa9273fc28f1cfd 0x133c3da496392c6 0x3bd62bb88729de7))) (q (q (w 0x1f6a77bc61f0e75 0x15dc3ec4ef98ae2 0x305e05d8c169df7 0x324277ec57111f1) (w 0x15c43da4eff82f2 0x1a4c44a869c9e03 0xa4c07381b30daa 0x24cc15482390522)) (q (w 0xd1c1a082a5023e 0x49244ac2e70176 0x2ec44a8bd597aa 0x38f438d489585ce) (w 0x3c165a48e529e07 0x386c321846b0c29 0x2b82235c52906c2 0xac42354643968a))))) (q (q (q (q (w 0x37aa158c9910c86 0x2a645fd446b8bd6 0xc045e386ed0d42 0x2d1610d8af28bd7) (w 0x2f42642c1711909 0xe4423a4bd180c6 0x2d246004f0781ce 0x5aa784c1711a26)) (q (w 0x22720b5c3891a8a 0x5c444a4b4b9696 0x39c1c88a8a912b 0x2a2c15985528723) (w 0x154c0e18cfc9e17 0x2b4c3248a8a99fb 0x362a786c0e91bfe 0x18c1d74d8b8522))) (q (q (w 0xc240738dba9e1f 0x321405d82e718ae 0xa0c52b4dbb82e2 0x156c537855c94af) (w 0x11d672d847494df 0x1a82559c3071565 0x2d72526cb49149a 0x2646714e5b822a)) (q (w 0x9ac34e86f49e23 0x3c5630b87bc9e27 0x3c5e0bc81810ef9 0x193a78cc1890265) (w 0xa8a78dc6370616 0x1b840d786e905be 0x3b46ed819f1b2a 0xa3c4ee8b35056e)))) (q (q (q (w 0x3c7e30f89029e3b 0x18e647d842d0c71 0x238a790c6171205 0xdcc4594f1f9e3e) (w 0x3c7c5df89030c42 0x3c842bb88fe9e47 0xafa78fcf231e3e 0x121c23e4f2183be)) (q (w 0x3c9626a86509e47 0x3c9e15f848105fe 0x11fa794c5d10ab5 0x164466f4f2b8222) (w 0x270423045938b26 0x337e05f86989383 0x1a0646e86811219 0x147a796c0431b29))) (q (q (w 0x2582797c4ef0986 0x22ea4b0cbff07ea 0x14141cd4f318c2e 0x2aac4fa4f338906) (w 0x158416285d108f2 0xbc45ef4aab8aba 0xbc65868ab91602 0x2fa2127c24f1591)) (q (w 0x5742404ac98cca 0x1b0404788cb1962 0x2e3a360c4c50a42 0x1b02580c3730ad6) (w 0xe143ef46c18c2e 0x49405680b90762 0x187c03288af114a 0x1f4c3d6878b1106)))))) (q (q (q (q (q (w 0x127404786211166 0x2dac23f40ad882e 0x1944528cb102ba 0x187c3d6878b1156) (w 0x1b0405684170c42 0x14840b6818d0322 0x1eba05cc4c50a3a 0x12043c687d51916)) (q (w 0x2b405c84ad02ba 0x14740c681910d82 0x2b6262852102da 0x21b205ccc9d0735) (w 0x2f941d8415d8c42 0x187c45243858246 0x18c1478e368d83 0x47c09282a5007a))) (q (q (w 0x2c3631088aa8fbf 0x351a5b5c16d1a8d 0x2f7e31084c50c56 0x64c4368dbb1129) (w 0x214c0b288bd17be 0x20e43e98b6b1d82 0x188445988830f5a 0x2e9c31584c5161a)) (q (w 0x262405d87de96d7 0x26225efc88308d2 0x27ca5efcbdf05ce 0x2d3407085c31b2a) (w 0x105c45b88530bde 0x148c636835915aa 0x1e2c1c182830336 0x19403184851036)))) (q (q (q (w 0x315c09280df007a 0x166c4578bf1117a 0x220c3fc863f0c3e 0x27ce31188390176) (w 0x1fd4154822502b1 0x315c092803d00c6 0xb7458282350176 0x21b4311883913e6)) (q (w 0x220c3fc88b317be 0x16f479641598d82 0x277415b8d390b86 0xbfc45785ef166e) (w 0x18fc1ac861f0b36 0x214c428828f05ba 0x1eb431188391106 0x2ec5f888bd1c5a))) (q (q (w 0x9cc31188b71072 0x21b420b8443028a 0x5bc0b885230f16 0x1f4c360815902da) (w 0x121c09d87f90f5a 0x2b42628b6b1962 0x21b457f89528277 0x4ec24987f90a12)) (q (w 0x3afc4584159815a 0x187c6388ab7115e 0x27746bd8f1c844b 0x187c55288af05fe) (w 0x22dc22480851bd6 0x31941e083c7044a 0x22ac0ac88b3022a 0x2b424986c1091a))))) (q (q (q (q (w 0x4ec0c68523082e 0x7c2112c989098a 0x22bc15888b1174e 0x89445e83070c3e) (w 0x123445581590a12 0x566056813b0926 0x22bc4c881c30589 0x7c445880fd0c3e)) (q (w 0x5644298165174e 0x4ec249848d1156 0x230209dc0ad0a12 0x313c41f41598c3e) (w 0xbec31f4225942a 0x23c41d42738b62 0x363c46542b19072 0x1126032878a8783))) (q (q (w 0x254e310808f0ead 0x5400580110ff6 0x2a966e7881c93e7 0x2ade4048ad51055) (w 0x2ada5b5cad51035 0x2ade0c9867f0c2e 0x2dae310867f16d5 0x1fe25efc6171011)) (q (w 0x64c5b54be58c42 0x1fec39f4b6b97ca 0x31b61b98b8e989f 0xab439f81111379) (w 0x1cfe5b5808f189e 0x1cfc5b5808f1039 0x1f1c51e8820989f 0x12bc39f8b6b0f46)))) (q (q (q (w 0x118c2cd86a69917 0x351e53982dd0c7e 0x2ecc408882106e6 0x2dac33f8e7b0f46) (w 0x1cfc6458623156e 0xbac0d9473f8c3e 0x2dae55e87fa956f 0x322e3fd808f0ff1)) (q (w 0x363e5e4808f19c9 0x73418c824f0581 0x19fc7658ad51636 0x322a0e6c73f0332) (w 0x1cfc0e6824f957a 0x2b1403841cd8c42 0x313c24681050266 0x93c56a8b1b0c46))) (q (q (w 0x1cfc0cc81cd0996 0x4c1cd40718cfe 0x133419841cd880e 0x734714424f898a) (w 0x13140cc867f0a4a 0x93a18cc48d099a 0x38a218cc31909e2 0xc6412784f1072a)) (q (w 0x3084428424f891a 0xf9c198431985ba 0x13ac33f8a950632 0x19fc0cc848d0a42) (w 0x204403888131036 0x188c6e08459049e 0x19fc1078afe849f 0x13ac0564319849e))))))) (q (q (q (q (q (q (w 0x2b560648850957b 0x1fbc3f687c50ff2 0xf9c16e8b050c42 0x188c33f848d00e2) (w 0xf3c57f43e78332 0x19fc55e831907ce 0x38a2127c48d049e 0x93c2788525080e)) (q (w 0x93e33f848d0332 0xc6626f85c10ca1 0x156a1f3c56f1be9 0x47a2ecc5d9072a) (w 0x7ca58dc123003a 0x127c50141f389e6 0x49401e8b629843 0xd2a5b1cc0b023e))) (q (q (w 0xbf202bcc9b00ae 0x1194230803d0042 0x15421a5c11f024a 0x34bc091803f0082) (w 0x322e5bc8344989f 0x48c14a803f1b31 0x322c15b82bb1636 0xdac23e4b1b966e)) (q (w 0x215404788529917 0x3706003886e9b77 0x13bc09d4dcf82ba 0x1bcc3b085a69beb) (w 0x10a62148b288b4f 0x1e2a594c4dd1dad 0x64c39b4e298312 0xef41f185e28e6f)))) (q (q (q (w 0x23c31088ac87c7 0xac631082b08bc7 0x203255ac2851569 0x19843654e378c2e) (w 0x12342924661901a 0x96c5fb87e89d7f 0x6942168da70762 0x127c2374bf7834e)) (q (w 0xf645cc4ec188a2 0x3b2e4a9880c9733 0x1d5c76bc6211019 0x3cb600880150016) (w 0x34f24a8c95109c9 0x15f43ff4f3589e6 0x3ce61838d889e6f 0x3b2a79dc93b0909))) (q (q (w 0x3b2e008800b002a 0x12240828f33164d 0x2fd65ff8bf49e67 0x1fb25ffc179192d) (w 0x32c4784f3d9212 0x1f1279fc28f016e 0x1dcc1478f2d18f2 0x1d647658f3d16d6)) (q (w 0x1e84008800b002a 0x3cb617387c496d7 0x441e7839b15a1 0x3d0e2278d829e83) (w 0x1e82027c0b7009d 0x154a334c42f0cd2 0x11827a2c1c7071a 0x3d2605b8f47889e))))) (q (q (q (q (w 0xf1c282814702cd 0x1e840c58213002a 0x262a0a3c2ff16d6 0x214423282eb06de) (w 0xc3400c80c90972 0x3d0424e880f0616 0x2c00a8147079e 0x150440187f30022)) (q (w 0x1134344898a828f 0x59e40187f30c1e 0x1184699870b05d9 0xb2c111816713ce) (w 0x200c3f98851054e 0x3243e24167851e 0x51c1e8857102ce 0x2c3b887a11276))) (q (q (w 0x2dac19a8011002a 0x11fc208839a828f 0x4424684f502d2 0x123c06e813282cf) (w 0x59c3fe81471012 0x62c14d854105fe 0x4400a877116d6 0x11643d0800b1276)) (q (w 0x59e2b883b0828f 0x2c00a845901b9 0x1c4434e40dd8536 0xdcc0d982fd0daa) (w 0x19a4111837506de 0x59c2a48851054e 0x22843fe8571085e 0x4bc247848d00b2)))) (q (q (q (w 0x200c3bf80dd18fa 0x1dc40e281c7051e 0x1e8449d8b6b0316 0x37600a80110016) (w 0x37404282831b3d 0x27743f481c71e7e 0x2dac3d087f3028e 0x51e0bb8be081bb)) (q (w 0x1e842a084891855 0x24ec06e87570022 0x4400580150ee2 0x23c40640dd8f42) (w 0x37676b87f901ba 0xafa109c4d508f9 0x3743b9831b0802 0x69c008800b002a))) (q (q (w 0x1fb206ecb6b0f42 0x37479e43cf8c46 0x1d542b589e281bb 0x5430d87f90c32) (w 0xe1c20c80110016 0x16fc4ad440181ba 0x7d412d8285100e 0x16429581a7034a)) (q (w 0x5420088a102ce 0xe1c20c80110016 0x203206ecb6b01ba 0x3b2c3b88167849e) (w 0x2c00a80dd0ffa 0x3765b587a10022 0x100633984f31d7d 0x203a282c61f1019)))))) (q (q (q (q (q (w 0x13542dd86490cbe 0x1fcc501466985fe 0x277c79b470b9006 0xfc41fc85df17ee) (w 0x188432f87f90e16 0x135410785e5101e 0xbfc0bf89eb093e 0x15e42f783dd0fd2)) (q (w 0xcd45b589fb085a 0x4400a800b12a6 0x1fcc5eb89ae8e17 0x18bc4c547119006) (w 0x1c44385880c8fd3 0x369c2f7826307ba 0x5fc4f5842d0cd2 0x15e419a8b6b13f6))) (q (q (w 0x4400a800b1142 0x47c71781248cd3 0x1c9c75483ce8e17 0x1fe21e7c8030fe6) (w 0x1414310875513be 0x44005801507f2 0x18843ab4505885a 0x14141e784b70e23)) (q (w 0x127c70b825f101a 0x541a089eb13f6 0x2dac0bf80110016 0x2ee43b943cf866a) (w 0x440058015060e 0x2032282c2ff034e 0x14144078507192a 0x254e1e7866905fe)))) (q (q (q (w 0x20044a9808d0a55 0x69c008800b002a 0x203a046c3cf0cd2 0x19a459486618cc2) (w 0x15042f283cf05fe 0x19824a9c20f011a 0x2c4a987710a0a 0xbfc3348011002a)) (q (w 0x2342a085e5079e 0x62046cecf041e 0x144c31487ab02a2 0x1d5c046842d13d6) (w 0x83e00880150016 0x83c28984b90f89 0x1bdc133420f885a 0x21c13343cf8dd2))) (q (q (w 0x2f0c00e8daa8cc3 0x1fcc4e98a0b089e 0x83c3178b3b1006 0x15d41d989df0082) (w 0x2c00a875506e6 0x10b476b87f90022 0x18c5cd8e468cd3 0x1cac390839301ba)) (q (w 0x104334850d096e 0x2cec4ef862f0766 0xdcc71b88a1000e 0x2c00a87550aea) (w 0x10b440187f30022 0x3b5c3fc820f011a 0x1a046c80d0c3e 0x21443d5420f8af2))))) (q (q (q (q (w 0x1fce2798ad88cd3 0x1482401c3e50a41 0x69c68749538986 0x2f8620d82fc93c7) (w 0x2c71b85791141 0x20325fbc011002a 0x447658771168e 0x1dca64ac0150016)) (q (w 0x2c00a885113c6 0x2dac0618f2d0022 0x1eac3fc8c950eb2 0x2c76587711212) (w 0x325676b8011002a 0x2343fe81670f41 0x540058ecb0ee2 0x269c29b41678022))) (q (q (w 0x119430787a1895e 0xdcc4d3cc4b05ba 0x18843fc89230186 0x54008800b0f56) (w 0x19fc4848bf71aaa 0x59c04687fd101a 0x47c06f89bc811b 0x23423d877282cf)) (q (w 0x2c7658771034e 0x1dc2046c011002a 0x540058ecb13c6 0x32143e247fd8022) (w 0x1d643fe8773060e 0x24243d58c95101e 0x2dac00880150016 0x122c23e408d811a)))) (q (q (q (w 0x70c2b187748f8b 0x362415d85bb0b7a 0x121406f81110ee6 0x13d43fec08d06d6) (w 0x123407f89aa9213 0x1ddc0b88c909357 0x1da42798c8b091a 0xefc1e283cb1212)) (q (w 0x3bfc6d44909811a 0xf141e58909137b 0x26f2484c08d077e 0x1dcc088848509ea) (w 0xdac1e58769060e 0x242404683bf078a 0x24ec2838484937b 0x278e234817f19ea))) (q (q (w 0x278c6d481f30ecd 0xf2c48482ff137a 0x2341df83c506d6 0x26f605e8c909213) (w 0x1d5c2468777023e 0x35dc7918c8b01be 0xf141b583cb09e6 0x278e484808d077e)) (q (w 0x18ac4f5849b0425 0x2fde30b88188427 0x24241b581150426 0xf144f18da908b2) (w 0x84e04683cb077e 0xdac4f584d51e75 0x1dda64ac469011a 0x36a44848c950426)))))))) (q (q (q (q (q (q (q (w 0xf2c1df83c513c6 0x1212109c711011a 0x1c46046836b1a56 0x1d9a109c2130ecd) (w 0x27ac6d449e38c46 0x19445338da8992b 0x37c24284d509ea 0xc1c1a282631636)) (q (w 0xdac1e5835f0ea2 0x242404683bf078a 0x36a2109c2130ed2 0x44424284f50e22) (w 0xefc1e2836b0796 0x84c3b98909011a 0x24242468c948427 0xf141df821319ea))) (q (q (w 0x120a484c08d0796 0x84c67a836b01fe 0x2341e583c5077e 0x3cea484c4d51212) (w 0x33d4484846906d6 0xf2c1e283bf0426 0x12e46484213811a 0x36a43ab842d0a26)) (q (w 0xf2c1e2848d0912 0x242626a808d077e 0x120a49dc4691275 0x242449d808d06d6) (w 0x2341b5893b090a 0xec403282669213 0x398437483f90dee 0x17bc4ad83dd0442)))) (q (q (q (w 0x15b42de830d0616 0x106c4a8493b893e 0x127c49d8a67884a 0x2c406086a09277) (w 0x4841d0854c8163 0xf2c4de84651aa6 0x2ed24dec3bf078a 0x30c491811f02aa)) (q (w 0x188c3ab87ab137a 0x1d9c1af87510c42 0x284c26f8ce89923 0x1bcc37b82671826) (w 0x369c2f782210dd2 0x32562de8a13885a 0x182c31a8c2d1921 0x26f449d8a970c12))) (q (q (w 0x3c8c242875701be 0x16f464a8da909ea 0x11a41b5835f0ea2 0xefc1e583c50426) (w 0xc2c4848777011a 0x339c2b1493b861a 0xae416e81c306b2 0x188c3d5828f1246)) (q (w 0xdac2f287670cfe 0x37c320808d078a 0x3c8c0c984850eae 0x2d3c1b58da909ea) (w 0xefc1e583c50426 0x24243bb82ff011a 0x324627a8484937b 0x15842ad82530701))))) (q (q (q (q (w 0x32560e8852a84a7 0xae406f81170e21 0x39443d54711851e 0x84c5a780ab0e22) (w 0x2341df83cb078a 0x5b4644877e8e23 0x19a252bc35314ae 0x1c4452b82dd1546)) (q (w 0x7740f481ed137a 0xf2c1098b4f0ee6 0x24243bb82ff077e 0xdac1e2864104a6) (w 0x32540e185e5011a 0x7740ea852a83bb 0x14ac088899c83bb 0x7742b1838105fe))) (q (q (w 0x2341e2864106d6 0x284c4de41ed8bca 0x16ec109835f0ea2 0x7742b18381046a) (w 0x159448487770616 0xdac1e2864104a6 0x7b43b985e5011a 0x135424d8c8a83bb)) (q (w 0x1dd4484808d152e 0x312a0f6c50903ba 0x30c0f6852b8c16 0x187c31087550eae) (w 0x24243bb862b0ece 0x1d9a0f6c9e30f56 0xf2c0f688190c2e 0x7b604683bf078a)))) (q (q (q (w 0x19a61b584f50f89 0xefc1e281ed1b52 0x1d9a388c08d0796 0x15b449d87730e7e) (w 0x7b46d487111142 0xf2c1e28213169e 0x1dd4484808d077e 0x23433441dd83ba)) (q (w 0x19a61118e2483db 0xadc388c0df1921 0x1c43b3473f851e 0x2d3c1b5873f0ee6) (w 0xefc1e583c50426 0x278c3d581dd011a 0x1dde0ee87fc8e7f 0x170c52386690549))) (q (q (w 0x1944525863708c2 0x1ddc26a864f123e 0x1eac1af87510186 0x36a44d6831913c6) (w 0xf2c1df83c50e7e 0x2682334c1dd011a 0xf141098b4f020a 0x1cfe04683cb077e)) (q (w 0x26543288b090ee9 0x70c06f848509aa 0x1dcc14789dd056e 0x1eac3348cf50e7e) (w 0xf141b583cb13c6 0x7760ee808d077e 0x1d5c334c6210ecd 0x1d9a0eec1dd0e7f)))))) (q (q (q (q (q (w 0x2d3c0ee8769168e 0xefc1e583c50426 0x23c3b341dd811a 0xefc1e281dd1792) (w 0x77639f808d0796 0x158c2ad81d50b15 0x1cfe2758c9c8b17 0x31c23bbc19912ad)) (q (w 0x199405647c58cde 0x1a1c2218df8815b 0xa9406581b28ffb 0x228616f82910546) (w 0x242663c80c91365 0x2fba49dc0af0d2d 0x2452344c5290d12 0x2a846e54957811e))) (q (q (w 0x1e422f499d89ce 0x26865268c0080f3 0x1740b549bd81c2 0x136c393416b80c6) (w 0x284e1ca8f2893c7 0x824115822f1a45 0xe601c84668457 0x11f2117c1710fcd)) (q (w 0x2452209c55b0826 0x2bc66f44678c42 0x2a6e1ca8a9a94af 0x1f9a550c4c914e1) (w 0xd1a584c881182e 0x48a5f7c2290442 0x24d264ac05d01ca 0x265c15b4cdf85fe)))) (q (q (q (w 0x348e1e9837e932f 0x78a654c41b1951 0xaa20f5c1fb03d6 0x181a695c21d0436) (w 0x39622d5c5ab0b0a 0x1026255840907ca 0xac2255ca410f91 0x1f226aac84b08d2)) (q (w 0x290e3d2817f1486 0x12ae3d28a150955 0x322a6bbc1111999 0x426240810f0212) (w 0x2afc3878a711cb1 0x10f472c4c8b957a 0x1943d24d9f886e 0x36ae2b38b8e9b53))) (q (q (w 0x702341c683158d 0x15dc48241c18412 0x301e05c8c06958f 0x372e031805d0d31) (w 0x124c41d80071071 0x29f44194df9891a 0x389607f848494fb 0x1e92717c4070812)) (q (w 0x105c28c8e2f1442 0x122423e4e2f895e 0x38be71782b09c6f 0x1e9406f816f023d) (w 0x20e43e48e7b0f06 0x132c21c89ab08fe 0x1024717883d0a36 0xeaa28dc2b1080e))))) (q (q (q (q (w 0x391e20b8e2f9ce2 0x102407f84850706 0x146c26388390562 0x28bc3d2440992d6) (w 0x1c3c41e87c90812 0x102625784170a36 0x15e64d805713e9 0x146e20b8a210a31)) (q (w 0x212a510c36f08c9 0x101c49244098812 0x79620481e4880f 0x322a204c5bd1421) (w 0x21241588df9031a 0x2fea492c84b1306 0x389c4184a1196fe 0x2132517c60b0c7a))) (q (q (w 0x13547954bfb968e 0x39860238da49ca3 0x2dba564c4f31591 0xf22281c5d50a06) (w 0xdbc52843c9973e 0x15ee2bd8a1294a3 0x137c20c8a050a25 0x284e2f2883516ce)) (q (w 0xeac01380411a99 0x2ef422784650766 0x89c5098211096e 0x2cec41a8c450a6e) (w 0x8464c188490aee 0x142c2e4c5c90c9d 0x33400283930756 0x1c0435b87210ec6)))) (q (q (q (w 0xeaa066c6ef0e56 0x137c20c864b07f6 0x741c983ae9427 0x1cac06687210002) (w 0x274c62584b91426 0x1824307852914a2 0x20d450a8b3b0422 0x179415884691086)) (q (w 0x260c424883f0aee 0x84608a8989019b 0x84441e8dfb1249 0x260c424883f0aee) (w 0x367c28e42118bca 0x37e438784f3015a 0x198c4c188490562 0x213449c82b0815b))) (q (q (w 0x2d9c4f0451d8422 0x5e428c84230832 0x16c431f800f1066 0x12b464c82170432) (w 0x17942bb8835093a 0x198c5b785d70fda 0x249625c89831092 0x27841a18b3b0bd9)) (q (w 0x20cc0bc85190832 0x16bc31f82dd001e 0x1f2425c89251cb2 0x1fb441a8b7305fe) (w 0x260c42486630aee 0x20e450a85070687 0x20f4158851d0912 0x15dc108884d015a))))))) (q (q (w 0x14764c18849107e 0x17b642685070561 0x2496242812908f9 0x39f449283831291) (w 0x1fb4419800f1022 0xac45b785bb0aee 0x21343318c711082 0x3102007c9831092)) (q (w 0x108c4f080791676 0x249628a851907ea 0x17b43e4800f02f2 0x12bc2638839142a) (w 0x2134056883d0a3a 0x20fc2bb88350422 0x3e2f289831092 0xad8956))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,66527433515093),(6,119860593524869),(7,76473450448202800123027508),(9,119860593524871),(11,119860593524883),(12,80273342496796),(18,1013428675696337044),(28,990910679572848773),(37,454910297111961625),(39,14647097636781151133702),(41,55531176370196),(43,9408924972111030304974),(56,139103321989303),(57,508963938873499696),(58,125351507066965),(60,3837377681477190844452),(65,4169428084752600719385),(70,1335409),(71,16979255381),(83,21103644621068987272914609235778748422),(86,626470506071677338604083519540),(88,14942245541958624911366),(90,9372026980913873535142),(92,8486502191785355886791),(102,5132046385738221288462039044751384),(110,10939588632),(119,9298172429180926763120),(131,6752319061932744146996),(132,999917878961782916),(134,9187518997881305768087),(150,999917329071677590),(157,77380587521269540861190228),(158,1769964133459124242),(159,3763527634444456501268),(160,1116976278525354005),(163,53332622417937),(165,38387158331941710465277956),(166,105015642783906),(168,418865005472260125),(172,139102583029846),(173,5719867316400044381368080398434316),(174,139101106503744),(178,140204712927415),(179,734116428223029268),(181,257522661627167861782427672585),(193,869299743725289634),(194,1008889885857849365),(206,32040223829836485148057604),(207,1324114368627269638),(208,1153060607592603709),(209,213861857525859),(216,1315079681447600132),(217,1315106069726666756),(222,88859885128368867582066694),(224,70126110063690805383864486),(228,1324087980348203014),(229,76775645023141753464930473),(230,1035947775090065607),(235,1044962121572753543),(236,139101106634816),(237,1044962120432017543),(238,80273342496881),(239,126457663250599),(240,572019281996062807),(241,70126183859670450447646854),(242,121510062096436),(243,4685981960860726591535),(245,574473699433006102560051069064),(246,75263934274198028650840177),(247,55313890766044538136477759),(248,9372085527155850346583),(249,1148557008301646014),(259,1806001728584532012),(262,436895897461628957),(263,66528037494869),(265,7932757550916841644097),(266,441403896880578610),(267,102266259734690),(274,68915413032346338462171156),(277,77380624486820780614983845),(278,633897844408075202315341512864),(279,1143983578947002393),(280,3874208115377978941460),(287,30239925592079),(289,7121294493398921978018),(292,1134960438250479669),(293,9408924972107942928520),(294,8412165704307899277362),(295,1139534415212847257),(296,1035933475532513344),(297,9372026980913873797318),(298,9334921801041160978575),(311,7674633757517434462344),(313,9445872508950931841197),(314,9335137974922786513058),(318,14647012062339038109700),(324,9445818439365111021713),(325,1085495069048692902),(326,1315106070867517444),(332,14351972260597132320786),(335,262472305979671133941301526556),(344,139102583685172),(350,495453140528382039),(355,824253300950188182),(361,32040297616812779986280454),(365,1008859097451470873),(375,32038784983802034472189980),(376,77380144799395826363547808),(377,70126220505421030774784055),(378,1139514621721690274),(379,9408708777335999340706),(382,32039670540121858879045636),(391,10773348928149528936452),(392,38085074315869460290191404),(393,32038895686787773938122796),(394,106115691282594),(395,9445881516150925041883),(396,572019281593229374),(399,972883632652992648),(400,1324114369768120326),(404,122060556427451),(406,1148522920622260386),(408,119860593524904),(409,31435797966661147397955637),(417,2843689418615475052979313963486948810107158580),(420,968391028141875336),(421,262471096758649569834780794900),(422,7896134314484615553175),(423,9445872482560169492625),(431,80273342496835),(432,60480052568151),(433,53332488495121),(435,1148557009375518910),(436,116561924366468),(437,896305396087570564),(443,34156213156227836361039905),(445,1035926878462746676),(447,11953940565911115702276),(448,1144046262788145326),(450,67103315556981958162718728),(456,4058752127208035393543),(457,12027736550504854511622),(460,1121527164670107745),(461,126457663250566),(468,1035927977974374454),(470,109406776229896),(476,1567305453124837404),(477,15053020595190753755202),(479,923326993851793540),(480,139104865665144),(481,508942495712141344),(482,932334193106534532),(484,2576121063724932449364843384258604),(485,986377388634980484),(486,1148550411231920273),(487,32038895664264827462058000),(495,671089676497076253),(496,508962289404715020),(497,5152328797761643523429053203087534),(499,508963388580823108),(510,69826572378191),(512,77077323003654061233012889),(513,12282150975),(514,10810269458237556883522),(515,1148536666665394383),(516,4685981958661636407358),(521,8560329700476840435910),(522,131957436235919),(527,123314603042287727034376258),(532,4169459613798752854093),(543,9298172442926567243921),(546,594278926303732231058777817224),(547,69826370871355),(548,954842291477094409),(555,13503584177088541343790),(563,17047396478),(565,2292187139337231843430017150418960),(566,1013428674756812935),(568,51683154124822),(569,1121528813467664553),(570,279806489139381418887819214852),(571,1135000025098764425),(573,118210453495974),(584,1121523314164293758),(588,1026943868463816800),(593,9335065917327406284953),(615,139103724306519),(617,138553499295951),(625,8412534999478484516884),(627,1324114371378864147),(630,15944596504593),(635,1148557008704381135),(641,1148557009375387855),(642,968363538605678655),(653,7711549724076007653401),(661,67626743799828),(669,4169432579003291901989),(682,131407277514886),(683,4685981958661636636759),(701,1085494519158989007),(708,1040457422366761129),(709,74962256325246109626187959),(710,91813382119477),(713,66527634972742),(715,4169432579004164341805),(716,92369177976853),(720,1639371844329701452),(721,1639371844329701420),(722,1639371844329504812),(723,32947139744644019507281964),(725,77380144817418472820965545),(729,999887088206897294),(731,684626314707345432),(732,75318224404500),(740,110621398517234025747955790),(741,1376308),(742,8301845569623179034640),(745,2292169807571370293487072987627524),(748,1148545463832207567),(749,140200551743650),(751,1080995317645164718),(752,1144045712428294318),(753,139103254085719),(756,139654956302436),(757,1182079706313987707294388824990926874981056516),(765,7969961814378463568008),(767,77078356138428975969476770),(791,57180980633668),(796,131948576833633),(797,279805883901555219397194653716),(798,572024230267854903),(801,463918594536169494),(802,4685972948162437439538),(816,91880723694654925561929737),(820,117107787350148),(822,141304358969408),(827,9445818464106941358256),(828,436895898602283028),(832,1157563659410341984),(833,1121528813870317761),(834,3210048751038498021398),(836,3837386693622905561120),(841,1751936540138848260),(842,869299193499615293),(843,1769950938648330244),(844,1787965337157812228),(845,414377898519330836),(846,1751958533056086060),(847,3285263),(848,1823994134176776196),(849,3318039),(850,1842008532686258180),(851,486445941139333188),(852,35735805804561),(854,3350793),(855,468430991934283783),(856,100061262946358),(857,1153061707238965410),(858,8486529217774857560160),(860,3186967),(862,3252503),(864,1139527262078312532),(865,3350807),(866,5608102961523896549396),(867,1121528813467279513),(869,9445881515601101832366),(870,633902372972501819284898897945),(871,76473450434700800018735264),(872,1008928926910283980),(873,3350817),(875,3219749),(876,3252517),(878,3350821),(879,3186983),(881,3252519),(883,3350823),(884,1769972931565568044),(885,810727101253754889),(886,1783483730447679532),(887,14352044320389790793794),(888,1819512527466643500),(889,1842030525603495980),(893,3285297),(895,3350833),(896,14499618272979467206722),(897,14794766178158820032578),(899,32038895677780574146494492),(901,14647012062339507888148),(902,72846340961465389056073890),(903,9335065932723052249140),(904,123709488152599),(905,391859898503315476),(907,3252549),(908,3318085),(910,3187015),(912,3252551),(913,3318087),(915,14942340130748496445506),(916,14647120165776485146642),(917,14610298737421724516418),(918,14757823148216879308818),(919,15052948535398095282194),(920,224307217989731),(921,141303419248704),(922,3318097),(923,1085491218207924393),(924,1315079681447600149),(925,126459139006569),(926,6980034645),(927,1013430327178879111),(929,8275485590897981956027835883208736),(930,3318109),(935,3318111),(936,80273342496875),(938,1026900988382969956),(939,954843394345042004),(940,864771401797632064),(942,1643850149081956356),(947,138548264091780),(948,1143994578694602878),(951,1080944183911415920),(952,963850593599782998),(953,819735405523927094),(954,1035908187637710950),(955,77077323035185857238147225),(956,1008886589873487968),(957,106115154362521),(959,657604719426961424),(964,118478567708927282362368006),(970,4169450606598088564753),(971,131951059804241),(976,633901771608649527651604340804),(981,810728206269186100),(988,1013431976379195575),(993,508960089911697440),(994,1148550411634614494),(1000,138542827675701),(1007,25994340362177373765050388),(1012,17614380549984726189074495716402249772),(1013,13745371906055),(1017,1148541614467752086),(1018,2150098844208105591415719610859524),(1019,138548733993092),(1022,8892344074404938391697),(1025,77379554490087315038904480),(1026,7969952790685863182469),(1029,1148557009173881015),(1036,1117012568181407864),(1043,810717208602132532),(1051,1044962120432017577),(1058,292763115253374996),(1064,32989040254996),(1069,1026904286045216792),(1070,972878135564640392),(1071,9408915964910768808070),(1077,292763116058705949),(1084,77077876473537963310186646),(1090,17614360195764928077432756408097587204),(1092,1153058409308422313),(1094,14647138180723541983236),(1095,8855473082259450224692),(1097,869294794445946934),(1098,3689740663647176466457),(1099,454899300049461268),(1100,9335133465271281197110),(1101,1144039658134380649),(1103,1026920778719633462),(1104,88255274563524378078126124),(1106,1026937271394050132),(1108,1135039062794510441),(1114,2150098845719558045365482201071620),(1123,3136216737647807332357),(1131,1153061707239252167),(1138,100616857993366),(1143,38217860739756093822885803305158148162),(1144,1744450652739608897723787269685252),(1150,1139534413736255650),(1152,139100301328436),(1154,12080414772),(1156,382843356084346909),(1163,56631157776466),(1164,901254504812913078959046492204),(1165,382835107532316694),(1166,51682885672982),(1167,69825297276990),(1168,382838957635182617),(1169,382838957366747161),(1170,2271887397666114474576857002426400),(1171,30225580658762184805892100),(1172,391843406298685460),(1173,572024230469492798),(1174,17593863946257),(1175,1134953839704072245),(1176,1013432525396541492),(1177,292763115857379348),(1178,34088551882774),(1179,3837386691973973835783),(1181,118779396986059571631013892),(1182,292764215905853465),(1183,1067452075250319412),(1184,1482872),(1185,141303955062848),(1186,138549270413376),(1187,1013428673683046536),(1188,495453140528439366),(1189,1116981226327769152),(1190,1745064),(1191,1376340),(1192,262472306053458114634320543810),(1193,77379554490088964776173728),(1194,3726688205987186515988),(1195,139646433157205),(1196,140202229817494),(1197,4464621033075656753200),(1198,7969682573058013659200),(1199,1153060057501933694),(1200,3837386685927398170694),(1201,17614096554156082120646062487361650708),(1202,106115690905654),(1203,140200014823574),(1204,869291495843684413),(1205,1139509669892268084),(1206,136904298913942),(1207,572017632124526614),(1208,1153061705292841113),(1209,47834460618772),(1210,10200973336),(1211,15089819494548301324294),(1212,1992356458997280194564),(1213,25994340200031293565616132),(1214,4685981954812271927321),(1215,30240126828564),(1216,105015239254048),(1217,16711581748),(1218,2039860),(1219,16979525716),(1220,16979230772),(1221,262470492037476332793191841836),(1222,122105677222655503794348064),(1223,118209782292615),(1224,56631627538470),(1225,1148541612990840974),(1226,572019281996005438),(1227,311992928795593608199726792726),(1228,508963937061052424),(1229,9445872508950931939516),(1230,262474119515960996575675080723),(1231,12282355862),(1232,153825243458008318291305909706028520456198),(1233,508942496047505425),(1234,76775645023141753464889494),(1235,633901768509583003671411007508),(1236,571992890495336480),(1237,123709488152729),(1238,69825498669118),(1239,14905541226988472623148),(1240,77380587521269540660576461),(1241,46733808001044),(1242,9445881507353825247385),(1243,1144046262788087982),(1244,131400163115070),(1245,9445818439365110866080),(1246,153825243458008318291305909706028520497158),(1247,571992890495352870),(1248,414377898989232148),(1249,2555860942180513008015369606545454),(1250,2271904730338006202848682145497134),(1251,4169432579004298559535),(1252,55313890842610679671480414),(1253,91812912341014),(1254,144296838723723621971026709771024144056324),(1255,32989040255012),(1256,572010484829143110),(1257,55531511914578),(1258,16711352344),(1259,684600475916083224),(1260,5608247094306171781144),(1261,468430989786751023),(1262,34088551882790),(1263,508962288934977606),(1264,3984965149814021595204),(1265,1002763471934474052089535889474),(1266,571992890495377446),(1267,436895898602479645),(1268,90713266470932),(1269,62128917299232),(1270,83568588398613),(1271,140754603065559),(1272,1026926273861558336),(1273,16980295843),(1274,117661570228358),(1275,67625669918740),(1276,62128917282848),(1277,508960090381361177),(1278,125355265302633),(1279,9445818464106941382829),(1280,47834460635158),(1281,311992929939422362203222278210),(1282,810701265482457140),(1283,4685909891719534927897),(1284,83015275585544),(1285,55531511914516),(1286,98961750958101),(1287,8412535003326976540692),(1288,3837386691972967055367),(1289,4686022491057880162372),(1290,1026919676791791668),(1291,1134960438116237332),(1292,1026920776303419446),(1293,391858252256043033),(1294,77077876473537962840424601),(1295,382836208453320729),(1296,50583239761940),(1297,572024229395554366),(1298,8412580039323250327572),(1299,53332488224785),(1300,4538191810746502094868),(1301,8855247856645999853600),(1302,508963939007643716),(1303,4503227306076033018442807381598260),(1304,9408924951217087725728),(1305,436895898468458528),(1306,436895897662758932),(1307,141303955308656),(1308,17047691390),(1309,1143983581094977621),(1310,454914145603788825),(1311,9445818439364641104025),(1312,436895897662758937),(1313,54407270201816810477068340),(1314,508960088569397265),(1315,382835108740366361),(1316,105559626096665),(1317,69825297104947),(1318,122406174350330066272141318),(1319,436900846605959197),(1320,53332018872397),(1321,954816452954169377),(1322,70126220757660545743331415),(1323,14647012061239526465542),(1324,1143983580289343509),(1325,572019281593335895),(1326,3579082728196762968084),(1327,819708464737198134),(1328,963823652813062229),(1329,30240126844950),(1330,508960090515578905),(1331,279806488954918483400961171522),(1332,47833453846550),(1333,140203706269879),(1334,238708374114467845),(1335,1071984270166900942),(1336,77380144799410672119685280),(1337,382843355748802585),(1338,508960089911599133),(1339,436896998315434013),(1340,2039976),(1341,17114259609),(1342,864790091011620897),(1343,752170961121763381),(1344,1153058409375604889),(1345,990910679572709445),(1346,68010194893611054185111712),(1347,1008859096646098965),(1348,495453140528291910),(1349,4058752127208035762198),(1350,77378373754332164943773841),(1351,819738700769837077),(1352,77380661164111952100982929),(1353,508963937195335697),(1354,9445746396616225054880),(1355,572024230469492830),(1356,14647106643980540108804),(1357,1040455223477985487),(1358,1013430327178879174),(1359,468429892288282644),(1360,77380144799408472895103136),(1361,869298644079460514),(1362,16980295848),(1363,8412580035474758303764),(1364,495453140528439334),(1365,8892375605649710964902),(1366,1153027620096721041),(1367,314470321470415540720478142508),(1368,468430992404308006),(1369,70126220505415531740192793),(1370,1085495066498506915),(1371,88255274455431388474875908),(1372,9445818439364976591008),(1373,9445746394417134698656),(1374,9445872500154771898583),(1375,77380144799408473029337248),(1376,106115154411670),(1377,12282282007),(1378,972865490711134341),(1379,98964167532596),(1380,77078356133924276428005582),(1381,4685909891719199383577),(1382,12752183319),(1383,9335137974922383736992),(1384,1148538315932745878),(1385,56631157776406),(1386,382838957366747165),(1387,140200686051494),(1388,1013431976379195542),(1389,103366240837765),(1390,8855473082259047522356),(1391,8855473099851636269140),(1392,56630687973398),(1393,279807395833728110513388732462),(1394,1085494519158849702),(1395,495453140528324646),(1396,77380144857964064949264560),(1397,8855464092651978825812),(1398,1148541614534877334),(1399,83017289097269),(1400,508966138500735047),(1401,4686017992406793510960),(1402,680113367083835445),(1403,1148518521837469846),(1404,544992186539229222),(1405,77380144799411771899838671),(1406,140200686051478),(1407,9445872482559229968537),(1408,59380540940373),(1409,56630687997974),(1410,1139516821281816738),(1411,1026919679208005684),(1412,76773873919503256791719961),(1413,106115154362518),(1414,139102582915156),(1415,53332622712849),(1416,138553766617157),(1417,138553766912105),(1418,1153061708514517182),(1419,1071984270166646953),(1420,140754602877121),(1421,2150098845719594947859730302967830),(1422,131400163344446),(1423,508963939007627272),(1424,56826191711672146827321412),(1425,118210788769887),(1426,382843355748802580),(1427,999917329071923353),(1428,572019281996030039),(1429,4685972947612547407904),(1430,62129588469808),(1431,25994340335139282386731012),(1432,2287643990609495269397),(1433,32946918338680239438708780),(1434,47832917008403),(1435,34088551653395),(1436,14429986999),(1437,53332421550148),(1438,572010485097168925),(1439,572010485097603104),(1440,140754602876991),(1441,4501460462632102674469),(1442,38387859393796452441759781),(1443,140204712845505),(1444,14942159953224739758086),(1445,1080933736537448515),(1446,572019281996062790),(1447,981897982156210240),(1448,34155991781788153232621605),(1449,69822679752751),(1450,122060287959063),(1451,1144034165945630846),(1452,1148557008100139198),(1453,121501739794452),(1454,1139537709519003673),(1455,633897237842002364170351968308),(1456,69827176046639),(1457,262473817100029646079260827668),(1458,69825296998447),(1459,33853944744784538091667500),(1460,1035946675980648595),(1461,12886237208),(1462,4132561606655657517102),(1463,1148557009375576286),(1464,468412848717209605),(1465,1148557009375445182),(1466,1135025315879510148),(1467,11252991316006586122306),(1468,30239858483222),(1469,123315119627687931564097602),(1470,1004420927289540672),(1471,468430992672219143),(1472,468430992873758767),(1473,544994935452770340),(1474,468430992672809039),(1475,262474118187664802384907116550),(1476,140754602877111),(1477,138553432137854),(1478,77380661380308928101482672),(1479,486445941273698372),(1480,980486898419940586668159139869),(1481,9445881489759759950000),(1482,1148557009375469775),(1483,33853944758301934177763372),(1484,57180846399558),(1485,17614157431096058850378155918396276740),(1486,8523702366),(1487,69825297129531),(1488,141295700803648),(1489,3837377684776262672452),(1490,9445881516150925017278),(1491,1482836),(1492,468430992873545735),(1493,572024229395554336),(1494,468427692124086289),(1495,1866194634914819644647154707906564),(1496,1026940575633997924),(1497,125355600846953),(1498,2150173129678587115110931150110740),(1499,88255274473445787856699396),(1500,118210252169382),(1501,972895727079120967),(1502,468429892288651341),(1503,58830852235332),(1504,69826370846779),(1505,62129185644621),(1506,4685981937218273861649),(1507,14905446628856175190060),(1508,981902380337037398),(1509,21103644601263457654040081686669410348),(1510,50583642480708),(1511,9408924972108614082722),(1512,468429891281559557),(1513,53332488609824),(1514,2213847997219260760069),(1515,122408425186410819356295234),(1516,119688342092277903713206338),(1517,1004420928631717972),(1518,17114521783),(1519,16979878008),(1520,279806488549036065635348561924),(1521,122060220317767),(1522,16979877972),(1523,122602056712224),(1524,9445881515601102094542),(1525,468427692862636064),(1526,311992929939422362203423604802),(1527,59927746158624),(1528,17114603713),(1529,3837386691975785865248),(1530,468430992672677956),(1531,1139530566318260344),(1532,463906499438460975),(1533,9335020881331870482484),(1534,144296838723706290810476723457673614475268),(1535,4685909879624235933725),(1536,1000289707807993883234538881053),(1537,10847149425139122552871),(1538,106115154436265),(1539,77077507502626044578029774),(1540,88255422209552704338296836),(1541,454914145603756037),(1542,1148554810150944999),(1543,62128917299292),(1544,32038895677780574146437148),(1545,53332622385169),(1546,436900846606229533),(1547,6752255964253524303897),(1548,468429892288561160),(1549,126457663250569),(1550,8486515702584237539465),(1551,15101255833),(1552,311992929939435873002104389698),(1553,999917878961954969),(1554,1080989266169765993),(1555,9408979015304142626978),(1556,972895730301067417),(1557,1035946675980648582),(1558,62129319985231),(1559,8560329699375181013126),(1560,126455112474729),(1561,972865490711117959),(1562,32038895686789422668619804),(1563,55312193634059060834254911),(1564,131952670613609),(1565,9445818464103182475345),(1566,15369404468),(1567,572019281391935567),(1568,33853944744784538091667493),(1569,88255274563518880117104644),(1571,9335137996365679403184),(1572,508963937061117969),(1573,55531042127892),(1574,123709555400902),(1575,299612925378856203508879925255),(1576,436899747497435168),(1577,52232909922324),(1578,436878302859436054),(1579,238708374383042582),(1580,436884899660742676),(1581,6715123802920658149430),(1582,549493036112338997),(1583,4685909891720541642781),(1584,8855247886883912065045),(1585,5704802357),(1586,67),(1587,688195),(1588,66528037576771),(1589,572019281391763503),(1590,486445941273698389),(1591,508963937195270151),(1592,1153061708514517214),(1593,140202162692249),(1594,554003234286264358),(1595,292763116192899092),(1596,382841706011574301),(1597,382841706145816605),(1598,972883632652992660),(1599,1153061708313141438),(1600,69825297096763),(1601,123709555400727),(1602,292768064196550681),(1603,571992890830938160),(1604,17593863929873),(1605,5192923329040788670459901453271092),(1606,572024230469156911),(1607,118761685901462),(1608,123709488152726),(1609,761192459732680849),(1610,30238717452295),(1611,571992890830938144),(1613,1148550411634647238),(1614,122060287959175),(1615,126457663250575),(1616,6308945987),(1617,81917643235378),(1618,7121289985950399873177),(1619,292768064666312729),(1620,279806488954909476201370763292),(1621,5608193040113849507864),(1622,76473450484245892672528553),(1623,968373436022988947),(1624,1139534415481462938),(1625,14227628085),(1626,1153061706366836926),(1627,9445746397715736690841),(1628,77379554490087314971697305),(1629,571992890495352854),(1630,571992890495377430),(1631,4685864843627626668057),(1632,508967238012108817),(1633,508967238012248081),(1634,1062977070777794597),(1635,436884902144081949),(1636,7969961801733610045576),(1637,8486502191785355886726),(1638,127005875314838),(1639,1067415241073754160),(1640,13503584177088541343783),(1641,118210252169369),(1642,77380439947316950446899353),(1643,1143983578141630485),(1644,7969961814377993674887),(1645,32040223843353881234153476),(1646,508942496182009901),(1647,105007051874326),(1648,110016382124033657992216644),(1649,25388475337673277540712452),(1650,981901280825409620),(1651,1144046262788145329),(1652,15053034108739421585474),(1653,2576128490155799620174094440783916),(1654,88859885128367218314625030),(1655,2150170653798360943369593620054020),(1656,247715573369307155),(1657,15089819494550180372486),(1658,981897982155882520),(1659,140204712927422),(1660,131956831363177),(1661,1080925486777049109),(1662,57430728629137086601814086),(1663,614085967227608350223638904980),(1664,426012),(1665,1139516821416157346),(1666,1116976278525190177),(1667,1837537925454880826),(1668,391858251249369095),(1669,127006345191593),(1670,32039855016569794759639046),(1671,14429905062),(1672,140204444623079),(1673,292749920375586836),(1674,8855464099249048592480),(1675,100617059377302),(1676,2150158273189152981948456065581074),(1677,130618134431408136),(1678,436884902009765913),(1679,423386197420032007),(1680,1040449723704877209),(1681,11953940565911451246596),(1682,69826370822199),(1683,1153027619291398205),(1684,75323526479940),(1685,29140346839060),(1686,544996034964398118),(1687,544992186538844167),(1688,436900846605934617),(1689,123314344747336099095494722),(1690,968379483134885942),(1691,1010193228048634083570570797104),(1692,454892702778163205),(1693,1144053402029727849),(1694,1148557009174143198),(1695,277331515607583399023986884652),(1696,3136252770842604445716),(1697,47833453633555),(1698,56630687506451),(1699,42540427859472084889041532142311645204),(1700,33539064520742),(1701,495453140528414807),(1703,544997684701659216),(1704,1080963974248079414),(1705,54432000286740),(1706,12080308276),(1707,116560313360519),(1708,62129185677397),(1709,56631627538517),(1710,4169432590551519699012),(1711,35735805788177),(1712,47832447107091),(1713,16979525732),(1714,4169459613796068098093),(1715,83569393803297),(1716,7969961813278951940243),(1717,8301994206003068993669),(1718,436899746758762513),(1719,131956697145449),(1720,89615902122005),(1721,1639370194458222636),(1722,15089945617330784911409),(1723,127008022913193),(1724,53332421533776),(1725,508963937866604583),(1726,1080962874736451636),(1727,1148544911525994665),(1728,2292184663457042605729569818902594),(1729,84023517582450822507331602),(1730,139103254118496),(1731,69826371084375),(1732,572017629976780822),(1733,30225580753349873957486598),(1734,544991085618315332),(1735,9335034403677772824780),(1736,53332622811168),(1737,29139474219027),(1738,30830043577577798159613956),(1739,262471399174598936929398964252),(1740,262463237744553761983627837444),(1741,1747451633954234372),(1742,1071983720276615337),(1743,8892344073304956895284),(1744,138548129570897),(1745,127558852329543),(1746,32038674285319895036256262),(1747,508967238012510256),(1748,810731499300200457),(1749,508966138433806404),(1750,1044931881915957381),(1751,116551789518869),(1752,247607957346947703477347958790),(1753,69824827506767),(1754,15033172020),(1755,1139534415614607388),(1756,1000293939306801620495058288684),(1757,1139528367697477686),(1758,119687567288493311217205314),(1759,13503521126143398363185),(1760,7896071221203576725568),(1761,423386197419933721),(1762,391847256133115929),(1763,2150098843603716468584700197396484),(1764,9334863199813199609908),(1765,1787965337627672585),(1766,1157564208629153856),(1767,9335016377178527694912),(1768,824241199543451680),(1769,122106193763037305243082784),(1770,468429893160902701),(1771,14429962423),(1772,32946918338680238968946732),(1773,454899300049502253),(1774,8191286718314249896081),(1775,118209782268057),(1776,77078356079876674463203382),(1777,1157564200911634496),(1778,972865490711109768),(1779,4169459613797343174701),(1780,8301967182756507205777),(1781,31435871731116694447521808),(1782,436895898468089885),(1783,382835107062530056),(1784,8264573737319713398837),(1785,454910295635566617),(1786,9445872500154771120212),(1787,7969952794534355206277),(1790,62568921720526574835605640),(1791,391851654649405465),(1792,1085493417432424617),(1793,572024229798355023),(1794,968361891083747464),(1795,968378385771577497),(1796,508963937866588197),(1797,9482765964655509372982),(1798,1035941177348726927),(1799,508967238012370989),(1800,32989308690452),(1801,454910295165779973),(1802,140200014823577),(1803,436884902143983641),(1804,15089914069593136472110),(1805,572013783833829438),(1806,12282282137),(1807,1319612968828518444),(1808,32038674276312695781498884),(1809,140754602959031),(1810,122060220711065),(1811,122060220711095),(1812,954851641956925456),(1813,8302025743299115614368),(1814,1153027619761291424),(1815,76471199386912926598742068),(1816,1182079702824601934320332160512943456423944196),(1817,1819482839713095684),(1818,69825901322327),(1819,999917329072046233),(1820,1143983578947231797),(1821,819708462119526425),(1822,15089828501747556081668),(1823,468427692728123400),(1824,869299194304921649),(1825,3837377684776531107872),(1826,418870503634346005),(1827,76472269640353219128901684),(1828,2271793298505211346584496205070345),(1829,8194355953691415560143200380420102),(1830,734156016010969188),(1831,1153060608667254845),(1832,972895730301067359),(1833,14905446628856040898589),(1834,14905446626656480772125),(1835,468429893093924934),(1837,139103723773977),(1838,18777495616066587974885953512409325572),(1839,9408978994411810865305),(1840,32039153918684608174850087),(1841,12953510054),(1842,9445881505702342918306),(1843,138553096519884),(1844,1035947774888738918),(1845,139100435415094),(1846,88514981232656),(1847,127004733988935),(1848,1139509667476054068),(1849,819690869933482009),(1850,123615875171906914477318165),(1851,8523143429417253658646),(1852,139098422149144),(1853,98966247743509),(1855,207992062516618659903748325382),(1856,972865490711117847),(1857,138544169787413),(1858,16979361820),(1859,574468258824014910867908100249),(1860,1576329145255452749),(1861,9335137992517187502225),(1862,16979230748),(1863,9408978994411810865312),(1864,77078356066349937293803673),(1865,72846303851795110653861975),(1866,436884902144081945),(1867,864737861994487829),(1868,468418896635412488),(1869,6715425574331791884309),(1870,10847153946333620658230),(1871,1134960438116098101),(1872,1085469776657326242),(1873,17614238568165740544017971682778382365),(1874,2028404388097684947838993942331398),(1875,869295344940499094),(1876,14905446628856040955950),(1877,8264952076524132671509),(1878,648554082684076057),(1879,262463237855265752723526688774),(1880,954809304853487669),(1881,47834259185671),(1882,468430992873914404),(1883,311992928795602618697717760029),(1884,6715051738727738425397),(1885,819701865049923605),(1886,88520954478620),(1888,51133398310982),(1889,88520953921552),(1890,68008017894027495310082076),(1891,9335137974922383736985),(1892,9371513475986406916121),(1894,4685941425714630418487),(1896,508960089374457885),(1897,53331481591837),(1898,89620399005729),(1900,153825243944818341567565991140744711487520),(1901,17046528094),(1902,1157564203730337856),(1903,1153027620231053345),(1904,9335137974921444212889),(1905,4685981960860726648879),(1906,18777495598732707710884520402922766365),(1907,2150187977402165231818591191613446),(1908,97926828761958442332684358),(1909,144297005566904261862805316873531551170626),(1910,18777495616067495112125664433872830493),(1911,77380660763244850986803225),(1912,15089733919008555704326),(1913,1139494275454263320),(1914,1026926276277772352),(1915,139103656943721),(1916,126451958226972),(1917,125352446599196),(1918,1144040757646008425),(1920,1035911485299957784),(1921,11990775497364351410180),(1922,2150098845719558013830939430526982),(1923,463922444504342535),(1924,18777495539307656041419176781375782918),(1925,33249297426088228964261943),(1926,38387232159450402956697625),(1927,468412848717111301),(1928,25388475337674377253666820),(1929,33853833920188962826453008),(1930,139098422444056),(1931,79171347292193),(1932,972861642219094161),(1933,69825297080375),(1934,17614340000019892293845105676510470190),(1935,107),(1936,8486430124843791212694),(1937,1013431976379195590),(1938,122604070223934),(1939,65289927183391671882604654),(1943,8302021240249244057760),(1944,16711843924),(1945,8486470664936548933766),(1946,1148557009174143191),(1948,572017630178107414),(1951,1744497695670285838739836003065862),(1953,688320656884113472759416635416),(1954,495453140528062471),(1955,50583239294995),(1956,50583239565331)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2711031 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeac1d980410725 0x137c20c85128423 0x131e158884a8957 0x79629281e50a41) (w 0x276252809d1a31 0x120a28ecd0d08bd 0x5fc64b45ed872e 0x311608582c49273)) (q (w 0x4b24c4c9891095 0x1884425412d81fe 0x289e5138782992f 0x17b264cc18d03c9) (w 0x1614300410f821e 0x3466111853c8c03 0x35364d78b650689 0x24e46fcc21d0689))) (q (q (w 0x37ee0bf83071636 0x2e42496c17d1259 0x19c45d24e5997b2 0x39f610e8b1a974b) (w 0x33fa12bc2570701 0x313c6cc43818316 0xda25c0c5291702 0x24ea01ac03507da)) (q (w 0x3fc18f43ed817e 0x25861f989609277 0x306e6478c1b0905 0x29b405f801f12fd) (w 0x1ebc05d87d494db 0x23ba75fc83b19ff 0x95c2ae48ef8a82 0x1dbe0ee876e9d97)))) (q (q (q (w 0x201a0edc39703b5 0x5c43ea4397811a 0x1eb404787ae9d9f 0x30e661c882a9daf) (w 0x20e442480071075 0x3ca61b989e09dff 0x3cae06980d70789 0x3cb61a082e91635)) (q (w 0x351a79bc0bb1a35 0x27f41b98465095e 0x188c30f87ed0ffe 0x198c31087f91ae2) (w 0x39323ffc08d100e 0x23604685770ae2 0x201e57c8cd11291 0xae2668c1170681))) (q (q (w 0x312a190c2b70642 0x1b6c34980b1089e 0x393602e80630daa 0x25dc1c18b990775) (w 0x118c2c5862f093e 0x1824307864b08be 0x285441f8e4d1812 0x18c02e88111b3a)) (q (w 0x25422c5c8351086 0xf0279dc073084a 0x2ad41cb4f3d8c2e 0x1ee627a87b8956b) (w 0x10026f4c1911bd1 0x62c42e44018332 0x3be03880ee9e83 0x169a60cc5771831))))) (q (q (q (q (w 0xe54209458f8b1e 0x155e2b785568827 0xbc22b7c2e71d6d 0xfac1f142f18d0e) (w 0x1e61b9807887c7 0x364a1f5cca11119 0x328423a45a7815e 0x22366328f3e88eb)) (q (w 0x351a627c569189d 0x5e47764ca18186 0x2e062b48b809a8f 0x23aa6c9c57111ed) (w 0x380275bc8f70ad2 0x23da743c1b91d0e 0x30c4254eed8ada 0x3bb44864f3f8f7e))) (q (q (w 0x341b58c9a9ddb 0x2d5e5ab80170026 0x1f1218bc66f062d 0x15dc5d84f4b89f6) (w 0x27fc21b843d16ae 0x19042b285cf062e 0x7fa105c20b0cde 0x181c21e83690062)) (q (w 0x9ec2d68e010372 0x15941058c310e76 0x2342ed40318cde 0x1c22c80310c82) (w 0xc627d866f0cb6 0xc4046c5791219 0x232018c007011e 0x343b7420b811e)))) (q (q (q (w 0x82e105800686d3 0x23c234858910c9 0x139c05389728b13 0x319414786e71cea) (w 0x25ca053c44b1b66 0xeec4b9c36f1d06 0x29c3988c5d0c6a 0x14b401d844b1b66)) (q (w 0x1504047890318ca 0x212c01889570b12 0x23c416808f0c4e 0x1c0478b128b13) (w 0x17222c4c58912af 0x2dec3b683bb09c2 0x189c42580a712e6 0x240c2a0820b0bca))) (q (q (w 0xc448a8db31146 0x20b461788651d66 0x1c2b2895708d2 0xc6047844b0b12) (w 0xc4003808f1b25 0x35bc1428bb28063 0xdac6148772814f 0x162604788ae89c3)) (q (w 0x49409180e512ed 0x25ce2118a3292af 0x17413e8b9b18b1 0x1cac1dd895700c6) (w 0x27fe25b84b102fe 0x174352897719e1 0x14e2519c95700c6 0x60c1604b578436)))))) (q (q (q (q (q (w 0x21b4018886e96f7 0xb2c15b4c2990fa 0x13cc64e4c2f859a 0x13d44018aba9863) (w 0x23c31088b09007 0x36ce2c785ee98bb 0x148a73acc5312a1 0x18843f24eb389ea)) (q (w 0x154a7a7c7d31e9b 0xeba7a8c23d048a 0x2f12691c3b11a46 0x250c340891505ce) (w 0x254a5e2c5090cd6 0x37cc45d44ef89de 0x1f4430c861b11d6 0x195c2aa863292a7))) (q (q (w 0x101c7338a9d193a 0x19ac2908cd507ca 0x6343df848b09e6 0x101c29245558f7e) (w 0x254e4a989848a4b 0x19ac4afc64112bd 0x19ac4a9887e8cd7 0x6443cd45558aaa)) (q (w 0x13ac21f466b9892 0x23342908a950a4e 0x312c232844b095e 0x30c475862d0c62) (w 0x2c442c3890d0cd6 0x186c45d85650c32 0x31243cd443f930a 0x18645888565087e)))) (q (q (q (w 0x186c45d8587121a 0x159439e88cc887f 0x4d2275c61b1176 0x323c60d839b1aae) (w 0x18ac4a084eb0906 0x1efc2c186310c36 0x307c3df44eb887e 0x2c0c466443f887e)) (q (w 0x13ac06f843f0a4f 0x186c45d858311ee 0x4e407a8476887f 0x22ec741898489d7) (w 0x125427545878c36 0xa3c4f481ea89d7 0x2192316c541055a 0x10fc2dc862d0222))) (q (q (w 0x22ec58188cd0916 0x261427587bf0c36 0x2e605c847c89d7 0x186c45d848b0a4d) (w 0x149e29388ba8b73 0x1f943cd8bc510c9 0x19ac3df8197020a 0x18cc4c285090d02)) (q (w 0x15ac27585b90a4e 0x22ec30c88eb1622 0x161c416843f0c36 0x7b401b81ea832f) (w 0x243429381050206 0x1efc24a86c7024e 0x1504416843f0c36 0x78a093c197014a))))) (q (q (q (q (w 0x186c29385410222 0x240168037087e 0x294093811501b6 0x186c3158941032e) (w 0x32f44c24009905a 0x2222016c555122a 0x11cc76540379286 0xb443281d51a16)) (q (w 0x122c2aa8a9b006e 0x2332016c43f0a12 0x1864475802d00a6 0x2447b861b1176) (w 0x264b6882d0b0e 0x18644758d590d01 0x1c4a016c61b1176 0xb454087bf1e7e))) (q (q (w 0x10fc31589410a12 0x24466861b1176 0x37c4b64009905a 0x2a0401688cc806f) (w 0xb621f80370a12 0x21946668d5b11ed 0x233401687bf01d2 0x22ec00480df006e)) (q (w 0x20b430c861b11d6 0xb63dc88648013 0x25ba01bcb110765 0xb5468340538a96) (w 0x36e0ea8aaa814b 0x49e00480311221 0x65e4888231000d 0x1141f984b11735)))) (q (q (q (w 0x364428b891d0a2a 0x112c451890308de 0x78e060812711ba 0x38f409183a51401) (w 0x136c26b8743000e 0x240c0cb80c103c6 0x49c46e844b1146 0x5cc3f241979222)) (q (w 0x49c46e819703c7 0x24440468006832f 0x237462f87e483d7 0x1a0f6c915024e) (w 0x20b2118c9111b26 0xbcc17f818b1376 0x65c3df80070aca 0x8c409388dd1222))) (q (q (w 0x28fc416423190ca 0x7ac0f6887f0462 0x7ae48a81970f7e 0x247406f83df0701) (w 0x1374225845908d2 0x1efc0f5868d122a 0x49c46e87e5032e 0x2edc1728e1e83d7)) (q (w 0x1514528899c83db 0x112c0758d611402 0x30543f24231800e 0xe0643f812711ba) (w 0x3b43f284b90a39 0x244411884d70896 0x237426d89031146 0x117a118c381024e))))))) (q (q (q (q (q (q (w 0x112c3f284b9073e 0x23741188a01000e 0x2192118c911024e 0x1efc118838194f6) (w 0x2c520cbc1eb032e 0x364c04686710646 0x244400381eb032e 0x7ae5fc85ea832f)) (q (w 0x2372118c0ab142d 0x26143f2812714ee 0x65e5d38127832e 0x136c26b84bb1dc9) (w 0x5e421689eb0a32 0x273c757897e873f 0x14041f48e66874b 0x37f404881690126))) (q (q (w 0xf7e3388b8c8123 0xfa608180f90ecd 0x233221fc2ff198d 0x30dc70d4197832e) (w 0x1bb2225c38909ba 0x34fc28c43eb87d6 0x189c58944739e52 0x3b4c5f68518892b)) (q (w 0x113425c8179182a 0x228c48182310fca 0x13ae31488bb024e 0x145c59d8beb1405) (w 0x189c0c08b1112e6 0x13ac649879b1b42 0x228c481849501fe 0x18a445d8127119a)))) (q (q (q (w 0x13ae43f8641105a 0x11dc054815f0901 0x22ec09388cd026a 0x49c46680ff0c52) (w 0x11da054c6291176 0x233405481391ad2 0x2a631488bb024e 0x1bc6d08627006d)) (q (w 0x18a445d849500b2 0x22ec09388cd1c0a 0x37b43f240378c52 0x22ec0b68c931b42) (w 0xdc09480370c52 0x2334054848d11ba 0xde31488bb024e 0xde01b861d1221))) (q (q (w 0x2432054cb1108c9 0x6246d0412993f2 0x22ec25c816d0a32 0x23720afc7e50c52) (w 0x1d9c095815f08da 0x4ae01b80d501a2 0xa0c03e83230121 0x28c409481770f36)) (q (w 0x12e43b3880d09d6 0x244424688dd0fca 0xfa40958137091e 0xdc068847701aa) (w 0x18a445d8127119a 0x11342278d0c8123 0x8c423284ab0253 0x237425c8091122a))))) (q (q (q (q (w 0xec0958137091a 0x1f941f484770ece 0xdc05580d501a2 0x22ec09388cd1206) (w 0x4a423040378c52 0x3e4576409188ca 0xdc4164129891a 0x4ae5a48cf0806f)) (q (w 0x17c13583191a8d 0x1a845a486f5024a 0x26b45a98e530d3a 0xba407280e11352) (w 0x5fc49c8dfb05c2 0x29b445a415f860e 0x31940af423198ca 0x107c5cc851882bf))) (q (q (w 0x1c8c3b683931b7e 0x1b8437286e70e02 0x35242238a23033e 0x26b456582ef05a2) (w 0x37ec0728231043a 0x2cdc4d48b5318ca 0x57c0bf8939060e 0x8c62b48b8e82bf)) (q (w 0x119462583dd05f9 0x1b0c6c143e986e6 0x113422783bb19d6 0x3a641d8446d8c26) (w 0x1d8c3b287011b96 0x13ec0f2445788ae 0x29a415b4477831a 0x13ae2ef865e892b)))) (q (q (q (w 0x13ee08a84cf1095 0x24a28ec1111349 0x10b402c883d0322 0x30646738259082e) (w 0xe0c1ca89b713be 0x325c41c89831092 0x39445324259908e 0x325c08a883d0936)) (q (w 0x283462545279306 0x96429384f5145e 0x20e462487830b76 0x211c27d883b192e) (w 0x260c4248d7d109a 0x179c506822484b3 0xe0c4ef8c190b16 0x20e441f81d50ac6))) (q (q (w 0x21246be8847192e 0x20fc50a82591306 0x44458588330a3a 0x13ec41d8c971072) (w 0x2c5a112c1d5109a 0x44c66642598b02 0xa146228dad0f56 0x306228ec58103aa)) (q (w 0x20e44c188491b46 0x312c05889ae8a4f 0x1516304860f0c9a 0x15145838a151811) (w 0x149c031805d1c9a 0x16ec08882c70432 0x210c3f6852d04b2 0x75464b8839106a)))))) (q (q (q (q (q (w 0x212428e88330b02 0x20ec11289051306 0x896408884d09f6 0x1e944258d210561) (w 0x259c112c811044a 0x1aa4419425983aa 0x35fc11244fb84ee 0x1e943c186a91066)) (q (w 0x96406f806d00d6 0x1e9408284c68a3b 0x7d413c878309f6 0x9e612c80df03aa) (w 0x9e4024851d020d 0x124083427984b2 0x311408982128093 0x35fc4194107898e))) (q (q (w 0x1241258847020e 0x9640ea8279036e 0xcb46854049844a 0x12611287ed0092) (w 0xecc39283f30725 0x41e08c8977075e 0x18c726860f1811 0x20420dbc1251896)) (q (w 0xd411940498092 0x89620c85168427 0x3e281861f001d 0x241428183730685) (w 0x92e42684af1096 0x260c424856d19f9 0x1242f2888f1082 0x3f426a89c884b3)))) (q (q (q (w 0x12442088490ada 0x389c77f42799306 0x12442084590ada 0x9e613c89831092) (w 0xe0c20482ff04b1 0x2104424856d04f2 0x1e0a12cc9830092 0x29ac0c485bb1986)) (q (w 0x9644268507143a 0x21242f2856d1dfe 0x116402488411306 0x5b40c48a2684b3) (w 0xcb61cd8e2684f3 0x1f432f85070baa 0x9e40b483630f06 0x96442380fd0496))) (q (q (w 0x1244268507065e 0x19bc2468c988497 0x92c41e42798a0e 0x964423884d04f2) (w 0xeac3468c3a8497 0x20fc50a80cd18da 0x9e64c1883d0c82 0x161470083e31d0d)) (q (w 0xc940a68ea104f2 0x45422c88410fda 0x345c32085e10706 0x3f4161804901fa) (w 0x260c22c8eff1c4e 0x96442383351022 0x260c22c8eff0496 0x79433d884a8497))))) (q (q (q (q (w 0x211c125848d031a 0x260c22c8eff04b2 0x96660a87c88497 0x92c26a84f5107a) (w 0xdec4c184591dfe 0x92e02489831092 0x260c424804906f5 0xcbc5b9884a84f3)) (q (w 0x9e477f884d0a0e 0x357a192c98308b2 0x37a41a1c7831cf6 0x6441a1437b8f4a) (w 0xdec1cd805102d2 0x92c3d28049090a 0x9e477f84f50222 0x2042028c98308b2))) (q (q (w 0xebc1b68a151c02 0x16b4300434380ca 0x30647268c0886f7 0x20fc50a852917a2) (w 0x260c424883506f6 0x1e0c22182811022 0x12141c185e10686 0x260c22c8eff1082)) (q (w 0xcac0a6883d0c82 0x1fb441e84f500a2 0x44412587a50092 0x260c22c82791dfe) (w 0x13541e44051864a 0x20d424d89730902 0x5fc59f850908b2 0x53410c89830f4a)))) (q (q (q (w 0x3bfc08887ed05fe 0x2104028845904f2 0xc944c1824b0092 0x120c6478f208503) (w 0x444024849b064b 0x260c22c82791dfe 0xa0412580510a12 0x211c1258a4280a3)) (q (w 0x37a4706424b80a2 0xe0c20482ff02d2 0x330c3c18e270322 0x20f427a8111111e) (w 0xab41258827108e 0x14456e8eff1082 0x260c22c88490092 0x8ec2a940499312))) (q (q (w 0x16ec32f4051846e 0x126c240424b8a9a 0x12459c883284f3 0xc1434e4049898e) (w 0xcae3098f428503 0x167c58f811d08d9 0x2854505859d13a6 0x20c441a8843107e)) (q (w 0x12ac41c84690092 0x211c21685191afa 0x30f44c18849192e 0x2cc42394343907a) (w 0x1e44e982270c26 0x20fc58380cd1416 0x21240248831106a 0x3362f2884b1306)))))))) (q (q (q (q (q (q (q (w 0x1d6c08b86b90655 0xadc59985a312e6 0xa145af437b8c26 0x8a464388330cfa) (w 0x16ec048837b0442 0xad415b864d0086 0x20d442186130c16 0x179442584691022)) (q (w 0x26b41a180cd0a5a 0x20e425580491062 0x16821bdc83d192e 0xdec52886ef0eb6) (w 0xd0c2f280cd0a5a 0x12ac41c88351086 0x33641e8c97135a 0xd0e4258dc91071))) (q (q (w 0xebc211801d05f9 0x2b94420437b8756 0xf260e183830a96 0xf8e4c1896b1091) (w 0x3ca41bd83c9107d 0x10c686809107c6 0x113c15a82b70c9a 0x210c1a186130c16)) (q (w 0x325c4d684ab1072 0x212c0248831107a 0x3ca44804343819a 0x212c06683431afa) (w 0x260c4248c971072 0x1bdc3308b1e819b 0x2b8c2c786e906de 0x19246d38d4f0442)))) (q (q (q (w 0x10b428c851309b2 0x146c65643438956 0x20f441f893f0b0a 0x211c33e8aff0f4a) (w 0xdee408884b0fda 0x1e460582271c41 0x2bfc3d2837b1e52 0x1fb41a188470cfa)) (q (w 0x212440888351086 0x20cc186830b1306 0x212c0248831060e 0x15dc1bd4343907a) (w 0xc1c41983430af2 0x20e40248831019a 0x28144c18849192e 0x131c41e8c971072))) (q (q (w 0xd0e33889ba819b 0x20f464b82591071 0x20cc5a3884a84b3 0x20ec066884d04b2) (w 0x3345fd42599aaa 0xdee4258d551076 0x2134281861f0159 0x20f46aa883b019a)) (q (w 0xdcc1318918815b 0x27fc317807307fe 0x211c6be89f9085a 0x28cc4b98761015a) (w 0x20cc0bf89891096 0x20f441888351086 0x260c42487a504b2 0x277a056c37b0092))))) (q (q (q (q (w 0x3c425425997c6 0x355441d80cd109a 0x1f2425c8a2b015a 0x3e64b8839107a) (w 0x2b60078a7d1079 0x5b40568e8f1095 0x2044066884d001e 0x2b60c6800f8fda)) (q (w 0xac433d848d1915 0x2b6056884b001e 0x123441c80311075 0x3c4c188490926) (w 0xdee0b881b6819b 0x20e43e48a0d142a 0x2414310852d0ad2 0x212441988351096))) (q (q (w 0x210405687a51306 0x110c37583b28793 0x5ec3c143e3882e 0x20c412d82871352) (w 0x204405687a50092 0x41c4fb446d9066 0xc1c79c864d01ca 0x16ec1f1860488e7)) (q (w 0x39c4236896b08e6 0x396c33d8c971072 0x1240078831106a 0x16042a080ad0f4a) (w 0x212441988110792 0x21321f1c84b1306 0x3c1e483e31e96 0xf8e03183b28793)))) (q (q (q (w 0xf2434381930a45 0x131c00784f5001e 0x13ee498800e88db 0x260c4248e710275) (w 0x212c00783c90d0e 0x1e0c03284fb0766 0x105c221843d1b3e 0x16aa09dc00f08da)) (q (w 0x20441428931087a 0x3c1e48687160e 0x4ee09d89831092 0x1943e48a0d1a35) (w 0x64c29184430f06 0x1a1c64b88390276 0x1faa09dc00f0792 0x11b604883c981ca))) (q (q (w 0x210c38783f1141a 0x12bc0248831001e 0x13ee42588390276 0x4ec27d84cb1095) (w 0x2b43d2413b801e 0x2b1c42440ad8276 0x39340d8413b9306 0x11de066847689f7)) (q (w 0x146e3e48a0d1a25 0x2d1c263451d9066 0x3cb2293c84b109a 0x20c441a884302e2) (w 0x11dc3d245458092 0x1f2429388330a8a 0x212c0f982ff0cca 0x11de426800f098e)))))) (q (q (q (q (q (w 0x13cc0f286651095 0x796007884d098e 0xd041e18a4d1ca5 0x2d1c17f883302e2) (w 0x394070884b03e6 0x210c0f2848d0f4a 0x211c0248831106a 0x21342638477015a)) (q (w 0x6da0f2c7c9001e 0x285424687a51cf6 0x20d430f8aed107e 0x1fcc41c81e502da) (w 0x2134263847701be 0x260c4248d7d001e 0x3a0dbc84b015a 0x37c42582b11922))) (q (q (w 0x3c0668c4c83cb 0xa5c19044778562 0x1c9c1dd86e50d4a 0x170404884b5097a) (w 0x8841e744c78b7a 0x105c293c5ef0be6 0xc341ac8b0504de 0x131c6c48d2505fe)) (q (w 0x5b433f88110506 0x1e0c02c806300ba 0x13b4090811f1066 0x11dc3d28e7b0a36) (w 0x20d442187ed03ca 0x325c41c8847001e 0x35f40248831036e 0x2b44c188491096)))) (q (q (q (w 0x63466441e58f92 0x64c723852284df 0xe54387838309ea 0xac464b883903ca) (w 0x212c007867f0276 0x325c41c851d08ef 0x325c7388838898f 0xbf423144ed9096)) (q (w 0x170421280630a37 0x11cc1d583af020e 0x20cc26380e509da 0xe0c41a884308ee) (w 0x20e4234854103ca 0x6dc09d82b1192e 0x12441880ad108e 0x173428f41079096))) (q (q (w 0xe5438784170862 0x1e9427a80cd03ca 0xac40568847020e 0x20e4717800f1096) (w 0xe0c09d884b192e 0x18f41e740cd83ca 0x17bc6bd86090442 0x154c2a68d2512b6)) (q (w 0x1244188843010a 0x223c4208383108e 0x2b40668add036e 0x79420b89831092) (w 0xec460f8da8810b 0x2143c18417001e 0x18243268f0b1076 0x223c0f283830a9a))))) (q (q (q (q (w 0x6dc0668add1082 0x20c44c18849015a 0x39ec5ad40858092 0x212c33f824f0a46) (w 0x20ec0c98c971072 0x2a5c785883309aa 0x1824307864d0c7a 0x223c56e80850a9a)) (q (w 0x7941c180cd1082 0x3c0568847036e 0x260c42480491062 0x1262088c9e801f) (w 0x192c17583f719d5 0x11341e98851123e 0x3244f384650c16 0xda042c4b90a26))) (q (q (w 0x2a8c00740ad8c46 0x41e2bb88c0819b 0x2f2209dc627001d 0x3a0dbc4c5099a) (w 0x3afc42841e585f2 0x4543fd8aa3001e 0x3845fe42b185ba 0xa5418582d685f3)) (q (w 0x12e445d42958c6e 0x191c37980a485af 0x19ec4d840a585aa 0xfde310858885ab) (w 0x104648f8c3f19d5 0x22ea239c1030bd9 0xd5223bc8cd024e 0x276c12344c78646)))) (q (q (q (w 0xc3411f85c7038a 0x1476536827c89db 0x71428fcb53048d 0x1516186823f0b8e) (w 0x1556310808f116d 0xadc617823d1821 0x8f444245638572 0x161e14789350572)) (q (w 0x841e980e519dd 0x1464092844f089a 0x19e45208a4f023e 0x16260b984b9017a) (w 0x2d8a2c5c3f50a31 0x155448645a197a6 0x44c085876e8b47 0x16e62798e648b57))) (q (q (w 0x22f22e6c0c30d35 0x33122eac8cf0062 0xc43e945df86da 0xc445845e18faa) (w 0xdc3df45e79186 0x22fc00388ac8bd7 0x180662e88c28bdb 0x2302313c5e3117d)) (q (w 0xb7c490462d87ee 0xa940578db08c63 0x198600488dc8c8f 0x95c23c86550c65) (w 0x1574666840f021a 0x7542c182c1106e 0x95e5eb8dd2821b 0x43423cc61710c9))))))) (q (q (q (q (q (q (w 0x138e74d84e2821b 0x195642c8a190d4e 0x19ae3e9808f0fa9 0x29e2004c6170011) (w 0x185c330410d821a 0x11e406d86328cf3 0x36e53c810d0afe 0x157e2e883950abd)) (q (w 0x11e44668d771059 0x3a4c08680db0cea 0x20b433c810d08f2 0x28dc08680db0cea) (w 0x36e08685e501b6 0xc82086c08f0491 0x23c093424981be 0x11c223cc8cf024f))) (q (q (w 0x186c23b447189ae 0x8dc78e457f8c2e 0x1a0628381088ceb 0x2f1c07680270d41) (w 0x358415182a51bb6 0xa3c63289dd0572 0x1a9e30d8f308d1b 0xa9c361c0431119)) (q (w 0xa3c1838cbd13ca 0xc1c792847c8d8f 0xadc36182b48dd7 0x1f4415146c3851e) (w 0x1dbc03681fb0352 0x11f4240849101f2 0x28e46888c0d0ca6 0x18cc30b80db051e)))) (q (q (q (w 0x7ee2c181d7091e 0x26dc67385590381 0x124653f855c8383 0x186400782530382) (w 0x194e06d86410b06 0x36c0fd85830921 0x3e479284808923 0x1bac2ac8dad06d6)) (q (w 0x194c24885bb0bee 0x75c20981fb060e 0x3c4ea848f0c66 0x15fc2c180db0c3a) (w 0x21fa06dc33516d6 0x275424786170d06 0x94a0ebc0db0afe 0xe640eb866d0382))) (q (q (w 0x36c30c86330c3a 0x160c4ea848f0826 0x36e30b86610afe 0x22ba0e0c1030edd) (w 0x70424041d7849a 0x70407c84808383 0x7ee06981dc8383 0x4ca126cb21001d)) (q (w 0x3fc0878ac503f6 0x36c53c410f8316 0x2a4417b8a8c81b7 0x94e11b833e83f7) (w 0x365a17bc3731035 0xda21ccc517093e 0x25421b4c0170026 0x23c43744138c6a))))) (q (q (q (q (w 0x12e42d0449190da 0x9046d3455982e6 0x1f5a2bfc2d3046e 0x2f0c17e4583927a) (w 0x17de16989e48b43 0x22ec25c8a5d01b5 0x36c05d861702e6 0x36e30b8661130a)) (q (w 0x36a30ec6171199 0x185c3f240db8c36 0x194e1b78cea8c67 0x39b206dc0db0c65) (w 0xcd40b6812500ca 0x11f446b80b88c67 0x1a0e0b88eac8cdb 0xca2140c3010501))) (q (q (w 0x188c007432989fe 0x7ee0fd800e89ff 0x1a62375c4b91479 0x20b222ac61508aa) (w 0x2d842f946ef811e 0x1c4e0b987068e1f 0x310a377c6ef129d 0x369a39ec6a10db6)) (q (w 0x3fc63e474384b6 0x1e0e5aa89348edb 0x2a923d2cb79138d 0x1eae417882d168e) (w 0x1f2603180bf0241 0x9d61ad827506ad 0x18443078955148d 0x2d942f947eb8186)))) (q (q (q (w 0x14472947ed8b86 0x253a408ccc7068a 0x1d8c2e44827800e 0x1d8e20c850b0e02) (w 0x1c9c50186491021 0x36c41548119da6 0x133453848239046 0xb52198cabf0662)) (q (w 0x141c35942d5887a 0x20be26d82248d67 0x20c61e384fd180d 0xd1c11c893312c5) (w 0x35146e548338682 0x1c3e2e1870e906b 0x20de48186211165 0x188e320862303e1))) (q (q (w 0x188c45e8e91099d 0x18843fc84690c4e 0x1fe472f84ce8c47 0x20e600388270c42) (w 0x296c4f581510cd5 0x133c57f867d116e 0x137423487f9001e 0x20e445e88270c46)) (q (w 0x1c5d380070c42 0x9ce33e82728c47 0x209e1c485711e19 0x24ca41cc22715e5) (w 0x100241dc1710176 0x6d4007483d880e 0x36606c800e836b 0x3a155c2ab001d)))))) (q (q (q (q (q (w 0x35400740d181a2 0x18a6314800e81ab 0x3a0ddc1bb001d 0xbd4007483f95b6) (w 0x21065d3800e85eb 0x355a421ccaf001d 0xa6c75548478536 0x90e121800e9093)) (q (w 0x7c2425c29b18c1 0xbc400741f18536 0x213614d8f3e85e3 0x3a01bc037001d) (w 0x2b400745eb8bd6 0x138e14d84e2815b 0x1952007c197001d 0x394c65341978536))) (q (q (w 0x5c418389a916a6 0xdf44d98d388537 0x118c3098a4686fb 0x22c232ac021003e) (w 0x20c2442c8b901b6 0x211c6194889891a 0x235e05e846c911f 0x1ebc3fd84a31039)) (q (w 0x17840db83f111ae 0x22ac4628dbb095e 0x3242f041b780e2 0xdcc29b860f1896) (w 0x13fc455862d0aee 0x6dc33f863f0b36 0x2b542f041b78c3e 0x22ac27f81b705ba)))) (q (q (q (w 0x25420dbc0711b76 0x6dc23b44a387fe 0x32c46382a8836f 0x24060328f36918f) (w 0x6dc482c6211199 0x1fec47e881c9233 0x24c670c8ce8923b 0x94e3468bc704a5)) (q (w 0xbfc1838cf71179 0x24fc311886c927f 0x188c3608884927f 0x1b0644288b11156) (w 0x2d5a442ceb5115d 0x13f432b42218442 0x1ca43a584e489fb 0x129630a864f094a))) (q (q (w 0x45c34c8d910e55 0xac5b84729817e 0x21444bf822317fa 0x171c2c8828f18ca) (w 0x375469149418c6e 0x273c0d68d229287 0x1a4c5fe87151286 0x250406180bf0232)) (q (w 0x16441478c650c6e 0xf5404547158b8e 0x1ec0c3826908ca 0x29b4015801f0046) (w 0x1a7c3698e191caa 0x1d4c3a786970df6 0x139411187490e9a 0x30c523844d12a2))))) (q (q (q (q (w 0x1854252864f1246 0x150c2a585470e2a 0x277449a8dc5038e 0x16f42c8828f18ca) (w 0x572011c5c70b8a 0x57203dc5e311fa 0x18846dd808b80e2 0x23320c3c4690bc6)) (q (w 0xb645d88dd005a 0x215a045c08b1cd5 0xf5645f82699bae 0x23da045c02d0116) (w 0xf5c59981e11a16 0xff46c385f10be6 0x61c4328c67129e 0x3bc4a743d78116))) (q (q (w 0x219443f88dd07ae 0x22a2077c08b030e 0x20b439b8eed0396 0x237443f886501de) (w 0x22e320808b030e 0x21fc077cb3910c9 0x204a0c3c45908ee 0x33020e5c81f00e2)) (q (w 0xa0c43087851aa2 0x224c5828359050a 0xf54038867f0fde 0x22c0c381270396) (w 0x61c6eb84908397 0x22c0e5884f08b2 0xc241868239048a 0x22e17f82350402)))) (q (q (q (w 0x21fa0c3c2ad1a69 0x13fc43f41cb8c42 0xf5630f887e8403 0x61e0c38ccd1029) (w 0x2f444ef8bc317c1 0xf5e43b8873154e 0x109417e8d0d1e1d 0x1296226844f0836)) (q (w 0xeac1ba873d0275 0x1296296844f094a 0x1b7c34980e10641 0x4ec1478c430daa) (w 0x21a4252846306ea 0x15e41e4854110ee 0xf5c29680db10fa 0x36c43e85790792))) (q (q (w 0x213c1c1887b1d2e 0x14921ebc1cb10da 0x17843f144a589e6 0x10041f287768a4b) (w 0x19c45c943e589e6 0x19f413a4401850a 0x3a9417282d28a87 0xb9c3ea45e39b16)) (q (w 0x1464217878c8d3f 0x2ae2369c16d032a 0x9d633e82751a06 0x232a37dcc7b0fa9) (w 0x23f446647158c3a 0x1cde43787fb103a 0x277239ec2811b35 0x2332122c241048a))))))))) (q (q (q (q (q (q (q (q (w 0x207446787fb1d1e 0xc8c1a1881c8e93 0xd0e464886f0316 0x371a025c2fd0095) (w 0x47c31982e305d6 0x33fc0b6828f054a 0x221c462816d14da 0xd623a6c8550f5e)) (q (w 0x2154191874d0562 0x33426342b18f5e 0xa1433887fb0562 0x215469681c51192) (w 0x175c2dd886f0686 0x33646485cf1186 0xac6460861f1199 0x14045e440cd819a))) (q (q (w 0x181433b84c7996a 0x110426345018cba 0x131e1428ede8883 0x201c091827d0ec9) (w 0xac5f9839d074e 0x15dc29482311706 0x166c42a8641110e 0x304c3c684410c06)) (q (w 0x197426a85171192 0x11042c288c08883 0x14042c088c3098e 0x33448c88bf0646) (w 0x23244378671050a 0x33640e83430f5e 0x30143fd8b051199 0x21bc066881d0802)))) (q (q (q (w 0xbc2066c7151192 0x12cc75142f18326 0x281c029814a8687 0x14e26e80e91b86) (w 0x2a24237414b817e 0xe3e26d85bf071e 0x1932200c0410d49 0x89c2f84441848a)) (q (w 0x11be17282630546 0x20b2259c2df1c21 0x30c6af44c78c3e 0x1d361848c6a8a03) (w 0x273a3b2c67b0a45 0x10b46a747778436 0x1fee20d85ee8fdf 0xa6a403c48d1845))) (q (q (w 0x1b0a14dc171149a 0xa5c30a48938186 0x1c7c1084297889e 0x2a7439f839a9283) (w 0x35ec63a448b8916 0xeaa39fc5bd0e1e 0xd024a1c36f0846 0x8dc63a494f9bf2)) (q (w 0x379c039495396c2 0xf1c24543f587ea 0x1240b4448b81b6 0x25561ca89aa82d3) (w 0x1c43d188d71025 0xc440e8825049e 0x121246bc94d1036 0xdbc202410b8216))))) (q (q (q (q (w 0x119401581b3089a 0x101606185cd08c2 0x17364ee80431269 0xcaa4adc04f0121) (w 0x1c0435d858919d6 0x2d4c729432b889a 0xf4c1a54963868a 0x159c411434b88ca)) (q (w 0x20a42638821184a 0x159e1c18c1887a7 0x32a2380c7011281 0x2c3c0334941885a) (w 0x1a5c39586ab0c5e 0x17ca027c0b7009e 0x2c941fd8beb067a 0x15d421683ab07d2))) (q (q (w 0xfec061804e87f7 0x1042ce85751676 0x13e2ba842d0756 0x1a4a1bec0cb06f9) (w 0x250c36a83b30082 0x113c5b381b1177a 0x8a468c43fb804e 0x11941fd89d28453)) (q (w 0xfee59d89e10956 0x12dc50987630e01 0x31b429b8f290c12 0x2af419845759676) (w 0x2ecc2b588228663 0x38ca355c4c71042 0x357c69780c10162 0xfcc60c46a98d52)))) (q (q (q (w 0x34e43ae43f38766 0x184c2278ce109fe 0x28f41e48c4b097a 0x1c43d185991026) (w 0x1bbc40e8817049e 0x1aac41682f70bca 0x206c26388210f8e 0x2f41bd475d929a)) (q (w 0x12340c6833086f7 0x2054484837b0f46 0xbdc355882d0eba 0x206c2638821102e) (w 0x1bbc40e87c7129a 0xbdc35589248663 0x12e42638821102e 0x1f1c0bc894d1036))) (q (q (w 0x207a3b1c5e50ebb 0x1d762f283310eba 0xfea3b1c763103d 0x1e450582270192) (w 0x1eac17b86ab0aea 0x207c25c875d102a 0x206c40b88250662 0x1f1c2638821129a)) (q (w 0x20b2198c5e50dde 0xfee19885e51dba 0x1d8c198867b1059 0x24242e5433187f6) (w 0x131c41087c705ee 0x3aca1fdc94d1036 0x1e0433f84af0336 0x106c218881f11ae)))))) (q (q (q (q (q (w 0x1bbc40e8417085a 0x20ac1fd8815105a 0x1f1c198882914f2 0x172e3178c3e8aeb) (w 0x18c62584bd05fa 0x20943d18599147a 0x20a43e3894d1036 0x15d41d583b30082)) (q (w 0x20841fd88150f56 0x166619883d3098e 0x282c22f80c70b41 0x93c40f84b90956) (w 0xeac1d980410b32 0x20744a6881b0aea 0x20841e9882d0dde 0x20543d58825098e))) (q (q (w 0x1f1c198882907f6 0x2534263882105ee 0x2441f88368818f 0xbde25784cd098a) (w 0x6da198c4cd1335 0x1c541b4c459011e 0x9b406343d3811e 0xcd4284807a84db)) (q (w 0x93c1e987f9036e 0xf4e310807b818e 0x17341fdc9ed07d1 0xbfc1b98dab06fa) (w 0x196c3da87bb0f66 0x19fc27b85030c3e 0x13c43d687b707e2 0x131e31083d31dae)))) (q (q (q (w 0xdf46368a1107f5 0x262a1fdc28f0a52 0x404884b5097a 0xbac34e86d50366) (w 0x27b456a897f05c6 0x15d63db8c650f3e 0xfc414784ed07f6 0x1eb426387c10f6e)) (q (w 0x15d21fdc3d30c42 0x15840e182b50116 0xa3c28487b30afa 0x269c56a457587e2) (w 0x16661b9879f13da 0xfec3da83950aea 0x19fc06384c70f82 0x18841e98ed70f5a))) (q (q (w 0x1ed42bd87ba87f7 0x15dc2b885790f66 0x18841e98ed707f6 0x3cf21fdcf1507a7) (w 0xf4e1e983fb049e 0x20241fdc8fd018d 0xfea2bac617098f 0x1fe447e43fb8ff2)) (q (w 0x12a2bdc0c70c42 0x6bc1998bbf1746 0x3652199c3730fd6 0x31242e1802306ea) (w 0x1e446a789dd166e 0x105c21c859b05fe 0x148c31f88e7045a 0x23b423684af0d9e))))) (q (q (q (q (w 0xb741e4833311c6 0x142463282a512fe 0x30c1de828f0cfe 0x187c5a3819309e2) (w 0x15ec1b483f107a6 0x174457440238aea 0x159439d8d6f014e 0x15d433f861f0046)) (q (w 0x31c1cb88fc8047 0x5160a2870c814f 0x2ec42628cb104e6 0x15dc011861f13fa) (w 0x15940638285188e 0x1b02116cef7014e 0x18842b8822d06d2 0x206406d8e68845b))) (q (q (w 0x20240a288f487a7 0x13142458cb104e6 0x8c116856b07a6 0x31c2b28285188e) (w 0x30e20a2c22d1ac6 0x185c0a2839711fa 0x9d20a2c22d1e7a 0x202419a85091296)) (q (w 0x27b43d6422d8c2e 0xb7442883d39b5e 0x19fc26685af0c7e 0x11b66fa8ce48873) (w 0x4c1b9861f0ea9 0x1314232800d002e 0x17e41ae448b895e 0x13d4245863f0a46)))) (q (q (q (w 0x248c06182dd0326 0x1eca245c0230cfe 0x19fc245861f0b32 0x10e42368369028a) (w 0x1ec11680230cfe 0x29c011c621045a 0x2464465407b89fe 0x5160dd82aa814f)) (q (w 0xa6a116c3730f65 0xc1c0b88c95166e 0xda60708a4c8537 0xcca21cc3731941) (w 0xdcc6f98a1f17ea 0xcce14785291422 0x1ec2bb86fb1b9d 0x122e2e682d288db))) (q (q (w 0x3b9a2b5c5cd1b29 0x15d614780050132 0x18b427f846d1619 0xc042c3446d9e7a) (w 0x3a46e280af0c02 0x20dc632811516ba 0x114c570457b811e 0x31940f582b308a7)) (q (w 0x5d4235826a83d7 0x2cd454c8ce30df2 0x7ac24a8341067e 0x2fe4357838906c2) (w 0x1a84129446b98ca 0x15d449f85cd1e3a 0x6bc2bd846b0c02 0x319442889cf0d1a))))))) (q (q (q (q (q (q (w 0x15dc6e7828f1bb6 0x23c41b862100f6 0x94c173866a84a7 0x15dc6e7846d0c42) (w 0x1ec27f8f3d0c5a 0x1102235c61f04a7 0x6e40634441861a 0x11b62c280c68373)) (q (w 0x1f120eac1d5018d 0x74200449589e6 0x1a4a200c3b30756 0xc822bdc0e101ca) (w 0x15ec5318def007e 0xc8662186d50dbe 0x214a16bc2d70fc9 0x23c467458594be))) (q (q (w 0x217c2b04599917a 0x16ec6d345a18aba 0x17e62198d6c8ba3 0x215c429803110a9) (w 0x1aae14783208c5b 0x1e32037c06f018d 0x2cba360c78b011e 0x9f472c46cf808a)) (q (w 0x49408f8ed300c6 0xef41e384d08dbf 0x13462188794877b 0x2152377cd9d018d) (w 0x2c74301425384a6 0x1bee2c080c68c07 0x230463c86131895 0x187c31088ab0192)))) (q (q (q (w 0x3772386c4ff0faa 0x6ec06347158312 0x7fe0ff80c68377 0x31a0a2c145018d) (w 0x1a406341b5836a 0x62c081813700d3 0x37606e88008207 0x369a3aec18b1c09)) (q (w 0x1d8e45e88b715be 0x31a3c0c105133d 0x74406341f583ea 0x35606a814483a3) (w 0x1a0a2c243018d 0x3bf400342438ada 0x3e45b4456d9226 0x1a1207cc48f01b6))) (q (q (w 0x156c2ae83830386 0x19d44ee455b81d2 0x19644c086768ceb 0x1a161658bc08cb3) (w 0x1c1c15386111ba9 0x9fc11947919822 0x1e56246883c84ff 0x32323d1c57702b1)) (q (w 0x8e43fa47ab8116 0xd1c01e83411076 0x2ec1738125023e 0x1f1e0138f108f8b) (w 0x1ec2400c9350b9a 0x1e2a16dcd6705b6 0x20263c687990062 0x31a409c98f018d))))) (q (q (q (q (w 0x13fc2f541d383a6 0x205e31085e0902b 0x206640a81711a01 0x389a1dbc3b709c9) (w 0x18842cc481b89ea 0xcc633d8330903b 0x146240fc6211b75 0x36ca410c42d1c76)) (q (w 0x2fac1ff825f06e6 0x95c50182df00e6 0x5fc28b89330fbe 0x15e40618007085a) (w 0x20862c288209047 0x1b746798e4b1141 0x2bc469987271316 0x12dc58f83ab0082))) (q (q (w 0x98c2f7823b0962 0x242412c42d0bea 0x1dca361c6c30b9a 0x31a414c07100f6) (w 0x2e7c34e482b83f2 0x16945b3875b09b2 0x2dac2c08ab48b4b 0x1d6e06380dd81ba)) (q (w 0x110c143859b0c05 0x182c307877f0a6e 0x35c41b98c4b1abe 0x188433d85050eae) (w 0x1ffc3b489fd0ede 0x2c02282c61f0eaa 0x2fbc2d243e987d2 0x13644088d968b4b)))) (q (q (q (w 0xe8428c85170a9a 0xfa42d28537074e 0x14a43448bf31c86 0xa1c0fc85810eea) (w 0x1dfc01e805900c6 0x1dbc6af811f024a 0x27f40d381a503ba 0x14143bc817f08d2)) (q (w 0x31c3ff87690ea2 0x187c3aa835f0fe2 0x2f920d2cb6b0ece 0x1d9c5b581a51ae2) (w 0x1d9c4f9876717be 0x3b5405d86de834b 0x4541af87510032 0x2ec76a8166834f))) (q (q (w 0x13fc08a8019034e 0x20a43bc876f01ba 0x3760638767034a 0x1dc20b3c1150eb5) (w 0x3744078127168e 0x1d9c5f28767034a 0x25fc2b1892281bb 0x31543b9817f051e)) (q (w 0x363c06f81111236 0xf141df87670796 0x1d5c3a880c301ba 0x363c1b584830cd2) (w 0xf141df87670796 0x19a408a849b01ba 0x620d2c62b0a12 0x69e3348757041a)))))) (q (q (q (q (q (w 0x1dbc0d38ee10eb1 0xf2c0d28cf50ece 0x31c06e83c5077e 0xd041508462834b) (w 0x1d7c5e3853d19c2 0x25cc5f5872716ce 0xa3c6ed83731676 0xb9c0b887de834f)) (q (w 0xd7c061801903bb 0x1de44148759024e 0x1d9c3348757034a 0x138463d801883f3) (w 0x1d640fc8cf5091a 0x1d5c0d287791052 0x1d9c1e586691b1e 0x2fdc06e83c5077e))) (q (q (w 0xf141df87670796 0x49c633401981ba 0x7e60938836834b 0x3d3a00ac01501b9) (w 0x165405240dd824e 0xa8624683e4814b 0x3ca21afc66f0b71 0xd9404e436b8aee)) (q (w 0xefe2c889c4813b 0x254a087c489021d 0x15dc1f9423b8476 0x3060608654878b) (w 0x22321e5cc6512f5 0x14a462743e58186 0xd961b2841087e7 0x31a13bc277018d)))) (q (q (q (w 0xa0c063427b84f6 0xa1614280c68507 0x31a208c57d018d 0x9c40634287850e) (w 0x1b603680c684e3 0x31a035c06b018d 0x6fc06341cf839e 0x7a60f480c6837f)) (q (w 0x31a0fbc1f7018d 0x2f42ac40c783fa 0x115e2c8845683fb 0x120e1a28e7d0681) (w 0x663b3801909fd 0x1582270c285018d 0xa141ad450583aa 0x15665b08f128a7b))) (q (q (w 0x15f6234846b0c4d 0x11c1c487c91b29 0x75437d882a8b03 0x16562b08d928b23) (w 0xb1c13d81b91055 0x165402a804d0b4b 0x203404681d31626 0x44440685a48b73)) (q (w 0x3a9c0dc81f68c07 0x311400c4655850a 0x19a2017c02f0cd3 0xb74119466980da) (w 0x22ec1b6803514e6 0x9ec2d686250a7e 0xbc33487bf058e 0x103c4fa86030222))))) (q (q (q (q (w 0x364c2ca813b0aba 0x8ce406808d1626 0x2eda1b6c38707d1 0x165636b86970526) (w 0x47c2b181551e8d 0x180e1e4857b0d26 0x1f1236bc0bd1a35 0x1d4605d82e717aa)) (q (w 0x754119c5b90465 0x1d560b887508b73 0x259a3abc8a31206 0x137c699475983aa) (w 0x85a3adc5190a2e 0x6ca138c27b04e2 0x1a7407886d50006 0x3aa416f82e50d46))) (q (q (w 0xadc0e382a5054e 0x3c614782b51126 0x2b5a3b3c50710f1 0x154161476983aa) (w 0x1dc6282818313ea 0x1fea3b9c71b1a45 0x152453147758b7e 0x152630780e91436)) (q (w 0x623bcc06d1ad5 0x4066f281370202 0x18023bfce790f7d 0x39da3e2c469099e) (w 0x6ca3e4c1d51586 0x6fc0fb47f1804e 0x74c08982be837f 0x1fee1728cdc8227)))) (q (q (q (w 0x4823ffc0710f4d 0x62406c041008a 0xc9207dc0fb01ea 0x96c4154325820a) (w 0x20160368804901f 0x2372408c28703fd 0x1a44ae48298c42 0x20de0b4847e905b)) (q (w 0x20ee4ca8bbb0811 0x19a2080cdf70201 0x7bc204466983aa 0x189c46e41ef8b7a) (w 0x3a9242fc469107b 0xcfc59a8bf90cea 0x19d6182828f0b9a 0x31e0ea86fb018d))) (q (q (w 0xa6015802912fd 0xb12446c0f715f9 0xabc0f548a183aa 0x754208856083d7) (w 0x1ae0358810855f 0x204600280af0fe9 0x189a465c4dd1e0d 0x7a411548d7968e)) (q (w 0x1b441cd848483d3 0x74c0ea8f33077a 0x16c413f83ef058a 0xa141aa818304e6) (w 0xdcc4844183820a 0x188445688d10fae 0x237430f887111ba 0x2c008801483a7)))))))) (q (q (q (q (q (q (q (w 0x37c66f865a8017 0x2fd462040118a0e 0x562948b011d6a 0x44a115c5cf13dd) (w 0xdd449343bd863a 0x1b465668c5487df 0x19a247ac6211179 0x60a47ec0c700d2)) (q (w 0x73c5828ac103d2 0x60e08282c5020a 0x296425c8a0b0bd1 0x298a0f4c7e7015a) (w 0x640e1880501be 0xd26244834903ea 0xa2a0f4c1e911e9 0x620e8c6fb03a2))) (q (q (w 0x360068013002e 0x2bea009c4cd098a 0x1ec6f0401789e2 0xfec436428b90e6) (w 0x213c577848487f7 0x2e5a1ebc18707ae 0x11942268bf50452 0x2a9c2948df31602)) (q (w 0x30c30f887313e2 0x8a62b888690bca 0x21642cd8e4f1be5 0x65e3d3861f032e) (w 0x27041758a3d0809 0x181a266c0bd098b 0x11b623685ad04f6 0x1e6c032817b0709)))) (q (q (q (w 0xeca0bdc4170886 0x89c00a8bbd09f6 0x1e44f08c0b179a 0x110e45188eb1622) (w 0x13c62798c311995 0x13c20fdc19b03f5 0x121c791865d081e 0xa0c1ad44fb89e6)) (q (w 0x1e54444800c8bd3 0x10dc00642a18542 0x1bec14283df0cee 0x32e218bc5cf062e) (w 0x130c00643df8926 0xf7c5508521086e 0x321efc4930332 0x10de40184ef157e))) (q (q (w 0x38b20c9c4870326 0x121c21b44c38336 0x13bc27c800c886f 0x66424983df1542) (w 0x213c75c885287bf 0x161462d44ef90ae 0x215c427886109f3 0x1a403680188a43)) (q (w 0x13be5ee84ee80d3 0x1a442778a7b103d 0x18ac34884ff0c56 0x218441087a689df) (w 0x1a844c6460790ae 0x201662988228f2b 0x444315849b12b1 0x2012410c4ef0c0e))))) (q (q (q (q (w 0x22ac4f587c30186 0x20160bf88c9110e 0xe2426b8b991b2d 0xe3c4f589fb0ea2) (w 0x20140478555034a 0x3b5c300863902fe 0x20843138dcf100b 0x13bc315869119f2)) (q (w 0x13be315869109fe 0x2bdc104832f0d95 0x13bc1cb8521020a 0x259c0e786ca8a43) (w 0x148440f80fd065e 0x2eda1c0c38109de 0x370443645218c22 0x214c00388548d97))) (q (q (w 0x181c2778b889043 0x33e440244ef8702 0x201667c86cb08ee 0xe0467c84ef0bda) (w 0x17b66ba83ba8703 0xe0427f84ef08ed 0x163c16f88508703 0x1dd41fa852908ba)) (q (w 0x3b645f98beb0b7e 0x10b44f58519093e 0xa3c5fc897318ca 0x3c42a589de87eb) (w 0xcf419c8da713ba 0x13be1478bf9085a 0x83431c83f50fc1 0x16fe10687db19f2)))) (q (q (q (w 0xdcc1be8bf507d1 0xa3c5fc80f10a52 0x15fc479437d9126 0x86442882df06fa) (w 0x176c4ee85cd1126 0x16fc0b6887905fe 0x4541cb80ff0a0e 0xe5e67c863908d2)) (q (w 0xbfc1328e2910f1 0xfa645b8341068e 0xed626083b509d1 0xb9c70c87470ea6) (w 0x27ac28c849f07d2 0x2f6c45b842d08d2 0x2fe452980ff0c82 0x18e414783971162))) (q (q (w 0x1174200439799f2 0x8742cb43e9816e 0x3fc12c81d889d3 0x21b443d842d16fa) (w 0x7661c08641072e 0x76443f8e9f1175 0x11344a083b283b3 0x25fc2328463003e)) (q (w 0x32e63280cb0052 0x22b41cbcdf110e1 0x161a0ecc38103b2 0x37c180833b0a76) (w 0x21440998893016e 0x5b42778ca3139e 0x23241fa80cb085a 0x3194003820d1186)))))) (q (q (q (q (q (w 0x18e4365828f022a 0x24c41a340b799f2 0x99458784d106c6 0x2fe42168deb0302) (w 0x22c445b88ab071e 0x4546328639016e 0x20f467c86cb051e 0xe0431581d9092e)) (q (w 0x127c41140b7815a 0xfd44f585190f6a 0x7664b98c65085a 0x24cc37680e10d31) (w 0x3254536891b17f2 0x23cc42582658c62 0xa3c63281d90f76 0xfd62e8865e83b3))) (q (q (w 0x214444982ff0676 0x141c3dd87b509de 0x33e431c81d902fe 0x2cdc3ca41d988d2) (w 0x24f43e9433b98ca 0x764277c7ad09a3 0x310c30186d483b3 0x291c19980cb0a77)) (q (w 0x1ea449185890186 0x764436887510f6 0x2dc63288050c72 0x7661c08cf9051e) (w 0x18c419980cb03d9 0x212463c8bf91246 0x234c43888d90f62 0xa3c0ec88d5115a)))) (q (q (q (w 0x76605b838119f2 0x190450183f10171 0x18e4315849b18ca 0x127c26a8973000e) (w 0x2dc216851913d6 0x13fc23b41ed99f2 0xb6c0ec81ed0aff 0x16243f041ed816e)) (q (w 0x18e463281ed0f76 0x210467c8381016e 0x16243e641d983b2 0x21dc43687a903db) (w 0x2dc1c08c6503b2 0x6144de8d1283b3 0x1ec446a8c650fae 0x1ec446c8c950786))) (q (q (w 0x22b443882db10e2 0x2de1c080b703b2 0x2c8a0eccb3b0029 0x12bc6ef851503be) (w 0xbfc1a082dd0c7e 0x41457b85b10586 0x59e281866302ce 0x3a7c106866b0f96)) (q (w 0x1f2a0efc0b7015a 0x198c0bc83819712 0x1e34037885c8b2f 0x18ac2cb8497103e) (w 0x1f940c0c18102da 0x2dc00381df02f2 0x16fe77b8d9283bf 0x77a047c08f0301))))) (q (q (q (q (w 0x69c3ec41818b7e 0x187c63285e500ea 0x77e27f81a798f6 0x2dc0ef892f006d) (w 0x2d0407841df8302 0x174614788e117f2 0x1f6a2edcb411125 0xdcc2f284b7002a)) (q (w 0x180c2ed8a0a8c07 0x31942e883731676 0x1c30f866302f2 0x19ac2e8c61f00ea) (w 0x77c0bc8115016e 0x1f922edc4ff0302 0x77e2ed81df02f2 0x77c0568c7b1df1))) (q (q (w 0x198c1c041818302 0x5fc2e841df8cd6 0xccc0ac41a7834e 0x77c0d387af1186) (w 0x60400380b7041a 0x4444ac415989fe 0x77e49982f8834f 0x1efc47b884d04c9)) (q (w 0x1efa132c28f18c6 0x11da132c26502fe 0x240c1328865034e 0x5640c0862b0936) (w 0x23ac58881d8834f 0x23dc0bf89730276 0x69c63285e50f7e 0x5660c080b702b2)))) (q (q (q (w 0x5620c0c5710c01 0x59c42941598b7e 0x128410a41678b2e 0xc047228e4a834f) (w 0x69c4c587271b2e 0x2e3a0ecc28f1bb6 0xd141ce82df16da 0x16ec17f89490682)) (q (w 0x145426a8b6f0cb6 0x390c50881d90a32 0x187c457852917e6 0x198c44188b30bca) (w 0x294c2b8828f17f2 0x22c405b84ff02ce 0x59e0ac88bb02b2 0x390c4778ec118a1))) (q (q (w 0x187c41783f70a52 0x15c41c485e50c82 0x22ec455888314a6 0x56445880b702ce) (w 0x8563a887d282cf 0x5fc44188b309fe 0x5640b387ad1176 0x13fc008884e82b3)) (q (w 0x20c4568849b020a 0xf444a18b4f0706 0x27c44398b3b002a 0x18ac33185030c3e) (w 0x1b2c43480b70bca 0x56443688750ae2 0x36d2008c15910fe 0x2192008c01103a6))))))) (q (q (q (w 0x26d205bc4f3100e 0x5663328ac9080e 0x11da05bc48d016e 0x142405b862d02ca) (w 0x3b143f040b78022 0x2b240f984a505fe 0x31ec3f2848d0cca 0x566246815882cf)) (q (w 0x2dc63d81670bc1 0x199433640b78022 0x30a443f84f3091a 0x2de008862b016e) (w 0x7cc17f8c850f95 0x47a0b3c8650f4e 0x1f920e9c3830e22 0x594132c7bf0eae))) (w 0xbe600880b702ce 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,66527433515093),(4,2040033),(5,163),(6,14631420108),(7,16913186868),(8,9408875428665697501305),(9,139103322218702),(10,2271887398270724949329562548338754),(11,77380144799410672119767247),(12,9798992004),(17,9335137992515239993397),(18,1013428675696337044),(20,37936842579973),(22,1134959888427548726),(23,7932924201697455186054),(24,123703179010133),(26,14228693133),(27,16912687156),(28,990910679572848773),(36,15436669071),(37,2150185507567564412943017328033796),(39,1260140484443277444373002052506786435105366020),(40,468430990793383983),(41,4685909891718528049156),(43,9408924972111030304974),(52,10268852361),(53,1085495064552153221),(54,10268778629),(55,10268844169),(56,139103321989303),(57,508963938873499696),(58,125351507066965),(60,468429892758446116),(61,139103321989175),(65,4169428084752600719385),(66,2576128492272010140842450311618589),(69,572023679572500527),(70,138554572218473),(71,2843689418615515597975460194417996775010254881),(72,3911124121526621863942),(78,262472003489934794403223273493),(82,553994985197125676),(83,1117016417008885846),(84,1135032456597643284),(86,1253428),(88,14942245541958624911366),(90,9372026980913873535142),(91,5172608729671089852742180268580917),(92,1035949974583173326),(96,382835107062423557),(99,1085494516071661704),(101,279806489250021333340371779589),(102,1148535560240545856),(104,84122639949876),(106,103364361756724),(108,117108257234996),(109,2040039),(110,712732),(119,138552895086646),(120,144296839413377551044330620662847837159448),(124,136903627317395),(125,10268893316),(128,7969952807179208827016),(129,972895729965277319),(131,1026938370905677910),(132,999917878961782916),(133,999917328065290387),(134,53332153114677),(135,8523364153084639125617),(137,118210252169351),(147,712789),(148,1148541614467260563),(149,1002751381126467643290396286982),(150,122060220833945),(157,1876020),(158,1769964133459124242),(159,3763527634444456501268),(160,1116976278525354005),(162,869298644213579828),(163,53332622417937),(165,38386973832958183657906197),(166,105015642783906),(168,418865005472260125),(172,77078356133924276428005529),(173,5719867316400044381368080398434316),(174,139101106503744),(175,314468810350088565321762267161),(178,140204712927415),(179,631417430045816953484165431349),(180,8486502182437828952214),(181,257522661627167861782427672585),(189,5111763975229425176207652649705497),(192,1139537163924217961),(193,348491351847953544009768202001684966424729),(194,1008889885857849365),(195,1040449724308971584),(201,9445818456958974992577),(203,5192923322692341409201353841360949),(206,32040223829836485148057604),(207,1324114368627269638),(208,1153060607592603709),(209,213861857525859),(210,712771),(211,53882311630898),(216,1315079681447600132),(217,1315106069726666756),(218,11611185204),(219,8301998720050741059670),(220,15369347237),(221,11074052148),(222,88859885128368867582066694),(223,1044961019443855493),(224,8855437073259546484868),(228,1324087980348203014),(229,14295760960),(230,1035947775090065607),(231,12282355879),(232,16175128751),(233,8302003146123993358356),(234,15503646887),(235,8412670115712501981234),(236,9683574668355899441942485220078167212158760632326),(237,1044962121572868231),(238,25994340384695371700576276),(239,79328026014026155469214960339066258176028000108314628),(240,572019281996062807),(241,138544974929945),(242,139101174472756),(243,4685981960860726591535),(244,1144053403841708129),(245,2150190459931704790379820694691844),(246,475401015198857005790552055833),(247,55313890842610679671480390),(248,9372085527150213128245),(249,1148557008301646014),(250,96768164659336),(251,127555161342116),(252,876631),(253,77380661308229888955785268),(254,3911164660520807800857),(255,127555161325704),(256,12885426228),(259,1806001728584532012),(261,131949516218453),(262,436895897461628957),(263,66528037494869),(264,98531291680774055686422596),(265,71334445664062866655125668),(266,524918616290571301926654443545),(267,102266259734690),(272,468429893160804397),(274,53332622827552),(276,5132046374855712088036689209368601),(277,1153061708514517207),(278,1026904283629002776),(279,1143983578947002393),(280,544994935452770372),(281,9298203948879618973801),(285,572014334193311791),(287,30239925592079),(289,544997684231725141),(290,61026586763311),(292,10847365614963733708806),(293,77077212210542447646490694),(294,56823350899569048402034740),(295,1139534415212847257),(296,1035933475532513344),(297,9335079445721494503510),(298,9334921801041160978575),(299,21103786607843360405955800022187941920),(300,67103315764165687594623056),(306,138548666179637),(308,1008924526782447670),(310,12953460911),(311,8302007728896579109000),(312,132503634845858),(313,1139543211641413805),(314,1139543209829220512),(315,12953460909),(316,74961665957369359715467414),(317,16174686381),(318,14647012062339038109700),(319,72846488364282292471103628),(320,14352044306644888641580),(321,12953460881),(322,16174817457),(323,16174686353),(324,9445818439365111021713),(325,77078356079878331918221376),(326,1315106070867517444),(330,571990141984759834),(331,549493036313665555),(332,14351972260597132320786),(333,38387305779781415947444249),(335,262472305979671133941301526556),(336,9408875429215654650009),(341,103365100077108),(343,127008962560183),(344,14362116182),(350,495453140528382039),(355,824253300950188182),(361,32040297616812779986280454),(362,9335137992517187469517),(363,138552692973661),(365,123155503390753),(375,32038784983802034472189980),(376,1085491218207752244),(377,70126220505421030774784055),(378,1139514621251829812),(379,626470203729609483816207024134),(380,347127895764717367345758659100225650999349),(382,32039670540121858879045636),(391,10773348928149528936452),(392,38085074315869460290191404),(393,32038895686787773938122796),(394,106115691282594),(395,9445881516150925041857),(396,572019281593229374),(399,972883632652992648),(400,2069053393272436344053318998499332),(402,8486475169636157939865),(404,120960977658043),(405,1416241615948902993988940351067877741032734749),(406,8486502191234995904646),(408,1139543211977056444),(409,31435871794169838010015769),(413,18777495536830869268515232106355408900),(417,2150175606465101724096830399414301),(420,4361245480440631997371145244827701),(421,262471096758663081733174534164),(422,7896134314484615553175),(423,9445872482560169492625),(431,77077913344504263832076450),(432,60480052568151),(433,53332488495121),(434,2576145826152643252826559937437740),(435,1148557009375518910),(436,1002751381126467643290396319750),(437,544994935318478933),(438,262474421894980842871523950596),(443,34156213156227836361039905),(445,2109620688359892092184251242618905),(446,144297005627724252969769744910572125880326),(447,11953940565911115702276),(450,67103315556981958162718728),(455,4169432591650964299855),(456,4058752127208035393543),(457,12027736550504854511622),(459,8265006088932597096501),(460,17614238568163927229129579126329704476),(461,126457663250566),(463,279806488991775929555812278301),(466,262463237633904823839481896966),(468,1035927977974374454),(470,109406776229896),(474,7099705005630095891171940699373596),(475,12913153249393488019533),(476,1567305453124837404),(477,15053020595190753755202),(478,1148536115432972423),(479,277332120254960645426268094510),(480,139104865665144),(481,508942495712141344),(482,4464566976134622248968),(484,30238247649287),(485,3172948079714691497988),(486,1148550411231920273),(487,32038895664264827462058000),(489,116558433525781),(490,15369502784),(491,4868350300277866700724274995830809),(495,9445818456958840610969),(496,508962289404715020),(497,468418346275250181),(498,25995041347460474903633926),(499,508963388580823108),(500,1012666387638228292889223798805),(501,262471701295256264959789809668),(502,14499438108649850052614),(503,247613700076690809788850913286),(505,4464575992126815543303),(506,77077212210547395515916336),(509,1139534415010627648),(510,69826572378191),(512,123616502338688522714783762),(513,12282150975),(514,2150183033803364289939448478924825),(516,4685981958661636407358),(520,15638257893),(521,2576170584953502769928000296812610),(522,131957436235919),(527,123314603042287727034376258),(532,4169459613798752854093),(539,9445818456958974992544),(540,633901772789241148368142901273),(543,860240859504279581),(544,572024226576769071),(545,5111731754631895416138354661949465),(546,594278926303732231058777817224),(547,69826370871355),(548,954842291477094409),(549,6752080345311889596503),(553,56630687481875),(554,982961267046061886760135213060),(555,171520924371698959144977180292695021789202),(563,17047396478),(565,139103322161207),(566,1153054011127627949),(567,34156213156219589218418733),(568,53332421566486),(569,1040450275608043655),(570,34156065568772145859969028),(571,16913187028),(572,139652339056725),(573,118210453495974),(577,262463238002880242657853120534),(581,2150187976495581556580910224474151),(584,1139528367697559616),(586,1148550411634614487),(588,1026943868463816800),(593,274854728797776962301364633666),(597,69825498677327),(601,35738087759892),(609,9445746381770603233425),(610,2150163224646857231062073138683924),(611,1139547060267655288),(614,262471096758649564338631974937),(615,139103724306519),(616,7821797825359368331289),(617,138553499295951),(624,1085495066498482312),(625,68915487017470571342905397),(627,1324114371378864147),(628,508963937866719277),(629,77077876473537964384174254),(630,4685941425712012869679),(631,7822104080580061093941),(632,9408875429215721939150),(635,1148557008704381135),(636,7822239204513948377142),(637,77380661330765482836009150),(638,1153061708313092311),(639,2072628),(640,382841706011369489),(641,1148557009375387855),(642,127558852591799),(653,262468980880201815603684622340),(654,119988322814696793961603095),(655,38387453335714109019439118),(656,88255274626574772458389508),(658,1117016417009041436),(659,2292184664061653044444680373518352),(661,67626743799828),(669,9683563500284130546566051879343153657794508521476),(670,1153054008711561376),(673,9335137974922853499040),(674,572013781216280623),(676,3800475183379724541977),(682,139104327958615),(683,572019281996038231),(684,314473646348532921974772826128),(685,8781695141198728454169),(687,8892375605649576943782),(689,262462633392364954807754260502),(691,896282853078900744),(693,2068969206398035638029838209662980),(694,9372063008604333727829),(695,38085074311364760614322205),(698,262474118335225248024327528467),(701,14351864157159685283844),(702,139094664077367),(703,14363033652),(704,1764745442952505436582666146332690),(705,8264573726323926016025),(706,954863183070994486),(707,17614360195764928077464281604348329988),(708,32040113270980228684161049),(709,436901396831920160),(710,91813382119477),(711,4021840609816753848364),(712,8892371075659052908680),(713,66527634972742),(714,973051096459062242643919552516),(716,1144053407936053374),(720,9408884439713376944262),(721,16107044951),(722,596757225082523976754632245384),(723,29139474259987),(725,1080982120351064196),(729,999887088206897294),(731,684626314707345432),(732,9298203975269038891113),(735,15436030057),(740,110621398517234025747955790),(741,4685981958660294303812),(742,34088551882759),(745,2292169807571370293487072987627524),(746,9371959417022582866041),(748,1148545463832207567),(751,1062977070776754213),(752,1013427578130604060),(753,1182078347344515516690720959719303668396343302),(755,8486515701484524347494),(756,1153027620230922385),(757,16911859736),(758,2292174755704676234238833057022001),(763,21103644621062941758269228964055973894),(764,508960090381066257),(765,7969961814378463568008),(767,77078356138428975969476770),(768,139103657705574),(771,8855446078257563369526),(782,16711860310),(785,76473081355648604629033015),(787,139103255052384),(788,1744948),(790,7896161326732369723446),(791,57180980633668),(792,382841706414252057),(793,869283240647794708),(796,131948576833633),(797,279805883901555219397194653716),(798,572024230267854903),(801,463918594536169494),(802,4685972948162437439538),(803,247607957346947703477348016134),(809,21103644591358426182450996003482296364),(810,596757225082569022097023320214),(812,633902378027517761154663850016),(816,16913473632),(820,8523364136589280223366),(821,139102583947292),(822,9445881510103007035607),(826,262469584900340221157644345391),(827,9445818464106941358256),(828,2039904),(832,1148536666665009284),(833,79169199546393),(834,69826370838587),(836,3837386693622905561120),(838,262473816915472123455556984870),(841,1751936540138848260),(842,869299193499615293),(843,1769950938648330244),(844,1787965337157812228),(845,414377898519330836),(846,1751958533056086060),(847,963817603619856437),(848,1823994134176776196),(849,3318039),(850,1842008532686258180),(851,2039892),(852,164713781448913786833308508560618141458449),(853,252569994295951702154945961988),(854,3350793),(855,468430991934283783),(856,100061262946358),(857,1153061706769203362),(858,8486529217774857560160),(860,3186967),(862,3252503),(864,1139528367697166352),(865,2150163224949346994430907441913880),(866,5608102961523896549396),(867,314462765019847561098163421208),(869,7896161332229927927872),(870,633902372972501819284898897945),(871,25994524856640257776566276),(872,7010586960071309369369),(873,64684652517758771890192470),(875,382821912922955784),(876,3252517),(878,3350821),(879,2576128492270976988047640312881172),(881,3252519),(883,3350823),(884,1769972931565568044),(885,454916894382858265),(886,1783483730447679532),(887,130857387729079),(888,1819512527466643500),(889,1842030525603495980),(893,16175145191),(895,3350833),(896,17614380567315887108058750832987373634),(897,14794766178158820032578),(899,32038895677780574146494492),(901,14647012062339507888148),(902,139102582915137),(903,4686022496006152257583),(905,2150175597699762306556868535001113),(906,8191286718313780134033),(907,3252549),(908,3318085),(910,3187015),(912,3252551),(913,3318087),(915,14942340130748496445506),(916,1182071540700742911100902374766373612128714758),(917,14610298737421724516418),(918,14757823148216879308818),(919,15052948535398095282194),(920,224307217989731),(921,141303419248704),(922,3318097),(923,123709420126272),(924,1315079681447600149),(925,126459139006569),(926,262473513872351470606270898180),(927,4685981958661636489263),(929,797199263834374241),(930,3318109),(932,963876433867817046),(934,572019281391788079),(935,3318111),(936,32038969482768517775466521),(938,3911007016939516305433),(940,140203236188310),(941,1010197459362789708318875598880),(942,968380033025605768),(945,628946083992607151607748657200),(946,76473450434700800018743456),(947,77077876473534115019489430),(948,140203236270263),(950,972895729965277332),(951,131951194325124),(952,574474001590633503574113747106),(953,123314270973865654329868292),(955,270246217769164845),(956,1013427027099984005),(957,106115154362521),(959,10201235480),(960,118209782341785),(961,8191327264448214130741),(964,118478567708927282362368006),(968,17614380564832148089224198570364862484),(971,131951059804241),(976,633901771608649527651604340804),(977,1139528361589940310),(978,34155991687203214269472790),(981,4686022500404802879535),(988,123709488275639),(993,508960089911697440),(994,139098422296663),(995,25388807397082652425232390),(996,1040432127760121943),(1000,138542827675701),(1007,25994340362177373765050388),(1012,17614380549984726189074495716402249772),(1013,454917993894682649),(1014,4685981958661032509487),(1015,544997684701659233),(1016,1315106069726666773),(1017,1148541614467752086),(1018,2150098844208105591415719610859524),(1019,138548733993092),(1021,508942496181952557),(1022,8892344074404938391697),(1023,9335065917326264549400),(1024,207992666979528472166406488085),(1025,9445746394417134674080),(1027,1013431976378949785),(1028,9150598488138068394000),(1029,1148557009173881015),(1030,39034340671495),(1031,1044926384022028337),(1032,2150098844208105591415719946510340),(1033,14429905031),(1034,426008),(1035,1139534415145148444),(1036,4362502177),(1037,123709488152759),(1038,139654957023358),(1039,139102583701558),(1040,7896161326732369788982),(1042,153825576576400220684860550885884285165621),(1043,4686017986907825692697),(1044,15034130528),(1045,1044931881714614408),(1046,7969682573057946550336),(1047,53332153065504),(1049,17614096554156082120668584334258864148),(1050,14647178713120188342281),(1051,69521425955105634350530710),(1052,38387859393793699971702821),(1053,534855082268683806469490794558),(1054,15034138720),(1055,103363288014900),(1056,688180),(1057,968358592548855860),(1058,292763115253374996),(1059,116558232870965),(1060,8264825944947502260245),(1062,1134990674685763605),(1064,32989040254996),(1069,1026904286045216792),(1071,15033172055),(1077,292763116058705949),(1084,77077876473537963310186646),(1090,68916593605952107541200932),(1092,9408875429215923265689),(1094,1148524020133732499),(1095,7969948290934727827509),(1097,3173222820734921252885),(1098,3689740663647176466457),(1099,454899300049461268),(1100,9335133465271281197110),(1101,1144039658134380649),(1103,1026920778719633462),(1104,15503646870),(1106,1026937271394050132),(1108,1135039062794510441),(1114,2150098845719558045365482201071620),(1123,46733271146501),(1125,4685936918815997894663),(1131,1148557008234356832),(1138,100616857993366),(1143,2555860939762476901350322098241602),(1144,1744450652739608897723787269685252),(1146,139654956302420),(1150,8892371093251708813465),(1152,29139004497937),(1154,14363041878),(1156,382843356084346909),(1163,56631157776466),(1164,1013427576855535702),(1166,1139534415145738326),(1167,69825297276990),(1168,382838957635182617),(1169,382838957366747161),(1171,30225580658762184805892100),(1172,391843406298685460),(1173,572024230469492798),(1174,53327991848977),(1177,292763115857379348),(1178,34088551882774),(1179,3837386691973973835783),(1180,4685909879624235933721),(1181,972895729965277320),(1182,292764215905853465),(1184,34156065532741149415456796),(1186,138549270413376),(1187,1013428673683046536),(1188,495453140528439366),(1191,35738289020960),(1192,262472306053458114634320543810),(1194,1040455223410811033),(1195,123615801299356177861386248),(1197,982956431121395484359301439494),(1198,7969682573058013659200),(1199,1153061709252583617),(1200,468430991934496847),(1201,8194407948684185913638484961394717),(1202,106115690905654),(1203,140200014823574),(1204,869291495843684413),(1208,1153061705292841113),(1209,53332018831392),(1210,10200973336),(1211,15089819494548301324294),(1212,1992356458997280194564),(1214,4685981954812271927321),(1215,30240126828564),(1218,2039860),(1219,16979525716),(1221,262470492037476332793191841836),(1224,56631627538470),(1225,1148541612990840974),(1226,572019281996005438),(1227,311992928795593608199726792726),(1228,508963937061052424),(1232,153825243458008318291305909706028520456198),(1233,508942496047505425),(1236,571992890495336480),(1237,123709488152729),(1238,69825498669118),(1239,14905541226988472623148),(1244,131400163115070),(1247,571992890495352870),(1248,414377898989232148),(1249,2555860942180513008015369606545454),(1252,55313890842610679671480414),(1253,91812912341014),(1254,144296838723723621971026709771024144056324),(1255,32989040255012),(1256,572010484829143110),(1258,16711352344),(1259,684600475916083224),(1260,5608247094306171781144),(1261,468430989786751023),(1262,34088551882790),(1263,508962288934977606),(1264,3984965149814021595204),(1265,1002763471934474052089535889474),(1266,571992890495377446),(1267,436895898602479645),(1269,62128917299232),(1270,83568588398613),(1271,140754603065559),(1272,1026926273861558336),(1276,62128917282848),(1277,508960090381361177),(1281,311992929939422362203222278210),(1284,83015275585544),(1285,55531511914516),(1287,8412535003326976540692),(1292,1026920776303419446),(1293,391858252256043033),(1295,382836208453320729),(1296,50583239761940),(1298,8412580039323250327572),(1300,4538191810746502094868),(1302,508963939007643716),(1305,15089819494550314680345),(1306,436895897662758932),(1309,1143983581094977621),(1310,454914145603788825),(1312,436895897662758937),(1314,508960088569397265),(1315,382835108740366361),(1316,105559626096665),(1317,69825297104947),(1318,122406174350330066272141318),(1319,436900846605959197),(1322,70126220757660545743331415),(1323,14647012061239526465542),(1325,572019281593335895),(1328,963823652813062229),(1329,30240126844950),(1331,279806488954918483400961171522),(1334,247727118711201797),(1335,1071984270166900942),(1337,382843355748802585),(1338,508960089911599133),(1341,17114259609),(1345,990910679572709445),(1346,68010194893611054185111712),(1347,1008859096646098965),(1349,4058752127208035762198),(1351,819738700769837077),(1353,508963937195335697),(1355,572024230469492830),(1357,1040455223477985487),(1359,468429892288282644),(1363,8412580035474758303764),(1364,495453140528439334),(1366,1153027620096721041),(1367,314470321470415540720478142508),(1368,468430992404308006),(1369,70126220505415531740192793),(1371,88255274455431388474875908),(1373,9445746394417134698656),(1374,9445872500154771898583),(1376,106115154411670),(1378,972865490711134341),(1380,77078356133924276428005582),(1383,9335137974922383736992),(1385,56631157776406),(1386,382838957366747165),(1387,140200686051494),(1388,1013431976379195542),(1391,8855473099851636269140),(1392,56630687973398),(1393,279807395833728110513388732462),(1395,495453140528324646),(1397,8855464092651978825812),(1401,4686017992406793510960),(1402,680113367083835445),(1404,544992186539229222),(1410,1139516821281816738),(1412,76773873919503256791719961),(1415,53332622712849),(1416,138553766617157),(1417,138553766912105),(1420,140754602877121),(1421,2150098845719594947859730302967830),(1423,508963939007627272),(1426,382843355748802580),(1427,999917329071923353),(1428,572019281996030039),(1429,4685972947612547407904),(1430,62129588469808),(1431,25994340335139282386731012),(1433,32946918338680239438708780),(1434,47832917008403),(1435,34088551653395),(1436,14429986999),(1438,572010485097168925),(1439,572010485097603104),(1441,4501460462632102674469),(1442,38387859393796452441759781),(1443,140204712845505),(1444,14942159953224739758086),(1445,1080933736537448515),(1446,572019281996062790),(1448,34155991781788153232621605),(1449,69822679752751),(1450,122060287959063),(1452,1148557008100139198),(1456,69827176046639),(1459,33853944744784538091667500),(1466,1135025315879510148),(1467,11252991316006586122306),(1469,869295344940531874),(1470,1004420927289540672),(1471,468430992672219143),(1472,1349339381350536310497796526711815125044707332),(1473,544994935452770340),(1474,468430992672809039),(1475,262474118187664802384907116550),(1476,140754602877111),(1477,138553432137854),(1480,980486898419940586668159139869),(1482,1148557009375469775),(1484,57180846399558),(1486,8523702366),(1487,69825297129531),(1488,141295700803648),(1490,9408924972110560370878),(1492,468430992873545735),(1493,572024229395554336),(1494,468427692124086289),(1495,1866194634914819644647154707906564),(1498,2150173129678587115110931150110740),(1499,88255274473445787856699396),(1500,118210252169382),(1502,468429892288651341),(1505,62129185644621),(1507,14905446628856175190060),(1509,21103644601263457654040081686669410348),(1511,9408924972108614082722),(1513,53332488609824),(1515,122408425186410819356295234),(1516,119688342092277903713206338),(1523,122602056712224),(1524,9445881515601102094542),(1525,468427692862636064),(1527,59927746158624),(1528,17114603713),(1529,3837386691975785865248),(1532,463906499438460975),(1534,144296838723706290810476723457673614475268),(1535,4685909879624235933725),(1536,1000289707807993883234538881053),(1537,10847149425139122552871),(1543,62128917299292),(1544,32038895677780574146437148),(1545,53332622385169),(1546,436900846606229533),(1547,6752255964253524303897),(1550,8486515702584237539465),(1551,15101255833),(1552,311992929939435873002104389698),(1555,9408979015304142626978),(1556,9150598488138068787264),(1557,1035946675980648582),(1558,62129319985231),(1562,32038895686789422668619804),(1570,118209782268051),(1573,55531042127892),(1578,436878302859436054),(1579,238708374383042582),(1580,436884899660742676),(1585,5704802357),(1586,67),(1588,66528037576771),(1591,508963937195270151),(1592,1153061708514517214),(1593,140202162692249),(1595,292763116192899092),(1597,382841706145816605),(1599,1153061708313141438),(1600,69825297096763),(1601,123709555400727),(1603,571992890830938160),(1604,17593863929873),(1610,30238717452295),(1613,1148550411634647238),(1618,7121289985950399873177),(1621,5608193040113849507864),(1624,1139534415481462938),(1625,14227628085),(1627,9445746397715736690841),(1629,571992890495352854),(1630,571992890495377430),(1631,4685864843627626668057),(1635,436884902144081949),(1639,1067415241073754160),(1640,2398355985746165424149),(1641,118210252169369),(1643,1143983578141630485),(1644,7969961814377993674887),(1645,32040223843353881234153476),(1647,105007051874326),(1648,110016382124033657992216644),(1651,1144046262788145329),(1652,15053034108739421585474),(1653,2576128490155799620174094440783916),(1654,88859885128367218314625030),(1657,15089819494550180372486),(1660,131956831363177),(1661,1080925486777049109),(1663,963853888912793621),(1664,426012),(1666,1116976278525190177),(1668,391858251249369095),(1671,14429905062),(1673,292749920375586836),(1674,8855464099249048592480),(1678,436884902009765913),(1679,423386197420032007),(1681,97926828761958441661038596),(1682,69826370822199),(1683,1153027619291398205),(1684,75323526479940),(1685,29140346839060),(1686,544996034964398118),(1687,544992186538844167),(1688,436900846605934617),(1689,123314344747336099095494722),(1690,968379483134885942),(1691,1010193228048634083570570797104),(1692,454892702778163205),(1693,1144053402029727849),(1694,1148557009174143198),(1696,3136252770842604445716),(1697,47833453633555),(1698,56630687506451),(1700,33539064520742),(1701,495453140528414807),(1702,1000293939048493144323469443104),(1704,1080963974248079414),(1705,54432000286740),(1710,4169432590551519699012),(1711,35735805788177),(1713,16979525732),(1714,4169459613796068098093),(1715,83569393803297),(1719,131956697145449),(1721,1639370194458222636),(1724,53332421533776),(1725,508963937866604583),(1728,2292184663457042605729569818902594),(1729,84023517582450822507331602),(1730,139103254118496),(1732,572017629976780822),(1734,544991085618315332),(1737,138553901129833),(1739,262471399174598936929398964252),(1740,262463237744553761983627837444),(1744,138548129570897),(1746,32038674285319895036256262),(1747,508967238012510256),(1751,116551789518869),(1752,247607957346947703477347958790),(1755,1139534415614607388),(1756,1000293939306801620495058288684),(1758,119687567288493311217205314),(1762,391847256133115929),(1765,1787965337627672585),(1766,1157564208629153856),(1768,824241199543451680),(1769,122106193763037305243082784),(1772,32946918338680238968946732),(1773,454899300049502253),(1775,118209782268057),(1776,77078356079876674463203382),(1777,1157564200911634496),(1781,31435871731116694447521808),(1783,382835107062530056),(1785,454910295635566617),(1791,391851654649405465),(1793,572024229798355023),(1795,968378385771577497),(1796,508963937866588197),(1797,9482765964655509372982),(1799,508967238012370989),(1801,454910295165779973),(1802,140200014823577),(1803,436884902143983641),(1804,15089914069593136472110),(1805,572013783833829438),(1806,12282282137),(1809,140754602959031),(1810,122060220711065),(1811,122060220711095),(1813,8302025743299115614368),(1816,1182079702824601934320332160512943456423944196),(1818,69825901322327),(1819,999917329072046233),(1820,1143983578947231797),(1823,468427692728123400),(1824,869299194304921649),(1826,418870503634346005),(1828,2271793298505211346584496205070345),(1829,8194355953691415560143200380420102),(1833,14905446628856040898589),(1834,14905446626656480772125),(1835,468429893093924934),(1838,18777495616066587974885953512409325572),(1840,32039153918684608174850087),(1841,12953510054),(1847,127004733988935),(1849,819690869933482009),(1850,2150173131189781296628164591108116),(1855,207992062516618659903748325382),(1856,972865490711117847),(1858,16979361820),(1860,1576329145255452749),(1861,9335137992517187502225),(1862,16979230748),(1866,436884902144081945),(1870,10847153946333620658230),(1873,17614238568165740544017971682778382365),(1876,14905446628856040955950),(1879,262463237855265752723526688774),(1880,954809304853487669),(1882,468430992873914404),(1883,1135033565236371561),(1884,6715051738727738425397),(1885,819701865049923605),(1886,88520954478620),(1889,88520953921552),(1891,9335137974922383736985),(1892,9371513475986406916121),(1894,4685941425714630418487),(1895,963817603619627033),(1896,508960089374457885),(1897,53331481591837),(1901,17046528094),(1905,4685981960860726648879),(1906,18777495598732707710884520402922766365),(1908,97926828761958442332684358),(1909,144297005566904261862805316873531551170626),(1911,77380660763244850986803225),(1912,15089733919008555704326),(1913,1139494275454263320),(1914,1026926276277772352),(1915,139103656943721),(1916,126451958226972),(1917,125352446599196),(1918,1144040757646008425),(1920,1035911485299957784),(1921,11990775497364351410180),(1922,2150098845719558013830939430526982),(1924,18777495539307656041419176781375782918),(1931,79171347292193),(1932,972861642219094161),(1933,69825297080375),(1934,17614340000019892293845105676510470190),(1935,107),(1937,1013431976379195590),(1939,65289927183391671882604654),(1941,7859245309593845407878),(1943,8302021240249244057760),(1946,1148557009174143191),(1949,18777495633400469678147806670021476400),(1952,972883634666283144),(1954,495453140528062471),(1956,50583239565331),(1957,140203907670241),(1958,1744924),(1960,468430990793498671)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2711031 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x336a1c0c16511ed 0x214431883330196 0x1f743cf87e112fe 0x31ec1478bf913da) (w 0xbe463d87db19f2 0x1d5440b42f9816e 0xbe43d788c508ee 0x2dc63180110062)) (q (w 0x74c1f981bc85f3 0x5b4371828b1466 0x148c39583bb0c3e 0x133425784bd096a) (w 0x3cd41f8840b0f9a 0x21dc63186651592 0x21fc061887509e6 0x2dc17c8c290f52))) (q (q (w 0x2de67c80110c56 0xda201bc159006d 0x5666898c01192a 0x1f920e9c4ff1219) (w 0x23ac588828b86f6 0x25d427f88a30276 0x442bf8cf9006e 0x13cc43c4037816e)) (q (w 0x1bb4058870a85f3 0xcdc64a8b2d178e 0xda663283050672 0xde05b80370401) (w 0x214c42880ab04dd 0x4a42468069100e 0x44417c40b789e6 0x1e2c17f81910253)))) (q (q (q (w 0x4a20c8c8b71346 0x6441a0816d065e 0x4a426888528253 0x2de75880b70f5a) (w 0x21b405b84ff1175 0x214a05bc011006e 0x4a645d846b02ca 0x64642981651175)) (q (w 0x4401b80b70251 0x222416a800c806f 0x21940b38b95091a 0x13cc40340b789e6) (w 0x8060b287be8253 0x1a4c02e8b7f1bdd 0x184414981b30daa 0x30c6f982a50552))) (q (q (w 0x318c46381290402 0xe04005835f0432 0x19bc246866c8253 0x1e7c137c4f30403) (w 0x4a405b8c7b1246 0x2de2df8011006e 0xc405b870d08ed 0x4c31f40b78022)) (q (w 0x4a633785030b62 0x3410b82d91961 0x140c19881290bae 0x1f44094c1f31e6a) (w 0xdc00580b705ba 0xc405b869f0022 0x1aa43cd40b78022 0x2c442578eb5079a))))) (q (q (q (q (w 0x5ec236844311d6 0x8642f584f30bca 0x23dc337800b0d66 0x442df8c6509fe) (w 0x2dc2bf80b7006e 0x214c3378e22816f 0x5ee00880b7006e 0x13fc16e8daf10a1)) (q (w 0x9bc3d688bb0252 0x1fe4008803702f6 0x29ec4294129816e 0x5ec23588ba82f7) (w 0x1eb4366819082f7 0x4a4455838902f6 0x19bc05b88b10ae2 0xda05bc011006e))) (q (q (w 0x18ac61484f30402 0x13fa008c0b70022 0x1ea443f886d0452 0xdc05b88750022) (w 0x1d9a01bcb470023 0x440c5832301fe 0x4a65a387be816f 0x2dc0088b390c0d)) (q (w 0x11fc191816882f7 0x37c5a386411716 0x18e42c485630c66 0x5a667c8c65066a) (w 0x5a20c8cb4711b9 0xa3c4918a1f0186 0x64431c85891a02 0x5ec67c8c650252)))) (q (q (q (w 0x18ac05b849b0022 0x4a60148464816f 0x4405b86711631 0x5a63ff87be816f) (w 0x248c1478c650a75 0x544232417b943e 0x8063398b188323 0x2da030c0611331)) (q (w 0xfd205bc0110402 0x25fa137c35304b6 0xa458f801f003a 0x2dc01b88ba803b) (w 0x22340348f40806f 0xd3c48086c0816f 0x1ebc23b86670cd6 0x1c0058011016e))) (q (q (w 0x1b4a05bc03719f2 0x5ea17cc74914c2 0xbe43d780c30666 0x231405b8821003a) (w 0x1c45f88c91186 0x4419a864119f2 0x2de01b862b092e 0x2dc2f281270199)) (q (w 0x2de01b8011066a 0x21443e987a50add 0x4e406f80ab0c86 0x3d04429818b063e) (w 0xec402c88b30c82 0x15c41c488ad085a 0x99c08e8d2a85f3 0x34dc1ec805113f2)))))) (q (q (q (q (q (w 0x135c35286f91b7a 0x350c032883500ba 0x8417c87ad0106 0x10b41c783e70762) (w 0x22b444188b3066a 0x1f4a010c5710712 0x1b3442989650da2 0xa1433889710f5a)) (q (w 0xe242b88021116e 0x2dc45888ab115a 0x44320862b092e 0xfec45d4021806e) (w 0x840db803100a3 0x8601b8011066a 0x2aa42dd880b001d 0x2b5c09d81c31182))) (q (q (w 0x16243ea4083800e 0x221c3d780831042 0x1c45f88c3118a 0x84056803719f2) (w 0x4ec39d40838022 0x20c2f280cd000e 0x440108037066a 0x70c4c888ae8107)) (q (w 0x3a05bcad70276 0x2dc4298eef0cce 0x22c445587ad0ae2 0x8405680370106) (w 0x5bc09140838022 0x214c404844901d2 0x1fe43d680b703f6 0x6dc2f380310a4a)))) (q (q (q (w 0x8405680830ce6 0x463158011006e 0x86632851d023d 0x214418082631c61) (w 0xf0c1478e951a3a 0x357201bc17f14da 0x16243f2408386f2 0x319446e890310ca)) (q (w 0x2fbc1ed8b66816f 0x7ee4418b83110a 0x1f543c684b90bf1 0xc40db42f9832a) (w 0x13c412836a836f 0x83425c8a24809f 0x13c1d943338192 0x1ecc00e842d06e6))) (q (q (w 0x1d43d487bb0f62 0x11942268940809f 0xdae12c835f9896 0xe064278eb910ad) (w 0x31ec1e6c61f0fc9 0x1f821f3c38107aa 0x10b412c43f598f6 0x13c07f828f03ae)) (q (w 0xccc3e68d6f0a0e 0x31941f383330fc2 0x13e1c083970702 0xcce0618b5518b1) (w 0xcca1c0c01b0d01 0x18ac08a849b0a0e 0xda42838782872f 0x88c318839711b2))))) (q (q (q (q (w 0x35bc061897f1246 0x126c1c086ab0a5a 0x1504005862b022a 0x37c12c43978022) (w 0x10b42c485070ac6 0x1d41cb887b10e2 0xe04355852d1ade 0x181c4bf828f1246)) (q (w 0x13c08a80c30936 0x442a0800b0c56 0x3544410404f98ca 0x31ec09387d48703) (w 0x1b2a1cbc04f0702 0xe5c1f3c87b0af2 0x7546ef404f809e 0xe5c106879e872f))) (q (q (w 0x101e082896687ef 0x1ec21fbc3f70021 0x440ea83f7080e 0xfdc6ef87a887ef) (w 0xfde008804f03aa 0x169c6d381a9101d 0x1f8401e805901e6 0x318c06085950d76)) (q (w 0x49408f803d182e 0x14b40618469055a 0x754208855d0b76 0x187c046817f0022) (w 0x75a205c61f11ba 0xa4c22780c31896 0x318c1568469165e 0x49408f803d0182)))) (q (q (q (w 0x75e20580c302fe 0xa7c3a08dcb0789 0x1194227844d097e 0x1fac1b98c4b0106) (w 0x318c0eb88d911a2 0x7542058d6f182e 0x75e0618f1f0022 0x75c5be8d350901)) (q (w 0x18ac1fb81150936 0x75e02782ad0c82 0x15842d080550589 0x1eba02ac1d50822) (w 0x1546b780071c2a 0x29844fd43c583aa 0x23621fbc1271192 0xf141fb88bf041e))) (q (q (w 0x4402781d707ce 0x307c65587a6809f 0x4540b341d7809e 0xcf459680ca841f) (w 0x1aac4918c7b14da 0x15e42968c65041e 0xb9c3f0420f8a82 0x83e10788611246)) (q (w 0x1aac06f837306d5 0x18c41b480cb126a 0x25fc491822318f6 0x31942a081670186) (w 0x35bc03a811509e6 0xfd44304075841e 0x13c00881d700ea 0xbfc1eb87a880eb))))))) (q (q (q (q (q (q (w 0x1d443f81f3183e 0x1d6027801109e6 0x18ac6148c7b0bc1 0x1d603a804f0702) (w 0x1d400881110eb1 0x15602a801082cf 0xdcc23b8909102d 0x59c61480551182)) (q (w 0x18ac027803100ea 0x13f432c800c809f 0x219404785030cc6 0x4437d85cf10ae) (w 0x1d633189ee80ab 0xe5c02a8c7b0fca 0x1efa02ac0110b9e 0x442e7805500ea))) (q (q (w 0x7546874055809e 0x23745c58332811f 0x126c2e7864100ea 0x13c3158055022a) (w 0x2e8411540558022 0x13c02a85e50c82 0x10ec53740558022 0x2c3c3c682870c0a)) (q (w 0x22fc331865709aa 0x1bec2e7812708ee 0x9c406341678022 0xb0407b832700d2) (w 0x13a07bc1d5058a 0x21fa0b3c05502ce 0x15602a81670922 0x173c0b3c1d50ab9)))) (q (q (q (w 0x11ac46641d78df6 0x215424a803103e7 0x15424a803103ae 0x2192027c011009e) (w 0x2ee202ac04f168e 0x4402a831d03aa 0x10b42e94055809e 0x11f20ebcc65003a)) (q (w 0x2c446c683831716 0x2432107c42d11d6 0x2b543f2422b968e 0xc8c137432785ba) (w 0x15e40c58507064e 0x8ac0278055168e 0x2d1c027426f809e 0x83c296817a864f))) (q (q (w 0x18e419387bf109a 0xcd43208579003a 0x9bc24d8055009e 0x156027822b0c56) (w 0x13c02a88d711b9 0x190417c874880ab 0x1ebc2c4866a841f 0x23143b48855041e)) (q (w 0x11dc45f88c9110e 0x1540278011024e 0x3d607a806880ab 0x32107c5790f75) (w 0x173c33884fd0bb2 0x19dc2ff84770457 0xa1433885cf0df6 0x13c008800b00aa))))) (q (q (q (q (w 0x166c3f5853680ab 0x378444c863f1432 0x13dc61380130c3e 0x21942798673066a) (w 0x19cc18b800b0f4e 0x1540db8c1f0ed2 0x962137c011009e 0x1a5c20d86e10492)) (q (w 0x34e42278bc305fa 0xa3c58888eb08c6 0x64453642499206 0x14b40bd802b0196) (w 0x240c04683c90492 0x1efc426897f121a 0x3194137807b0323 0xcd4339831709e6))) (q (q (w 0x1540db8c1f0a82 0x27ea027c011009e 0x17ac43f88dd05ae 0x15602781d309fe) (w 0x2eb40dd806b0f35 0x22841198b1116ea 0x237443281d50276 0x15427f86fb0bd6)) (q (w 0x3b9202ac04f0022 0x319425c8c150b16 0x2241a2406b8f86 0xeec3938957178e) (w 0x10ac0bf8c650842 0xab405b85ea8113 0x15602a804f09fe 0x15602a804f0afd)))) (q (q (q (w 0x1da440a84ff016d 0x156008804f00aa 0x173c37d86770455 0x4ea0ddc2850ce2) (w 0xa2c47541d3809e 0x228c43f8b110bd6 0x13c27f81d31ade 0x74c24a857e83a7)) (q (w 0x13e02a804f0022 0x1540278201036d 0x15630f88ba809f 0x75420341b7809e) (w 0x39bc5cc41d38022 0x14d42d342018852 0x1d041d885ef1b96 0x130431783f907fe))) (q (q (w 0x27ac24f82011b2e 0x1eb40bf89fb182e 0x22cc00881d503a6 0x10b457588af1106) (w 0x74e02788ad116e 0x1bcc3978b430c5d 0xc04059849f1406 0x146476989cf014a)) (q (w 0x331c63b89eb0786 0x376c216817905ce 0x74c42987d3051e 0x22b444188b30c82) (w 0x2bac4578469116e 0x6de027886d036e 0x33c40082810d6d 0x75470a40cf804e)))))) (q (q (q (q (q (w 0xe7c3e941d38022 0x74c42988831166 0x22dc00885410f8a 0x6dc43688ad1156) (w 0x6de02788bb009e 0x15e431141d3968e 0x5dc5f38b588457 0xa0c3c583230866)) (q (w 0x22b433387d312e2 0x6de0db804f116e 0x1a62124c38b18dd 0x22ea12cc6e309ce) (w 0x22ea0dbc04f036e 0x22ea0e9c04f03a6 0x74c455826f899e 0x6de0278011036e))) (q (q (w 0x13c2e780751175 0x9ba03ac011036e 0x440db800b01ee 0x1d602780751156) (w 0xbfc4ee81c30ab9 0x22ec37d85cf06ce 0x1d442981b70022 0x22ec0b28075809e)) (q (w 0x307c23540f7809e 0x13c03a80f710a6 0x214c03a83fb09de 0x13c45d804f01ee) (w 0x13e02788bb09fe 0x1d6376827d1e11 0x3de15385df08c9 0x1f6a0b2cb7f165d)))) (q (q (q (w 0x13a418841b798f6 0x61e0c3884e83a7 0x9be01e81190795 0x337a145c0ad0f65) (w 0xbe632d848101be 0x13a17ecc73009d 0x77c62c43178c42 0x77e0bf828f17f2)) (q (w 0xe0c1d18a090909 0xcce0328e48864f 0xdae31583170d21 0x16ec70780750fad) (w 0xbfc18083050cbe 0x1d628388d911aa 0x1a8412f8c010fad 0x18c03a8b37068a))) (q (q (w 0x236446a838500ba 0xacc78440758a0e 0x16ec7a285530fae 0x235417f83050cbe) (w 0x1f5a1c0c50711b2 0x2c6c12f80e51342 0xe0459b894f068a 0x141c46c8075064e)) (q (w 0xc5c3df407591aa 0x21921c0c2fd064f 0x2044350438b862e 0x369c2378337178e) (w 0xf0c17f865d0b76 0x27ac26a828f0676 0x14a4774433782fe 0x280c38c8c2d070e))))) (q (q (q (q (w 0x17bc70783dd178e 0x190417f865d0b76 0xed21cfc4d5093e 0x97c3a0874b1802) (w 0x2cdc70b8dcb0d42 0x127c02784590c82 0x18c02e817f13d6 0xed41cf88f6876b)) (q (w 0x13541c2838b062e 0x11644fd842d13d6 0xdac632804f08d2 0xe040bf8cf90c72) (w 0x29344ed8e52870b 0x2cdc74a8e171e8a 0x195c17f85bb0fc2 0x2184283817f0cb6))) (q (q (w 0x31941c0838511e6 0xe1667c863906d6 0x215c4698c6500e9 0xe1467c82fd0f62) (w 0x21fa03ac2fd05b6 0xc9203ac075062e 0xdac5c443258912 0x1d443f0407580ea)) (q (w 0x1f5a1c2c89d06d7 0xb7c0ef439f8ea2 0x77e0bf8a6d10a2 0xd1c4e7821b178d) (w 0x2bc3508ea91d2a 0xa3c5368bf903be 0x319447b8865192a 0x215a1dac90302fe)))) (q (q (q (w 0x13c31083b50b06 0x18a402743b58702 0x1efa1dac3b5078b 0x3c8c2078d3d18e6) (w 0x13c24384f1009e 0x199c5f443cb80ea 0x38dc081839a87af 0xfd61eb87bf0912)) (q (w 0x3cac51684d31505 0x122471b81030706 0x2d1c46e890d0f7e 0x33e41e5804f07ea) (w 0xbe43d341038016 0x40c24386730542 0xcb2081c3cb009e 0xa8608183cb077a))) (q (q (w 0xa84713840f0cbd 0x40e08183cb063a 0xa86136832309d5 0x1f92081c1031029) (w 0x21fc432831d927a 0x3c8c2078d3d065b 0x40c03a848709e2 0x1d402787b9009e)) (q (w 0x111203ac04f0c52 0x134032879b031e 0xe0c024839b0762 0x13667c88dd085a) (w 0x121406f8c550fc9 0xf5c08188dd009a 0xf5c48680750542 0x30844fc404d80ea)))))))) (q (q (q (q (q (q (q (w 0x1f940b98ed113d6 0x190423488dd1206 0x18841f88c650206 0x1884486804f009a) (w 0xbe44b2404d809e 0x13424386730cb6 0xf1403a804f0c82 0x1d614786c4809b)) (q (w 0x213a081c17d1911 0xa8663287cb0ea2 0x740bf8c95066d 0x27742e681d685f3) (w 0xbe443f4337966e 0x2434481862b0d22 0xbf43df8c650716 0xbe618b88dd062e))) (q (q (w 0xbe46b78625009d 0xbfc1a8865a85f3 0x12bc01c89350692 0x18843cb88650a32) (w 0x5b424080df08e6 0x35c0368139032a 0x13c244804d0382 0xe617c804f1052)) (q (w 0x1efa036c62110c9 0x2ec3f241c18c42 0x17cc11c81d310a2 0xcd4320865f0b76) (w 0xcdc02786210646 0x1342a08639085a 0x18841c58327121a 0x237401c804f05f2)))) (q (q (q (w 0x23201cc04f0c42 0xe602780390c42 0xa863e581710541 0x18841c0831d0395) (w 0x196a17cc38b009e 0x24d417f82f90ce6 0xe43f980df0716 0x23c0264039809e)) (q (w 0x1640fa40398072 0xbf61cc8518809b 0xe602780390c51 0x13c31083b510fd) (w 0x1884338895e863b 0xc7618e8039009e 0xc7401c81bb05f1 0xbe613e8a628377))) (q (q (w 0xf12095c12b1499 0x189447541bb8376 0x23dc1258529063b 0x389c1c1832f0c42) (w 0x6ec04781bb009e 0x13c3108d92811f 0x23c2b285b9011e 0x23e02781bb0c42)) (q (w 0x10dc24a816109f5 0xe4047866f0fe6 0x35c00c4039809e 0xe62838038811f) (w 0x1f9a06bcbd713d5 0x58644088bd041a 0x25cc25c82570f99 0x98c2238ea28377))))) (q (q (q (q (w 0x22c456f87d30476 0x137c0dd876310da 0x14644f5863902c2 0x28ec45e424b885a) (w 0x1841c6836c84c7 0x36041338373169a 0x16f439f8da71c1e 0x34cc3ed86ff07d2)) (q (w 0xc9e21689730972 0x2d345548d251805 0x33a4599898b0dce 0x8ec3f78e0f0976) (w 0x1d8c4588adf0fa6 0xcd413184df064e 0x10b44f585190496 0x389c430424b8c72))) (q (q (w 0xec2a8839b038e 0x2446a984d5073a 0x293c28c84ab08ca 0x23cc3f084b90192) (w 0x18e41e388b7121e 0x127401c824b0072 0xe413185188077 0x12e44ef8e84838f)) (q (w 0x381a193c2d7085a 0x1fba197c1d50636 0x214429a8e550b86 0x2ac197885312fe) (w 0x3ba412b886d0eba 0x2f5c38b83270fa6 0xe0c5168b9917b2 0x3fc0a1848500d2)))) (q (q (q (w 0x135425784ad0c72 0x10b40e389eb0a32 0x187c473403b8076 0x12e4064890d1416) (w 0xee01d88b70fc2 0x1eb43dd842d13b1 0x42a01dcc650076 0x16403483b10706)) (q (w 0x50e26a8e248217 0xd041a2823b1c31 0xa320e3c933135e 0x25fc4288c4b06ea) (w 0xc9e28c83e90422 0xd26487826313f1 0x50c4f543518072 0x275c3d64143872a))) (q (q (w 0x146424f824b0286 0x319401c842d13d6 0x21ec14180928287 0x31dc03781890102) (w 0x146430984170f2e 0x1f8425c80c913ce 0x340a188b70f76 0x6cc2d3403b8076)) (q (w 0x1742748dcb0096 0x1f7c5ec86dd0182 0x30c3e1875b024a 0x27ac26f8c69085a) (w 0x372c14685a68103 0x137c5ec804b0db2 0x146a060c05d0182 0x145c20c8143874e)))))) (q (q (q (q (q (w 0x27ac26a8480851b 0xe066d7811f01be 0x25cc52780c10fbd 0xe0445b889d0fc2) (w 0x18e46d781250692 0x18ac01d81150936 0xee284803908d2 0x1f2a1c0c547052d)) (q (w 0x116c3cf8327065e 0x146463281bb0972 0x11a421685410422 0x3b8a0ddc9eb09be) (w 0x21444bf8e550a6a 0xa8c0d68cea864f 0xc9c05981571b06 0x1614147801d06fe))) (q (q (w 0x1eb43e9886d065e 0x92c2a082110376 0x1af436c87170e42 0x2f645eb84d90776) (w 0x27ac28c84df04ae 0x319401c8469085a 0x1fc5828ca48377 0xa0c04a809300ee)) (q (w 0x31dc037818910f6 0x243430984170f2e 0x12e406489e70a32 0x6ec45b87bb0fc2) (w 0xec1e883510c72 0x75479340778016 0x92c72a86070b86 0x13643e987df0042)))) (q (q (q (w 0x27ac0408bd917ae 0xec1e8846918d2 0x142431581150936 0x18e46d7811f01be) (w 0xee01c80770692 0x1f842c484b9175d 0x18e401d88b7113a 0x47c092806300ba)) (q (w 0xee23480771b5e 0x9745db860d0ab1 0x3aa41ba8373068a 0x20cc10889af05be) (w 0xeec1f481c71266 0x1de28c8973167e 0x360c2e68381033d 0x81431b8d491a4a))) (q (q (w 0x214411182ed19d6 0x1fe632828f12fe 0x282c49981b30d35 0x71e082812e8377) (w 0x2f2a125c3070d85 0x24da12ec7271a9a 0x183430885c9071a 0x33cc22e821b0546)) (q (w 0x9741728933068e 0x1c9c3b583bb0a2a 0x25cc59f85170832 0x25fc6088850864f) (w 0x1a6404c8bb68693 0x1f7c78f80c086a3 0x4944b98c6308d2 0x3b6c14640c18186))))) (q (q (q (q (w 0x7a448a40c18182 0x1f2a0f4c0390f82 0x1f3403f879f1d8e 0xfa403b82d70972) (w 0x1b6c1dd85e50a32 0x1afc39387090dca 0x1c8426c84df0e06 0x2c4b98c6517b2)) (q (w 0x2ac03781c680ef 0x1f2c3cf877d1d86 0x11a4125820d0376 0x426c87270db6) (w 0x137c4b98bd912b6 0x62c13a407f98ca 0x1a6c55b89c08377 0x1f32125c0c91416))) (q (q (w 0x2c1258ec304ea 0xa3412587e4851b 0xa34125879e851b 0x142c4ad800100fe) (w 0x2f6436d8077085e 0x25cc63284690e4e 0xec0f484d909be 0x9541ae40779e3e)) (q (w 0x65433e80930a86 0x1f94037828700ff 0x10bc3cf877d0f9a 0x145c5278327082e) (w 0x31940f480771db6 0x2c01d85e50072 0x98c5e9809080ef 0x1744b980c1120e)))) (q (q (q (w 0x1dc6d7812500c6 0x7ec45840778072 0xdfc08580c70a5a 0x31420085850436) (w 0x2ffc12d89af0166 0xb9c43583411066 0x1c5c5eb84d50bca 0x220c26f83bb17b2)) (q (w 0x1f4c7698b3d1166 0x30601c88bd0a32 0x56a0cac00b0375 0xc0c4d780b3043e) (w 0x3041a088330a16 0x65443682e710d6 0x2f5c26f87030d92 0x2cf476988831166))) (q (q (w 0x1f4c01c88bd1176 0x2ac0e385848183 0xb9c4998bff0312 0x2cf444188b304ba) (w 0xe445e85150fa6 0x1fc436415b80de 0x1e2c037828702b6 0x145c20b842f0832)) (q (w 0x1f4c45d8ed30182 0x19f41a7407f8016 0x1b7c436878b10a6 0x1eb46d781dd1202) (w 0x220c3e988bb00fe 0x11a403b88bd1166 0xee005803b0072 0xb7419e8ccf0c7d))))))) (q (q (q (q (q (q (w 0x1174694875c80ef 0x18ec6dc407f8156 0x1de39380770bda 0xdf41228b8710a1) (w 0xc1c02186511126 0xa3c65d86c713ca 0x39042f940c1973e 0xc34122865082b7)) (q (w 0x71a0f4c3490377 0xdbc58f410b8216 0x17cc2938ceb010e 0x7ee185830d1c1e) (w 0x144c26c86c30c92 0x87e2558c65085a 0xbfc1ac867d0f7d 0x12ac3db816d0d86))) (q (q (w 0x19240ad424b8f76 0xa434b415b85fe 0x360c44986bb08ca 0x3d241478c650b9a) (w 0xdd41b9817a84ab 0x14442b1811b0766 0x248c14780c302fe 0x282c1f7417b943e)) (q (w 0x9766318f4908ca 0x7a62868f1b03d1 0x75a146c7fb05a5 0xb7c14a892b013e) (w 0x279402183070c6e 0x84204fc28f1976 0xa9c39187310a62 0x26437286e70c2a)))) (q (q (q (w 0x16f40eb819f0142 0x35ec14786371a4a 0xc9e0dc81fe8133 0x349418585bd066d) (w 0x9d60058274867b 0xd4c1aec1cf1609 0x2594141837d9c0e 0x24543e088810f3a)) (q (w 0x219c0b9817902ee 0x2c0b680390fce 0x193455787da8703 0xb7c305836f072e) (w 0x119434d83390446 0x143426c89c108c2 0x71c055817918c6 0xb6c0b68f1700de))) (q (q (w 0x17041bb438b8a12 0x1a3c3f080770632 0x5e419a85090c56 0x28a43284077973e) (w 0x86447243778c96 0xa1c06342198016 0x12dc55780770fb6 0x318c25785110962)) (q (w 0x3c5c03781790fca 0xddc5cf850905b6 0x118419c891e80ef 0xe2c10c80771382) (w 0x3fc03781c70156 0x5e416d8f170f96 0x3c7c0b685090072 0x1ac423240778702))))) (q (q (q (q (w 0xe5c43a42199d76 0x1e4c38a839a8717 0x15441c5832f0636 0xe0c1d8805b007e) (w 0x211c6a980911c4e 0x9e4088810b0156 0x5b4284862b0222 0x143c10c84df09aa)) (q (w 0xec1c080770a1a 0x654430405b9e3e 0x213c2898865085a 0x1f6a048c7a70b0a) (w 0x2b3c3f089c9065e 0x12e43cf87cd020a 0x247a085c00b05ae 0x71c05584610806))) (q (q (w 0x1eea0e3c10500de 0x71c3c34219959e 0x42c289842f1672 0x1dc02d809102da) (w 0x1ea20e3c03b0702 0x10b40e387bf0432 0x1dc048810b0a26 0x16c01d838102da)) (q (w 0x2ce43e5405b8016 0xec02d81731492 0x304286825480b7 0x5e40b087dd060e) (w 0xe4234833502fe 0xd4a03bc05b0076 0x1e7416e82ff0506 0x5840bb8ad504aa)))) (q (q (q (w 0xe423487e704c6 0x1fc0f4409182da 0x14443ee879f0f9a 0x16c048807702a2) (w 0xbac329407f8076 0x2b543618465089a 0x21dc25580c913ce 0x1f92060cc650f9a)) (q (w 0xcaa085c7e1032a 0x2b5423282eb06de 0x7ec08580c913ce 0x137c2878c6508d2) (w 0x240a0b0c64909b2 0x9540b08639032a 0x1dc048807f0182 0x586234803b00b6))) (q (q (w 0x214289842d0215 0x319401c81611db6 0x1dc048807f0182 0x42e234803b00b6) (w 0x214414182dd0495 0x1edc4f685b7043e 0x24403f80c10216 0x1dc02d803b08d2)) (q (w 0xf24111825c80ef 0x248c52387dd02f6 0xa3c03b81731b5e 0xdf202dc03b00b6) (w 0x7d203bc00b0636 0xb740d4815b0b1a 0x544428897f0a26 0x22dc216807710a6)))))) (q (q (q (q (q (w 0x1d7405588bb032a 0x21b43c5828300de 0x5cc0bc81770f5a 0x5b402d88bd0fa6) (w 0x94201dc0390076 0xd429f405b872e 0xd62d681b904fe 0x754063802f03ed)) (q (w 0x83c7808113050a 0x169443d40778636 0x3bd4128857903aa 0xc9a03fc00b0aca) (w 0x1cec67c8ac1050a 0x16403f82c503aa 0x159408f812501be 0xf5477a407f8186))) (q (q (w 0x3060ea847a8123 0xe5c3cf410b99f2 0x44e1068ef90f96 0x318c3a8861f1df5) (w 0x44c08a8a4904ca 0x2192089cf1f066a 0x1ea20a8c89f0c3e 0xe5c67c405b80b6)) (q (w 0xe433e818282b7 0x56c2848d930016 0x1dc0ad828511fa 0x44c2b2815100b6) (w 0x44432a405b8076 0x42c77d8ef903aa 0x544048807f02e6 0xec2b2811300b6)))) (q (q (q (w 0xf3477d405b8016 0x23203fcc7b00ef 0x364a048cd6f0c3e 0x12e406480f70b52) (w 0x3de2b2873b1df2 0x2b54142818b12d1 0xb5c3f2887f04aa 0x2c4a085c61f0f7e)) (q (w 0x42c42d8ef5032a 0x16c234807f0122 0x14cc471407f8076 0x319477d85891482) (w 0x1aac16b81288217 0x291c085852d0c3e 0x3dc2a0807f1b5e 0x16c1478c650122))) (q (q (w 0x154452405b8076 0x1c1a01dc03b00b6 0x30d415340558d0a 0x12e44c3405b854a) (w 0x24630b807f8fc6 0x186c16b40f79222 0x14fa048c09101ee 0x9ec2d681b90426)) (q (w 0x42e0d384be81ef 0x44e1838af51075 0x32094c0910cf1 0x19ec16a8abd002e) (w 0x22e46f98d62802f 0x1ef448882e70c42 0x236c60f81290fc6 0x1982048c0910252))))) (q (q (q (q (w 0x4a630b861b05ae 0x2444094807f11b5 0x131c488407f8252 0x1fc048812990fa) (w 0x6467381be8123 0x76c622855d072a 0xf8a0a8c1d50a0a 0x10440a8415b86ea)) (q (w 0x5861c384e482a3 0x1fe03f80090121 0xc3411f8d7b0a3d 0x5ee50588e88123) (w 0xc6c15f835d06a9 0xcea0c1c00b0222 0x69e1838cbd01ca 0xec20dcc6211221))) (q (q (w 0x2c10b41bf808e 0x7a60058314838f 0x2c120fdc00b1559 0x2c17a42138016) (w 0x8660058bce842f 0x53210fc00b159d 0x2c1a7414d8016 0x97600582c68497)) (q (w 0x422131c00b1d8d 0x2c5bd41098016 0x9fe00582f084f3 0x9c2163c00b0ee1) (w 0x2c0a242718016 0x51634384c28017 0xbac0648a211315 0xb5626c84df05c6)))) (q (q (q (w 0x1db4178c0d300d1 0x2ffa17ac0ff063e 0x314478431585ce 0x5ea062c28f0166) (w 0x32448888b90c3e 0x1fc3f181b91172 0x2a606180a882f7 0x6e645688491415)) (q (w 0x3218fc4e310a5 0x200c0e643278992 0x7360c689ab1576 0x186430b80a91175) (w 0x275403f817b0c36 0x211c09a407f82f6 0x1a430d80ff1856 0x1fc06d80f9091e))) (q (q (w 0x1774163407f82f6 0x75405a855d0412 0x1fc1e040a98822 0x49c45c40b59222) (w 0x3e60ea8a5481b7 0x1a820bdc1d504b9 0x84c1ab420980be 0x25c40c5832304da)) (q (w 0x6bc1f5425d8cce 0x21c1e741af835a 0x14d42f785f50b86 0x9b41094087835a) (w 0x23a163c35706b6 0x20b4099808f81a6 0x94178810081a7 0xa9a012c493031a))))))))) (q (q (q (q (q (q (q (q (w 0x7a2080c2a31d5e 0x7ee16381fb05f6 0x1872163c3230bd1 0x237a03fc0b500fe) (w 0x31fa086c8bd021a 0x219c4b28993082a 0x7ee0c781fa85f7 0x1f2a03fc12700fd)) (q (w 0x1a9c05a432b8176 0x32243c2407f80fe 0x9061208550816b 0x23ba197c50b1dd5) (w 0x1f621a7c4d709b6 0x1eca1aac0bb0c4a 0xa3c15283550c4a 0xd6e186819c86ab))) (q (q (w 0x372c34c81bf0571 0xcdc18686ed04fa 0x3194147833d085a 0x9c67d87e7037f) (w 0xa9405780bb139e 0x1fc6b78639051e 0xd5431289cf035a 0xa3c15280bb0fae)) (q (w 0x75c1378a6286ab 0x2cc58f8a2d0082 0xd561aa81c084df 0xcdc00e833d06b5) (w 0xd760b986de86b7 0x2fc21684e9037d 0xd6c15341bf815e 0xd6e21681bf09d2)))) (q (q (q (w 0xd6a0a5c14b027d 0x35bc47388ed11c6 0xd6e03f828f0c4a 0xd6e1ad862511a1) (w 0x35221b7cc6506b9 0xbb43708205033e 0x15ec07087050d2e 0x3861118c650ac6)) (q (w 0x382102c2d305f1 0xf241538d3906de 0x6fc67d42f9851e 0xd6c2bb863905f2) (w 0x8e46d3436f80fe 0x10b419b81d3048a 0x15dc31c836f121e 0x1bb20e9c07f06b6))) (q (q (w 0x2542102cc65040a 0x129c03981e70b3a 0x8143d581bb16a6 0x319414780e105c6) (w 0xa9c69c822300fe 0x15dc147813f0792 0x2354543807380fe 0xd6c0e988d911be)) (q (w 0x55c0a7851883a7 0x35e76980d6829f 0x54c60783e117ad 0x2420a9c0d702aa) (w 0x3952048c28f048a 0x1dfa0a9cc6502a6 0x55e22c835503a6 0x22ac45e802700a5))))) (q (q (q (q (w 0xa3c49189cf054a 0x1624048805a80a7 0x15e42168337037e 0x52c46488c51156) (w 0x1fc01d8c65051e 0x6fc08688ce837f 0x55c03f803b00a6 0x1354226836480a7)) (q (w 0x56c0848463084a 0x88c355801b0052 0x248c5238073117e 0x212446a85790416) (w 0x14c46c88ad11be 0x55c24d8c65051e 0x1eba029c07f0c56 0x1ec43d680070076))) (q (q (w 0x1fc0ab8053041e 0x241c64a820480a7 0x86c11c83070602 0x29b41a389cf0682) (w 0x26a45a9848a8213 0x5fc18389e51e3e 0x32541e18204821b 0xb7c086890f120e)) (q (w 0x5fc536810905ca 0x55e66882a4821b 0x6ec6bd84a71e75 0xb7c16987ab16a6) (w 0x27942e687fb02ae 0x15e41838cbb197e 0x43446c88df11aa 0x43603f8c65051e)))) (q (q (q (w 0x279404885cd0519 0x1f042168307013e 0x83c3dd87b70f62 0x14e03f8053021a) (w 0xcf42de8e0f17f9 0x15c42768c65085a 0xa9405789cf004e 0x2ec3f0807f051e)) (q (w 0xa3c2b88639054a 0x2404383409f80fe 0xcf42de84e90a4e 0xa3c2b884ed085a) (w 0x2ec1ae410d80fe 0x4343f041bf98ca 0x15c431c81bf013e 0xa3c764409f80fe))) (q (q (w 0x9144ed8da6821b 0x1f9a0e9c07f0ae2 0x173459b86a11caa 0x74c08684e90622) (w 0x27c487842d003a 0x1fc2b8863918ca 0xdc49c890e813f 0x2bc64a86a11d52)) (q (w 0x77c5fc817f017e 0x31941478639013e 0x2d1201bc07f0ae2 0x9c0578bfd044e) (w 0x1fc14789cf054a 0x18d422a409f98ca 0x163c4c58d390a52 0x99c20d84250be2)))))) (q (q (q (q (q (w 0x31941a489010a4e 0x1a7437a86ed1e8a 0x3494147857109da 0x1bb452b807f0b7a) (w 0x3d1414784ed18ca 0x1fc2de8d250ae2 0x79e10e8d64821b 0x27c0f385830219)) (q (w 0x23542de84ed1a4a 0xa3c01b88d911be 0xde03f80530ae2 0xa3c15280b30f3d) (w 0x6cc0a987908417 0x1b6400e828f054e 0x53c38341538dda 0x10b4707820b02a6))) (q (q (w 0xd420a7c7b71a4a 0x32ec4d6831915c6 0x1b6434c814f060e 0x17bc7a28d250dda) (w 0x742de81d31c1e 0x1edc3d887c1085a 0x14c2b880370f76 0xde03f828f18ca)) (q (w 0x4841d8880d01e5 0xa4c5258dcb09ba 0x1fc2168c69054a 0x99c69b40538d7a) (w 0x38fc58f817d029f 0x1c9c02980af1b96 0xc4c37a89ad0632 0x1bb437886f30d3a)))) (q (q (q (w 0x17d2029c07f18d2 0x2cbc29a892d04ce 0x1c7c37b842d0422 0x1f2447b41d38d2e) (w 0x82e3e284dd10ca 0x9c63481d30c8d 0x1fc15280af0546 0x18546bc8298851b)) (q (w 0xa660d986d50346 0x18541338d7916ed 0xdc429a85310bea 0x2c7c1d88045125a) (w 0xa64634828d00ba 0xa8c1528027015e 0x14c31b82911242 0x192a022c07f085a))) (q (q (w 0x112146c5c109be 0x14c31b828d0416 0x191c21483ba808b 0x2bc15180270d4a) (w 0x14d46ec428d854a 0xa8c146805d163e 0x1fbc26c84df0c1a 0x1142e187ed0e1e)) (q (w 0x116216807f18d2 0x1f6c3ec86ef0f95 0x215405488c0867b 0xcf21a4c86f1186) (w 0x167c29c43558176 0xa8c154861106aa 0x11470785bb1c12 0x5cc06b4045885a))))) (q (q (q (q (w 0xd6e63486f10e0e 0x6cc1c9871d0da9 0x27e417e80631732 0xd762168c69024a) (w 0xae031802b163d 0x1be40be814f0421 0x1b7436c835d0e3a 0xa640d980050daa)) (q (w 0x10b41a4803b08b2 0xa9c01585c10b86 0x1bfc392414f80fe 0x395c2fa839304ce) (w 0x20464482fd0b3a 0x170c216807f18d2 0x2845a140818b82 0x84214cc121163e))) (q (q (w 0x1bf4390826716a2 0x28c5e187270e56 0x2040be82990236 0x170c2168c6903a6) (w 0x1fc153802b0b82 0x17440683b08103 0x26b4040814e8147 0xb2c17182cd059e)) (q (w 0x13a4105835b0c6e 0x1fc21680a3008a 0x1c7410840818b86 0x2ccc0d983db0daa) (w 0x10a429a87008237 0x1834153802b0236 0x1fb438784d909be 0x13a4634820b06b6)))) (q (q (q (w 0x1fc34287ef085a 0x99a015c0450102 0x1946e585f50df2 0x27e417e8e3f07ba) (w 0x17d2040c42d18d2 0x1bf430a82670a5e 0x2c7c1b88727013a 0x20408e817d06aa)) (q (w 0x18dc1658c81135a 0x13a4634820b06b6 0x2ec061807f085a 0x114015829d015e) (w 0x2062e085c30b76 0x2f5c38e83db0421 0x1fb4382870909be 0x31a4105835b05da))) (q (q (w 0x1a1403f842d09d2 0xac05d80810fde 0x492015c07f008a 0x11615381a9009a) (w 0x218410580c11191 0xdc01588f310f6 0x1360a880a88057 0x33e46b78d5110f6)) (q (w 0x18e401540818af2 0xae03f80370102 0x137c39183d90421 0x27ac6e9808184ae) (w 0x31a421689fb12fa 0x18e41c2817f00fe 0x23ec1b5409d82fe 0x5fc04e8579113a))))))) (q (q (q (q (q (q (w 0x233a015c07f0056 0x23e448a84cf0182 0x2c24015803710ce 0xac47c886703aa) (w 0x1741d8402b806e 0xa32054c38d013b 0xa4454b8e0309b2 0x383c39f80530c6e)) (q (w 0x15c421680a90b7a 0x1a141ad405380fe 0x16f439f8e0f00a6 0x14e03f8571085a) (w 0x2a603f86210075 0x2184225890d1192 0x15c45a5863900a6 0xf7412b405380fe))) (q (q (w 0x16f44fd89eb0fde 0x1d443f0817f00fe 0x18e45a5805302fe 0x2452029c07f0ae2) (w 0x46e48a881d0152 0x46a0a7c7510fcd 0xae01b802b00a6 0x23744388b390c4d)) (q (w 0x2354445839f00a7 0xac42b805305b6 0x398c3d4402b806e 0xdc01587a703aa) (w 0x146426e808080a7 0x359c21689eb1ba6 0x1eec63287b500a6 0x1f0410787b10f6e)))) (q (q (q (w 0x1ea2029c07f0056 0x1e7a040c7a71672 0x111c3788d6701ae 0x1cfc3d78e0f0102) (w 0x10b40298b290b7a 0x1eec3db87b10f82 0xdc0158c65041e 0x3504539402b80fe)) (q (w 0x160404e40378176 0x2bc15c87a503ae 0xa3c19b813f01d2 0xe43108865119a) (w 0x1fc2168c690af2 0x20660b87d480a7 0x397204ec31700fd 0x2ec62a812500c6))) (q (q (w 0x23aa06bc07f18d2 0x2e641008383055e 0x27e441780d705fa 0x1fc2168c690af2) (w 0x23dc46681e303aa 0x13c22c8053013a 0x15e431c802b0072 0x1f14486405380fe)) (q (w 0xac01c80531192 0x180447b405380fe 0x1fc01c8904813b 0x35c5cc82fc8237) (w 0x31a42b88389071e 0x46c03f89f9085a 0x18e4015804f08b2 0x14e03f80530ae2))))) (q (q (q (q (w 0x13c02981731e99 0x2432029c07f0056 0xac02780530c42 0xe441e405380fe) (w 0x1dfc029802b00fe 0x1fc015804f08b2 0x38ac79783268057 0x23dc3cd8a9b0336)) (q (w 0x3d32029c48700f6 0x35e2438c8318ae 0xab40a8c6210659 0x75e310802c83a7) (w 0xc2c08e808712fd 0xe0c6c682b70762 0x2b6479188eb01be 0x1ec48a84f50c4a))) (q (q (w 0x72c03f8579051e 0x116428481d6810f 0x105c2188052823b 0x14e0e5811d010e) (w 0x14240eb833503a5 0xac029802b08b2 0x248a029c02b01ae 0x1ce06186ab00e6)) (q (w 0x142403d83fb1102 0x245403988ba810f 0x1ce2848a6d010e 0x18fc18f85b503d1) (w 0x2cbc16e844f06b2 0x18c02e811f0fbe 0x66c14180c3024a 0x322433f80710f0a)))) (q (q (q (w 0x61c43a40d78186 0x106c2128142830f 0x17417b80d68287 0xac1fd80c3024a) (w 0x184c141804481af 0x2c4464484630f36 0x22ec0ea804d0186 0x61c06b88f710ca)) (q (w 0x116029802b00e6 0xb7c17283691179 0x29b408481a70676 0x13603f8579192a) (w 0x1b6c0d187450215 0x312c1ec81b30daa 0x169c2278f4908c6 0x56c0518b2f0526))) (q (q (w 0x1ce061807f0af2 0x1cc02e80630285 0x30c08f81251266 0x1d4402687d30ea2) (w 0x14c0158509008a 0xa401b80ca808b 0x1fc2bc83fb010e 0x22ec27a8190809b)) (q (w 0x13603f802b009a 0x1c450c80370f95 0x2192039c3fb0c3e 0x61c03988f70182) (w 0x12a026c02b009a 0x1fac0418d7b0836 0xb94102832113ba 0x248c06583c90672)))))) (q (q (q (q (q (w 0x30c0b88579051e 0x39cc025c07f0c62 0x20e1b98e8480e7 0x20c1d583831035) (w 0x1cc0b8807f0af2 0xcf42dd837680e7 0x20e0b880c30fce 0x39d4041837306bd)) (q (w 0x12c039841b084a 0x5c428487d30186 0x11402681710fca 0x116632802b00a6) (w 0x221c025c7510fa9 0x299a026c91d10de 0x1eac04881bb0c6a 0x21bc767804c80a7))) (q (q (w 0xac02288cd123a 0x1ee43e540459e3e 0xa4c5548350809b 0x1b8c0108dcb0392) (w 0x1a1437687070db2 0x47c3ef805d00c6 0x16f403f8579024a 0xb4089810c80e7)) (q (w 0x1fc2bc85090c42 0x75a041c48708b2 0x20c10181e7013e 0x16f403f85790a12) (w 0x104c4ca408388b2 0x22c3d5841b084a 0xfea043c5790e7e 0x154a04fc8bb042a)))) (q (q (q (w 0x4ac2938da50746 0x1cc1718e550ea2 0x15e43ef8c890b7a 0x79c03f812500ba) (w 0x20c04f80c30fbe 0x1fc2bc8509010e 0x18c3fa40738b7a 0xaa2041c12500ba)) (q (w 0x27e03f8d2b1072 0x27c051c0bb1e99 0x16f403f857903ce 0x2474025886e8183) (w 0x2d2c0158073119a 0x12e022807f0af2 0x1ce490819d0551 0x1a14202841b0a4d))) (q (q (w 0xdd41b9807302aa 0x43408e8051006e 0x16f42bc890102e2 0xde03f8509010e) (w 0x183414883130c99 0x16f40868055054a 0x102431a816080ab 0x1ce2de83070c7a)) (q (w 0x32e2a68e610a9d 0x182415283391255 0x1d3c03980cb0c22 0x15422383770de2) (w 0x21c2de8579006e 0x14201bc07f0a12 0x156284810d03ae 0x32f4043ce8d0059))))) (q (q (q (q (w 0x30c05d811700aa 0x27a01bc509006e 0xdc0f380c11b5e 0xac2de807f0af2) (w 0x11403f85791696 0x79c04f40378096 0x1ec03882fa8097 0x53c28488811bc6)) (q (w 0x229c2a0811f01be 0x15406188f480ab 0x1ec038886680ab 0x27c1178880813f) (w 0xdc48a8055122a 0x12a01bc0450056 0x188402840458b7a 0xde78f80368097))) (q (q (w 0xdc03f811b009d 0x1560ea8e62806f 0x154060c26510fd 0x11a404e813f10ca) (w 0x245202ac0370f8a 0x35e234846b104e 0x42623484670ba9 0xa943d586851b49)) (q (w 0x2b9c1c886110c12 0x4242de8557008a 0x14240fc805501ae 0x1fc01b85790056) (w 0x2ec3e287e48217 0x1dca086c0370216 0xe445458ef10232 0x4341c485bd03c2)))) (q (q (q (w 0x1c01581a50212 0x2fc03f8579006e 0x3c0c691410b8216 0x21fc33982c6821b) (w 0x3d342848895128a 0x44e03f804f0c42 0x46e339832318fd 0x7e408d875510fd)) (q (w 0xd842dd8f4d034a 0xe24549879b0226 0x1fc02786210af2 0xdc085802b00aa) (w 0x1fc085804f0146 0x1f2c4808784806f 0x42e150884e80ab 0x2182086c1190219))) (q (q (w 0x1f82089c07b00e2 0x2434089887b0eaa 0xdc47d889d0056 0x5a403d87be806f) (w 0x46601b802b0227 0x4f2029c05300fd 0xd040a4809b0952 0xa545cf86e110a2)) (q (w 0x14c169819f05be 0x26fc18387fb0b9a 0x187c3df4053851e 0xa7a08dc0370137) (w 0x113448484650b96 0x1ecc62583731786 0x83c63285090236 0xe43e087bb0f6e)))))))) (q (q (q (q (q (w 0x1ea43dc87ad00fe 0xf4c01b802b0232 0x142402987a70f72 0x1edc1078c650056) (w 0x1f043dd81190f52 0x1fc01b87af0072 0x46e77987be8233 0x1ca08cc0370232)) (q (w 0x11bc37889950e9e 0x14241478bf9060e 0x44c3d484470f6e 0x1f042de820f0056) (w 0x1eec03f87af0072 0x32a039c119006e 0x16f430686110f56 0x1edc28480450d8a))) (q (q (w 0x83c08987a9088e 0x1fc01c87c10b7a 0x18843d689ed0f76 0x1ebc01587bf00e6) (w 0x1dfa015c0370232 0xdc08c87bb0486 0x2372015c02b00fe 0x5f469c80379b0a)) (q (w 0x194480812501c2 0x25fc1e48851051e 0x1e3c0df877c808b 0x32e0df87e480e7) (w 0x7ea070c62111ba 0x357c02241198cfa 0x1e1c0af878e808b 0x21c41868712823b)))) (q (q (q (w 0x26fc4ee8d49024a 0x7dc0ff81c300b2 0x6a4022811d050e 0xa3c428897f0446) (w 0xec461411d8df6 0x22aa095c07f11a6 0x4f603f88ad0076 0x1fc3c7803b0f19)) (q (w 0xec17c82b08287 0x12bc139414f80fe 0xa2446881e90372 0x53c46e8dcd0c3e) (w 0x4f4061802b066a 0x1140a1811d05ba 0x4ac09e80c31246 0x42a08ec02b01c2))) (q (q (w 0x50e08187850232 0x47442b88650656 0x64c053411d8056 0x29e03f862b0d0e) (w 0x53e015811d02a2 0x22c401181b710e9 0x1642b3415191ee 0x70c475882b090a)) (q (w 0xadc4ee803501be 0x6a41ac82ff03d2 0x248c50f84f505ba 0xa140118051128a) (w 0x142403f83350d0e 0x1e8201ac6fb051e 0x27c443984650fd6 0xca4138415b80a2))))) (q (q (q (q (w 0x157c0fb8013001a 0x187c0ad89bf0386 0x1bec147867b0662 0x6a442882dd006a) (w 0xa1c0fb415f92fe 0x14044df879b0386 0x6a40af88bb10fe 0xd437d828f12fe)) (q (w 0x7cc0a7815107a6 0x42a01ac11d0056 0x121c26580550ffa 0x12bc30f8a0e80ab) (w 0x15442980c3032e 0xd442a88651c16 0xac2f2811d0a12 0x23e401c88c2806b))) (q (q (w 0x11408c879c8217 0x1fc01c891519ae 0x33606688ce808b 0x1162f28335008a) (w 0x47644087550fcd 0x3d320a7c07f0072 0x53c43781518eaa 0xec4674045808a)) (q (w 0x53e03f804f11be 0x57e42a803910cd 0x319403f814f008a 0x2454011811c808b) (w 0x57c03f81f30072 0xac6328035008a 0x19f40c1403580fe 0x1d543ed4045850a)))) (q (q (w 0x224447b804510ea 0x7dc0ed802e808b 0x75437d828509c2 0x164413d817a805f) (w 0x37c59785a70352 0x47c02c805d00c6 0xeba08ec2ad024a 0x3020b0c1230d9e)) (q (w 0xac022802f0c42 0x7743eb4045806a 0xec01780c310e2 0x114659812b027a) (w 0x11603f80350056 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(3,66527433515093),(4,2040033),(5,106115557154868),(6,14631420108),(7,16913186868),(8,140203169316985),(9,139103322218702),(10,2271887398270724949329562548338754),(11,76473450434700800018809047),(12,9798992004),(14,4169432588349610565637),(16,14646962521644095184916),(17,9335137992515239993397),(18,123709353812121),(20,37936842579973),(21,16107372597),(22,1134959888427548726),(23,1085494518219284663),(24,123703179010133),(26,450656117392201950040456339481),(27,15033204832),(28,17114521721),(29,968390476238168117),(34,4543792111377959212012368086605849),(36,15436669071),(37,139103321096256),(38,1013428127952977948),(39,17114497145),(40,123709285892160),(41,172882219891470141722498053266704754466869),(42,42041723984550449833513168401863188505),(43,9408924972111030304974),(45,262462633466142923903941705748),(48,508963937061052421),(52,10268852361),(53,2292174757820739180954049361215517),(54,14295679030),(55,10268844169),(56,139103321989303),(57,554640663615306896327951196176),(58,5608102962623609503764),(59,8121032732),(60,468429892758446116),(61,139103321989175),(63,983093),(64,64684283605358460048678937),(65,2150098844208105591415720416321556),(66,2576128492272010140842450311618589),(67,432392848865148956),(68,17614238560736589261707130940143378449),(69,572023679572500527),(70,138554572218473),(71,117108257235078),(72,38387564205343480058650671),(76,11601929379991342166493857930050459769698812878854),(77,15369175064),(78,15436791910),(79,1144053408674095230),(81,117101545332757),(82,553994985197125676),(83,8892344070555103313973),(84,139102650114101),(86,1253428),(88,14942245541958624911366),(90,6715263390865579778068),(91,1135030263614185497),(92,1035949974583173326),(96,138551351246901),(98,1744450652739608911237335333642246),(99,1085494516071661704),(101,76167012586151250739240985),(102,963839597006733376),(103,144293681786926463786706882932916894212114),(104,84122639949876),(105,65289853292825438789042240),(106,103364361756724),(107,76775091125354307491651609),(108,117108257234996),(109,136353669906519),(110,712732),(112,67707704783410064536281113),(119,138552895086646),(120,144296839413377551044330620662847837159448),(122,10268893321),(123,8892375604549863833773),(124,8560329682328992096343),(125,10268893316),(128,262463237560104336745761579014),(129,53327991832593),(131,1026938370905677910),(132,1144038008866938967),(133,1035897191648772182),(134,17281992401591228375501383194072227844),(135,8523364153084639125617),(137,123708011380760),(140,139104395731089),(141,83569729527832),(142,4888632698089731802474968353284116),(147,712789),(148,136354542321728),(150,122060220833945),(157,1876020),(158,1008922870535585845),(159,3763527634444456501268),(160,1116976278525354005),(161,5132046371832844109639264053174292),(162,8892344059559316684945),(163,53332622417937),(165,38387158345452509347618841),(166,12819292332),(167,1008922873219956789),(168,7858790393249016487961),(169,11601929382714764399424563860085863104632754372628),(171,19647332235247982129389591),(172,18777495539307656041419178430911684628),(173,2854839789054805698817132910392520593306230804),(174,139101106503744),(175,819724409534857270),(176,17281708400809615002633798908729425924),(178,2109625644049722230233499940569092),(179,130857454854327),(181,257522661627167861782427672585),(192,1139537163924217961),(193,9445872494655468658864),(194,1008889885857849365),(195,968379479846551606),(202,139104395731097),(203,5192923322692341409201353841360949),(207,1324114368627269638),(208,1153060607592603709),(210,712771),(215,2150185510287979467404467859922966),(216,1315079681447600132),(217,1315106069726666756),(218,11611185204),(221,572008833413980207),(222,88859885128368867582066694),(223,38387305919387506703573017),(224,14295433240),(227,12483674284),(228,1324087980348203014),(229,14295760960),(230,77379738971039950998003865),(231,12282355879),(232,16175128751),(234,15503646887),(236,9683574668355899441942485220078167212158760632326),(238,25994340384695371700576276),(239,2150190462954056241911740909166612),(242,139101174472756),(245,2150190459931704790379820694691844),(246,475401015198857005790552055833),(247,55313890842610679671480390),(248,9372085527150213128245),(250,96768164659336),(252,876631),(253,140754468479121),(254,3911164660520807800857),(255,127555161325704),(259,1806001728584532012),(260,122406174318798821029650438),(262,436895897461628957),(265,139101174472878),(267,139100905914420),(268,1148550411634352305),(271,1139543209829392544),(272,468429893160804397),(274,53332622827552),(276,5132046374855712088036689209368601),(277,76473081355648605233012791),(278,1026904283629002776),(280,544994935452770372),(281,9298203948879618973801),(285,572014334193311791),(287,30239925592079),(288,4095645615356193062959),(290,61026586763311),(292,508963938336120839),(293,1153060605781270673),(294,56823350899569048402034740),(295,1139534415212847257),(296,1035933475532513344),(297,9335079445721494503510),(298,27808467073957205939494936),(300,119989651124392437494104068),(302,140204712665241),(305,1139543209829392537),(308,1008924526782447670),(310,12953460911),(311,153824911881255355326298945702563202375684),(314,139104395731104),(315,12953460909),(316,106115154411686),(318,14647012062339038109700),(319,132506252222516),(320,14352044306644888641580),(321,12953460881),(322,16174817457),(323,16174686353),(325,125351036878872),(330,571990141984759834),(331,549493036313665555),(333,38387305779781415947444249),(341,103365100077108),(343,127008962560183),(344,14362116182),(350,495453140528382039),(361,32040297616812779986280454),(362,172881056634409857544816624294116884594717),(363,138552692973661),(365,123155503390753),(375,32038784983802034472189980),(376,117108257235081),(377,70126220505421030774784055),(378,972895731307782297),(391,10773348928149528936452),(392,38085074315869460290191404),(394,4685909879623900373021),(396,572019281593229374),(398,16913178724),(402,8486470664937018941593),(407,144297005566904261863026691315413971157058),(409,277318517883936931956115259401),(417,2150175606465101724096830399414301),(421,262471096758663081733174534164),(422,7896134314484615553175),(423,2555860939762476932879918140325954),(433,53332488495121),(434,2576145826152643252826559937437740),(435,1148557009375518910),(438,262474421894980842871523950596),(443,38387453479834795056046100),(445,2109620688359892092184251242618905),(447,11953940565911115702276),(459,127008022913177),(466,262463237633904823839481896966),(468,1035927977974374454),(470,109406776229896),(475,12913153249393488019533),(476,1567305453124837404),(477,15053020595190753755202),(479,277332120254960645426268094510),(480,139104865665144),(484,30238247649287),(489,116558433525781),(495,9445818456958840610969),(498,25995041347460474903633926),(499,8855401042261960499264),(502,14499438108649850052614),(505,4464575992126815543303),(510,69826572378191),(520,15638257893),(527,123314603042287727034376258),(539,9445818456958974992544),(540,633901772789241148368142901273),(543,860240859504279581),(544,572024226576769071),(549,6752080345311889596503),(553,56630687481875),(555,171520924371698959144977180292695021789202),(563,17047396478),(568,53332421566486),(569,1040450275608043655),(570,34156065568772145859969028),(571,16913187028),(572,139652339056725),(577,262463238002880242657853120534),(581,2150187976495581556580910224474151),(584,1139528367697559616),(588,1026943868463816800),(593,274854728797776962301364633666),(601,35738087759892),(610,2150163224646857231062073138683924),(624,1085495066498482312),(628,508963937866719277),(630,4685941425712012869679),(636,7822239204513948377142),(639,2072628),(656,88255274626574772458389508),(661,67626743799828),(670,1153054008711561376),(674,572013781216280623),(676,3800475183379724541977),(682,139104327958615),(685,8781695141198728454169),(687,8892375605649576943782),(689,262462633392364954807754260502),(693,2068969206398035638029838209662980),(694,9372063008604333727829),(698,262474118335225248024327528467),(702,139094664077367),(706,954863183070994486),(707,17614360195764928077464281604348329988),(708,32040113270980228684161049),(713,66527634972742),(716,1144053407936053374),(721,16107044951),(723,29139474259987),(725,1080982120351064196),(729,999887088206897294),(732,9298203975269038891113),(742,34088551882759),(753,1182078347344515516690720959719303668396343302),(757,16911859736),(763,21103644621062941758269228964055973894),(765,7969961814378463568008),(787,139103255052384),(788,1744948),(790,7896161326732369723446),(791,57180980633668),(798,572024230267854903),(802,4685972948162437439538),(816,16913473632),(820,8523364136589280223366),(821,139102583947292),(826,262469584900340221157644345391),(833,79169199546393),(836,3837386693622905561120),(838,262473816915472123455556984870),(842,869299193499615293),(844,1787965337157812228),(846,1751958533056086060),(848,1823994134176776196),(849,3318039),(850,1842008532686258180),(853,252569994295951702154945961988),(854,3350793),(855,468430991934283783),(858,8486529217774857560160),(860,3186967),(864,1139528367697166352),(875,382821912922955784),(876,3252517),(881,3252519),(884,1769972931565568044),(885,454916894382858265),(886,1783483730447679532),(887,130857387729079),(888,1819512527466643500),(889,1842030525603495980),(893,16175145191),(899,32038895677780574146494492),(902,139102582915137),(908,3318085),(915,14942340130748496445506),(916,1182071540700742911100902374766373612128714758),(918,14757823148216879308818),(921,141303419248704),(922,3318097),(923,123709420126272),(924,1315079681447600149),(925,126459139006569),(926,262473513872351470606270898180),(929,797199263834374241),(930,3318109),(934,572019281391788079),(935,3318111),(938,3911007016939516305433),(946,76473450434700800018743456),(948,140203236270263),(950,972895729965277332),(951,131951194325124),(955,270246217769164845),(956,1013427027099984005),(957,106115154362521),(959,10201235480),(960,118209782341785),(964,118478567708927282362368006),(977,1139528361589940310),(981,4686022500404802879535),(988,123709488275639),(993,508960089911697440),(994,139098422296663),(995,25388807397082652425232390),(996,1040432127760121943),(1000,138542827675701),(1007,25994340362177373765050388),(1012,17614380549984726189074495716402249772),(1016,1315106069726666773),(1019,138548733993092),(1033,14429905031),(1036,4362502177),(1039,139102583701558),(1040,7896161326732369788982),(1043,4686017986907825692697),(1051,69521425955105634350530710),(1053,534855082268683806469490794558),(1054,15034138720),(1055,103363288014900),(1056,688180),(1057,968358592548855860),(1058,292763115253374996),(1064,32989040254996),(1069,1026904286045216792),(1071,15033172055),(1077,292763116058705949),(1095,7969948290934727827509),(1097,3173222820734921252885),(1099,454899300049461268),(1101,1144039658134380649),(1103,1026920778719633462),(1104,15503646870),(1106,1026937271394050132),(1108,1135039062794510441),(1114,2150098845719558045365482201071620),(1125,4685936918815997894663),(1152,29139004497937),(1154,14363041878),(1156,382843356084346909),(1163,56631157776466),(1164,1013427576855535702),(1167,69825297276990),(1169,382838957366747161),(1171,30225580658762184805892100),(1172,391843406298685460),(1174,53327991848977),(1177,292763115857379348),(1178,34088551882774),(1180,4685909879624235933721),(1181,972895729965277320),(1186,138549270413376),(1187,1013428673683046536),(1188,495453140528439366),(1191,35738289020960),(1194,1040455223410811033),(1195,123615801299356177861386248),(1198,7969682573058013659200),(1200,468430991934496847),(1201,8194407948684185913638484961394717),(1202,106115690905654),(1208,1153061705292841113),(1209,53332018831392),(1211,15089819494548301324294),(1212,1992356458997280194564),(1215,30240126828564),(1218,2039860),(1221,262470492037476332793191841836),(1227,311992928795593608199726792726),(1228,508963937061052424),(1236,571992890495336480),(1237,123709488152729),(1238,69825498669118),(1239,14905541226988472623148),(1244,131400163115070),(1247,571992890495352870),(1249,2555860942180513008015369606545454),(1253,91812912341014),(1254,144296838723723621971026709771024144056324),(1255,32989040255012),(1256,572010484829143110),(1259,684600475916083224),(1261,468430989786751023),(1262,34088551882790),(1263,508962288934977606),(1264,3984965149814021595204),(1265,1002763471934474052089535889474),(1266,571992890495377446),(1269,62128917299232),(1272,1026926273861558336),(1285,55531511914516),(1292,1026920776303419446),(1293,391858252256043033),(1295,382836208453320729),(1305,15089819494550314680345),(1306,436895897662758932),(1310,454914145603788825),(1314,508960088569397265),(1316,105559626096665),(1325,572019281593335895),(1329,30240126844950),(1334,247727118711201797),(1337,382843355748802585),(1338,508960089911599133),(1341,17114259609),(1346,68010194893611054185111712),(1349,4058752127208035762198),(1351,819738700769837077),(1359,468429892288282644),(1363,8412580035474758303764),(1367,314470321470415540720478142508),(1368,468430992404308006),(1369,70126220505415531740192793),(1374,9445872500154771898583),(1378,972865490711134341),(1385,56631157776406),(1386,382838957366747165),(1392,56630687973398),(1401,4686017992406793510960),(1404,544992186539229222),(1415,53332622712849),(1416,138553766617157),(1417,138553766912105),(1421,2150098845719594947859730302967830),(1423,508963939007627272),(1426,382843355748802580),(1427,999917329071923353),(1429,4685972947612547407904),(1431,25994340335139282386731012),(1434,47832917008403),(1435,34088551653395),(1436,14429986999),(1438,572010485097168925),(1439,572010485097603104),(1441,4501460462632102674469),(1444,14942159953224739758086),(1449,69822679752751),(1456,69827176046639),(1459,33853944744784538091667500),(1471,468430992672219143),(1472,1349339381350536310497796526711815125044707332),(1474,468430992672809039),(1480,980486898419940586668159139869),(1486,8523702366),(1488,141295700803648),(1490,9408924972110560370878),(1492,468430992873545735),(1493,572024229395554336),(1498,2150173129678587115110931150110740),(1499,88255274473445787856699396),(1502,468429892288651341),(1505,62129185644621),(1507,14905446628856175190060),(1515,122408425186410819356295234),(1516,119688342092277903713206338),(1525,468427692862636064),(1528,17114603713),(1529,3837386691975785865248),(1532,463906499438460975),(1534,144296838723706290810476723457673614475268),(1535,4685909879624235933725),(1545,53332622385169),(1546,436900846606229533),(1547,6752255964253524303897),(1550,8486515702584237539465),(1551,15101255833),(1557,1035946675980648582),(1573,55531042127892),(1578,436878302859436054),(1586,67),(1592,1153061708514517214),(1595,292763116192899092),(1597,382841706145816605),(1603,571992890830938160),(1610,30238717452295),(1613,1148550411634647238),(1625,14227628085),(1627,9445746397715736690841),(1629,571992890495352854),(1630,571992890495377430),(1635,436884902144081949),(1641,118210252169369),(1644,7969961814377993674887),(1648,110016382124033657992216644),(1654,88859885128367218314625030),(1663,963853888912793621),(1666,1116976278525190177),(1668,391858251249369095),(1674,8855464099249048592480),(1678,436884902009765913),(1679,423386197420032007),(1681,97926828761958441661038596),(1682,69826370822199),(1683,1153027619291398205),(1685,29140346839060),(1686,544996034964398118),(1687,544992186538844167),(1688,436900846605934617),(1689,123314344747336099095494722),(1693,1144053402029727849),(1698,56630687506451),(1700,33539064520742),(1701,495453140528414807),(1711,35735805788177),(1715,83569393803297),(1719,131956697145449),(1721,1639370194458222636),(1725,508963937866604583),(1729,84023517582450822507331602),(1730,139103254118496),(1732,572017629976780822),(1737,138553901129833),(1740,262463237744553761983627837444),(1744,138548129570897),(1746,32038674285319895036256262),(1752,247607957346947703477347958790),(1755,1139534415614607388),(1758,119687567288493311217205314),(1762,391847256133115929),(1765,1787965337627672585),(1766,1157564208629153856),(1768,824241199543451680),(1773,454899300049502253),(1781,31435871731116694447521808),(1791,391851654649405465),(1797,9482765964655509372982),(1799,508967238012370989),(1801,454910295165779973),(1802,140200014823577),(1803,436884902143983641),(1804,15089914069593136472110),(1805,572013783833829438),(1806,12282282137),(1818,69825901322327),(1820,1143983578947231797),(1823,468427692728123400),(1826,418870503634346005),(1829,8194355953691415560143200380420102),(1835,468429893093924934),(1850,2150173131189781296628164591108116),(1855,207992062516618659903748325382),(1856,972865490711117847),(1860,1576329145255452749),(1861,9335137992517187502225),(1866,436884902144081945),(1870,10847153946333620658230),(1876,14905446628856040955950),(1883,1135033565236371561),(1886,88520954478620),(1889,88520953921552),(1894,4685941425714630418487),(1897,53331481591837),(1906,18777495598732707710884520402922766365),(1908,97926828761958442332684358),(1911,77380660763244850986803225),(1914,1026926276277772352),(1915,139103656943721),(1918,1144040757646008425),(1922,2150098845719558013830939430526982),(1931,79171347292193),(1932,972861642219094161),(1933,69825297080375),(1934,17614340000019892293845105676510470190),(1935,107),(1954,495453140528062471),(1957,140203907670241),(1958,1744924),(1960,468430990793498671)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2711031 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1640b68cff0249 0x233443784e1043e 0xac37d888702a2 0x87c437412b83aa) (w 0x30c08e816d02fe 0x274466812b027a 0xac02288bf110e 0x77443a4045806a)) (q (w 0x23dc3ed80710176 0xb740ad411d9122 0x1444f880c314e6 0x1f4c21c87d88257) (w 0x4ac60b861f0cf6 0xbc33d80130c3e 0xac37d81d50abe 0xac01787b90182))) (q (q (w 0x4ae01a8045023a 0x75409580810e6d 0x3c7c01a8045023a 0x173411b85e2806b) (w 0xc1c4f289a9166e 0x3bdc03f4045851e 0x215a040c07f1b26 0x386070811d8286)) (q (w 0x2f6424283d90759 0x146406f827d09aa 0x5f4217892d1826 0x46403987d700ca) (w 0x38405f80bb0f96 0x6fc3e6407398ca 0x1ce039884f10e2 0xac08e82db0089)))) (q (q (q (w 0x45c02240e198ca 0x1d5407087cb197a 0xd403f857700e6 0x2192022cc650056) (w 0x11602288dd0196 0x1140ea86210465 0xd4040807f0aca 0xec1584045920a)) (q (w 0x1fc2bb8045006e 0x16e44324037806a 0x18843128b12808b 0xb9c3ec407380fe) (w 0x1fc01189231dea 0x3bd460b87d88197 0x32c44f81d5005e 0x15dc3d1861f114a))) (q (q (w 0x17dc38340cb80fe 0x5540e384410592 0x118c23280f70c16 0x29b401481ab05ba) (w 0x1aac4918a1f0792 0x1fc65985770aca 0x2c4c0e880450186 0xdc03980cb1176)) (q (w 0x1594015807f0102 0x103464d4037806a 0x198c4608c7100ae 0x2332022cd3b0072) (w 0x11402bc9150072 0x1fc085807f0aee 0x11478f8036808b 0x219201ac02b006a))))) (q (q (q (q (w 0x11a404e814b01f2 0x2194051813e806f 0x1e6a022c46908ee 0xa143f281451202) (w 0x237402280c100e7 0x27437d87c5006e 0xde01a802b08d2 0x2742e786fb0ab5)) (q (w 0x59c432404588d2 0x1bec48a85cf008a 0x1f1401b8469013a 0x21ba01ac02b006a) (w 0xad201bc07f1232 0x21ba022c31105a6 0x1f9a040c8810072 0xe446f40c18072))) (q (q (w 0x6fc7a640cb917e 0x6fc3ea807f0076 0x24040fd878e81c3 0x23746e688710fae) (w 0x1f7a070c02b01c2 0x5cc18d818f0d2a 0x228c3f288650f36 0x28c14281030c42)) (q (w 0x19f4125878c8147 0xf4c46688210206 0x15c401580a30076 0x8c2051c07f006a) (w 0x25245f983a116ce 0x2e4207bc5710a52 0x6cc36d86d917ae 0x2cbc55785a701ee)))) (q (q (q (w 0x17403182eb05c6 0x3b4c59e81250fbe 0x1f3452480bb18aa 0xac2f280a310d2) (w 0x28e070807f006a 0x21c442b82850305 0x28c46e88bf1b9a 0x28e78f802b01c2)) (q (w 0x251445d8d271245 0x1ccc2848023014e 0xfc426240a7850a 0x65c25780130f96) (w 0x319402a80510186 0x1fc01a857100e2 0x219202ac02b0e66 0x29c02a807380e6))) (q (q (w 0x28c01b8f1f0056 0x1562658016806f 0x21fc025822900fd 0xd401580a3006e) (w 0x27c233814e806f 0x15c04080cd0072 0x1fc01585e5006e 0x10d41db8376806f)) (q (w 0xecc1d783870a96 0x1d3c0108dcb0052 0x77c3768bfd0e6a 0x2cdc11182df1d52) (w 0x25fc42889e518ca 0x15c414784ed060e 0x8603f8d5f1e3e 0x14a469686451c2d)))))) (q (q (q (q (q (w 0x1b6437b8bb704d6 0x1fc37686e91b4a 0x8ec1848e168147 0xa4c05080a2814f) (w 0x3c7c0418b2f05be 0x24cc08f80211abe 0x5fc092806300ba 0x319403f8571014e)) (q (w 0x34bc2908b7e8107 0x372c09080f30002 0x636c807f0ae2 0x2edc0de836d010d) (w 0x400180050526 0x1bb435186d90dc6 0xd43aa85710de2 0x21a000c07f006e))) (q (q (w 0x182c31a8b85176a 0x22c328864d0c12 0x20c01085710b8e 0x3c7c3aa802b0bca) (w 0x403f8037006a 0x179404180211e3e 0xd401b84b30056 0x1f9427a8e8a8003)) (q (w 0x1f4c23084af0d06 0xdc0158269009a 0xbfc15882a50c26 0x225c4998d2b067e) (w 0x3c7c3aa800105ca 0xd401b80830042 0x6632802b0bca 0x2fc49c8c951169)))) (q (q (q (w 0x15c4053817f015e 0x1c641bf400380fe 0x26bc71f81611702 0x347474a83330606) (w 0x5fc05780bf0186 0x3c7c0018571014e 0xfcc691400580fe 0x1c643508dcb071a)) (q (w 0x1416f8ea90dda 0x2bc05f80c31e3e 0x1fc2b880a702fe 0x153c1d18b2a800b) (w 0xfb437081c919da 0x8603f857100ba 0x184401081650245 0x253c68e821b0546))) (q (q (w 0x3c7c001800505ca 0x29c0bf80af017e 0x2ec3e7807f0ae2 0x173445a81568007) (w 0xa3c27683071976 0x15c404380af017e 0x2ec061807f1e3e 0xd401b80010006)) (q (w 0x2ec3e7802b0bca 0xe448340018002 0x3043ea4003918a 0x40018755000b) (w 0x229a010c07f006e 0x401088870072 0x5cc092400180fe 0x183c11e816b00b6))))) (q (q (q (q (w 0x27445588e1b0c26 0x164c413857109ba 0x21fa010c07f0712 0x217c028862100e6) (w 0x15c40038021006f 0x1ca2010c07f104e 0x232c15e8ad30b8a 0x164c6a2857109ba)) (q (w 0xdc03f8e350712 0x209c2b880070042 0x207c432402180fe 0x16e3aa80dc809b) (w 0x1fc1c485930042 0x14a436d830e8043 0x18c0b586a10c22 0x24a408f812501ce))) (q (q (w 0x17603f8d450ae2 0x3a44bf856310a1 0x259429e4063851e 0x20e0ae887e80e7) (w 0x17945d0806300e6 0x164c2b8800702e6 0x5b4010807f0712 0x3bbc06b406380ba)) (q (w 0x17945d0803710be 0xde03f8571000e 0x17602e817f00c5 0x164c02e805b006d) (w 0xde010807f0712 0x3d442288b8508ad 0x152450d8ad31516 0xe242b880e91b8a)))) (q (q (q (w 0x115a02dc07f1a8a 0x183c22883ff0482 0x15c45698ae11516 0x17603f8d450712) (w 0x39c08683ed0f11 0xdc05f805b00ba 0x1c1c485e50042 0x40d2807f0ae2)) (q (w 0x1c9a000c0350056 0x3b4c59e8bd7044a 0xd600081c08043 0xec3d880230f7d) (w 0x1ea401787a7006a 0xac00087b50f5e 0x404d402380fe 0x2144111897e805f))) (q (q (w 0x16e0008074806f 0x1bc202ec1790041 0x21ac02e860d16c2 0x31943cf8d6718ee) (w 0x401c87c10f6e 0x68429b406380fe 0x312c1b9860f164a 0x1ee43d6861f0f66)) (q (w 0x157c000867b0026 0xae01586fb03aa 0x12cc01580630f61 0x16c3d387bf0002) (w 0x216a015c0010f6a 0x1fc011802b005e 0x1eca015c0010f5e 0xac00088970136))))))) (q (q (q (q (q (q (w 0x2a43d840238046 0x1ea400087bf0226 0xf4a015c0010f5e 0x43df80230c42) (w 0xb943bb8c868047 0x408d8022805f 0x242430f822c8047 0xd43d6879f0002)) (q (w 0xae01580010f7e 0x15c401580070efd 0x6000807f0046 0x1e4e787f110a1) (w 0x8e468807111d5 0xa92015c56b13b9 0x49201ac29105c6 0x22fa01ec11f007a))) (q (q (w 0x144456405b8e6e 0xe404f88de80c7 0x2792039c05700b6 0x230203ac3070916) (w 0x243a043c8ed0072 0x2312045c8c90072 0xc4025409b83f2 0x202025c62700b6)) (q (w 0x38c104407380e6 0xf608f8125007a 0x41a04fc04f1179 0x1cec000807f072e) (w 0xd3445040a180fe 0x1bbc1578397081e 0x307c46140a38002 0x405080a311a6)))) (q (q (q (w 0x28e2bc807e8143 0x29e466870d00b5 0x16bc26a89b90bf9 0x4c0068017087a) (w 0x3bd455e830712aa 0x1234589824f0cf6 0x227c6b785650002 0x41c01c889b0142)) (q (w 0x1cec03f849900fe 0x307c000400d80fe 0x4c30f88dc8027 0x360068017814e) (w 0x2282050cabd0399 0x1a1c1ef40a981fa 0x31940628c76815f 0x17341478001022a))) (q (q (w 0x93c42740bb860e 0x4c05340bf90ca 0x32c05d87d68183 0x4469839710ae) (w 0x65446e40c380fe 0x30446c80c310e2 0x2060c001014e 0x233412981d51c3a)) (q (w 0x4c061c8c3107a 0x3161cb80008027 0x3194062805310ad 0x234c46a80c30182) (w 0x3403f80130196 0x336087800080a7 0x11341b287ab0fd1 0xd4625860b1786))))) (q (q (q (q (w 0x1fc63280c9006e 0x26643c7403586e6 0x206bc05900de 0xd43eb40e181fe) (w 0x31442b80cd115a 0x234c468805310e2 0x30c00980cb11aa 0x5c006807f0182)) (q (w 0x217c0128864801b 0x4e00686210002 0x11a400980a90c59 0x5e03f800d0002) (w 0x7e478e87d10ce9 0x1884632830711d6 0x2bc0004053801a 0x5c42f805310fe))) (q (q (w 0x4ca00bc00d0c42 0x5c486405381ea 0x7c423b40178c42 0x19040068469015f) (w 0x32da00bc0170183 0x35ec3a6841709aa 0x23ac0fc8f1d13ca 0x1a2c00983071152)) (q (w 0x1904632862b066a 0x124c03f86210bca 0x4e000800d10be 0x21fc3bc87f701a5) (w 0x217c2498621031a 0x5c0098001001a 0x3d2c08440138182 0x1fc006885f0026)))) (q (q (q (w 0x4c04f8621121a 0x1fc006885f0062 0x306234804c802f 0x40188025013d) (w 0x1f4442840c380fe 0x14c00040c58156 0x114420d872680a7 0x11c01f8d090762)) (q (w 0x11d4169874f1d12 0x6c1808305178e 0x37c07d893514c6 0x23ac6ed80530262) (w 0x240c1478c65031a 0x30c06080a3018a 0x27c3108493002e 0x442f80310026))) (q (q (w 0x1fa00bc07f001a 0x21fa00dc85f0212 0x188400b801b17e2 0x217c0188013013e) (w 0x4da009c07f001a 0x5e000813305e2 0x1894009401b81f6 0x4c02780ae8027)) (q (w 0x274006846900fe 0x6a009c00d08d2 0x2a442a401b8ef2 0x19a409a403f8002) (w 0x3c643c24047820a 0x3fc24084d5161e 0x1224239808f008e 0x15040098001007e)))))) (q (q (q (q (q (w 0x1f9a023c0c1007f 0x385415f87d1087e 0x754000862101fa 0x11e2a08013008e) (w 0x11c26e87c90099 0xfc2a0801308d2 0x5e476989e2807f 0xc040678471035e)) (q (w 0x3c742ba82b3178e 0x19d415182a50d1a 0x376c000811518ca 0x23ac3e88013051e) (w 0x150431089030c4a 0x12023c03f08b2 0x1cb45a1405385ce 0xa3c4f5826f014a))) (q (q (w 0x9c03f85770026 0x233c26a812c811f 0x22c1358367161e 0xa0410386f5011e) (w 0x331c11c82ff0602 0x15d4067817910d6 0x408a82a3054a 0x4c1478ddb00ae)) (q (w 0x150422c803f0006 0x1894043805300fe 0xa92001c07f008e 0x408a82a30f8e) (w 0x4c18a8f4c808f 0xe001803f0a82 0x974045810f119d 0x1fc0018081032a)))) (q (q (q (w 0xfe03f80570002 0x14e037828303fd 0x4bc0fa80df1395 0x15e000806f0506) (w 0x96404682491219 0x3b4c26a8dbd174a 0x15c3cd8177028e 0x9c055818b0646)) (q (w 0x319415182a50352 0x1504009828f0002 0x1d0a043c07f03f2 0xc8c0228353048a) (w 0x15e44cb80ed0316 0x1fc0fc8013051e 0xb74000887f122a 0x2e8410c8970808b))) (q (q (w 0xbac1718045121a 0x21fc48a8541010e 0x18840018f4d0002 0x3b4023403f807e) (w 0x1da443f4045851e 0xc310891510ca 0xc341d2403f807e 0x319402982f30352)) (q (w 0x2e741478d1f0002 0x11e2a0801309ba 0xff452d81ad0685 0x6ec475890d074a) (w 0x1e6c02384110df6 0xa3c68f8c65028e 0x4c26e8f1b173a 0xc0e58f4d0a82))))) (q (q (q (q (w 0x2192023c621007e 0x188426e80470f92 0xfe01f85410026 0x72a023c48905e9) (w 0xfc48240038006 0xe0008003008e 0x187c220852b1181 0x4f41f284b300ea)) (q (w 0xc1c01782f30b9a 0x11dc04d84910b32 0x4c284804f0df6 0xfe03f80030a82) (w 0x15e400e874d0055 0x31942aa84dd166a 0xae183807f0026 0x26425b80911315))) (q (q (w 0x9542bc842d0632 0x26b4015813d1192 0xbc65e89bf0b9a 0x11dc04d8599060e) (w 0x454632803f07ce 0x1424147804f0002 0x1fc00185410026 0xc2a080130076)) (q (w 0x11e445e402b80fe 0xbe001807f009e 0xac000819508ed 0x8ac2aa403f8006) (w 0x2b5425c82d480a7 0x2443358c65010a 0x4f44648579085a 0xfc23b809b00a6)))) (q (q (q (w 0x4c284802b005e 0xec03f80030a82 0x1fc00185410026 0x4054804c8057) (w 0x4c001803b0056 0x1a001c07f0a82 0x38644e783470436 0xd3c6de83bb0db2)) (q (w 0x3194216850f0846 0x135c26d828f17f2 0xcbc29481d8800f 0x37ac1d5836307b2) (w 0x45463284db000e 0xa3c5fc86af0002 0x108c4e140078712 0x11446f58961085a))) (q (q (w 0x1c48b82bd161e 0x364c04e887f17f2 0x408a8c651206 0x188414784590006) (w 0x3d44123400780fe 0x71411f89db048a 0x3a0415b402b851e 0x2732017c28f0002)) (q (w 0x6b418e403f83d6 0x273c013802f007e 0x1abc0c687d1054a 0x240c6c9887f018a) (w 0x1884147800318ca 0x4249801300fe 0x23da003c007107a 0x114c73f40138006)))))))) (q (q (q (q (q (q (q (w 0x1abc0008115008a 0x366201fc07f0ae2 0x2e840e3801d0592 0xd5c075826d04ee) (w 0x319416e899706a6 0x51a00ec335051e 0x36c43cd8e571b7a 0x9c05980570d32)) (q (w 0x273c01f80ab0352 0xa3c632801d054a 0x40c5802b0d5e 0x7648a83890646) (w 0xa0c5d08da109d1 0xcd416e835306ae 0x5dc7698ee88057 0x1a946d0879b0e36))) (q (q (w 0x9c0d680b300ae 0xac4e7803f0352 0xc8c00e80370156 0x245435783890316) (w 0x31940098d930136 0x1fc31084590006 0x6a009c001000e 0x4c41e81990926)) (q (w 0x1e4828001000e 0x188448a8a7b0001 0x6e012883c8027 0x1e00380130099) (w 0x20f4249818d005d 0x3141838e1b09ba 0x404e804d10fe 0x4e31080070006)))) (q (q (q (w 0x5a00ec4dd1d99 0x20f424987790fee 0x274026818b003a 0xc00080131b26) (w 0x4e03f8621000e 0x4c003844b0035 0x18846c9809d0002 0x3d32003c07f0006)) (q (w 0x1c48240138176 0x6e2b688bc800f 0x1342be85710039 0x6c03f8477013a) (w 0xc00380110c56 0x18ac00d401d80fe 0x1fc00180070022 0x962b8844a8037))) (q (q (w 0xc04e801b003a 0x9844d7402b80fe 0xb9c0ba83470682 0x3a7426a87651b6e) (w 0x109c20e87270dca 0x1bc1d886c1082e 0x26c1568c6500b2 0xac313818d1c6a)) (q (w 0x15c407e81ef0aaa 0xc04e81270712 0x124400d8001003a 0xbe003847700fe) (w 0x10c4bc81ab1b49 0x352c2a88ae10b8e 0x31dc30886130526 0x15c40008115108a))))) (q (q (q (q (w 0x19ac03f84b30712 0x634017812f0156 0x400e82ad01fa 0x26c001809d0036) (w 0x11dc01586270922 0x94031402b800e 0xac19a809d024e 0xc003801d0036)) (q (w 0x834335401b80fe 0x1c23b801b1156 0x54a00ec01b014e 0x32456a8d251c1e) (w 0x23243ea85bd085a 0x16c46288ab032a 0x151400084770922 0x230c00888cf051e))) (q (q (w 0x1fc00d801d0006 0x11dc0018181000e 0x1b02012c07f000e 0x96c14185f30866) (w 0x232410985bd06a6 0x98c18d818b039e 0x230c00888cf0ef6 0x423b849100b6)) (q (w 0x740018025009a 0x15c403f80070036 0xc03f801b1186 0x1cf45d486a0800f) (w 0xc0410d86f10b0e 0x5e466380b3068e 0x2fe44838c65000a 0x214401388f9051e)))) (q (q (q (w 0xe40408e39139e 0x1c234815f0006 0x307c065401180fe 0x1c23480010022) (w 0x11a4009401180fe 0x440e5806d000e 0x1fc01d80068023 0xee45da40138022)) (q (w 0x113c14b863504aa 0x384c72586a10e8a 0x1f4c44980f10a52 0xc1c05d84ed0b9a) (w 0x408a8c65051e 0x3c7c009800d0022 0x28200dc00708d2 0x20dc17f883b1c16))) (q (q (w 0x123407f818d09ea 0x400d886510ae 0x11a4009800d0006 0x2a1405c401b800e) (w 0x20dc17f8255095e 0x26ac07f818d09ea 0x21b44278871091a 0xc00081150036)) (q (w 0x1c23480130022 0x20463d80048027 0xe400988bd02be 0x1c234801100fe) (w 0x1f6c2b8807e800b 0x460028003062a 0x1fc00885710019 0xea4002800708d2)))))) (q (q (q (q (q (w 0x944002800300fe 0x3bf4002807f0006 0x1c01c8003000a 0x11c01d400580fe) (w 0x1fc0008005000e 0x1f5c12787e48023 0x417a80068027 0x1242d980688037)) (q (w 0x1db407f84f5128e 0x1c00188dd1356 0x249a00ec0010316 0xd404b83751e8a) (w 0x23643b780d70b7a 0x3840ca893b158a 0xa9c00e824f11aa 0x223c56a80c905d6))) (q (q (w 0x4c0c5801b00c6 0xa3c000833518ca 0x4e0038469001a 0x1846b9826715e5) (w 0x1bdc0d9802908ca 0x1bcc37486d90ec2 0x32401a82230dda 0x34943eb810115aa)) (q (w 0x65446c85bd1e8a 0x122446e88d5027a 0x46328013091a 0x3414784ed066a) (w 0x15c403f800708d2 0x1c234807f001a 0x1c234801100e6 0x36002833500fe)))) (q (q (q (w 0x3400880bf10ad 0x1c0008005066a 0xc940b18b26800b 0xc01d8489002e) (w 0x4002810500fe 0xc60e400d800e 0x1c0008005020a 0x17ec0b68dd08023)) (q (w 0x1c0008005020a 0x4c66c8c2a8027 0xc43887d705ce 0x1c0008005020a) (w 0xb9c0094003801a 0x442fd895d1d7a 0x400281050006 0x3612001c00d000e))) (q (q (w 0x32459288dd06e6 0x21c43eb88ad05ce 0x34001848d0912 0x12000c0070002) (w 0x600380011672 0x431440038276 0x1e00084fe800b 0x9fa006c0011309)) (q (w 0xa6c3eb40118002 0x359c035879e8027 0x29d43f140178f6e 0x7600085ea8037) (w 0x9aa012c0010159 0x255c0cf805f0b7a 0x34cc37186990dfa 0x35245d58bd917ae))))) (q (q (q (q (w 0xbbc1688f1b1a4a 0xa6000821d096e 0x2c420f86fd04d5 0x137c1a5808912ee) (w 0x39401485150a32 0x2cdc2c48b53043a 0x26a459f84830682 0xa60bf83071e3e)) (q (w 0xaaa015c7c31dc9 0x4068402f8002 0xde00081b0806b 0x20fa01cc00103c9) (w 0x410b403b8002 0x10e000824c807f 0xbba022c0011081 0x442140478002))) (q (q (w 0x3e000800e8093 0x2062029c00101b1 0x40da40578002 0x186000837a80b7) (w 0x1ce2034c00101a9 0x4005406b8002 0x6000828a8017 0x1b631a849f0c9d)) (q (w 0x1ce632829b0fc9 0x6203ac6611221 0x1c432407f806a 0x1744b18cc68103) (w 0xc1c3cf8d6700bb 0xc1c0bc805c810b 0x9ac02f812480bb 0x39413e86f51e0a)))) (q (q (q (w 0xb8458d86ed0d3a 0xd045a98f1f043a 0x349202fc3071352 0x1f62023c047077e) (w 0x11a043c00300ba 0x25cc5f58b53002a 0x26b41a28341129e 0x561b9805d060e)) (q (w 0x282c625850d123d 0x3c5c037812f0156 0xc1c043801502da 0x1146328f1f01fe) (w 0x5678f8c65010a 0x1d7c50c8ce108bd 0x146426f8bbd0e4e 0x1f2c0bc8b3d182a))) (q (q (w 0x116400a88590b0a 0xc0228c651e3e 0x5402e8076802b 0x5444f8c651e3e) (w 0x128c31e40158006 0x3914625860b123e 0x11e18384bd00da 0x1ac6c186b90da9)) (q (w 0x1e4309844f044e 0xdcc22f846513c2 0x1ac02387d680d7 0x23544688577008f) (w 0x5442b8003060e 0x3b0a00ac04518ca 0x2a7a015c16d0056 0x1ab40558067003e))))))) (q (q (q (q (q (q (w 0x2c7c699812f0082 0xdcc03589df00de 0x10b402e87d90efa 0x179407f802b1ade) (w 0x26b452283191e3e 0x546328003060e 0xc1c4d68017008a 0x116427c8045002a)) (q (w 0x11a00bc045002a 0x179468a88d11e3e 0x5c42b8003060e 0x5600a804518ca) (w 0xa442c81fd0f95 0x5e0018f1f18ca 0x319400b801310ad 0x4e02280151e3e))) (q (q (w 0x4bc03e803300fd 0x6240378093012a 0xd8c20b8799050e 0x3fc3f184b90a32) (w 0x5e43f140158f7a 0x11400d890b002a 0x28d200ac01311b6 0xd145a9898b06f2)) (q (w 0x137c5ff82e105d2 0x26b43f181411a62 0xc1c00a811502fe 0x218c47f88e911b6) (w 0xc63280450026 0x840a482948027 0x8d436a86db0d3a 0x89c16e803f006e)))) (q (q (q (w 0x27840218a0b004e 0x3bd44f8801d00f2 0x1f3425c887710e6 0x213c632800310e2) (w 0x7b4022801310fa 0x4c427887710e2 0x72009c04518ca 0x16c0e34015800e)) (q (w 0xd4024802f05b2 0x7200bc0690032 0xd2a00bc017007e 0x2ac28a851909be) (w 0x1c16e802f05ae 0xbfc0a6834100b6 0x116400a81110586 0x4c02b80451e3e))) (q (q (w 0x334c40980168033 0x18200bc7b10f02 0x1ad44698af90742 0x37c16281c303aa) (w 0x1f5c0c2811f024a 0x45444588d100ae 0x4c00c80170006 0x1c43f4013808a)) (q (w 0x2442009c013002f 0x4e0098019800e 0x22fc00a81fd0fa9 0x11400988c1118a) (w 0x16c0fa40138006 0x275c021401b84ee 0x216c1b9801d0072 0x4c02280250002))))) (q (q (q (q (w 0xab405b40018006 0x60228001000e 0x4c000800701dd 0x1c007800711ba) (w 0x1437588b88003 0x943de88db11d2 0x3400180010fc6 0x4e003890c8003)) (q (w 0x42348007001d 0x760b8805e8003 0x7e001800711d5 0x63409980f50271) (w 0x8602980010926 0x54632801d0fc9 0x1843f2401d800e 0xc451802d1622))) (q (q (w 0x9e03087ca804b 0x428480070049 0xa600f8015003a 0x219411981d51d6d) (w 0xa400380030aca 0x13d402a401d803a 0x18c2438437128a 0xa600087330a12)) (q (w 0x1d843c3816f1465 0x12bc25e8ce11d16 0x1f3405e8a3d154e 0x13d41b98c6510fe) (w 0x401480110006 0x15dc00f801d002a 0x440414029803e 0x2d2008c01d0002)))) (q (q (q (w 0x9d4547816d0336 0x1b5a015c11510ca 0x5143f2879b00ca 0x5c142802b00e2) (w 0x44014801d0002 0x1c4664011802a 0x96c06340118022 0x15c091834500b2)) (q (w 0xb0417f82c501be 0x44009401d83aa 0x4e00380748023 0x4600880010a12) (w 0x112014c0090001 0x44015c0010062 0x36c01087bc805b 0x2aca010c02d0022))) (q (q (w 0x37fc2a5809d0df6 0x3a41838d890576 0x9aa016c469009a 0x1bc437b8b49007a) (w 0xd1c18182210dd2 0xbe00f80110682 0xbc782816b0249 0x1a241f98529055a)) (q (w 0x7c008856900ae 0xb400e809d01ba 0x4423481f9034a 0x1424025800e803b) (w 0x44000801d08d2 0xf0403a400f8042 0x7623480010a12 0x40048011001e)))))) (q (q (q (q (w 0x3c2d18010801f 0x216414d87d8801f 0x460018c6511c6 0x3c7c00380730029) (w 0x214c50c8026803f 0x15cc00f88650c42 0x319400a800f0022 0x97c0ac40118006)) (q (w 0x341445c80bd1352 0x45400780050fc6 0x5443188ff18ca 0x22a401240118022) (w 0x4284800711d6 0xab400a800f0bca 0x142400980110006 0x2162008c0290002))) (q (q (w 0x23ac439802300f6 0x39d2009c0030a12 0x14dc2cf83650c5e 0x12d425e8c4b0c1e) (w 0x1f3400fca3d017a 0x15cc00a808313e2 0x31940088013001e 0xc00085091e3e)) (q (w 0x2c4400f87e48043 0x8403d800500a2 0x15cc78f8c65002a 0x14240088013001e) (w 0x4a404080030002 0x6a001c0010022 0x5c00582790076 0x3c2f282c50b56)))) (q (q (w 0x3c2de8d2c8017 0x61c03888f6801f 0x2c0e181d5001e 0x4c0948003055a) (w 0x2400880010e6e 0x7401580018002 0x2452000c0290002 0x4002804f000e)) (w 0xd0032 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h20 h28 h36 h44 h58 h59 h62 h64 h78 h79 h92 h100 h122 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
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
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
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
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2711031 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4004,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1044 21),(R u37 Z1973 37),Z2908⟩,⟨⟨(R u79 Z335 79),Z4078,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1224,(R (R Z2219 u105 105) u123 123),Z3307⟩,⟨⟨Z546,Z4157,Z546,Z546⟩,Z1554,(R u79 Z2424 79),Z3555⟩,⟨Z797,(R Z1760 u100 100),Z2680,(R Z3900 u20 20)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4026 u20 20),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1080 21),Z2020,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R u1 Z421 1),Z4098,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1305,(R u37 Z2281 37),Z3325⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1588,Z2484,Z3645⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1822 36),(R Z2774 u62 62),Z3921⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4043,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1142 21),Z2053,Z3211⟩,⟨⟨Z474,Z4125,Z474,Z474⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),(R Z2354 u62 62),Z3428⟩,⟨(R (R Z644 u5 5) u15 15),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2594,Z3745⟩,⟨Z934,(R u101 Z1891 101),Z2814,Z3939⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4061,(R u36 Z154 36),(R u36 Z154 36)⟩,Z1196,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3291⟩,⟨⟨Z515,Z4141,Z515,Z515⟩,Z1503,Z2394,Z3500⟩,⟨(R u79 Z756 79),(R u37 (R u1 Z1666 1) 37),(R (R Z2644 u113 113) u123 123),Z3817⟩,⟨Z985,(R Z1931 u166 166),Z2856,(R Z3957 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4012,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1060 85),(R u101 Z1986 101),(R u57 Z2923 57)⟩,⟨⟨Z372,Z4084,Z372,Z372⟩,Z1228,Z2253,Z3311⟩,⟨⟨(R u79 Z551 79),Z4161,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1562,Z2435,Z3603⟩,⟨(R u79 Z808 79),(R u36 Z1773 36),(R Z2697 u100 100),Z3905⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4030 u20 20),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1085 21),Z2025,(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4102,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u37 Z2291 37),Z3351⟩,⟨Z598,(R u79 Z1595 79),(R u57 Z2490 57),Z3663⟩,⟨Z883,(R u36 Z1834 36),Z2790,Z3925⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4047,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1156 85),(R Z2060 u100 100),Z3231⟩,⟨⟨Z478,Z4129,Z478,Z478⟩,Z1447,Z2366,Z3446⟩,⟨Z672,Z1634,Z2610,Z3752⟩,⟨(R Z957 u20 20),(R u101 Z1896 101),Z2829,(R Z3944 u78 78)⟩⟩,⟨⟨⟨Z175,Z4065,Z175,Z175⟩,(R Z1204 u20 20),Z2170,Z3295⟩,⟨⟨Z522,Z4145,Z522,Z522⟩,Z1514,(R Z2408 u15 15),Z3517⟩,⟨(R u79 Z775 79),(R u101 (R u65 Z1692 65) 101),Z2649,Z3823⟩,⟨Z1019,(R u101 Z1935 101),Z2863,(R Z3982 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4017 u20 20),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1068 85),(R u101 Z1997 101),(R u57 Z2927 57)⟩,⟨⟨Z400,Z4089,Z400,Z400⟩,(R u57 Z1242 57),Z2261,Z3316⟩,⟨⟨(R u79 Z557 79),(R Z4165 u62 62),(R u79 Z557 79),(R u79 Z557 79)⟩,(R Z1577 u15 15),Z2450,Z3610⟩,⟨(R u79 Z812 79),Z1785,(R u37 (R u21 Z2716 21) 37),Z3910⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4034,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1111 85),(R u36 Z2030 36),(R u122 Z3092 122)⟩,⟨⟨Z463,Z4117,Z463,Z463⟩,Z1355,Z2330,Z3375⟩,⟨Z613,(R u79 Z1599 79),Z2551,Z3670⟩,⟨(R Z904 u20 20),(R (R (R u36 Z1843 36) u44 44) u164 164),Z2794,Z3931⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4052,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1167 85),(R u57 Z2076 57),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨⟨Z488,Z4133,Z488,Z488⟩,(R u21 Z1456 21),(R Z2377 u78 78),Z3471⟩,⟨Z684,Z1652,(R (R Z2618 u59 59) u179 179),Z3756⟩,⟨Z969,Z1905,Z2838,(R Z3948 u78 78)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4070,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1215,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3299⟩,⟨⟨(R Z534 u15 15),Z4149,(R Z534 u15 15),(R Z534 u15 15)⟩,Z1527,Z2413,Z3524⟩,⟨Z789,(R u36 Z1724 36),(R u36 Z2655 36),Z3866⟩,⟨Z1028,Z1958,(R (R Z2881 u64 64) u184 184),Z3988⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4021 u20 20),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1076,(R u36 Z2016 36),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨(R u1 Z408 1),Z4093,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1256,(R Z2273 u100 100),Z3321⟩,⟨Z567,Z1584,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3639⟩,⟨Z822,(R Z1813 u100 100),(R u101 (R u85 Z2742 85) 101),Z3915⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4039,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1131 21),Z2046,(R u57 Z3124 57)⟩,⟨⟨Z470,Z4121,Z470,Z470⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2342,Z3422⟩,⟨(R Z617 u92 92),Z1609,(R (R Z2563 u58 58) u178 178),Z3701⟩,⟨Z922,(R u37 Z1879 37),Z2804,Z3935⟩⟩,⟨⟨⟨Z141,Z4057,Z141,Z141⟩,(R u85 Z1171 85),Z2117,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z501,Z4137,Z501,Z501⟩,(R u85 Z1487 85),Z2385,Z3491⟩,⟨(R Z692 u142 142),Z1656,Z2639,Z3774⟩,⟨Z980,(R u37 Z1910 37),Z2849,(R Z3953 u78 78)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),Z4074,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1220,Z2205,Z3303⟩,⟨⟨Z542,Z4153,Z542,Z542⟩,Z1539,(R u79 Z2417 79),Z3547⟩,⟨Z793,Z1729,(R u36 Z2664 36),Z3872⟩,⟨Z1038,(R u37 Z1969 37),Z2901,Z3996⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4007,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1046 21),(R u37 Z1974 37),Z2909⟩,⟨⟨(R Z349 u69 69),Z4081,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1225,(R (R Z2220 u105 105) u123 123),Z3308⟩,⟨⟨Z547,(R Z4158 u62 62),Z547,Z547⟩,Z1557,Z2425,Z3560⟩,⟨(R Z799 u15 15),Z1765,Z2682,Z3901⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4027 u20 20),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1081 21),(R u36 Z2022 36),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R Z429 u137 137),(R Z4099 u62 62),(R Z429 u137 137),(R Z429 u137 137)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u37 Z2284 37),Z3326⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u79 Z1589 79),Z2485,Z3649⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1825 36),(R Z2775 u62 62),(R Z3922 u20 20)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4044,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1143 21),Z2057,Z3225⟩,⟨⟨Z475,Z4126,Z475,Z475⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2356,Z3430⟩,⟨(R u79 Z657 79),(R (R Z1630 u64 64) u160 160),Z2601,Z3746⟩,⟨Z936,(R u101 Z1892 101),Z2815,(R Z3941 u78 78)⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4062,(R u36 Z156 36),(R u36 Z156 36)⟩,Z1197,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3292⟩,⟨⟨Z516,Z4142,Z516,Z516⟩,Z1506,Z2399,Z3501⟩,⟨(R u79 Z760 79),(R u37 (R u1 Z1672 1) 37),(R (R Z2646 u113 113) u123 123),Z3820⟩,⟨Z988,(R u101 Z1932 101),Z2858,(R Z3958 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4013 u62 62),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1061 85),(R u101 Z1987 101),(R u57 Z2924 57)⟩,⟨⟨(R Z376 u136 136),Z4085,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1230,Z2255,Z3312⟩,⟨⟨Z554,Z4162,Z554,Z554⟩,Z1566,Z2437,Z3604⟩,⟨(R u79 Z809 79),(R u36 Z1774 36),(R Z2699 u100 100),Z3907⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4031 u20 20),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1103 85),Z2026,Z3052⟩,⟨⟨Z459,Z4114,Z459,Z459⟩,(R (R Z1335 u89 89) u92 92),(R u101 Z2304 101),Z3352⟩,⟨Z604,(R u79 Z1596 79),Z2511,Z3665⟩,⟨Z900,(R (R (R u36 Z1839 36) u44 44) u164 164),Z2791,Z3927⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4048 u62 62),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1157 85),(R u57 Z2067 57),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨⟨Z479,Z4130,Z479,Z479⟩,(R u21 Z1449 21),Z2367,Z3449⟩,⟨Z674,Z1641,Z2613,Z3753⟩,⟨(R Z959 u20 20),(R u101 Z1898 101),Z2830,(R Z3945 u78 78)⟩⟩,⟨⟨⟨Z179,Z4066,Z179,Z179⟩,(R Z1205 u20 20),Z2183,Z3296⟩,⟨⟨Z528,(R Z4146 u62 62),Z528,Z528⟩,Z1517,Z2409,Z3519⟩,⟨(R u79 Z776 79),(R u101 (R u65 Z1698 65) 101),(R u36 Z2650 36),Z3824⟩,⟨Z1021,(R u101 Z1937 101),Z2869,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4018 u20 20),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1069 85),(R u101 Z1998 101),(R u57 Z2928 57)⟩,⟨⟨Z404,Z4090,Z404,Z404⟩,(R u57 Z1245 57),Z2262,Z3317⟩,⟨⟨Z558,Z4166,Z558,Z558⟩,Z1580,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3613⟩,⟨(R u79 Z813 79),Z1791,(R u37 (R u21 Z2719 21) 37),Z3911⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4035,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1128,Z2031,(R (R Z3103 u92 92) u123 123)⟩,⟨⟨Z465,Z4118,Z465,Z465⟩,Z1358,Z2333,Z3385⟩,⟨(R Z614 u92 92),Z1601,Z2557,Z3690⟩,⟨(R Z906 u20 20),(R (R (R u36 Z1844 36) u44 44) u164 164),Z2795,Z3932⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4054,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1168 85),(R u57 Z2080 57),Z3245⟩,⟨⟨Z489,Z4134,Z489,Z489⟩,(R u21 Z1461 21),(R Z2379 u78 78),Z3475⟩,⟨Z685,(R Z1653 u92 92),(R (R Z2619 u59 59) u179 179),Z3757⟩,⟨Z970,(R u37 Z1906 37),Z2839,(R Z3950 u78 78)⟩⟩,⟨⟨⟨(R Z268 u5 5),Z4071,(R Z268 u5 5),(R Z268 u5 5)⟩,Z1216,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3300⟩,⟨⟨(R Z538 u15 15),Z4150,(R Z538 u15 15),(R Z538 u15 15)⟩,Z1530,Z2414,Z3525⟩,⟨Z790,(R u36 Z1726 36),Z2658,Z3868⟩,⟨Z1034,(R u37 Z1959 37),(R (R Z2884 u64 64) u184 184),Z3991⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4023 u20 20),Z35,Z35⟩,(R u21 Z1077 21),(R u36 Z2017 36),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨(R u1 Z411 1),Z4094,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1288,(R Z2275 u100 100),Z3322⟩,⟨Z570,(R u79 Z1585 79),Z2472,Z3641⟩,⟨Z823,(R Z1814 u100 100),Z2753,(R Z3916 u62 62)⟩⟩,⟨⟨⟨Z88,Z4040,Z88,Z88⟩,(R u21 Z1133 21),Z2047,(R Z3129 u62 62)⟩,⟨⟨Z471,(R Z4122 u62 62),Z471,Z471⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2344,Z3424⟩,⟨Z618,Z1614,(R (R Z2565 u58 58) u178 178),Z3703⟩,⟨Z923,(R u37 (R Z1888 u5 5) 37),Z2806,Z3936⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4058,(R u36 Z148 36),(R u36 Z148 36)⟩,Z1182,Z2122,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z509,Z4138,Z509,Z509⟩,(R (R Z1496 u89 89) u125 125),Z2387,Z3495⟩,⟨(R Z695 u142 142),(R Z1657 u92 92),(R (R Z2641 u113 113) u123 123),Z3810⟩,⟨Z982,(R u37 Z1911 37),Z2850,(R Z3954 u78 78)⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u15 15),Z4075,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1221,Z2214,Z3304⟩,⟨⟨(R u79 Z543 79),Z4154,(R u79 Z543 79),(R u79 Z543 79)⟩,Z1541,(R u79 Z2418 79),Z3548⟩,⟨Z794,Z1730,Z2674,Z3895⟩,⟨(R Z1039 u92 92),(R u37 Z1970 37),Z2903,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4008,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1050 21),(R Z1983 u167 167),Z2910⟩,⟨⟨Z353,Z4082,Z353,Z353⟩,Z1226,(R (R Z2222 u105 105) u123 123),Z3309⟩,⟨⟨Z548,(R Z4159 u62 62),Z548,Z548⟩,Z1558,(R u79 Z2426 79),Z3598⟩,⟨(R Z800 u15 15),(R u36 Z1770 36),Z2686,Z3902⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4028 u20 20),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u21 Z1082 21),(R u36 Z2023 36),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨(R u65 Z434 65),(R Z4100 u62 62),(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u37 Z2287 37),Z3327⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u79 Z1591 79),Z2486,Z3651⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1828 36),(R Z2777 u62 62),Z3923⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4045,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1144 21),(R Z2058 u100 100),Z3226⟩,⟨⟨Z476,Z4127,Z476,Z476⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2358,Z3443⟩,⟨(R u79 Z660 79),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2604,Z3747⟩,⟨Z954,(R u101 Z1894 101),Z2823,(R Z3942 u78 78)⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4063 u62 62),(R u36 Z159 36),(R u36 Z159 36)⟩,Z1202,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3293⟩,⟨⟨Z520,Z4143,Z520,Z520⟩,Z1511,(R Z2404 u15 15),Z3505⟩,⟨(R u79 Z772 79),(R u37 (R u1 Z1677 1) 37),Z2647,Z3821⟩,⟨Z1016,(R u101 Z1933 101),Z2859,(R (R Z3959 u62 62) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4014 u62 62),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1064 85),(R u101 Z1995 101),(R u57 Z2925 57)⟩,⟨⟨(R Z377 u136 136),Z4086,(R Z377 u136 136),(R Z377 u136 136)⟩,Z1231,Z2256,Z3313⟩,⟨⟨(R u79 Z555 79),(R Z4163 u62 62),(R u79 Z555 79),(R u79 Z555 79)⟩,Z1571,Z2439,Z3608⟩,⟨(R u79 Z810 79),(R u36 Z1775 36),Z2700,Z3908⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4032 u20 20) u62 62),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1106 85),(R u36 Z2028 36),(R u122 Z3089 122)⟩,⟨⟨Z460,Z4115,Z460,Z460⟩,Z1341,(R (R Z2325 u105 105) u125 125),Z3359⟩,⟨Z606,Z1597,Z2541,Z3666⟩,⟨Z901,(R (R (R u36 Z1840 36) u44 44) u164 164),Z2792,Z3929⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4049,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1159 85),(R u57 Z2070 57),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨⟨Z480,(R Z4131 u62 62),Z480,Z480⟩,(R u21 Z1452 21),Z2369,Z3469⟩,⟨Z681,Z1646,(R (R Z2615 u59 59) u179 179),Z3754⟩,⟨(R Z960 u20 20),(R u101 Z1901 101),Z2832,(R Z3946 u78 78)⟩⟩,⟨⟨⟨Z181,Z4068,Z181,Z181⟩,Z1213,Z2188,Z3297⟩,⟨⟨Z532,Z4147,Z532,Z532⟩,(R Z1524 u62 62),Z2411,Z3521⟩,⟨Z777,Z1712,Z2652,Z3825⟩,⟨Z1022,(R u101 Z1938 101),Z2875,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4019 u20 20),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1073 85),(R u101 Z2000 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z405,Z4091,Z405,Z405⟩,(R u57 Z1248 57),Z2268,Z3318⟩,⟨⟨Z565,(R Z4167 u62 62),Z565,Z565⟩,(R u79 Z1582 79),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3632⟩,⟨Z820,Z1808,(R u37 (R u21 Z2720 21) 37),Z3913⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4036,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1129,Z2035,(R u57 Z3117 57)⟩,⟨⟨Z466,Z4119,Z466,Z466⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2336,Z3386⟩,⟨(R Z615 u92 92),Z1606,Z2560,Z3694⟩,⟨Z920,(R u37 Z1873 37),Z2797,Z3933⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4055,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1169 85),(R u57 Z2083 57),Z3246⟩,⟨⟨Z499,Z4135,Z499,Z499⟩,(R u21 Z1462 21),Z2382,Z3488⟩,⟨Z687,(R Z1654 u92 92),Z2626,Z3765⟩,⟨Z971,(R u37 Z1907 37),Z2840,(R Z3951 u78 78)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4072,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1217,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3301⟩,⟨⟨(R u79 Z539 79),Z4151,(R u79 Z539 79),(R u79 Z539 79)⟩,Z1533,(R u79 Z2415 79),Z3545⟩,⟨Z791,(R u36 Z1727 36),(R u36 Z2659 36),Z3870⟩,⟨(R Z1036 u92 92),(R u37 Z1960 37),(R (R Z2885 u64 64) u184 184),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4024 u20 20),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1078 21),(R u36 Z2018 36),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨(R u1 Z415 1),Z4095,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1294,Z2276,Z3323⟩,⟨Z576,Z1586,Z2482,Z3642⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1819 36),Z2765,Z3917⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4041,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1140 21),Z2051,(R u122 Z3197 122)⟩,⟨⟨Z472,Z4123,Z472,Z472⟩,Z1384,Z2347,Z3425⟩,⟨(R (R Z640 u5 5) u15 15),Z1620,(R (R Z2567 u58 58) u178 178),Z3706⟩,⟨Z924,(R u101 Z1889 101),Z2811,Z3937⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4059,(R u36 Z150 36),(R u36 Z150 36)⟩,Z1190,Z2135,(R Z3261 u125 125)⟩,⟨⟨(R Z510 u78 78),(R Z4139 u62 62),(R Z510 u78 78),(R Z510 u78 78)⟩,Z1500,Z2388,Z3496⟩,⟨(R u79 Z751 79),(R Z1658 u92 92),(R (R Z2642 u113 113) u123 123),Z3813⟩,⟨Z983,(R u37 Z1913 37),Z2851,(R Z3955 u78 78)⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4076,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1222,(R (R Z2217 u105 105) u123 123),Z3305⟩,⟨⟨(R u79 Z544 79),Z4155,(R u79 Z544 79),(R u79 Z544 79)⟩,Z1544,Z2420,Z3550⟩,⟨Z795,Z1732,Z2677,(R Z3896 u78 78)⟩,⟨(R Z1040 u92 92),(R u37 Z1971 37),Z2906,Z4000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4010,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1985 101),Z2911⟩,⟨⟨Z370,Z4083,Z370,Z370⟩,Z1227,Z2250,Z3310⟩,⟨⟨(R u79 Z550 79),Z4160,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1560,(R u79 Z2427 79),Z3602⟩,⟨(R Z801 u15 15),(R u36 Z1771 36),Z2691,Z3903⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4029 u20 20),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1083 21),(R u36 Z2024 36),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨(R u65 Z437 65),Z4101,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2290 37),Z3328⟩,⟨Z593,Z1592,Z2487,Z3661⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z1831 36),(R Z2778 u62 62),Z3924⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4046,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1154 u151 151),(R Z2059 u100 100),Z3227⟩,⟨⟨Z477,Z4128,Z477,Z477⟩,(R (R Z1393 u89 89) u123 123),Z2361,Z3445⟩,⟨(R (R Z669 u69 69) u78 78),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2607,Z3749⟩,⟨Z956,(R u101 Z1895 101),Z2824,(R (R Z3943 u20 20) u78 78)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4064,(R Z162 u20 20),(R Z162 u20 20)⟩,(R Z1203 u20 20),(R Z2165 u105 105),Z3294⟩,⟨⟨Z521,Z4144,Z521,Z521⟩,Z1512,(R Z2406 u15 15),Z3506⟩,⟨(R u79 Z773 79),(R u37 (R u1 Z1678 1) 37),Z2648,Z3822⟩,⟨Z1018,(R u101 Z1934 101),Z2862,(R Z3960 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4016,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1065 85),(R u101 Z1996 101),(R u57 Z2926 57)⟩,⟨⟨Z385,Z4088,Z385,Z385⟩,(R u57 Z1239 57),Z2259,Z3315⟩,⟨⟨(R u79 Z556 79),Z4164,(R u79 Z556 79),(R u79 Z556 79)⟩,(R Z1574 u15 15),Z2444,Z3609⟩,⟨(R u79 Z811 79),Z1782,(R u37 (R u21 Z2710 21) 37),Z3909⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4033 u20 20),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1109 85),(R u36 Z2029 36),(R u122 Z3090 122)⟩,⟨⟨Z462,Z4116,Z462,Z462⟩,Z1352,Z2329,Z3372⟩,⟨(R Z612 u92 92),(R u79 Z1598 79),Z2547,Z3668⟩,⟨Z903,(R (R (R u36 Z1842 36) u44 44) u164 164),Z2793,Z3930⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4050,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1166 85),(R u57 Z2074 57),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨⟨Z481,Z4132,Z481,Z481⟩,(R u21 Z1455 21),Z2372,Z3470⟩,⟨Z683,Z1647,(R (R Z2616 u59 59) u179 179),Z3755⟩,⟨Z967,(R u101 (R Z1904 u69 69) 101),Z2837,(R Z3947 u78 78)⟩⟩,⟨⟨⟨Z184,Z4069,Z184,Z184⟩,Z1214,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3298⟩,⟨⟨(R Z533 u15 15),Z4148,(R Z533 u15 15),(R Z533 u15 15)⟩,(R Z1525 u62 62),(R u79 Z2412 79),Z3522⟩,⟨Z788,(R u36 Z1723 36),(R u36 Z2653 36),Z3854⟩,⟨Z1027,(R u101 Z1940 101),(R (R Z2880 u64 64) u184 184),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4020 u20 20),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2011,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z406,Z4092,Z406,Z406⟩,(R u57 Z1251 57),(R Z2270 u100 100),Z3319⟩,⟨Z566,Z1583,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3635⟩,⟨Z821,Z1811,(R u101 (R u85 Z2736 85) 101),Z3914⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4037,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1130 21),Z2045,(R u57 Z3118 57)⟩,⟨⟨Z469,Z4120,Z469,Z469⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2340,Z3412⟩,⟨(R Z616 u92 92),Z1608,(R (R Z2562 u58 58) u178 178),Z3697⟩,⟨Z921,(R u37 Z1875 37),Z2802,Z3934⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4056,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1170 85),Z2086,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z500,Z4136,Z500,Z500⟩,(R Z1470 u157 157),Z2383,Z3489⟩,⟨Z690,(R Z1655 u92 92),Z2630,Z3773⟩,⟨Z972,(R u37 Z1908 37),Z2841,(R Z3952 u78 78)⟩⟩,⟨⟨⟨Z289,Z4073,Z289,Z289⟩,Z1219,Z2201,Z3302⟩,⟨⟨Z541,(R Z4152 u62 62),Z541,Z541⟩,Z1537,Z2416,Z3546⟩,⟨Z792,(R u36 Z1728 36),(R u36 Z2661 36),Z3871⟩,⟨(R Z1037 u92 92),(R u37 Z1961 37),Z2894,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4025 u20 20),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1079 21),Z2019,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨(R u1 Z417 1),Z4096,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1296,(R u37 Z2278 37),Z3324⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u79 Z1587 79),Z2483,Z3644⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1821 36),Z2766,(R Z3918 u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4042,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1141 21),Z2052,(R Z3208 u125 125)⟩,⟨⟨Z473,Z4124,Z473,Z473⟩,(R (R Z1388 u89 89) u92 92),(R Z2353 u62 62),Z3427⟩,⟨(R (R Z642 u5 5) u15 15),(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2590 u113 113),Z3742⟩,⟨Z925,(R u101 Z1890 101),Z2812,(R Z3938 u62 62)⟩⟩,⟨⟨⟨Z152,Z4060,Z152,Z152⟩,Z1191,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z512,Z4140,Z512,Z512⟩,Z1501,Z2390,Z3498⟩,⟨(R u79 Z754 79),Z1659,(R Z2643 u113 113),Z3816⟩,⟨Z984,(R u37 Z1914 37),Z2855,(R Z3956 u78 78)⟩⟩,⟨⟨⟨(R u79 Z334 79),(R Z4077 u62 62),(R u79 Z334 79),(R u79 Z334 79)⟩,Z1223,(R Z2218 u105 105),Z3306⟩,⟨⟨(R u79 Z545 79),Z4156,(R u79 Z545 79),(R u79 Z545 79)⟩,Z1553,(R u79 Z2421 79),Z3551⟩,⟨Z796,Z1737,Z2678,Z3899⟩,⟨(R Z1041 u92 92),(R u37 Z1972 37),Z2907,Z4002⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
