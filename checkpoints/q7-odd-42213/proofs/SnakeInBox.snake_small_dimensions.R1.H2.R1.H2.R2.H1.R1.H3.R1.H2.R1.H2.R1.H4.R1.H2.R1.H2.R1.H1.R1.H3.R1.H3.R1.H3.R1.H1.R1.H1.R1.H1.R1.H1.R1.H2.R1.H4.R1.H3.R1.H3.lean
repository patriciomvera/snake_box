import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s2715732 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125358687682646) (lf 57349) (lf 57349)) (lf 1080961229026328720) (lf 47834259308566) (lf 68727664902204)) (node (lf 114910844559501) (lf 8523341883) (lf 69825498701903) (lf 3195197)) (node (lf 2147663880) (lf 7896134315035445444742) (lf 1071984270166769830) (lf 138548129792016)) (node (lf 6912598055) (lf 7449862223) (lf 69826572574767) (lf 1925288))) (node (node (node (lf 872488965) (lf 126459138850916) (lf 872488965) (lf 872488965)) (lf 3355754518) (lf 136904298930377) (lf 141304359002361)) (node (lf 10403111059) (lf 581699) (lf 140202833862871) (lf 3342667)) (node (lf 8117414157133615939732) (lf 114912455614601) (lf 132506789404901) (lf 136349911810076)) (node (lf 876603) (lf 53331750395977) (lf 9372022478413690945710) (lf 136351522422836))) (node (node (node (lf 4764917767) (lf 16644923512) (lf 4764917767) (lf 4764917767)) (lf 4094124061) (lf 51133398294557) (lf 3227907)) (node (lf 46732801122309) (lf 97926681079912863791333380) (lf 8302034753247350751392) (lf 3228003)) (node (lf 6509830175) (lf 1695949) (lf 9150666052579048063144) (lf 1925150)) (node (lf 12685025453) (lf 123709085556937) (lf 9445818463007429755056) (lf 1925187))) (node (node (lf 9740205138888510980100) (lf 103916399665309) (lf 139103053766813) (lf 3309861)) (node (lf 188423) (lf 43435608825863) (lf 468429893160960036) (lf 3342715)) (node (lf 15033704592) (lf 7315628109) (lf 110016382146554406048989228) (lf 1335403)) (node (lf 12819226791) (lf 6107619411) (lf 1876149) (lf 15772221512)))) (node (node (node (node (lf 548871) (lf 131955757547606) (lf 548871) (lf 548871)) (lf 483379) (lf 122060287959190) (lf 1153060608667254972)) (node (lf 7674638247921714299016) (lf 69823216607263) (lf 52232909938719) (lf 3227973)) (node (lf 10404368998033204142098) (lf 44535120453701) (lf 1908841) (lf 11275567132)) (node (lf 127005338443943) (lf 14966972615) (lf 110620845065368920025317422) (lf 17047027838))) (node (node (node (lf 2483200005) (lf 136354743648356) (lf 2483200005) (lf 2483200005)) (lf 2031796) (lf 1794139) (lf 141304358969569)) (node (lf 3556941843) (lf 1630403) (lf 1008928926708973774) (lf 3342673)) (node (lf 34636831121431) (lf 8560262138234951729288) (lf 136905372803303) (lf 1335326)) (node (lf 1532077) (lf 62128917192777) (lf 62129722499121) (lf 13423370312))) (node (node (node (lf 13355786375) (lf 17047576702) (lf 13355786375) (lf 13355786375)) (lf 68723570860061) (lf 68725987057741) (lf 3326211)) (node (lf 99516339626117) (lf 112713432342661) (lf 9445746396616225063072) (lf 3228009)) (node (lf 2214830097) (lf 1695939) (lf 876643) (lf 17046683678)) (node (lf 15906218125) (lf 123709085556881) (lf 811091) (lf 16643981379))) (node (node (lf 110512261111941) (lf 139100905906333) (lf 139103322218701) (lf 3309863)) (node (lf 5838659603) (lf 56630687948871) (lf 61029942616135) (lf 98965710602256)) (node (lf 811043) (lf 14832738501) (lf 132507057823949) (lf 16912769148)) (node (lf 16040452239) (lf 51132995510293) (lf 2040041) (lf 139651399532616)))) (node (node (node (node (lf 1204357) (lf 125359358771296) (lf 1204357) (lf 1204357)) (lf 33538661720085) (lf 119311441764553) (lf 69827176546366)) (node (lf 1543675923) (lf 4094042145) (lf 69825364418591) (lf 3227975)) (node (lf 120409073885339) (lf 57729259986953) (lf 66528037642343) (lf 109961632350236)) (node (lf 11342766217) (lf 16040714383) (lf 132507192058063) (lf 116560312827956))) (node (node (node (lf 13221568645) (lf 15772467302) (lf 13221568645) (lf 13221568645)) (lf 8254890043) (lf 8255168603) (lf 141304224686305)) (node (lf 1946329093) (lf 42336097181701) (lf 53332622934096) (lf 3293533)) (node (lf 3468267126628559306774) (lf 630851) (lf 128108608430249) (lf 1597470)) (node (lf 1925307) (lf 101553310987325458780586000) (lf 508966138500743216) (lf 14362894422))) (node (node (node (lf 13355901063) (lf 138555109113976) (lf 13355901063) (lf 13355901063)) (lf 4094009373) (lf 68725718556701) (lf 3326217)) (node (lf 954862087049461892) (lf 117111747289221) (lf 59930162520133) (lf 3342701)) (node (lf 53328528777233) (lf 1925339) (lf 1941613) (lf 1335363)) (node (lf 3288719375) (lf 132505178546321) (lf 2072825) (lf 17046683715))) (node (node (lf 112710479126669) (lf 8523341883) (lf 139103053652125) (lf 3244331)) (node (lf 14362534022) (lf 98531217785703672605851654) (lf 495453140528414790) (lf 116557896908816)) (node (lf 55528894341157) (lf 15906480269) (lf 139104127590605) (lf 1597608)) (node (lf 3288702993) (lf 414377900465750036) (lf 8523833435) (lf 126458065109076)))) (node (node (node (node (lf 1597575) (lf 131956428636256) (lf 1597575) (lf 1597575)) (lf 32988905898004) (lf 136903762043081) (lf 140754603065534)) (node (lf 5570224147) (lf 4161142816) (lf 105785658223678075989245982) (lf 3195211)) (node (lf 3394471143134332092428) (lf 468418346611163144) (lf 62129454227529) (lf 125354795368476)) (node (lf 8560081976655523119240) (lf 62127843434569) (lf 140203773452495) (lf 126455917625396))) (node (node (node (lf 1543577607) (lf 139653412798566) (lf 1543577607) (lf 1543577607)) (lf 12685107355) (lf 1810525) (lf 1157563659344281824)) (node (lf 5704425477) (lf 55531042086981) (lf 123709890961617) (lf 3277151)) (node (lf 2214846493) (lf 876623) (lf 136905372803273) (lf 15033171998)) (node (lf 7315267629) (lf 132505178595529) (lf 9445818464107210014896) (lf 15302418532))) (node (node (lf 4899020807) (lf 68723570810925) (lf 123709890978005) (lf 3293467)) (node (lf 5838659603) (lf 8412670172895966150788) (lf 57731139018789) (lf 3342703)) (node (lf 794657) (lf 6241787981) (lf 68727060930637) (lf 14362632278)) (node (lf 7449600047) (lf 8855378520966094717072) (lf 2072805) (lf 123158724870216))) (node (node (lf 1187857) (lf 4228243487) (lf 53332690034719) (lf 3178801)) (node (lf 17593662603272) (lf 127008023060679) (lf 128108608413863) (lf 9664552976)) (node (lf 10773348923200854310916) (lf 6376005711) (lf 69826572574823) (lf 15033761888)) (node (lf 132503030849705) (lf 1761367) (lf 68727732019293) (lf 136353669906516))))) (node (node (node (node (node (lf 155653) (lf 126458199326806) (lf 155653) (lf 155653)) (lf 434227) (lf 51682885550102) (lf 68727664771132)) (node (lf 97317584773257) (lf 69823216705567) (lf 53332689936415) (lf 3277117)) (node (lf 2147647496) (lf 8486430125394151096454) (lf 127558852591782) (lf 139647641436176)) (node (lf 56628003266567) (lf 14027448519) (lf 62129856700463) (lf 16107503728))) (node (node (node (lf 1409359877) (lf 15301697636) (lf 1409359877) (lf 1409359877)) (lf 4161060886) (lf 1117015867454570708) (lf 141304359002353)) (node (lf 84672462880915) (lf 680003) (lf 140202833862863) (lf 3178833)) (node (lf 8117414157133615939724) (lf 8560262142083443769540) (lf 136904835916005) (lf 138548935098396)) (node (lf 10994736881380318609442) (lf 62127843418185) (lf 1974385) (lf 138550545711156))) (node (node (node (lf 4765048839) (lf 16912449643) (lf 4765048839) (lf 4765048839)) (lf 8389107771) (lf 53332555767885) (lf 3252619)) (node (lf 83418980840616371454885892) (lf 97926681115943859833552900) (lf 9445746397716005191840) (lf 3309923)) (node (lf 2214846481) (lf 1679555) (lf 1925227) (lf 16107044894)) (node (lf 15906250925) (lf 132505178579145) (lf 1007715) (lf 1597547))) (node (node (lf 110510650499207) (lf 139100906021021) (lf 123709890928845) (lf 3326245)) (node (lf 5838659591) (lf 56630687899719) (lf 486445941139210276) (lf 9663922192)) (node (lf 303139) (lf 14027432133) (lf 110016824881924623630434348) (lf 1925283)) (node (lf 16040452263) (lf 5839151123) (lf 1745077) (lf 131954818023496)))) (node (node (node (node (lf 548883) (lf 136353804124246) (lf 548883) (lf 548883)) (lf 417811) (lf 118761685827734) (lf 2089087)) (node (lf 7674638256168252850312) (lf 12819316910) (lf 69825364451359) (lf 3293509)) (node (lf 10404369013426501156891) (lf 57729259987013) (lf 62129454243941) (lf 98966515908636)) (node (lf 783718705347707014) (lf 16040714439) (lf 110621361578709332567638062) (lf 12080144436))) (node (node (node (lf 4630683653) (lf 138553766936676) (lf 4630683653) (lf 4630683653)) (lf 2031784) (lf 6376104027) (lf 141304358904033)) (node (lf 5704425491) (lf 1613893) (lf 1843297) (lf 3178845)) (node (lf 52229017165847) (lf 8560262142083443769480) (lf 132506789404873) (lf 1376286)) (node (lf 1925293) (lf 53331750363153) (lf 508967238281003088) (lf 14227767363))) (node (node (node (lf 10134610055) (lf 136355548954736) (lf 10134610055) (lf 10134610055)) (lf 4094074925) (lf 68725987057693) (lf 3350935)) (node (lf 117108525670533) (lf 125908377215173) (lf 6913040483) (lf 3178861)) (node (lf 270365) (lf 1794255) (lf 1007723) (lf 1376419)) (node (lf 1433647) (lf 132505178579089) (lf 811059) (lf 16644595832))) (node (node (lf 110512261177481) (lf 1564735) (lf 123709890863261) (lf 3326247)) (node (lf 5838725143) (lf 56630151012359) (lf 57731273252903) (lf 9664225296)) (node (lf 1351843) (lf 15906480325) (lf 132507057823917) (lf 17046986878)) (node (lf 1450033) (lf 50583239802948) (lf 8523849851) (lf 117661971955796)))) (node (node (node (node (lf 1335429) (lf 126458870415456) (lf 1335429) (lf 1335429)) (lf 32988906012708) (lf 136903762043093) (lf 69827176415294)) (node (lf 3422724115) (lf 4161241136) (lf 69825364353055) (lf 3293511)) (node (lf 102265051635858) (lf 57729259970569) (lf 62129454243913) (lf 116558702215196)) (node (lf 11879653541) (lf 8781650092566125265038) (lf 132507192058031) (lf 117659824472116))) (node (node (node (lf 13221601413) (lf 131956831289446) (lf 13221601413) (lf 13221601413)) (lf 4228341787) (lf 4501428942933745877018) (lf 141303956250849)) (node (lf 3557007381) (lf 55531042054213) (lf 53332622934048) (lf 3342685)) (node (lf 1318945) (lf 745549) (lf 132506789388489) (lf 13422362654)) (node (lf 1053944579064430754) (lf 101553901283135817486237712) (lf 132507192107217) (lf 15033172035))) (node (node (node (lf 13356032135) (lf 139654620758136) (lf 13356032135) (lf 13356032135)) (lf 8389107757) (lf 105180088500219139439820828) (lf 3211535)) (node (lf 1237015) (lf 7822338331541218279556) (lf 59930162520101) (lf 3211631)) (node (lf 6509830173) (lf 1053962173398220994) (lf 68727060930661) (lf 1597603)) (node (lf 7449485359) (lf 132506252353681) (lf 2040037) (lf 17047249022))) (node (node (lf 918828892453707908) (lf 516143) (lf 1826911) (lf 3260715)) (node (lf 2214780949) (lf 98531217821735768159698950) (lf 495453140528414758) (lf 117657408552976)) (node (lf 55528357404677) (lf 8707854109071898083468) (lf 8855504637150434525356) (lf 13423149128)) (node (lf 7583703085) (lf 50583239688212) (lf 8523833403) (lf 14227955796)))) (node (node (node (node (lf 1335443) (lf 136354475212896) (lf 1335443) (lf 1335443)) (lf 4228177943) (lf 123709622493385) (lf 140754602934462)) (node (lf 3025491222364862709779) (lf 4026925088) (lf 123710025195735) (lf 3244363)) (node (lf 88521223397525) (lf 468418346611146760) (lf 66527500738633) (lf 126454307012636)) (node (lf 385069) (lf 44535523123217) (lf 140203773452463) (lf 12080472116))) (node (node (node (lf 2617319431) (lf 16107044971) (lf 2617319431) (lf 2617319431)) (lf 12819325083) (lf 53332555817045) (lf 3162371)) (node (lf 5704687637) (lf 46734412128261) (lf 141302345474257) (lf 3293535)) (node (lf 53328528793629) (lf 745539) (lf 136905372803241) (lf 15301640222)) (node (lf 4094009381) (lf 114912858284177) (lf 8892402629997261095088) (lf 15435874371))) (node (node (lf 1140924421) (lf 68723570810909) (lf 139103322218715) (lf 3326235)) (node (lf 2080563207) (lf 1630279) (lf 59930162274341) (lf 3252619)) (node (lf 6509830161) (lf 7315529805) (lf 68727060930605) (lf 15033720928)) (node (lf 11879702695) (lf 5839167571) (lf 2072789) (lf 125357748158536))) (node (node (lf 26939175854089) (lf 8523341871) (lf 53332690001999) (lf 3211569)) (node (lf 17593662603272) (lf 118210990497927) (lf 131407143297191) (lf 15771762704)) (node (lf 125905692598437) (lf 7449747535) (lf 62129856897103) (lf 15302197348)) (node (lf 132503030833321) (lf 52232641372183) (lf 68727731888189) (lf 138552693194836))))) (node (node (node (node (node (lf 548869) (lf 14362173526) (lf 548869) (lf 548869)) (lf 3959857203) (lf 122060287959238) (lf 68726725247036)) (node (lf 114910844690577) (lf 4228243487) (lf 69825498701855) (lf 3350935)) (node (lf 1269787) (lf 8486466157489704943750) (lf 1071984270166769830) (lf 10469228572)) (node (lf 6912532487) (lf 14966989007) (lf 69826438291535) (lf 16644374648))) (node (node (node (lf 2483101701) (lf 15772450916) (lf 2483101701) (lf 2483101701)) (lf 16711590057) (lf 1117012018962530504) (lf 141304359002337)) (node (lf 1220629) (lf 811075) (lf 140202699612375) (lf 3211601)) (node (lf 8117414155484147122316) (lf 7969930299079227113608) (lf 128108608659657) (lf 139648446742556)) (node (lf 1433773) (lf 62128917192781) (lf 62129856946225) (lf 139650057355316))) (node (node (node (lf 10134560903) (lf 16913358972) (lf 10134560903) (lf 10134560903)) (lf 33539064504349) (lf 68725987057749) (lf 3260675)) (node (lf 99516339626131) (lf 117111747322053) (lf 9445746397716005126304) (lf 3342691)) (node (lf 53328528793617) (lf 1794253) (lf 893035) (lf 16643981342)) (node (lf 15906218149) (lf 114912724066449) (lf 1007699) (lf 16107044931))) (node (node (lf 110512261111943) (lf 103915996946589) (lf 139103322218709) (lf 3211559)) (node (lf 712727) (lf 47833655336967) (lf 1062977070777794724) (lf 10939924496)) (node (lf 319523) (lf 14832771277) (lf 110016824868412175078228012) (lf 16107462768)) (node (lf 12819226767) (lf 1744981) (lf 2039929) (lf 136352864600136)))) (node (node (node (node (lf 9518817198302440767492) (lf 138552827412566) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1482805) (lf 122060220711062) (lf 69826438225983)) (node (lf 7674638256168252833928) (lf 4228358193) (lf 69825364418639) (lf 3342661)) (node (lf 10404369013426366930962) (lf 40136939708425) (lf 66527500755045) (lf 10469531676)) (node (lf 1035923583015338118) (lf 13893165199) (lf 110621361574202983892762670) (lf 13087703092))) (node (node (node (lf 4630814725) (lf 139653278580836) (lf 4630814725) (lf 4630814725)) (lf 4228358203) (lf 8255152219) (lf 141304224751857)) (node (lf 46731190509587) (lf 46734412161093) (lf 53332690051153) (lf 3244381)) (node (lf 52231030448159) (lf 8560262142083443753096) (lf 132506789404841) (lf 12080021534)) (node (lf 1433763) (lf 62127843385361) (lf 508967238281003056) (lf 14228676692))) (node (node (node (lf 13355835527) (lf 138554572243056) (lf 13355835527) (lf 13355835527)) (lf 4094074909) (lf 68725718556749) (lf 3178761)) (node (lf 117110136348821) (lf 117111478853765) (lf 106993846205060452603936802) (lf 3244397)) (node (lf 6509830173) (lf 1925327) (lf 1941739) (lf 12080930868)) (node (lf 3288719399) (lf 132506252353737) (lf 679987) (lf 16912449603))) (node (node (lf 86321394720901) (lf 516155) (lf 139103322218653) (lf 3162411)) (node (lf 5838659591) (lf 56630687883271) (lf 56631493189671) (lf 13087408144)) (node (lf 1368227) (lf 13758931085) (lf 139104396091597) (lf 12080971828)) (node (lf 3288719377) (lf 50583239802900) (lf 8389615707) (lf 123159530176596)))) (node (node (node (node (lf 1597573) (lf 15033262176) (lf 1597573) (lf 1597573)) (lf 32988906012692) (lf 123709622509769) (lf 69826371108926)) (node (lf 1812127763) (lf 4161241120) (lf 105784551419033653416149022) (lf 3342663)) (node (lf 1286173) (lf 468418346611163204) (lf 66527500755017) (lf 117658213859356)) (node (lf 11879653513) (lf 1712209) (lf 140203907735759) (lf 123157382692916))) (node (node (node (lf 13221798021) (lf 136354877866086) (lf 13221798021) (lf 13221798021)) (lf 4501284810151336230938) (lf 14967087323) (lf 1157564759124410608)) (node (lf 5704491029) (lf 46734143692805) (lf 53332622835744) (lf 3211615)) (node (lf 2214846493) (lf 647235) (lf 132506789388457) (lf 14227767326)) (node (lf 3288703013) (lf 101553901350691461298487312) (lf 141303419117745) (lf 15033983072))) (node (node (node (lf 1122313) (lf 139654889193596) (lf 1122313) (lf 1122313)) (lf 8389107741) (lf 105181121531399715726917660) (lf 3244303)) (node (lf 2080563219) (lf 8412634141899923931268) (lf 55531981545509) (lf 3244399)) (node (lf 270353) (lf 1679437) (lf 62129722662989) (lf 13423108168)) (node (lf 4228243495) (lf 8855446076609906966728) (lf 2040021) (lf 116561655005256))) (node (node (lf 9961593105863934074886) (lf 516127) (lf 53332690034775) (lf 3309867)) (node (lf 1543675913) (lf 118211393167559) (lf 468430992672604198) (lf 125353990062096)) (node (lf 55528894275589) (lf 1695823) (lf 9298226494919463764140) (lf 14228455508)) (node (lf 7583703057) (lf 14832804037) (lf 114248139091603012690067514) (lf 15772319828)))) (node (node (node (node (lf 1597587) (lf 138553498501216) (lf 1597587) (lf 1597587)) (lf 4161159206) (lf 136904298930389) (lf 1153061708313116862)) (node (lf 10134659219) (lf 1597507) (lf 140202833862875) (lf 3260747)) (node (lf 103914654638235) (lf 114912455614661) (lf 66528037642313) (lf 10469859356)) (node (lf 876589) (lf 62128917192783) (lf 8855513644349823500462) (lf 15772057652))) (node (node (node (lf 4764803079) (lf 16108052592) (lf 4764803079) (lf 4764803079)) (lf 1548349) (lf 68725987057755) (lf 3187075)) (node (lf 46731190509573) (lf 55531042021381) (lf 123709890896033) (lf 3318163)) (node (lf 2214846481) (lf 876635) (lf 132506789159081) (lf 15435874334)) (node (lf 7315234853) (lf 132506252353743) (lf 9445818464107209818288) (lf 15436636262))) (node (node (lf 4899020805) (lf 68723570745373) (lf 123709890977949) (lf 3178789)) (node (lf 253975) (lf 47834058006599) (lf 486445941139456068) (lf 3187075)) (node (lf 123705863938193) (lf 6241755205) (lf 68726792429645) (lf 15302156388)) (node (lf 12819243183) (lf 6107603027) (lf 2072757) (lf 126457259802696))) (node (node (lf 44532435656713) (lf 8523341855) (lf 69825498701911) (lf 3244337)) (node (lf 2147663892) (lf 127007083520135) (lf 130857454854342) (lf 131951059927056)) (node (lf 125906229469349) (lf 6375989319) (lf 62129856897071) (lf 15436415078)) (node (lf 132503030800529) (lf 51682885648454) (lf 68726792364093) (lf 139652204838996))))) (node (node (node (node (node (lf 155655) (lf 15772336214) (lf 155655) (lf 155655)) (lf 3557187603) (lf 999917878962077846) (lf 17249050845)) (node (lf 7674566190327676371080) (lf 8523341855) (lf 69825364451415) (lf 3178821)) (node (lf 10404224882845128286226) (lf 1646665) (lf 130857387475110) (lf 10940022812)) (node (lf 10847144907794593103878) (lf 16040730831) (lf 69826438291503) (lf 16912810108))) (node (node (node (lf 4630585349) (lf 131956697071716) (lf 4630585349) (lf 4630585349)) (lf 1474728) (lf 1117015867454554312) (lf 141304358969585)) (node (lf 1946329107) (lf 1614019) (lf 140202699579599) (lf 3293521)) (node (lf 8117414157133615890572) (lf 8560226109437932765320) (lf 128108608659625) (lf 286750)) (node (lf 1417379) (lf 53331750395921) (lf 62129722695729) (lf 13422362691))) (node (node (node (lf 11208302727) (lf 17046683755) (lf 11208302727) (lf 11208302727)) (lf 68723570860085) (lf 53332555767837) (lf 3293443)) (node (lf 117108525670547) (lf 125907840344261) (lf 9445746397715736690848) (lf 3211625)) (node (lf 6509830175) (lf 1925325) (lf 909419) (lf 16912449566)) (node (lf 15906349229) (lf 132506252353741) (lf 1007667) (lf 16107724912))) (node (node (lf 110510650499205) (lf 139100905971869) (lf 123709890928797) (lf 3227943)) (node (lf 2080563219) (lf 56629748359175) (lf 1892455) (lf 11275468816)) (node (lf 417827) (lf 15906513101) (lf 139104396091621) (lf 16644333688)) (node (lf 16040583343) (lf 51132995624981) (lf 2105593) (lf 138551887888456)))) (node (node (node (node (lf 1106053) (lf 139652339056726) (lf 1106053) (lf 1106053)) (lf 29140480991253) (lf 123709622509781) (lf 69827176546398)) (node (lf 1204243) (lf 4228358177) (lf 52232641437727) (lf 3211591)) (node (lf 120407060603027) (lf 44535120453641) (lf 57731273498697) (lf 13087506460)) (node (lf 11879653543) (lf 16040845519) (lf 140203907735783) (lf 109963242962996))) (node (node (node (lf 10000343173) (lf 15435915366) (lf 10000343173) (lf 10000343173)) (lf 4094124083) (lf 6376087635) (lf 141304224751841)) (node (lf 46732801122323) (lf 55530505183301) (lf 53332690051105) (lf 3277149)) (node (lf 2287540397372235497486) (lf 647245) (lf 136904835915977) (lf 548894)) (node (lf 1925295) (lf 62128917192721) (lf 508967238012370992) (lf 14362001475))) (node (node (node (lf 11208417415) (lf 139654083887216) (lf 11208417415) (lf 11208417415)) (lf 8389107765) (lf 51132995575837) (lf 3227913)) (node (lf 810733704834072708) (lf 125908377247941) (lf 1876069) (lf 3309933)) (node (lf 2214830097) (lf 1794243) (lf 1958123) (lf 548899)) (node (lf 4228259887) (lf 123709085524113) (lf 67076786634802) (lf 16913031292))) (node (node (lf 95118293082253) (lf 4228341791) (lf 121510330736797) (lf 3195179)) (node (lf 10134634630) (lf 98530627489893313900199942) (lf 61029808136231) (lf 109960827043856)) (node (lf 1351717) (lf 15906611405) (lf 139104396091565) (lf 1376323)) (node (lf 7583703087) (lf 46734747664404) (lf 8389615675) (lf 125358553464916)))) (node (node (node (node (lf 1335431) (lf 15772418144) (lf 1335431) (lf 1335431)) (lf 29140413874196) (lf 136904298930391) (lf 140754603065566)) (node (lf 3422740499) (lf 34088887386144) (lf 105785658228184424664121374) (lf 3162443)) (node (lf 51131384569883) (lf 468414498119122952) (lf 66528037642341) (lf 123155772080156)) (node (lf 15637815465) (lf 53331750412361) (lf 140203907735727) (lf 125356405981236))) (node (node (node (lf 7231862348606289805445) (lf 138553901154406) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12819341499) (lf 122060556427418) (lf 1157564759124410592)) (node (lf 3556941829) (lf 55530236715013) (lf 53332488618016) (lf 3244383)) (node (lf 18144022470673) (lf 745551) (lf 128108474212521) (lf 14362001438)) (node (lf 4094042157) (lf 123709085573321) (lf 9445818464107210014928) (lf 15301640259))) (node (node (lf 1140924423) (lf 33538661785629) (lf 105181121517887267174711324) (lf 3277077)) (node (lf 188435) (lf 8412670170696942895236) (lf 59930430971973) (lf 3285391)) (node (lf 6509830161) (lf 5436448837) (lf 62129722662957) (lf 14228414548)) (node (lf 7449468967) (lf 8265082710607389065360) (lf 2039989) (lf 117661166649416))) (node (node (lf 113261375774854) (lf 1040447) (lf 69825498701915) (lf 3326251)) (node (lf 2214780937) (lf 127007486189767) (lf 495453140528185382) (lf 126453501706256)) (node (lf 10773132750418740527108) (lf 5436465223) (lf 1957999) (lf 14362673238)) (node (lf 11216124826914795126800) (lf 990910679573102740) (lf 2072701) (lf 131955623329876)))) (node (node (node (node (lf 873787397950718084) (lf 139653010145376) (lf 873787397950718084) (lf 873787397950718084)) (lf 4161159190) (lf 136903762026697) (lf 140203706269886)) (node (lf 10403094675) (lf 565315) (lf 123710025162959) (lf 3293515)) (node (lf 6936696433977169445004) (lf 128106595147973) (lf 13282160193960349040712) (lf 15771861020)) (node (lf 876591) (lf 53331750412305) (lf 9372026984762365821102) (lf 131953475846196))) (node (node (node (lf 2617434119) (lf 16643981419) (lf 2617434119) (lf 2617434119)) (lf 4094124085) (lf 68725718605909) (lf 3195139)) (node (lf 46732801187861) (lf 97926090784102505085681668) (lf 9445746397716005191888) (lf 3342687)) (node (lf 270367) (lf 12175328519692063703106) (lf 136904835670185) (lf 876574)) (node (lf 7315365933) (lf 123709085573265) (lf 9445818464106941382832) (lf 876611))) (node (node (lf 4899086345) (lf 95509714816837451367415836) (lf 121510733455517) (lf 3227941)) (node (lf 5838725143) (lf 56630151028807) (lf 486445941139456036) (lf 3219847)) (node (lf 10805805200) (lf 7315497029) (lf 68726792429613) (lf 15436374118)) (node (lf 16040468655) (lf 5704933395) (lf 1876181) (lf 13422649416))) (node (node (lf 44533509398537) (lf 4228341791) (lf 53332690001951) (lf 3309873)) (node (lf 1476558856) (lf 127008023109831) (lf 130857454854310) (lf 136349106503696)) (node (lf 1368103) (lf 7449731143) (lf 69826572574799) (lf 1376363)) (node (lf 797232803100295312) (lf 51682885648406) (lf 68727664902236) (lf 123159664394326))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa522fac54b0be9 0x216609c885784ea 0x216e174847b07f9 0x184a42ec0bb01f9) (w 0x2186143885f8bd6 0xfaa431c3db07fd 0x184a432c5ff0b8a 0x14c419348678b8a)) (q (w 0x17842f182d890d3 0x21b623f840290d7 0x80c437c0bb0429 0x21ce253840490e3) (w 0x49243ac48510c1 0x5e2092c36d06d2 0x3431d863d0cba 0x21e607280fc90ef))) (q (q (w 0x44a43dc5790c21 0x40204fc11b013e 0x171c10f411b80be 0xffa43fc61310fb) (w 0x12741a948818b9a 0x80c10f48838946 0xfb2443c0eb110b 0x17ac301488987b6)) (q (w 0x3ac24883fe9117 0xbd4203488d87b6 0x2cc10a488f893e 0x21b606f886c9123) (w 0x2142449c5d10f45 0x225e2eb88958bba 0x1e4244cc4cb09e1 0x226e3d0878f083e)))) (q (q (q (w 0x16ba44ec6df0d31 0x1724270489f8a22 0x228e17c840a9143 0x183a452c5eb0c1d) (w 0xf6c1f748a78b8a 0x22ae2f586109153 0x17ac456c2770c25 0x22c623284be915f)) (q (w 0x85a459c50d1021 0xb141fb48b58406 0x22e61358298916f 0x22ee3f386210fd1) (w 0x1fe2449c5d71125 0x22fe2e888bd8bb6 0x23062ee85db0f21 0xcfc33a86bd0d3d))) (q (q (w 0xbec00f48c38346 0x68c3258676918b 0x231e2e584e08cef 0xcaa464c5790c29) (w 0x7a465c32906c6 0x18223e5c7670f96 0x233e23888cd8ada 0x184a462c2a91189)) (q (w 0x11a425f48d18be2 0x23562e683ee91a7 0xd4a33ac6750345 0xcb4195836905ee) (w 0xe2c2d048d78a62 0x236e1b585b691b3 0xe2421a836906a5 0x10da46ec4c70992))))) (q (q (q (q (w 0x219c1ff410f821e 0x1ca4398801e91bf 0x238612682148e63 0x80c10a48e38406) (w 0x1812473c25b11cb 0x2cc47148e98aa6 0x23b613b821c91d7 0xa6a477c24f1115)) (q (w 0xea425a48f183ea 0x23d6127860291e7 0x23de19f889d0da5 0x9f414c48f98b12) (w 0x23f6101821c91f7 0x19c447fc6db0c81 0x23fc34d4901801a 0x1a6a47fc33f001a))) (q (q (w 0x170c26f49038db6 0x241e15983ea920b 0xa62484c15b096d 0x9dc47e490b84ee) (w 0x243e2e5821c921b 0x6ca043c071010d 0x1922131c26304d2 0x172426e42698c96)) (q (w 0x17fa325c3eb0c93 0x2fc1f649118bd6 0x5642594913888e 0x245e2398915888a) (w 0xfca48cc1410965 0x9ac47e491b8566 0x80c1278214923b 0x12da490c0bb123f)))) (q (q (q (w 0x245c30b49238752 0x70c2db492589f6 0x80c11041c38b7e 0x8942ea879101ba) (w 0x5b430c81e10316 0x1cd2493c05302fe 0x249e49389298baa 0x88a495c24f0529)) (q (w 0x13ec493492d81ca 0x16dc0e18574924f 0x76c0c7818a925f 0x2496492892683b7) (w 0x100a493c24f0535 0x156c300493181ca 0x24d606f81009267 0x1e4249bc5a50c01))) (q (q (w 0x1dd40bf8225121a 0x243649285d50ffa 0x40249cc8750e69 0x21d4396493b81a6) (w 0x154c2dc879e927b 0x2d4385493f8aa2 0x250e1ca84b69283 0x63c3d2893f1221)) (q (w 0x111427d84f9044a 0x24fc2e98796927f 0x3249fc2251242 0x1e22320c6430c82) (w 0x190e4868925127e 0x85c4a2c5cd07d9 0x190c43a872a928f 0x190e492890d127e)))))) (q (q (q (q (q (w 0x16e42df83670ae9 0x24362a985fe90eb 0x24963ed85530fc5 0xf6c49fc0e50801) (w 0x1e3c15987969293 0x253606980fc9297 0x17fa2f3c5e70c85 0x2ec45a494f86be)) (q (w 0x240648081a292a3 0x2ec4a9c5c70429 0x1db447ac8f5049e 0x255e22288f492ab) (w 0x17fa338c6710345 0x17fa4acc3ed0b8a 0x170c26e495b8b8e 0x1a6e34d833e92bb))) (q (q (w 0x98613282610365 0xfac132c5c50c05 0x25860ac892292bf 0x258e15980bb07e5) (w 0xacc4b2c5190629 0x20ac310882c92cf 0x1884313884c92d3 0x2154316884e92d7)) (q (w 0x17443f3462d92d6 0x1e94112878892d7 0x25be2e8885492db 0x21d44b8c1a90515) (w 0x25d61d4896692e7 0x62c0c78973109a 0x17440f088451056 0xb6c4b5896f0c32)))) (q (q (q (w 0x13ec27c805302da 0x8943c3496b85f2 0x18b416d897492df 0xbe44b589691176) (w 0x1214395462d8ba6 0x25a605d82169177 0x25024b5c159096d 0x37439649418176)) (q (w 0x25d606e822292e7 0xfaa4bbc5c70c25 0x25d43a349798886 0x324bdc27702fe) (w 0x18b231dc63d0c76 0x5043a3462d92f6 0x25ee14389748c7b 0x179e2f385d10c59))) (q (q (w 0x21e2316c44707d9 0x25bc3d180bb02b2 0x12ca4b7c5e7101a 0x534259497d888e) (w 0x26062f5890c92ff 0x25224c1c4730965 0x8943c9498585b6 0x179c4b7898512ae)) (q (w 0x179e2f389850eee 0x88a4b7c0e10201 0x934438498584ea 0x179e2e885e6930f) (w 0x10020edc16d03b5 0x174081498987b6 0x80c47687fc9317 0x10042e68220931b))))) (q (q (q (q (w 0x40a4c8c0e5131f 0xb6c4c84993816e 0x189c4c6499582fe 0x265e23984b4931b) (w 0x5644cb891d0c3d 0x1fdc1d489390ffa 0x1fac17c87d5131a 0x1fec3c88643132a)) (q (w 0x17442f384fb02fe 0x171c30145e78bae 0x17542f34643842a 0x24764a684088bcf) (w 0x80c059825b0429 0x26360a0872c9273 0x8524cbc8590e59 0x18024ccc25b017e))) (q (q (w 0x1ad24cdc55b04b2 0x126444ec33f113a 0x267e2a9873a933b 0x5b40c581e10c31) (w 0x24c440649a180a6 0x7d449349a38ba2 0x249e49888090de6 0x268c49388790f25)) (q (w 0x7c04480a3014a 0x1324164836d0266 0x220c1e088d7065a 0x6a40d8823b10ea) (w 0xa2c03b85d10ba6 0x5b4210849d01e2 0xc04239861905b6 0x6240c886170712)))) (q (q (q (w 0x13e40ed89a1044a 0x28e02982a909f6 0x11cc05189310ffd 0x13ec2f382db0c2e) (w 0x12844ba87388147 0x76e127860081e3 0x9ac0bf80f10c2d 0x179c27d80a30c32)) (q (w 0x215449087fc8147 0x25b42e880f18baa 0x1ff2051c0a309f3 0x18bc07844fb90e2) (w 0x25b405185e7103e 0x21d62ea87ec81e3 0xa6a441c5e70176 0x1de246bc2550296))) (q (q (w 0x28c0788629044a 0x220c10a49278bce 0x249c3ca824f0406 0x3c43148621103a) (w 0x180a051c5e70146 0x114444440f188a2 0x16fc1b385b89107 0xb8c248840286cf)) (q (w 0x10042e484f0924f 0x220e05a888292db 0xfb24d0c5790c1d 0x148c28149a388a2) (w 0x26962cd81b28a47 0x10124d3c49f0809 0x132c27949a98936 0x3c62f580f09357))))))) (q (q (q (q (q (q (w 0x26b62c285871185 0x21824d7c5c909e9 0x170c27849b18922 0xef424f84c69367) (w 0x126c22e84c2936b 0x26e62a98600936f 0x10024ddc55309c5 0x103c20449af935e)) (q (w 0x784027818a937b 0x26fe248885e83c3 0x16fa4e0c0490a05 0x324e1c533079a) (w 0x1144302426984d2 0x271e2508408938b 0x3c24e4c5790b59 0xeb42d849cb84aa))) (q (q (w 0x273e1e9808c939b 0x274617184cb09e9 0x1a224e9c0bf1345 0x240e160833f1206) (w 0x20aa4eac5530ab2 0x7824ebc7e70566 0x153c2d041e182da 0xc1615483048b43)) (q (w 0xc0a2cec54f0b39 0xaa418043038552 0xb6615382d88603 0xb4a435c2a710d5) (w 0xa9c16a42d3854e 0xb5e15382d685ab 0x62a447c415111d 0x5b40c6418b82da)))) (q (q (q (w 0x167e2a7859e831b 0x15d22b9c54d0ae5 0x153c46c45758a9a 0x15962a2856491b3) (w 0x15822b1c5450ac5 0x5940c345618a8a 0xb0e14f82c2830f 0xbba160c29f0581)) (q (w 0xa8417942ef8542 0xbc615082f085e7 0x162a0bbc16302ed 0xa7c15f458b8a8e) (w 0x16362a3858c857f 0x13322c4c5470b11 0x58c0bc44cd8a92 0x274628789d082f3))) (q (q (w 0x2612493c0df124d 0xa9c46e498581d6 0x27562a289d491bb 0x21da4d6c5471359) (w 0x191c006416382c6 0x18fe31f800c8c8f 0x68a006c6450019 0x19bc0d146458cda)) (q (w 0x68e33981a28cdb 0xcfa337c697067d 0x1a7419f46738d32 0x1a6634f833e8d2f) (w 0x133219fc6a1067d 0x1b14266469d8d82 0x133636184cc8d3f 0x19122fac6e10be9))))) (q (q (q (q (w 0x1b7433746458dba 0x1a0636f86808cdf 0x19b231fc6df0c7d 0x1b7c339466d8dbe) (w 0x193e36d864e8ce7 0x199a32fc6db0cbd 0x1b6c34446678db6 0x1a4636d86908d13)) (q (w 0x1a72350c6db0d91 0x1b5c006469d8db6 0x68e36b81a2801b 0x196234bc6d70d2d) (w 0x1af434546598d7a 0x1a4e35e86928d17 0x1ac2353c6bd0d4d 0x1af435d46b18d7a))) (q (q (w 0x191e35e86468d77 0x198a34cc6bd0d31 0x1a1432d46638d0a 0x19ae342866a8cb7) (w 0x7a328c6850ca1 0xa9c00f43498692 0x1a163e1801e854f 0x7a14ec29d003d)) (q (w 0xd0c00f42a98552 0xd3e1a7801e8687 0x7a35ec771003d 0x1ea400f46c18f72) (w 0x1b163d6801e8d87 0x7a364c7cf003d 0x1f1c00f46d78fa6 0x1b763d8801e8db7)))) (q (q (q (w 0x7a36fc7bd003d 0x1e3400f46e18f6a 0x1bb6376801e8ee3 0xd4a00fc70f003d) (w 0x1d4c1a9401d803a 0x5600a83528e1f 0x1c3a00cc01906a5 0x1d8434243538ec6)) (q (w 0xa763a8829c8d0b 0x133234fc1690d3d 0x5a434e44cd82d2 0x1a763a586bc82d3) (w 0x1b0a35ec75d0d81 0x1d5c36246c18eaa 0x1b163b486c88d87 0x1b6a364c76b0dad))) (q (q (w 0x1d6436e46d78eca 0x1b763af86de8db7 0x1dc236fc75b0dc1 0x1b9437646e18e9a) (w 0x7e383801e8dcb 0x221a376c29f13a9 0x231c109470f84ea 0x81c10289008ea7)) (q (w 0x6400e87ca8ee3 0x87a3c6c841002a 0xa523d4c27501d6 0x154c4e647ad84fa) (w 0x14f419547b183ea 0xb8c3cc47b5879a 0x79c14547b98f1e 0x19023dec6170c36)))))) (q (q (q (q (q (w 0xffc20183e305ca 0x123c24486988f87 0x1e7c2bc87988f8f 0x1f4e0fa82988f9f) (w 0x21de3cf85170f2d 0x231e4168517109d 0x27363f4851b1059 0x275639d851b0e65)) (q (w 0x276628b851d0fb5 0x276e41585171099 0x27763f785170fed 0x277e28685171065) (w 0x278612782550e15 0x128c4f1c3bd097d 0x279e13a873293cb 0x27a63c7851b0f2d))) (q (q (w 0x27ae415851b0fcd 0x17fa4f6c25510b1 0x23fa4f7c4df0b86 0xfca47fc3df07ba) (w 0x27ce22389f1816a 0x19024fac8d50429 0x11dc46849f781ae 0xe741d2833e93f3)) (q (w 0x25604a810893f7 0x185a084c4790965 0x82448049fd88e6 0x15142a385ac93ff) (w 0x280e079821e9403 0x35c502c20b043d 0x282621d83ea940f 0x282e21d84770965)))) (q (q (q (w 0x3f2084c43b0211 0x87a506c0ab01aa 0x37407e4a0f8b9a 0x97c0d186829423) (w 0x3600686568347 0x184a039c36d00e5 0x121430a465788e6 0xbd44394683850e)) (q (w 0x285605386469427 0x285e265857909e1 0x1b2250cc5c70439 0x286e42480150032) (w 0x19e03680670119 0x12da036c5510b55 0xa0c30943a5874a 0x287e1c085aa943b))) (q (q (w 0x87a4fbc0e113ed 0x154c26e4a2181ba 0x289622284b69447 0x15142a586011085) (w 0x1fbc2f589b8944f 0x11144f74a298ff6 0x152c2ff4a2b8aa6 0x28be10485ce945b)) (q (w 0x924518c5ef0c05 0x73c0e986108493 0xa8c14f83ea9467 0x73c0e98614946b) (w 0x19bc3658562946f 0x286451946cb8a8a 0x19e250cc1cf039a 0x19bc3514a398c8a))))) (q (q (q (q (w 0x10121d9c3b30d47 0x9a43464a3b85f2 0x28f614f802b057e 0x137a51fc6230c2d) (w 0x7341114a418a92 0x15145164a43839e 0x29160db8604945b 0x17fa518c2431461)) (q (w 0x291e2ae835712ba 0x13d2006c00d0185 0x7344d540c38082 0x132c26f4a4983a6) (w 0xfcc15c88fe9497 0x13c2526ca3507da 0x30a527c37d0702 0x190433e40c3807e))) (q (q (w 0x294626584dc8cfb 0x294e1ae836109c5 0x1abc05580a708ad 0x29e34d86970c82) (w 0x115e2a585470c1d 0x295613885f30c25 0x137251ec3e91479 0x178c3fd4a5786c2)) (q (w 0x296e17c84fc94b3 0x30a52ec58f0a56 0xf441934a5f8996 0x12d41bd860e94c3) (w 0x15145204a638902 0x157c0db86009483 0x299e138829494cb 0xa9a534c95d0c01)))) (q (q (q (w 0x17f42714035806a 0x90c137829494d7 0x73c0e8812e94db 0x29be1d5831a83a3) (w 0x29962af890514c9 0x5400e80190d79 0x29160dc8a4494e3 0x18e2539c35707d5)) (q (w 0x29d630d861f0b1e 0x296253bc4111145 0x163c2824a598bba 0x29ee1b682d894f3) (w 0x192a01ac16b0069 0xa6253ec35706b6 0x152426e4a7f84f2 0x17cc3084a818a8a))) (q (q (w 0x2a1606e82209507 0xaa2543c5950c2d 0xd6c4324a89803a 0x1b642c44a8b86ae) (w 0x24061298900951b 0xa62533c24314cd 0x9b414a4a8f84f6 0x163c27e4a918486)) (q (w 0x2a5652a88c29527 0x1d254bc3dd07d5 0x104451d46538ca6 0x2a6e06e81009533) (w 0x14ac54ec2f90655 0x2a861bc84b2953f 0x1024202805101dd 0x2a962c786169547)))))))) (q (q (q (q (q (q (q (w 0x2a9e24084770d31 0x2aa624084770d35 0x286a504c3dd1411 0x25d250dc849003a) (w 0x154c2d8497584ea 0x2ab61c183d49557 0x12ca557c0b51421 0xe9c25b4ab1888a)) (q (w 0x2ad622584b29567 0x2ade2a786171091 0x2ae622285530c95 0x2a2617a82fb1511) (w 0x20f400e80190dad 0x9d4242887e9577 0xb26164832c957b 0xa6a55fc5ed0bfd))) (q (q (w 0xb641944ac184a6 0x9dc43f4ac39196 0x13f40f1818a90ff 0xc4191418b8a06) (w 0xb641914ac58656 0x185c0f3859c958f 0x114192459d8c36 0x2b2e2f5887a9593)) (q (w 0x24ba566c2d90649 0xe1c2cf4acf8b2a 0x2b4e34a82f295a3 0x12d2537c05f14dd) (w 0x5da56ac31506fa 0xe5c56a4ad78cc6 0x7b60f68a7e95ab 0xa6253fc0b51345)))) (q (q (q (w 0x94c14a4ad99486 0x2b76187810095b7 0x2b7e1398a490531 0x1372570c2750e89) (w 0x1eaa571c2af0aba 0x9d410f4ae5946a 0x1641794ae781ba 0xb7c18a4ae9862a)) (q (w 0x2bb64ba874495d7 0x12d2574cae90635 0x10c1774a4f949e 0xb0434586ce85df) (w 0x6fc0158aef8ac2 0xae44324af187da 0x17b43014af38aba 0x2a8655084b695eb))) (q (q (w 0x66251cca3903ed 0x60410e418d831a 0x6141104af784e6 0x19c432389f715f3) (w 0xddc2784afb8cea 0x293e5278afd86f6 0x162a57fc2db0629 0xc543d34b018da6)) (q (w 0xa6a581c2a1053e 0x120c25a4b0583e2 0x2c262528404960f 0xfca585c1bd02ed) (w 0x13fa586c2bd0172 0x28e30584fd0146 0xeae0ab83ab0969 0xa52587c15312f9))))) (q (q (q (q (w 0xedc2634b1184ee 0x2c562bc88a49627 0x29a258bc3890609 0xacc18b4b198aa6) (w 0x11e02389c09637 0x2c624e0c5690b81 0x145c3c14b19849e 0xebc2d84b1d8ef6)) (q (w 0x2c7e23f84b2875f 0x2c862bd82df09e1 0x1df2591c0eb10c5 0xb02592c7730a2a) (w 0x12c2343c63b0d0e 0x179c27f4b2788fe 0x11fc25a45e789fa 0xacc4f84b29828e))) (q (q (w 0x2cae2bf860e93e3 0x1f0c06c80e304d1 0x1a6a3e1c69b067e 0x1382596c1770cbe) (w 0xf342e04b2f8566 0x2cce32483ee9663 0x2cd6265850b09bd 0x2cde21e84750965)) (q (w 0x2ce61298a450535 0x87c503818113fd 0xf3426349ff8446 0xfb259ec4151677) (w 0x1baa217c42b085e 0x4cc0ae810100be 0x19d432c810c967f 0xa6403d81f1025e)))) (q (q (q (w 0x4cc0ae81010dd6 0x24fa086c70d0e9e 0xfba5a0c2a30542 0x2d0e14f82a30176) (w 0x1dba5a2c0ef0811 0x2d263c58b47844a 0x25825a5c0a101dd 0x111451a4b4d888a)) (q (w 0x2d4605980fc969f 0x1eaa5a9c15901f9 0x2d043d74b5587de 0x2d6613a829896af) (w 0x173a49bc9370c21 0xa941518b5b8406 0x4d45084b5d8bd6 0x2d862078b5696bf))) (q (q (w 0x2d8e1e68415097d 0x2d9606582cd07ed 0x13725b3c0dd0e5d 0x2da6152829f0a2e) (w 0x18c45b5c3d30989 0x1eac5a1878a96db 0x2dbe3e685db0bba 0x194a5b4c55316d1)) (q (w 0x4bc129866d00f6 0xa545368a430202 0x1efc3a783350532 0x37409f82750012) (w 0x265b781050e5e 0xa941518231145d 0x7400a829c80f7 0x23825b7c3bd0ca7)))))) (q (q (q (q (q (w 0x10e451a48e1817e 0x95442c872e96e3 0x119423387cd0e1a 0x2dba42ccb710f56) (w 0x2b145634b6f878e 0x22461018890958f 0xfba5b8cae70e5d 0xa8c20787ab016a)) (q (w 0x80c5b84b73853e 0x176c3d54b718f16 0x52c05a80fc96eb 0xefc2634b7781ca) (w 0x28861018a2096f3 0x2df63978b7b850e 0x232a5bfc24f0425 0x2dba465c2f90a5e))) (q (q (w 0x8ec30d4b6f8f82 0x2e0e45787d09703 0x10225c2c41716ad 0xa62028c40500a2) (w 0x6625c3c275028e 0x21ea5c4c05503fa 0x10642054b8b84ee 0x2b44195404f809e)) (q (w 0xa844b287b695a3 0x17ac5c54965853e 0xa7c15183ee9717 0x2e3e0a58294971b) (w 0x1f425c8c3c10981 0x119c5724b7d96fa 0x2dcc2124ae58872 0x2d5e20a8b5696e7)))) (q (q (q (w 0xa5259fcb67167d 0x2e4e13a8b67827e 0x2cfc090823d0e5e 0x2cfe5ab87a70012) (w 0x2cfc05280cd16a9 0x2d0c3c5829f0546 0x2b965728b610f56 0x2b943868b6116e5)) (q (w 0x1f32572cb570bca 0x11cc318862b1706 0x2dba59fc4c10992 0xb2c1fb4b558032) (w 0x9d403d810c96af 0x1bac06e8b9303da 0x2d4386815d0e5e 0x2c3df82a307de))) (q (q (w 0x2e099833b053e 0x1eaa03dc4a1097d 0xf3459f85e30016 0x17c1da410d95ca) (w 0xcc419a86610d4e 0xc5c0de81770956 0x146c27084dd1606 0x17843db810d0f4e)) (q (w 0xa9414f80050542 0x194a002c5a3041a 0x1f045aa410d8032 0x216400241ed877a) (w 0x4363e0810c800b 0x10da198c1dd0b79 0x2e343d543358936 0x48219dc0a50bc6))))) (q (q (q (q (w 0x2c386846d04ce 0x2e345b480b50f9a 0x1edc2f187ab0676 0x143e280090bc2) (w 0x126c24f810c800b 0xcee13b82928017 0x194e3d784a116f9 0x10da002c00516e1)) (q (w 0x2d0432946a7893a 0x26643864653897e 0x11a423587cd0dd7 0x141617c85048e1b) (w 0x18bc3e88b5d0f99 0x1c343d5472f8c52 0x80c397865308c6 0x24ca329c0050f92))) (q (q (w 0x194c5a4470d84a6 0x87a329c0050f92 0x394101885984ee 0x1bae22e86ea9267) (w 0xeb60fa83ad0b5d 0x12744ccc9330fa1 0x434251899895cb 0x2d2400587af15ca)) (q (w 0x1eac05d83f09333 0x1f2414f82a30baa 0x2d1c3c58439000a 0x1f243298999097e) (w 0x1cbc5a443f1800a 0xfc600287c907e2 0x1e2a329c2030dd5 0x2c3d7822515ca)))) (q (q (q (w 0x1eac32987cc8017 0x17542e8878b086e 0x1f240058009044a 0x2592004c76f000a) (w 0x1f143d3800b8ba6 0x2408681ed076e 0xfc41ca80050f92 0x1f2400587c48013)) (q (w 0xf043d38395000a 0x2e141f88009078e 0x12da002c0050f92 0x13c28140098872) (w 0x2e29782f90316 0x13e1e580710119 0x1ecc5a785dd0f99 0x165a1878b000a))) (q (q (w 0x28e2086c3b90b7d 0x1eaa0f6c7bf0e9e 0x165b880050bc6 0x16fa1e5c16f09c9) (w 0xc0c20243f18b2a 0x1bae1e6832c8ca7 0x13c2397c4a10c2d 0xdac16c474f8a2a)) (q (w 0x2b3a4b2c323158a 0x26663158341077a 0x2c8251cc8810441 0x3041344acf8a26) (w 0x11144af4ae5815e 0xcd622d83349607 0x2c861db83c10031 0x2cfe28a851d1065))))))) (q (q (q (q (q (q (w 0x2d1e0728881043d 0x2aee41e80151575 0x8525a4c13516a1 0x51425a47718ee2) (w 0x8840218400969f 0xddc1784b5581da 0x124413e88de96bb 0x2d8612a829491bf)) (q (w 0x37c46f4b698296 0x187c23983fe91bf 0x229e45383fe96df 0x59c0b28a850e4d) (w 0x59e2c7861882cb 0x2c7a393c4451111 0x16540864a858282 0x28e2c780a2821b))) (q (q (w 0x2c7e1b881c90ae5 0x13225b8c4430749 0x14a40514b73870a 0x15b41e385c08147) (w 0x5741e780668a53 0x133615284cc80cf 0x1a7a0b4c2a502d1 0x18ac4f242a5854a)) (q (w 0x27962868a5e8d3f 0x285a465c4191195 0x14643d84a178a16 0x292e2868a4a8f63) (w 0x266252fc44d15e5 0x145c5114999869a 0x29960da8a649447 0x29f2560c1f31581)))) (q (q (q (w 0xd645234a7d86b2 0x2a2e2268a8a948f 0x2bce3c2806b0dfd 0x2df637a850d0ded) (w 0x1963c280650f95 0x2e0e21d8443067d 0x2c60b280b11429 0x28563048b1f024d)) (q (w 0x1a1a58fc175042d 0x189430b468782ca 0x2dae3158b6a970b 0x10025c6c0e510c5) (w 0x2e5617183e301b2 0x87c0c0822d15f5 0x10925cbc1650442 0x2e6626184c5079a))) (q (q (w 0x5940fb81ed0cf9 0x8b4117821c83db 0x73c48784f28cfb 0xb8c278490f83a6) (w 0x3fa5cec4cb1737 0x20945384b9f81ca 0xf3420d84be94e3 0x2e8e2e483ec9743)) (q (w 0x125a5d2c0d907fd 0x211c5d3c6730d6a 0xb8c2004ba98fa2 0xabc2aa84dc9757) (w 0x10fc1f54bad8b92 0x5941348687067e 0x3a41058220975f 0x11344a783ea9763))))) (q (q (q (q (w 0x180c01589009767 0x24060b283ed07d6 0x203a0a8c151096d 0x1d225dac48508fe) (w 0x2ed65da873708fa 0x2764413851b0fc5 0x241648289b893b3 0x2696283854f1349)) (q (w 0x138426e81bd0ac5 0x2dcc2614bb78b92 0xfcc15a88fe96e7 0x5942fe855907da) (w 0x2eee250840c9773 0x2ef61e3846b0989 0x180a595c5c51655 0x5545824bbf84a6))) (q (q (w 0xd7c2ab88c29783 0x2f0e0b284e109be 0x183a5e2c2f91351 0x229a5e3c5f1090e) (w 0xffa5e4c0df0922 0x18425e5c0df0912 0x1a541784bcd90fa 0x121c24688c2979f)) (q (w 0x146c18a4bd182ca 0x816102886e97a7 0x37c5eac13f0201 0x12d41ac84b297af) (w 0x26b60b289ac97b3 0x18fa31dc1650c75 0x59447f463f82ca 0x9a60b2826891ff)))) (q (q (q (w 0x191a320c1650c81 0x59433a464782ca 0x19de0b286768ceb 0x1912338c1650ce1) (w 0x594336464582ca 0x29360b28a4c8cdb 0x230a54ac1651529 0x5940d148c382ca)) (q (w 0x28f60b28a3c8347 0x32053c165014d 0x5944fb400d82ca 0x2bee0b28afa93ef) (w 0x1f0a4ffc16513fd 0x5943b847c382ca 0x5960b28ae48ee3 0x20ca572c27d16cd))) (q (q (w 0x61a5edc57f0b0a 0x296a5eec6470cd2 0x191c33a45258a4a 0x18431d864c97bf) (w 0x58a5f1cb1f17c3 0x2ec4b48be3004a 0x2f96246861497c7 0x7400a80190dbd)) (q (w 0x9a419f4be7902e 0x2ad60a98ab497d3 0x17bc2f6855d1185 0x1c4a5f5c6030c0a) (w 0x2fbe05d8bed8166 0x2fc633786ab08a5 0x15fc30783790b55 0x4fc06f80fc97e7)))))) (q (q (q (q (q (w 0x2fde0b8821297eb 0x2fe623d84750d35 0x190a5fdc1d30b11 0x2fa25fec451017e) (w 0x111448c4bff855a 0xfdc01783249233 0x39410f402f859a 0x148427f4c018406)) (q (w 0x30162398ab69807 0x301e34d869105e1 0x184442f848b1359 0x302e09e81009813) (w 0x12341ad86a30761 0x229c2d78bc708fa 0x1f042a185791392 0x2f1e2ad88c2914f))) (q (q (w 0x1fd2606c60d0445 0x187a607c8630bbe 0x10c32044a98952 0xb6c2804c118d36) (w 0x30560728a389827 0x2f3a60bc54f09f9 0x176c4224bcf84d2 0x13fc4ca84fc9833)) (q (w 0x153c52d8807132b 0x30760cb87809837 0xf6c60fc5e30fe9 0x308e0a387409843) (w 0x39443f4c258532 0x4fc47d487f88fa 0x30a61bc8be8984f 0x1e02615c9770439)))) (q (q (q (w 0x283c49f4c2d831e 0x13fa618c0e5185f 0x1e040cb854f185a 0x30b609f8298832f) (w 0x6fc57e8af71185 0x171c2e185f106b6 0x21ec4e485af1506 0x1f042a185110af2)) (q (w 0x9dc0cb883103d6 0x7f40aa86fa9867 0x229a619cc33107a 0x170c5cd84f107f6) (w 0x14442bc887b0c2a 0x7ac37d81fd107a 0x1d02453c1971062 0x9d43a04b9b84fa))) (q (q (w 0x30661278c18986b 0x1fd461bc0bb13e9 0x64c27285df0556 0x176442241938a9a) (w 0x20f20c9c193049e 0x7ac1ca85b50b62 0x293c4f288fe9873 0xfca61dc15901fa)) (q (w 0x30ec40b4c3d8422 0x14343e08543082a 0x30ee0cb88310996 0x65c4188c23149d) (w 0x15f40c189aa987f 0x150c46188ff0d96 0x21ea0c1c3dd0f82 0x212441e864504f6))))) (q (q (q (q (w 0x115431286310d56 0x18240c18c3f102e 0x17141ee843906c2 0x8440ba83ef07e6) (w 0x15342a184e109ba 0x65c41884cb0a1a 0x8fc125824d047a 0x30643fa824f108a)) (q (w 0xf3c035832c8307 0x105430486310402 0x15340d781ab08da 0x2f0c21d89469357) (w 0x49c2bd857d014a 0x214040889f09b6 0x1ac19683951872 0x6bc0d5883d0402))) (q (q (w 0x14340f587c10a86 0xaac0cb88310996 0x13c2040c2b30fc2 0x56c50582db135a) (w 0x16d437d88490646 0x182404081fd0c46 0x132c28687c10a9a 0xae415581971062)) (q (w 0x2422040c2b30fc2 0x7f42db86fb072a 0x3012042c54d0a9e 0xe5416d84b1142e) (w 0x804035832d0652 0x10e43038085107a 0x20c40d781ab0102 0xacc3f082ab032e)))) (q (q (q (w 0x10ec13988c28103 0x30ec14c8a4f07da 0x205c04080bb02b2 0xaf415c87e11356) (w 0x1fd40c182ab0566 0x8fc60c871f108a 0x8f4126824b049e 0x14340f587c10a86)) (q (w 0x20c40c988250996 0x128430f4081832e 0x2e6c42440858a9e 0x9ac6118817010a) (w 0x7ac04082930536 0x171409483fe8103 0x1d0412789b90536 0x189441e8473108a))) (q (q (w 0x212430c862b0c3e 0x7ac2a7826b1736 0x80403c88a68253 0x182431286311092) (w 0x93c38f884508da 0x4a4149823d049a 0x7ac2a681af0356 0x205c0f58c248253)) (q (w 0x12a442441838252 0x4a40c1826b1736 0x64c4128081100e 0x2061a8834d0a9e) (w 0x1d02094c5e11049 0x3ac5b741839362 0x6bc2a787410516 0x21140c188490362))))))))) (q (q (q (q (q (q (q (q (w 0x201c3ce85dd1842 0x6fc26f40818102 0x21440b41838376 0x21243a0828b028e) (w 0x30d414c81b1035e 0x30d414c8c3303d6 0x7ac61a829303d6 0x177c41240818102)) (q (w 0x153c39741938a1a 0x8061458618832f 0x6c40d7854f0c42 0x93c112879c86a3) (w 0x56414d8351108a 0xd46040884103d6 0xd4440b86290401 0x21040d881af0a9e))) (q (q (w 0x56414c42018102 0x8fc125867686a3 0x2114490879c8953 0x1d022dac5d10bae) (w 0x306419d460781ba 0x1fd411281eb0f3a 0x210410088490b6a 0x14432940818102)) (q (w 0xbb407689ae8403 0x20604087808b6b 0x17fa310c65f0ce1 0x1d02329c5ed087e) (w 0x3074040471f827e 0x1cbe33b86d88103 0x211244fc57d1185 0x17543fa48a78ba2)))) (q (q (q (w 0x1e74127820310de 0x21be3c088a7044a 0x12c2453c5eb0c01 0x12143a0494788fa) (w 0x155c2aa88c29357 0x13602683028aab 0x2ec4d7c2b307dd 0xc64171880696df)) (q (w 0x1bec1eb805f032e 0x1f841ca834d068e 0x301602e89f69737 0x22d410a81bb0ce1) (w 0x150c02e80f513ee 0x3f207ac2030f82 0x2642e74c1981ae 0x1904054820701fe))) (q (q (w 0x137204cc31b056e 0x187a585c4e11616 0x153c127829504d6 0x30862f1879c983b) (w 0x12d42398c23983a 0x1fd425585f70c6e 0x21bc0ac84b7088a 0x15342a785bb072a)) (q (w 0x7da612c83d0102 0x19cc239867b0756 0x293c5f5843d183a 0x20942658a6515c6) (w 0x20f43e085430a6a 0xa6c14a81cf0a2a 0x5644378841049e 0x2cb427043ab8f02))))) (q (q (q (q (w 0xacc5048b0d1672 0x5643e08543088a 0x132c5278c1f15c6 0x56441e8535104a) (w 0x1e7443788410a2a 0x18dc61283ab0f02 0xeae43785f70956 0x13fc0bf89750e81)) (q (w 0x20c43c0854f0a5a 0x4021d5c83d0756 0x17c0aa8b2d8c0e 0x153c2dd83d30df6) (w 0x2625f5c0810a9a 0x7dc02f810113ca 0x28cc338866d0cf6 0x1f042a18a670536))) (q (q (w 0x93c300855f0996 0x2662f5886f1082 0x307605d82b313e9 0x281c2c38a6517bd) (w 0x150c13b88ab0532 0x17402c8a670f82 0x2cb638f8a65965a 0x2a5a612c66102ed)) (q (w 0x30e61598c33887e 0x14d44188b2d1049 0x21245f585090a5a 0x2cb641e88170c56) (w 0x1e02351c6a30769 0x1fd21d5c3ab165a 0x12d422284731846 0x205c31b8159096e)))) (q (q (q (w 0x14f42dd8395079a 0x17dc040854d0a9e 0xeac3c087e110de 0xf4c37d43ab907a) (w 0x18de0ac8155102e 0xf4c5cd8a651091 0x14f43f085090c6e 0x14d4412852d1062)) (q (w 0x2042dc85bd0f02 0x299641e854d0a9e 0x11143fa80991841 0x12d42398ab7096e) (w 0x20c44128a65102e 0x14f429685350fc2 0x14241ca86370f02 0x153c1d585b90b7a))) (q (q (w 0x26641e80810a9a 0x1e7405389e50251 0x1f042a180bb0172 0x1fd4221886f1082) (w 0x211408081030bb6 0xeae2a78a5b1062 0x29960538c190c81 0x10ac3e085431552)) (q (w 0x29444124ab78902 0xd741b087f50bbe 0x16c02b8ab70886 0x201c52d88310756) (w 0x1bec215848108fa 0xe541e884b7096a 0x153c3f0853d0b76 0x138255bc0810a9a)))))) (q (q (q (q (q (w 0x24432082b70052 0x1f04080810313ca 0x246265886f1082 0x23fc15980ab07dd) (w 0x1fd215bc7c10a86 0x190415b8b2d8bb6 0x2aa4048805d00b2 0x12da15bc7c10a86)) (q (w 0xabe1d082af14ae 0x10b6259842d1159 0x24402e805914c9 0xadc259842d0d36) (w 0x150c2658a4f055e 0x2460ac88450f82 0x19ea157c5d91049 0x7dc02e80590c7e))) (q (q (w 0x28640db8319056f 0xa6414a8a0705b6 0xf5c13b8c1700f2 0x20c429685bb072a) (w 0x2adc18382af0122 0x15341a683470a9e 0x188c42480810f82 0x2114318881702b2)) (q (w 0x240c1f74347907a 0x110c5c188ff02ca 0x64c09487f50f3a 0x16c02b88310a1a) (w 0xf441d58a5b0df6 0x21043e085430fc2 0x20428485bb10de 0xaba0c9c54d0a9e)))) (q (q (q (w 0x11f440381930a36 0x12dc25a842b0902 0xd1c28485bb072a 0x18c4424881702b2) (w 0x2042a6854f0c46 0x21144378841107a 0xc6c1598b2c8327 0xe541e986fb00be)) (q (w 0x12d44fe8848868f 0x20941a388170122 0xe5431b87e11062 0x142429e852d0a6a) (w 0x1e040c985b90b7a 0x153c41e8099108a 0x2a0a040c0810a9a 0x11342ff409184e2))) (q (q (w 0xde42bf85ae8133 0xd1e1e784c08327 0x1d021a6c5dd0f39 0x10ac2ff43ab81be) (w 0x10f44fd43d78bda 0x9a2216c4b3096a 0x30822a6c0d901c6 0x24543fa87411442)) (q (w 0x17bc12386008c6f 0x1bee125834c848f 0xa6241ecc35168d 0x65a48acc350e3e) (w 0xfc0c341978c4a 0x19b43328c2b10fa 0x184c30a8a550af2 0x2040f781f30a86))))) (q (q (q (q (w 0x27f60cb8849186a 0x201a510c1b71185 0x205c48a883d13fa 0x2eb43f0483d908a) (w 0x149c2988673104a 0x61c28086650a12 0x153c4d08b2b1062 0x1e0404087c10a86)) (q (w 0x2e5a293c5c502fe 0x137c2d681b7005a 0x20942a989b91446 0x20c42888c0f09de) (w 0xf8c2938849134a 0xb6c2e285c907c2 0x22040bf81d50086 0x39451c840307fe))) (q (q (w 0x150c0d887630356 0x2104040883d0f82 0x1d020d5cb4710de 0x214424883d10c2) (w 0x6ac403881704d6 0x1d8e2988c1a8a4f 0x34c10f82031841 0x7cc1494825937a)) (q (w 0xa2c042491584a6 0x6bc42f89a59092 0x201c41e88170362 0xaba0d5c5270356) (w 0x8fc1a642af8a2e 0x7bc21d839d1186 0x12d45ec829503e6 0x150c0ac83510966)))) (q (q (q (w 0x21140d580810f82 0x149e4228b2d186a 0x18da41ec1591255 0x6ae29381ab186a) (w 0x11521a6c0bb0699 0x193c35780610292 0xf41ae869b0d2e 0x22241be8027061a)) (q (w 0x10bc43c8b9f1152 0x1f042a1834d1312 0x2cb407288450356 0xa4461b4527908a) (w 0xd641b0835d0b62 0x7cc0f786748c6f 0x19bc2bf81931506 0x18dc22a86ab0d62))) (q (q (w 0x10bc04087c10a86 0x17743ce834d0356 0x58a0c9c8450296 0xb437d857f149a) (w 0x25a410a8611007e 0x17143ce821d043e 0xfb41f985dd0b9a 0x150c13b8a070326)) (q (w 0x21241a680810f82 0x21142938807032e 0x3d45f14193902e 0x64c30380fc81eb) (w 0x21145968845069a 0x65e22184b68327 0x8fc081803f01e9 0x2ec10188fd10ba))))))) (q (q (q (q (q (q (w 0x7bc2ee87d30f3a 0xa5414c8a0703e6 0x2043e08159186a 0x263a07ac193108a) (w 0x64e072803d0076 0xabc42280f51659 0x2044378841108a 0x130c1e7842481eb)) (q (w 0x10c13442af898a 0x2ecc6088222869b 0x150c2f58277090e 0x3941ed80f50f82) (w 0x2e405581ab06fa 0x1f042a18ba68a4f 0xf5c2a981288c0f 0x4a604080f50356))) (q (q (w 0x2ecc31f85c716a9 0x149c24b86070d6a 0xdf407a87c1027e 0x2ac0d583db127e) (w 0x42a293c1290172 0x26c09e810b8466 0x184503820b0467 0xcfc32d865104d2)) (q (w 0x11340c98027061a 0x268c4548889173e 0x39449f837d0a4e 0xf6c0d587c10a86) (w 0x149e40380f50252 0x21f40ec8a450ce9 0x11342d585b10bde 0x1a6c54585591766)))) (q (q (q (w 0xdf40c986470c82 0x2e4072893f0202 0x6ac3e085430156 0x3d43ce812907b6) (w 0xeac07e46078102 0x1e7440385270c0e 0x149e33686648757 0x1e72303c3590b61)) (q (w 0x16aa1d5c3ab183e 0x18de2ac85ff06b2 0xeac37dc20d0451 0xdf418a43ab90de) (w 0x169404c88c2900f 0x150c094829903de 0x3d4040870d0f82 0x26441287f48133))) (q (q (w 0x299c61a86110afe 0x17ac04081ab08e6 0xde4403409981ea 0xeac04c88168253) (w 0x6c40d789a50e3e 0x1fd204cc3ab102e 0x10e4261840f10e2 0x168c12786351116)) (q (w 0x205c2fb81ab08e6 0x182c04c879d0756 0x6be437808101ea 0x6ba0d8c527030d) (w 0x1eb43a041af8266 0x2643ce80f5049e 0x1c7c14a41af835e 0x2124042826b049e))))) (q (q (q (q (w 0xeac04c879d035e 0x6aa042c0f5102e 0x185a04cc0851356 0x153c04c88490c72) (w 0x17dc0d584730b46 0x20407a80850956 0x9c433a408590de 0x1d8c3f0409984f6)) (q (w 0x214288851d1062 0x21bc42080810f02 0x2164f289888103 0x88a07ac3db1765) (w 0x170c27941ab82fe 0xeae1bd88c2835f 0x11fc07588810f51 0x150e23a88c28a4f))) (q (q (w 0x16d22a7c4491565 0x76427945b5830a 0xacc450471f83aa 0x23842e689128e83) (w 0x1e0606086408ec7 0x1e761c083790b5d 0x186a3e0c1550fa5 0xbb420047e18c4a)) (q (w 0x201e2a682690feb 0x205e15c8a5707d5 0xff4412c37f1149 0xbb40424831891a) (w 0x1a5c3578454810b 0x115619b84548d5f 0x2bd2420cb5d07f9 0x30e41784845887e)))) (q (q (q (w 0x21261348695067e 0xfaa437c55f0c01 0x9cc4ff48818572 0x3f42a68b829143) (w 0xf6c1f684af08f6 0x82c0a482329227 0x19441348061140e 0xaf40c9833f0cb6)) (q (w 0x2e7c217835d0566 0xdf41f683ef10f2 0x39443183db127e 0x263e2f786008467) (w 0x18424d2c5ab1075 0xc3434349ab84ee 0xc3448149fd804e 0x100407f837d004e))) (q (q (w 0x12bc0138102948b 0xf6c1f783ed1226 0x218c2178a449227 0xf6c1f683ef06ba) (w 0x296e53984b6948b 0x9dc5e684ef0445 0x18fc5e786b5092e 0x7d42d84a6586fa)) (q (w 0x2a0e1ab84b694e7 0x296e19f8b8314b5 0x1cb2559c5c71765 0x3d419f4ab781be) (w 0x2bd6243848d0bd6 0x2cae12581710431 0x2e62437c25310dd 0xf341914b2d8c56)))))) (q (q (q (q (q (w 0x17643cb4b5d8a56 0x90c4c74b978f46 0xad416e8be89733 0x11042278be89737) (w 0x1a8c18d40bd817a 0x152c2a485ce975b 0x28762f98a1c97c7 0x2a4a5f5c5810c29)) (q (w 0x1a6426645218a42 0x113421f869a9527 0x9bc13c8670981f 0x115619784549823) (w 0xfb41f7835d0d0d 0xab41728b9a982f 0x1abc1b086069737 0x26a303c79d0856))) (q (q (w 0x163c601409b81d2 0x306e24787389807 0x2b405e4c1f88f6 0x2f60748a04815b) (w 0x6ca502c0230635 0x20446e41b38102 0x98e040826291bb 0x24ba130c08104c1)) (q (w 0x20400a492f8102 0x660408018802b 0x2a2200ec0810039 0x2045904a898102) (w 0x2c8651688428103 0x1dac3b28c030ebd 0x28ba610c16d0eba 0x543704a2f8bde)))) (q (q (q (w 0x30d61be8ba69847 0xfba61dc2730ce9 0x7436240ad815a 0xf041db8081002a) (w 0xf041db8a1a987f 0x7400c86dc9883 0x14b453c4c43802a 0x311605d872c94f3)) (q (w 0x594623c20316a9 0x308e00c8c229893 0x15ac2724c4b803a 0x1a72626c53502f6) (w 0x2852627c015003a 0x18242ec8b850b66 0xf6c62445b3898a 0x19040768a42942b))) (q (q (w 0x290e13980bd0532 0x290c5188b390ce9 0x312612786049487 0x3d4302828f10f9) (w 0x9a401e840090fb 0x2ac2a6810118a3 0x11ec19f83db02b2 0xfac0158a3508ea)) (q (w 0xd7c43e4a3587b6 0x84a43ec3db07d6 0xd5c4b542138b8e 0x22241ed83eb146a) (w 0x37c6288bd692d7 0x2e9c19f83db0156 0x22845e74a35800a 0xfac0c9830d1202))))) (q (q (q (q (w 0xf6c2008bbf1462 0xa6c0c1867498a3 0x21343e081f504e6 0xc9c2e7853d0412) (w 0x193461f84cb00c2 0x191c4fe87e7179e 0x1540c9830d0c76 0xb6c07282ab0202)) (q (w 0x2284338430d927e 0x7cc2ab85b08c9b 0x19041d882090c9a 0x132c04286a90b9e) (w 0x14f441b884d100e 0x30fc035832710d2 0xaac267890713ae 0x1c0449f82db01ca))) (q (q (w 0x2074055830d02aa 0xf6c1f588890056 0x13b433b82a4810b 0x2ec42e7827309a2) (w 0x1002049c093017a 0x3ac4c280bd069a 0xa965d3833f04ea 0x21f435b86bb1485)) (q (w 0x171c3d480e5092e 0xccc197802b01ea 0x24fa186c3db07d6 0x13461ed834d86fa) (w 0x21242b083090b5d 0x27fc36681d7179e 0x88c02186411202 0x3144080828f0522)))) (q (q (q (w 0x2efc07284010126 0xa9421883d7108a 0xac002896b09a2 0x28c444483db07d6) (w 0x2224002896b061a 0xc262f0882a8127 0x28d42148431010a 0x25ac1f5802b000a)) (q (w 0x1e1c49f837d1112 0xc22042c3db0126 0xfac04980850572 0x13b40c3408587b6) (w 0x8fc1258674861b 0x13b605d87a28863 0xf6c04283ed0126 0x24e12a8708810b))) (q (q (w 0x180a326c0bb0f29 0x1aee26d86a98426 0x1392380c5dd0109 0xb9420045678ace) (w 0x123c24482a49093 0x5400e8730854b 0x132c27044898032 0x228605d879e90fb)) (q (w 0xf6c15c82a51889 0x2ec3cb42a58056 0xfac00282a50bb2 0xf6c38083ed12d6) (w 0x15dc30e4085810a 0x3b60768848854b 0x29a380c53d1661 0x212605c81010326)))))))) (q (q (q (q (q (q (q (w 0x1114215800501ca 0x21423d8443095e 0x240400289129203 0x142688ba69203) (w 0x1346042844d0856 0x283405c819304d1 0x25ae07588790202 0x190405c82331489)) (q (w 0x4b405e82230086 0x4b6075894912d6 0x14247833f0d36 0x1344042842b089a) (w 0x172c40b830889a3 0x1abc3a383db0f52 0x10ac268894906fa 0x2e9a184c005010a))) (q (q (w 0x39407e837d026a 0xc2422780b51292 0x177400280850856 0x90c14a43099202) (w 0xcfc0968ba689a3 0x10ac222844d181e 0x4b64a4837d010a 0x12bc22188491225)) (q (w 0x25241be80e50856 0x172c40b8b96895f 0x2d4357872d15ce 0x10ac1ed813310f2) (w 0x4b4257894906fa 0x181a40bc0850f16 0x5540fa8879016a 0x10941e786e9095e)))) (q (q (q (w 0x2cb426184c50f3e 0x12bc3ca8625102e 0xfe41f2812d0f46 0x21421c84730bca) (w 0x182184c3090f16 0x4f415982bd007a 0x3f4522840101fe 0x303c5d3864f01be)) (q (w 0xfbc22684450856 0x8343268c1b07b6 0x21422287b30612 0x2f4085809a895f) (w 0x85c1f7802d0c82 0xf6c6238203142a 0x834622410b8cb6 0xc245a1847f1226))) (q (q (w 0x8cc0728a44902f 0x10ac60f86ae8467 0x1ecc1ed83ef06ba 0x240606f8b489093) (w 0x205c32688490e72 0x12bc184820d010a 0x1afc0b283ee895f 0x10ac5d3849706ba)) (q (w 0x1acc08586ac902f 0x311c215881708aa 0x14096410b87b6 0x199418685ce825b) (w 0x2bc50a863f0bea 0x9fc1ae83ef0182 0x1abc1108401050a 0x42c24780eb110e))))) (q (q (q (q (w 0x12ac042842b025a 0x80c1ed8c47095e 0x5e2085c309000a 0x17d432e85cf09aa) (w 0x95c04d82690c76 0xfbc0168245022e 0x2fc22888b5042a 0x311c10180050216)) (q (w 0x21421583db0612 0x2ec2ee87a4810b 0x4b442a87d10466 0xe2c30b4085810a) (w 0x42e52482968137 0x16fa08bc1eb1171 0x2b2096c3cd0a7a 0x11041ed82dd1736))) (q (q (w 0x9160168c16815b 0x2e3212bc24b17ed 0x303c1f54085810a 0xa1600c8c4e84ff) (w 0x58e016824b02c5 0xc2613981ef0531 0x2f4186c1d5030d 0x223439644559762)) (q (w 0x2b40f98606895f 0xaec178858907d6 0x19b434986d915ea 0x19a433586730c7e) (w 0x82402181870cca 0x87c11184ef03ae 0x2b61ed8401179a 0x281215ac2b517fd)))) (q (q (q (w 0xbc42c483ef0746 0x18fc34986d90576 0x1994334866b0ce6 0xdfc27781d7030e) (w 0x3a430a8c2b0be2 0xff40208277115a 0xaee042886307b6 0x17d605580b904d1)) (q (w 0x2b2303c1b50535 0x2d04246848708fa 0x3940428277017a 0xff415082ba810b) (w 0xa4a042c3db010a 0xa4a056c61117f6 0x6ec0bc42bb9466 0x1ab62f088228cd7))) (q (q (w 0x1ab2359c0850566 0x2992356c3e91502 0x2fd43598193004e 0x111435683ef01fe) (w 0x1efc19e85450bfe 0x82c3cd894901ca 0x15241ed854b0b9e 0x177442146ad810a)) (q (w 0x2e34042879b0d5a 0x152c1ed8b5a8d5b 0x21635680850a92 0x1d12356c0b50e41) (w 0x26c439646b388fe 0x4ee09d872c8f7f 0x1cb240bc35d0d5d 0x11743c64849950a)))))) (q (q (q (q (q (w 0x130c5de83bd110f 0x46a45cc62b098e 0x1e32489c13f01ca 0x1324251849d08d6) (w 0x57431583d31172 0xd361a68ba69173 0x56449f8add096d 0x1ab44d1496b81ca)) (q (w 0x13224c2c72107b6 0x241a4ebc63107a6 0x15e44d94a0587b6 0xa5e0fa82969367) (w 0x2f3a50ac9b10e79 0xfa44f74a358086 0xd3443149bb9376 0x3941ed844d087e))) (q (q (w 0x2b764038b829487 0x13ca57ac44507d9 0x2f1a2bec57d0302 0x11ac00e4b2d8ab2) (w 0x170c5e14b4988ba 0x894446874496b7 0x244c3a24b97810a 0x1f9421288b90dfe)) (q (w 0x214c40d83f907ca 0x13fa45cc085130a 0x18ac2c7812d031e 0x2e44ff412d8a7a) (w 0x9d450882530fea 0x20d43a28b93027e 0x214c40d88b9025a 0xf6c042822501ca)))) (q (q (q (w 0x26ea096c085112e 0x154c3e3866102ee 0x94c43187c78172 0x11340728a431726) (w 0x22e609f80fc8feb 0xf6c3fa8b8d069a 0x1fd621f844d01ca 0x1f1a1a6c3d70699)) (q (w 0xf6c1a68b9304a6 0x256c10f434d8aa6 0x1fd4570855301ca 0x1f1e0428225000a) (w 0x1fd62d8837b0b59 0x4b442587c71129 0x2144148005172e 0x214359412d844a))) (q (q (w 0x89409680e510c6 0x1ace0998878825b 0xfba3e3cbf50e89 0xf6c1f54895804e) (w 0x26ee09f8744930b 0x24fa096c5e10259 0x3b42fa833f05ba 0x3b621f844d07b6)) (q (w 0xd324ffc13f0e59 0xf34396879f1362 0x10842268439097e 0x1e843ca80ed0f1e) (w 0x1e92076c473010a 0x1e5407686290f7e 0x4b400280850f42 0x3f2076c0e510c6))))) (q (q (q (q (w 0x1e5c07280ed13fe 0x15408040ed825a 0x12441a6879f0dd6 0x27fc4c282ab0e5a) (w 0x108429f83db1102 0x140728a050f1e 0x21409687a10f2a 0xf6c07683ed168e)) (q (w 0x1e84449812d0f2e 0x1cb2076c12d010a 0x4b4076834d84ea 0x17c0aa810081db) (w 0x2206489872c8f7f 0x244e072847310c5 0x4b43d085d301d9 0x111444940ed810a))) (q (q (w 0x21409687a101da 0x3b609680ed1092 0x1e32096c46b110d 0x308a443c49d0946) (w 0xc62502c45d1692 0x11a46254a4380be 0x9ec15d4b9788b6 0xacc4ae89b88577)) (q (w 0xfa410a495d8aa6 0x93c58c8b9b9892 0x76a5dfc2030aa6 0x3fa4a9c24f12a6) (w 0x22343a34bc380b2 0x2fde16d83fc978f 0x15dc2804bfb8652 0x305e01689f497ff)))) (q (q (q (w 0x28d25e3cbc710a9 0x1004431822106fa 0x2fd43a34a3587b6 0x1d1a60fc0bb1837) (w 0x15fc4614c238e1e 0x113421f88c29857 0x135626a83ee987f 0x12c2608c6411821)) (q (w 0x55447848419082 0x311e1e384c8988b 0x2cea627c05f01f5 0x4fc42e4b3b8842) (w 0x314e3338bf898a3 0x315617682e917d1 0x1f4a5ffc2db17fd 0x92c0bc4c5782b6))) (q (q (w 0xfb210bc215042e 0x25a240bc3ef102e 0x58e05d821502c6 0x2f921d7c1f5075d) (w 0x9b461d4be58afe 0x30ee13e88c884db 0x86262cc23d024d 0x862122c9f5048a)) (q (w 0xe8c3574c5b804a 0x39462887488747 0xad614f82b498bb 0x184c2c0857f16b5) (w 0x212a5adca1d0c2a 0x1a5262fc8290a32 0xf6c1f6884102ca 0x206428b88109083))))))) (q (q (q (q (q (q (w 0x318e2ec882898c3 0x7400a80190d81 0x319e286877c98cb 0x19ae4a8866b10e1) (w 0x21445a84d91151 0x209c288882098d3 0x31a605d8c6898d7 0x1702489c9131549)) (q (w 0x44421b4c6d92ca 0x183c13889ac98df 0x18342d742718c26 0x31ce0f7843098e3) (w 0xdca44fc57b113d 0xb1c23883c500e2 0xcc03943c58ae2 0x1ce20a8bc48067))) (q (q (w 0x14a2238c35d1479 0x18cc59d45298c62 0xa8e15188fe947b 0x272247fc3e11795) (w 0xa7c34349c98a22 0x2cee1508bce8d0f 0x240a4fec2a113f9 0xa846034903853e)) (q (w 0x2cb62a28b2c978b 0x31522aac5450aa9 0x3746284bcb8542 0x227e2a3889e979f) (w 0x16ca487c181121d 0x1c22a45b388da 0x11561518bae800f 0x299251acb411469)))) (q (q (q (w 0x143c5ce4a658542 0x27f601e89fc973b 0x16ca5d7c25b17f9 0x15145dc45b38c4a) (w 0x2ff6542872a9773 0x1e92603cbcf0e71 0x2f3c3994c5198ba 0x55402f810298ab)) (q (w 0x1f1e2e887c698bb 0x31d61e083b70029 0x163263bc14b01f9 0x128c589458d8e5e) (w 0x2c4e05a87088e5f 0x40463cc055064d 0x31f605a870698f7 0x24fc11180431675))) (q (q (w 0x2f41ed80b901ca 0x1f1c05d87a098ff 0x7bc33b47c78ba2 0x149c3a24c8183e6) (w 0x1f1e2ee87c68a4f 0x1dea633cc670ef5 0x8aa641c7730a36 0x10ec5e24c858bca)) (q (w 0xffc02088410886 0x2fdc27e484187b6 0x123463f4bf788e6 0x29165c680e5148a) (w 0x2ca41fe83771081 0x1e943a48bb50a36 0xfe441688470fa2 0x210640f808507b6))))) (q (q (q (q (w 0x2ca62c78bf71549 0x14241ed88410c46 0x21063e384e7010a 0x21043188b2918a1) (w 0x1f1c042850907b6 0x1e5c28687989083 0x22ce45988129653 0x1cea5dacc690f8d)) (q (w 0x21045948bb50e1e 0x12ba420c7c7010a 0x12be2ec88411266 0x12ba274c4e907f9) (w 0x64c59d44af8bba 0x24fc080884188f6 0x2e40ac8b8d01ca 0x1a1a499c3db0156))) (q (q (w 0xf449983570a1a 0x24fc4b58101096e 0x214055815901ca 0xf6c1f683eb0056) (w 0x1d74286875e92d7 0x146c28687dc976b 0x1f6c28a882097ef 0x163c27f4bf797ee)) (q (w 0x13f227fc16d0ed6 0x145c3a14c518552 0x38c06c80270d0e 0xd7404280fd0206) (w 0x2fd41ed83ef07da 0x56404289d9060e 0x276418384e71266 0x1a1e3e384af010a)))) (q (q (q (w 0x1d0a4efc9df18d5 0x31a6042851717ea 0x12bc6348bf50e75 0x1f844634c698f8e) (w 0xdf463f826b04ee 0x31a45c6893f08e6 0xc1c1ed868718c2 0x12bc4ef84e713b2)) (q (w 0x1d72257c7c7010a 0x1e62343c7650a2e 0x12ba3e3c79f0a22 0x14443a144af8bb2) (w 0x2ac05c8adc918f 0x2064419885b12d6 0x204a42dc3db1076 0x2cfc42d85111266))) (q (q (w 0x14443ee485b810a 0x2fac33a49338fc6 0x5d43b84add8132 0xffa595cb2b0432) (w 0x4fc3954c6981c6 0xa54639829898d7 0x16c263fc09918e7 0x6ca643c1bd036a)) (q (w 0x7cc04c41dd83ba 0x90412886749913 0xa54644829a84a3 0xf842f884329913) (w 0xd8c16a4433890e 0x323601384e09917 0x31fc644819b0861 0x15dc6098c308337)))))) (q (q (q (q (q (w 0x3940d580e5179a 0x304e1e7832c8357 0x19941f18be30cd9 0x6ec116818717ba) (w 0x23940ea80250326 0x22d46008221173e 0x199607280050406 0x862336c0c70dc1)) (q (w 0x1e52303c24b0c0e 0x106c5ab4b9f96a6 0x2db60ae8b6c96af 0xc5a63fc1590529) (w 0x17441144c8986ae 0x324609f8738991f 0x2b9a649c10f0039 0x21042004c958406))) (q (q (w 0x2b9c3a2484187fe 0xf841ff4c978406 0x2e9264dc4871933 0x7d43734ba587c6) (w 0x327e1268294993b 0x208a546c6771519 0x37c5a84ca18a1a 0x328e075840296a3)) (q (w 0x329637f805f0fc9 0x2a924b8c1a512e1 0xcc0444ca7893a 0x32a60a4811a8067) (w 0x2945facbf50e61 0x24ce59f89329957 0x30c44b6826b0549 0x195403a42a581ca)))) (q (q (q (w 0xa94239840280eb 0x7cc13642a581ca 0x226232ac29b052a 0x211a174c57b05d2) (w 0x15dc2dd445788ae 0x183c0ec8588995b 0xffc0208bc48b13 0xfec63d4caf87fa)) (q (w 0x2e744174c7b85b6 0x151c4d24cb18a8e 0x75c58049a58a8a 0x32c45ce89d10ce6) (w 0xc5401382c293a3 0xb8c15242c38632 0x2c0603f829a854b 0x3232334c6930cd1))) (q (q (w 0x138a349c99302ea 0x1fa25cec025004e 0x143439d4c8d8a3a 0x32ce28e87329963) (w 0x28e651c84eb0805 0x1d0a646cc8d109d 0x14543f44cb39966 0x14543c74cb59072)) (q (w 0x316c0814cb78f32 0x32e6572872a98b7 0x2eaa65dc0b104a1 0xfec2784a0f941e) (w 0xf0c00a43fb8b86 0x52c64f4bab8772 0xd1e0ae8346993f 0x13de4b6821b09ed))))) (q (q (q (q (w 0x15e443d83fb1191 0x25b4306840287f7 0xc5a306c0e51862 0x1ad431f82b100ba) (w 0x151c1c08497174e 0x25b4201827507c2 0x16d4507893f000a 0xac65ca82e301ca)) (q (w 0x6aa2dac1eb0675 0x2e4c395463f84ee 0x2c44c586468d6b 0x1d7428d875490f7) (w 0x7dc32286789193 0x23464688b5a92db 0x262e28c82b31571 0x140a507c15d0989))) (q (q (w 0x26925adc2f90a62 0x1e6a65ec83b0752 0xacc5404cbf83b6 0x4fc13e892a9983) (w 0x15242a3874e9987 0x331629784fc8e9f 0x76a663c14710ad 0x9d46164cc98aa2)) (q (w 0x332e312859c985b 0x28411c811d0225 0x71404f80368473 0xc8415481a90392) (w 0x10140288573063a 0x28411c86090bb2 0xacc2878a50806f 0x7d428b85b0813f)))) (q (q (q (w 0x10220e2c8011012 0x15cc0d381c5006e 0x10dc08e86090aa2 0x17642578395068a) (w 0x12fc1e7815f079a 0x130a01bc45b0986 0x71625f83cf02be 0x71408e806d0c11)) (q (w 0x15e428883950986 0xf3c37e86f70e06 0x1cc2ce84bf079a 0xf3c01b86f3066a) (w 0x116c25f834b079a 0x1441814037895e 0x2fc12689f480db 0x17c05d8102823b))) (q (q (w 0x71637987d70f26 0x43e22d810f1545 0x177408784af0389 0xdc261813302be) (w 0x71622d84bf07a6 0x12bc39b8aaf0e29 0x6a42ec85728643 0x28411c81130c12)) (q (w 0x57419083350812 0xd2c01b81c507b2 0x130c09984bf068a 0xf4c0af403788b6) (w 0x18240d485d90ae6 0x102405082390226 0x116c25f84c3068a 0x202a087c10f066a)))))))))) (q (q (q (q (q (w 0xdc257810f0ba2 0x1f5406f811a806f 0x176c39a86f10fd6 0x46e42b87348227) (w 0x1c4a0d4c0371181 0x176c39a87eb16a2 0x4cc089815d0352 0x43c01b845b0986)) (q (w 0x1bc409988f0821f 0xf343fb84c3047a 0x12fc08783cf0bb6 0x29ca089c03708b6) (w 0x277408986090aa2 0x1bc43fb85d9117e 0x43c1e683cf0bb6 0x116c25f8395006e))) (q (q (w 0x252c5998796806f 0x17341038244821f 0x55409f86e28227 0x1e4425787928353) (w 0x81e2ed8774838b 0x294211cc2f50809 0x105411c42458566 0x15443244239893e)) (q (w 0x30dc11e860907de 0xa9c5448b5c8643 0x7400a8abb1886 0xc0a1ecc4150032) (w 0x2de22b9c3830032 0x126c01b48bf893e 0x23c607788a29183 0x252e4528bff07f9)))) (q (q (q (w 0x8e080802301f9 0x26460c282ed1321 0x2f420b9c17309bd 0x19c24eec2530486) (w 0x1f82539cb391462 0xe452647e18942 0x2a8e58680fd0206 0x14e29080531805)) (q (w 0xa8a557c43d067d 0xfcc1f68039004e 0x13d2599c0fd0206 0x2794080803b007a) (w 0x82401d8bde89eb 0x87c11180230202 0x10125a8ca0715b2 0x2b943984b798552))) (q (q (w 0x19dc368856497ff 0x33360a387348acb 0x5bc2e38cc909c9 0x33261278219042a) (w 0x333e25785db0fd9 0x1d6417c816d0a05 0x129c2528c4a99a3 0x7162ed81c499a7)) (q (w 0x1ca266ac45d06a5 0x11ac66a4cd784ea 0x33664f0888a99ab 0xb0e2a985a90585) (w 0x12522d4c36117e1 0x12845c2489d913a 0x2f3613b8bcc970b 0x136c1fb84390c09))))) (q (q (q (q (w 0x2bf457544db8556 0x1294253835295d7 0x2e462358b9099b7 0xc0a057c0af0f01) (w 0x17643b447818706 0x287c4614cdd8bfa 0x1d4426884490bfa 0x10ac0ac82950ec2)) (q (w 0x287e1a881ef03e6 0x301607e8c050205 0x10c466fc5dd0e99 0x10c63b087510d32) (w 0x176c35e89670ead 0xe041be85ab19ba 0xea400b80130036 0x110c2ed86c299bb))) (q (q (w 0x287c3b48cdd0862 0x2584215835103de 0x6c28e829511e6 0x5641d480170026) (w 0x10c42e887668863 0x3376112869c943f 0x338600b80130036 0x20f43b44ce38e9a)) (q (w 0x33743a64a1f943e 0x5c00d8013143e 0x10c666b84310ece 0x2196156855910c9) (w 0x1ca229bc5370d39 0xbbc278469d8282 0x2ec66f42ef89e6 0x335e06e8730943f)))) (q (q (w 0x4c34e8a1f01fa 0x176c3ab80170036 0x19dc34682be8d3b 0x18144c784450892) (w 0x29a40e781f30056 0x1d840ac8c7f0536 0x4c3e585170862 0x1da42a980170036)) (q (w 0x564184498f8d3a 0x5dc2f7865d0c8a 0x2e451581bb0bfe 0x263c2f18757088a) (w 0x1f2c28b87610e9a 0x154c00b801b0026 0x2f7c69d0ed2 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(3,161635055099923),(4,121502545084448),(5,1121523315238314152),(6,207993875794555023565875363844),(10,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(17,2147663877),(23,66498890031625530464845957),(25,515042602433362833698198765704),(26,108312969494662),(27,9445872500154973249752),(35,127558852092039),(38,1035941177416278159),(39,72845344589573134576918664),(40,122060287959175),(41,1148550411634647175),(50,9150490364358582894712),(51,8301940153461960220805),(54,69521425955105635424600263),(57,1040455223679312073),(58,14610172612438741082118),(61,77380661308244735987212496),(64,1013429776953188487),(66,66527433515093),(67,62871706505693199774892168),(72,8523726907),(73,92369446740029),(74,10404368998033204142103),(76,1819524075560099884),(77,1153061707239252167),(79,486445391383535689),(81,140204444623079),(83,20605184100368234123130393486312914948),(86,906210496653181138926179958844),(87,14647097636781151133702),(88,1823994134915096582),(94,5838979091),(97,468430992672219143),(118,6235476935654773530676),(120,572025877857533981),(122,563017029469773901),(132,436899197338517535),(133,31435871794157193961791520),(134,77380661380308926490812592),(135,564561110846428449288239874068),(137,2028451431934945550567630908325894),(139,12819243040),(141,116553870180384),(142,46733808017437),(146,7564052382712138514580),(148,468426593351049284),(150,9150598491985956544632),(157,810701262730567709),(168,436899746758762513),(177,247613700076690814737525653510),(178,15089819494550180372486),(179,1153061708514517182),(180,218259904036963),(185,3984965149814423920645),(187,1315079681447600132),(188,1315106069726666756),(193,468429893160902701),(195,1324114368627269638),(197,1044962120431894662),(198,574473697957081921931403395206),(201,5838544903),(203,436895898468458528),(205,14905541230839514701856),(209,307041168527758110209454997532),(212,1179681),(213,1044962115666501694),(215,554003234286264358),(216,32040297616812779986280454),(217,102266259734690),(225,9445818464106941382829),(226,139102583685172),(232,1807992606000289103894),(237,68727664902197),(238,860289795288826018),(240,105014636109975),(246,2271773491464582780496249394085892),(256,8486502191785355886792),(258,46733271195701),(259,16979918932),(265,67623992074276),(267,10773348928149528936452),(281,477429394961874964),(284,123709488226505),(290,3984965150914137202761),(291,68726724976693),(292,68725651234845),(296,1819512527667970077),(299,55528894382125),(304,851279847053607069),(305,1139514621251829917),(306,68725651431484),(308,1842008532686258180),(310,222108462866476),(312,314473646016437503046470615084),(319,980486293956976729561779175490),(322,119860593524904),(331,508940846780121105),(334,80273342496835),(337,32039670540121858879045636),(338,9445881440825787473993),(339,887298196832829572),(340,896305396087570564),(343,5192910944804581875748044407046289),(344,4649047937567345533001),(346,262470492295739760873408970758),(347,2271810634803806764752605657825289),(349,69827176136751),(351,11953868503918762827780),(352,11953940561512800755716),(353,53836269410296945255788731606604759089),(356,70125667467949770584162437),(361,954875284611965060),(362,1026932878649892996),(363,1026937276696404100),(364,1026937276964839556),(372,4169432591651232735311),(375,807170154911494033511581073480),(376,12027736546106405347334),(377,12027736550504854511622),(384,963883583378350214),(385,1035941177416278150),(386,1035945575865442438),(388,7583686688),(390,1324114369768120326),(400,5192923322689463487431827654090772),(408,77380144857966262831538351),(410,1139534415481462938),(413,8523317296),(415,15053020595190753755202),(417,923326993851793540),(419,68010268698602296885616785),(420,932334193106534532),(422,12080111668),(423,986377388634980484),(424,6510067760),(425,119860593524899),(435,9445818464106941358256),(465,168798831488399070400004514319924462108700),(466,508960090381459488),(469,2251609936497483573855380341899308),(470,508967238012313617),(471,508966138500882449),(473,2271892346101135253292025345753104),(482,9335083938325132976273),(485,1062977070777794597),(491,68726725271643),(492,4564081967666118052877509807964262),(504,77380661380308926557970608),(509,38387564205356126589927447),(534,1010196855158174857030877593632),(535,52232909922324),(536,89617781760073),(537,572007736318550042),(554,170158797759864815615706548080821821030404),(555,17046528094),(568,3431418694817707868166),(580,119860593524766),(596,1842030525804879918),(599,16979255381),(614,222108194734179),(616,68723637968928),(618,3726688205987186515988),(621,534854477731978009061391564837),(628,4095650118955552137298),(630,1135006070466060309),(634,36573843430036157654892551),(635,4058752127208035762239),(636,17047691390),(637,1144030862040858677),(639,1085495069048594558),(642,8781695141207319584934),(656,1148550411634647238),(657,1121523316177813670),(658,1071983720276877513),(659,136347495702615),(660,9335137996365679403184),(667,8597214173174036480132),(673,17614238573116594006839822205619388460),(678,1842020080779714564),(679,563003284902903825),(682,279807395833728110513388732462),(688,13429734148748914294828),(689,13429788193594314162220),(690,307042076882518952194490089516),(691,9335137996365947764900),(697,8486484173537817460935),(698,1135037413527748780),(702,508963939410526255),(708,906210496653181138927253831743),(709,13503584177088541343790),(710,311994441502579288907440308268),(718,9445881515601102094542),(719,1144046262788145326),(720,1144045712428351662),(724,2211045119104011747347490360803356),(729,631425892895669301145259712660),(730,11879309372),(755,1121527164670107745),(759,74959414963637327885664277),(762,1842018981268070406),(771,29140078297108),(774,572014334193623110),(784,1319612968828518444),(790,436895898602283028),(795,4612235519711716900941),(797,1751936540138848260),(798,138546787393569),(799,127558852010071),(800,1787965337157812228),(801,563000534983155732),(802,1751958533056086060),(803,1823994134176776196),(804,486445941139333188),(805,3984965149814021595204),(806,1008905279020638229),(807,3252489),(808,3350793),(809,68726725238869),(810,1819516378978680864),(811,122604070322238),(812,3318043),(813,3350811),(815,3252517),(817,3350821),(818,56080931921940),(819,3252519),(820,2679079),(821,1315106072478261252),(822,64381941429492603098791988),(823,14352044320389790793794),(824,1783483730447679532),(825,14499618272979467206722),(826,1819512527466643500),(827,1842030525603495980),(830,4094124070),(832,3219773),(833,69826371133471),(834,80273342496875),(835,1080989265834221673),(836,3252549),(837,3318085),(840,3252551),(841,3837377684773577949189),(843,14794766178158820032578),(844,14942340130748496445506),(845,14610298737421724516418),(846,16979877985),(847,9408924968811891458255),(848,3252585),(849,2271892347914856037619194541916176),(851,1148541614803345562),(852,563000534983155748),(854,1116978477548609557),(855,2515281263158786803703400460992540),(856,3318109),(857,10805239828),(858,1376316),(861,37782953708079374922121269),(862,1026900988382969956),(864,900800198816596040),(865,954843394345042004),(866,1134987379439861884),(868,1143994578694602878),(869,307042983687519092713074475052),(875,1080944183911415920),(877,963850593599782998),(878,1035908187637710950),(879,1008886589873487968),(880,810728206269186100),(882,657604719426961424),(885,72846340934460285912645768),(886,309519165997544756919897989124),(893,2031669),(896,77380144848953015792959657),(902,68727664943149),(903,5838905375),(911,468430992672546863),(915,563003285574426644),(919,77380661308242536359862432),(920,80273342496798),(928,3837377677628765970468),(935,544994385696727110),(937,3837377668281373466660),(945,53332018634781),(952,2150098844208105591415719610859524),(960,1035942826683719814),(966,1117012568181407864),(974,508963938873499696),(980,5838880799),(982,69823015157791),(984,563012082606874641),(986,72846082639502610793832584),(988,8486403092793753395252),(990,140754602934458),(991,4899127313),(992,7583809553),(993,2150168177918503742550628840783876),(995,8855473082259047522356),(997,1116972980930379896),(999,8855473082259450224692),(1001,62126567981073),(1008,1148557008301646014),(1018,508966138500735024),(1027,123616465476733269268643844),(1035,20605184107795874617124120365495451668),(1042,572025878461669447),(1048,572025877991931983),(1054,68725986803765),(1056,2069045966237253913933491984211972),(1058,68725584339004),(1060,810701265415364660),(1067,4026794015),(1068,8523235350),(1069,594280740356296701540376789013),(1070,46732801212438),(1071,69827377741886),(1072,69827377741855),(1073,51682885672982),(1074,4612194975768520532041),(1075,69825297276990),(1076,69823140833611887920095368),(1077,112163407962244),(1078,53332152991775),(1079,68727664844845),(1080,5704745013),(1081,1148536666665377990),(1082,136904230830164),(1083,8855464075059792781364),(1084,5838733332),(1085,122406432757871135072337926),(1086,468430992873914404),(1087,8523620439),(1088,810695766581870609),(1089,68725315903517),(1090,4161183766),(1091,9408956494009484279928),(1092,50583374045204),(1093,69827377725500),(1094,69824827531295),(1095,1013428127551529110),(1096,4026966045),(1097,16711122996),(1098,382851049645481989),(1099,12147720312),(1100,495453140528439366),(1101,8006697641899207491636),(1102,2150173131189928875084353894891550),(1103,279808000370424893023302664236),(1104,1080962874132307989),(1105,1040450275608436886),(1106,69827377872990),(1107,69827377856572),(1108,47834460618772),(1109,69827377872958),(1110,8523825246),(1111,8523849822),(1112,77380587521269540660617424),(1113,8486529217774857560160),(1114,3557064724),(1115,8117540287063462060180),(1116,2080555028),(1117,92367500353631),(1118,139104864895060),(1119,77379554463065167384281233),(1120,9445872500154771898583),(1121,262470492037476332793191841836),(1122,7933005284632488460420),(1123,1080930438069674014),(1124,1026930677142986857),(1125,9187518998432538239112),(1126,9445872508950931939516),(1127,9445872508949925167261),(1128,21103786607845476247582119300849500191),(1129,77380587521269540660576461),(1130,46733808001044),(1131,8389001245),(1132,1144045712428294318),(1133,77380144857964063808397509),(1134,77379554463061318557016224),(1135,8523538463),(1136,46732801359901),(1137,3557007380),(1138,4026966036),(1139,68723033743380),(1140,563012082607030332),(1141,434205),(1142,8523235366),(1143,69827377725493),(1144,8523368657784314937478),(1145,508960090515644448),(1146,68725651447861),(1147,13540387581146570522690),(1148,2271904730338006202848682145497134),(1149,69822209851423),(1150,4161183782),(1151,6107619359),(1152,47832312832029),(1153,262473514794756239832910438404),(1154,37783101313563761207377956),(1155,454914145604223049),(1156,53332488618001),(1157,8523218976),(1158,563017031214735452),(1159,57181517258799),(1160,69827377856604),(1161,9445881516150923911253),(1162,68727060545581),(1163,122603935899733),(1164,563003286044188703),(1165,454914145604149268),(1166,999917878960717844),(1167,8389042196),(1168,8389304373),(1169,508960090381426720),(1170,8855464086055177527368),(1171,572013783363952671),(1172,16710795294),(1173,68723637919776),(1174,5838979110),(1175,633901471333153050184327495884),(1176,6308945990),(1177,1080990367828877417),(1178,47830903545864),(1179,38388007008284184792236081),(1180,8389042205),(1181,10133700616),(1182,810717760304455732),(1183,5839142982),(1184,98966516178965),(1185,114905475416096),(1186,50583239548948),(1187,572010485164728400),(1188,5839167558),(1189,574473999819390250738065793106),(1190,10133700628),(1191,563017029805252677),(1192,5704687652),(1193,68726724927508),(1194,810740300292784213),(1195,68725986992181),(1196,563009333223923732),(1197,68726725247027),(1198,37783101295547712356819004),(1199,563000536661000252),(1200,62128917282889),(1201,454914145604149301),(1202,586853704731496090487578239174),(1203,4169419070955336572998),(1204,46732801359908),(1205,544988887400505429),(1206,33853833920188962826453008),(1207,2147549191),(1208,1564845),(1209,12080021527),(1210,311327),(1211,69825297104947),(1212,436895898602676292),(1213,8523137055),(1214,436900846605959197),(1215,53332622934045),(1216,572025879736918108),(1217,122602056810528),(1218,50583374045252),(1219,5704687645),(1220,47834460635158),(1221,4612194980717128228937),(1222,98962556485665),(1224,6912925703),(1225,29139205685253),(1226,130857454854231),(1227,98960073457693),(1228,77078319244940828349309135),(1229,563017031214342189),(1230,2555846082063747991168796903096350),(1231,1026889442101403678),(1232,572024230469492830),(1233,562996688168656916),(1234,131948576833616),(1235,1013428677844263110),(1236,1013430327178879174),(1237,8523825262),(1238,314470321470415540720478142508),(1239,454910297112125460),(1240,69827377684511),(1241,4686026999605779816518),(1242,77380144799408473029337248),(1243,77379554476576516559077533),(1244,563017031214735420),(1245,16643981345),(1246,1013431976379195542),(1247,572025877991768095),(1248,77380144830940816776732848),(1249,77380144857962415681773744),(1250,563009332753956893),(1251,1148541614534877334),(1252,4686017992406793510960),(1253,69827377668125),(1254,9371972920119112179817),(1255,72846082459336082153635976),(1256,313080715180081920597080500675855549800514),(1257,562996688168853533),(1258,1026930674324283422),(1259,76473450434699700238286993),(1260,1080989268317249641),(1261,9298240002412830990441),(1262,2576175536713622981926657091674158),(1263,1080990369707925609),(1264,98966516506685),(1265,77380144799411771899838671),(1266,544992186538844167),(1267,13422362687),(1268,8412616116501197168692),(1269,9298185943824139755625),(1270,8388861981),(1271,4612172464368527310884),(1272,454914145604149277),(1273,53332018757661),(1274,382843355748802580),(1275,218257487486980),(1276,69825498669118),(1277,123314603042287727034376258),(1278,3689691127350883926025),(1279,12080021537),(1280,62129588469808),(1281,34088216174613),(1282,68010231742057156204273716),(1283,507923),(1284,53332421550148),(1285,572010485097603104),(1286,46731391918099),(1287,77379554490089513994657937),(1288,2147737620),(1289,1148536666665377993),(1290,1035897741673021527),(1291,572019281996062790),(1292,8523227183),(1293,1144034165945630846),(1294,69825297080351),(1296,2150158270771006118243477641109550),(1297,4612231016111485501508),(1298,563003285440167968),(1299,16912310332),(1300,76170739305852197136924732),(1301,37783101295547713162223652),(1302,8389484636),(1303,68726054076475),(1304,8389361723),(1305,69827176046639),(1306,252566065287064973457032888324),(1307,69825296998447),(1308,472934592031678486),(1309,1040453574210543817),(1310,9187564039927510933664),(1311,1148557009375576286),(1312,58830852235300),(1313,468418346611163153),(1314,2576128493783388785307267050782782),(1315,563007134804615245),(1316,468430992873758767),(1317,544994935452770340),(1318,262473817100029646078455365636),(1319,3837386691975785865248),(1320,486445941273698372),(1321,468429892825489444),(1322,8523595835),(1323,3837377684776262672452),(1324,12147720276),(1325,8275485590897981956027835883208736),(1326,1148550411634532553),(1327,68726255427661),(1328,72846340826363998915141768),(1329,572024229395554336),(1330,15952663001182307739230251070636736516),(1331,69827377455136),(1332,4612172464368527114300),(1333,37782769240639187515318308),(1334,68723436421151),(1335,468427692459982865),(1336,1026940575633997924),(1337,14610384314611676856352),(1338,77078319276465475716628670),(1339,1040449725718405270),(1340,9408924972108949561510),(1341,1026937276494618756),(1342,468429892288651341),(1343,68725181661213),(1344,58830852235332),(1345,436899746557763616),(1346,53332488675359),(1347,1153061708514443471),(1348,65894390187793823386845316),(1349,68725181653069),(1350,277332120402588641210264829996),(1351,69822209974304),(1352,8389091360),(1353,262474119626695511910847709250),(1354,2576128491365168170659189658861612),(1355,50583642480708),(1356,1040453574143418569),(1357,2147737608),(1358,70126220906306276918108296),(1359,72846304000439192561197192),(1360,53332488609824),(1361,32040260876468462656159764),(1362,1153061708514517214),(1363,122408425186410819356295234),(1364,119688342092277903713206338),(1365,4612194982366664065072),(1366,8855446076609772716231),(1367,1010196854899879905402200621122),(1368,563003286044188704),(1369,562996688169050163),(1370,68725987065885),(1371,98961885397015),(1372,37783101295547713162223684),(1373,1080983771162443888),(1374,69825498177558),(1375,68726725247067),(1376,68727060406304),(1377,574473094970082794893887996036),(1378,8560262142083443769477),(1379,574473094970082798742581878982),(1380,65289669010057028514799751),(1381,572025879736934462),(1382,4624924243810295344893577338617988),(1383,508963389319012425),(1384,5152326322788259254326881546518664),(1385,15053002578593220976646),(1386,3837359659931050475552),(1387,1842000837849948164),(1388,34088014839830),(1389,68723637854240),(1390,122106193763037307189280812),(1391,468430992873742368),(1392,16643981375),(1393,4612154448320548937801),(1394,8523317279),(1395,409631),(1396,807168341448901064183173947460),(1397,3837386691974577856580),(1398,16643981350),(1399,277331515718200808123054522372),(1400,18611402971251436539972530031500501053),(1401,1117003217701371920),(1402,563003285440184340),(1403,6912622639),(1404,56628204453895),(1405,2150190453584585924434242635448324),(1406,468430992672694351),(1407,896273505820680260),(1408,364824557313466377),(1409,563003285440069692),(1410,32988368994321),(1411,436893149621911583),(1412,1148538315999994054),(1413,88255422209552704338296836),(1414,55531511914501),(1415,53332622876701),(1416,8523317280),(1417,92369446412309),(1418,572025879736934494),(1419,1035950524204638342),(1420,4612194982366663966773),(1421,3837377677628094857224),(1422,1080989266169765993),(1423,454892702778163205),(1424,16912310364),(1425,51682885672991),(1426,1035937876733272169),(1427,436899747228942367),(1428,8486529193585601749044),(1429,262473816140686350512724017158),(1430,309519165997544756919495245870),(1431,3837377684775725768740),(1432,77380144848956865694474416),(1433,32039928803546090067722260),(1434,508966138433806372),(1435,563003285842878496),(1436,68725651120160),(1437,30830486416546749686530052),(1438,77380144799411771564171424),(1439,1080990362527146057),(1440,712771),(1441,5704802357),(1442,999917878961651846),(1443,6308945982),(1444,1013431426018943123),(1445,10403111046),(1446,563012082338537545),(1447,436900846270406673),(1448,3911007015289644908566),(1449,6509740052),(1450,47834259144711),(1451,8449622216635707891860),(1452,3221487647),(1453,1040449724912836774),(1454,72846304040972138493558980),(1455,2080612372),(1456,68723637747741),(1457,77380144799411771899830473),(1458,8117540287063193264261),(1459,4161241119),(1460,8389115933),(1461,77077913344508114605703313),(1462,76473450434700800018325649),(1463,454910297112125493),(1464,508960089911697440),(1465,9445746396616225054880),(1466,16979230787),(1467,5839167517),(1468,67103352950414751847989380),(1469,8523259935),(1470,8486529173794392449040),(1471,68723033915428),(1472,1153061707239088283),(1473,123314344747336099095494722),(1474,1148557009174143191),(1475,6509953055),(1476,72846340682231216505757705),(1477,69827377897575),(1478,6308946005),(1479,4161241117),(1480,68010268680581851062206621),(1481,491551),(1482,56630687899667),(1483,9335065932723052249140),(1484,8389492795),(1485,37782916742520988477333554),(1486,486445941138726917),(1487,1008905276067332116),(1488,77380144799411771899814089),(1489,54432000286740),(1490,6308945939),(1491,2555846082366163931527589801771038),(1492,628911624662493794067850821662),(1493,1085487370991116421),(1494,1248986028123200653213149531296884149048180744),(1495,68725181423645),(1496,5838782483),(1497,563017029335531597),(1498,1035953269560516713),(1499,901257829432703996034072281156),(1500,20771479616321144268780476713712910342),(1501,1148541614467629206),(1502,77380144799411770892746909),(1503,4612194982366664106037),(1504,4026900497),(1505,40133650972679),(1506,262474119257666047147497807878),(1507,1144052852139417685),(1508,69826371051551),(1509,262474421489161483201370275844),(1510,8523726870),(1511,5704687647),(1512,2576128491667288936085707345477676),(1513,4464566973385440542788),(1514,2080555016),(1515,5838725128),(1516,53332622811168),(1517,1080990362929848399),(1518,30830043577577798159613956),(1519,262463237744553761983627837444),(1520,21763099804354644795244548),(1521,7181320242),(1522,572019280922140734),(1523,1008926177124515936),(1524,262470492037476332790507159556),(1525,572019281391763503),(1526,954848888547090453),(1527,116558701961237),(1528,2150173130585465956269840052797468),(1529,4686022496006420889679),(1530,657599221734236180),(1531,1035953272043544681),(1532,119687567288493311217205314),(1533,574469467639149535459931775058),(1534,92365487046743),(1535,657599221734563900),(1536,5838979125),(1537,1148550411634647206),(1538,1787969188669947924),(1539,123151745458229),(1540,21104030036374498170841165133007650847),(1541,17043906764808),(1542,572018181947047958),(1543,119688268305299409180672066),(1544,262463237929012188374643032068),(1545,70125999545369695016329352),(1546,6308945958),(1547,3136216737647807332357),(1548,2147647507),(1549,138546787311636),(1550,454910296508039221),(1551,1134975281657454645),(1552,734156016010969188),(1553,138546787311669),(1554,1819482839713095684),(1555,8523218975),(1556,2150170653798360943369593620054020),(1557,21103786620225480697436294949256937516),(1558,393247),(1559,47833453936662),(1560,5839044670),(1561,68725584339012),(1562,2555846082366163931526489954598942),(1563,46733808074805),(1564,563005484866117705),(1565,572019281996005407),(1566,3394583752918373408805),(1567,2535563671855448907461402672087084),(1568,9371959419221405409406),(1569,1035947774888738918),(1570,7583793169),(1571,77380144799410672119685280),(1572,68726725247029),(1573,981897982156111924),(1574,1085493417432424617),(1575,328780366460649489),(1576,71939646596741221290393732),(1577,89162190343223924555874370),(1578,109956867620917),(1579,62128917037073),(1580,8117288054694178029629),(1581,270245116848013317),(1582,4899110929),(1583,9150666049822886010953),(1584,8855464099249048592480),(1585,139104864895076),(1586,981897982156275784),(1587,1035953269896061033),(1588,51682885648391),(1589,1376289),(1590,42540184500304882955576795958911484080),(1591,999920078253678749),(1592,38387564205351728073662512),(1593,14905478176593488027680),(1594,1013429776953188485),(1595,1946337300),(1596,8560226109437932765193),(1597,574467049787510283661124100128),(1598,89620667342869),(1599,6510067772),(1600,1842034377115516977),(1601,1026930677478531177),(1602,1376377),(1603,508963937866588197),(1604,3837287601237500936200),(1605,1026935627428962436),(1606,9372026963314640625769),(1607,2072756),(1608,15033172001),(1609,8191345273908451582099),(1610,434207),(1611,16643981365),(1612,51683154124822),(1613,69825095983126),(1614,92368641335345),(1615,4161183773),(1616,1026887242675462247),(1617,51682885550111),(1618,1117002668415320073),(1619,9445881516150925041883),(1620,40134120751121),(1621,671116617820700759),(1622,8892393620597372223599),(1623,2150187986168168849249794175631432),(1624,1026887242541228062),(1625,1080973869852729374),(1626,9371981927318366920809),(1627,8486403092796035375156),(1628,11275329596),(1629,32038969464750270773895174),(1630,1080922741421121609),(1631,810716660591591531),(1632,481942341511979081),(1633,69827377405983),(1634,1121527164602753222),(1635,6510051359),(1636,8560320682276428357652),(1637,77078356133924276428062926),(1638,116554742792225),(1639,139103254085719),(1640,1044962120633180246),(1641,9408843898519966613556),(1642,1013431426018992285),(1643,80273342496791),(1644,810733703357505628),(1645,1148540514956050595),(1646,1121495822816559236),(1648,16711590051),(1649,16711442484)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2715732,get4 s2715732 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2715732 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15344c7cbf907fd 0x104434686890eb2 0xaac2e483f7057e 0x138c26f84390892) (w 0x1d543b0875113de 0x5c00d80130d86 0x1a24071898e8d1b 0x11c420882bf0eb2)) (q (w 0x181426d85c50892 0x1a341088a691372 0x2ec05b80a90d86 0x1d4428b85530bde) (w 0x1da421887550ec2 0x6c00987cb0d3a 0x2afa238c0a5002e 0x177c36145ef887a))) (q (q (w 0x5c009801b0176 0x1a342f0874c8d1b 0x852238c4710eba 0x13922fdc5c70bf6) (w 0x5ac1f982ab0a6e 0x25642a884310eaa 0x1d742ef8757088a 0x5c00d801308e2)) (q (w 0x2f8229bc69d0ed2 0xe45ce83af01ae 0x1d440ac80fd0206 0x11c429b85170aa6) (w 0x4c3e5869d0ed2 0xebe21880170036 0x1ac372447199c2 0x6c0f581f50332)))) (q (q (q (w 0x5b40b580170026 0xebc3a5853f0536 0x5ae0ac84310eaa 0x1da40b5824f19c5) (w 0x11c4647416b875e 0x2f3c394416b82d6 0x10c625089bc875f 0x1ca2238c4a11689)) (q (w 0x1ca229bc6e10e1e 0x24843ab468d95ce 0x1da467086e10baa 0x176c00b80130036) (w 0x1a741d787568d3b 0x6c00980170dc2 0x5c009801b19ba 0x1a1e2f08686875f))) (q (q (w 0x1a1c04285e30d85 0x9944d146878b46 0x9c5f0469d88a2 0xa6c08180db03ea) (w 0x1d4409f8a0d01fa 0x181415983e90e52 0x178435e855314d2 0x1d7600b801b0026)) (q (w 0x1ca24accb930e51 0x1d743ab498f95ca 0x35c5ce8bde8ebb 0x3f4081830901c2) (w 0x1ca23a8c7610ea2 0x94c1218751027e 0xfa451147518aa6 0x1a342a985cb12b6))))) (q (q (q (q (w 0x4c00d83af0f96 0x6c35e8751002e 0x1cc2346c0170026 0x17843464751827e) (w 0x1da2346c7570eba 0x1d2a346c68d0bba 0x14743af875516b6 0xebc3e5816d0a22)) (q (w 0x1d7600b801b0026 0x1a363ae85e30d19 0x1f2c34686870eb1 0x5c009801b075e) (w 0x9dc49b833a875f 0xebc29b433b8bd6 0x14de00b801b0026 0x191c1f0848718d1))) (q (q (w 0x2ec05980a908a6 0x1ca21f0c6b1016e 0x2404398468791be 0x118c22c83528d1b) (w 0x199605d86648d63 0x57414c81f50dc9 0x1f842d9826b0266 0x93c12687690e0e)) (q (w 0x1b840688959047a 0x14dc36d84a1075e 0x1d6c00b801b0026 0x103c23845b382d6) (w 0x4c29b86db0b66 0x5ac3ad80170036 0x11cc430873082d7 0x1dac5bd872888e3)))) (q (q (q (w 0x4c1d786e102d6 0x2d420b5c0170036 0x7cc66b829d0d0a 0x1cc21d7c7510532) (w 0x21921d7c3af04ea 0x2e43234537889a 0x78c2cf45b38156 0xbba0f1c50309fa)) (q (w 0x5c410944fd8d22 0x191212cc99b04b2 0x60c0bb865d0afa 0x2a143984183805a) (w 0x1c1e24f80508b3f 0x2a923a8c49b00a1 0x189401b47598c56 0x1e742bf88a48ebb))) (q (q (w 0x2cb412e86008ec3 0x171448349018cee 0x1c7c08549378bfe 0x3004006410b8996) (w 0xeba38fc005017a 0x744accabb002a 0x1274040c3c10102 0x18a42618b730992)) (q (w 0xbdc563495b8842 0x314c5d2499b8a5e 0x1d041f54007800e 0x268e22484b68e83) (w 0x269a201c47b0805 0x126c20449ef85fe 0x2a162318c46943f 0x2aee0df81b90535)))))) (q (q (q (q (q (w 0x47a4b7c05912dd 0xc9a08fc09d0142 0x1812031c2fd00c6 0x2d5a12ec25d0ab6) (w 0x1754114455b88ce 0xe8e1cc83a2957f 0x2d5e1de8633097d 0x318a5aec2f916b9)) (q (w 0x9545884b9d8ba2 0x205e108881697bf 0x2a2e2228a8b096d 0x52623c4850e59) (w 0x266a544ca8905ea 0x33140f18341070e 0xe141b28c4a83c7 0x11646254385886a))) (q (q (w 0xf241df8c4a9337 0x7a60f4807698a7 0x2a9402889990605 0x6ca181c5e9080a) (w 0x13f433841e783ce 0x17a606e8abc89fb 0x318e3ca8abd8e5a 0x31a61de83c71895)) (q (w 0x130c264849b18a5 0x22fc2358c4a998b 0x33160ae8cc508ba 0x265a66bc7b11125) (w 0x1ba4662870b13c2 0x174c3cb889319ae 0x2ef450284c2932f 0x174c1814a05936a)))) (q (q (q (w 0x335e44985f70942 0x17c54dc1551535 0x3314374872d19bb 0x132424d8c6899bf) (w 0x17543c84ce18986 0x222c385889308a2 0x335c3d28cdf13c2 0xc1c44989970f3e)) (q (w 0x1db40768793132f 0x174c3cb879b0a32 0x1e4431480a30f3e 0xbe42ce4cd78baa) (w 0x18a4250840505ea 0x133c0f14cdf882a 0xbe429784210b46 0x2b42671c78f0baa))) (q (q (w 0x148c29281890322 0x10842d18ce30f2e 0x89c3c782f90a5e 0x16fc0e381e68a47) (w 0x266a0e3c2370b82 0x103c67089b5150a 0x1496173831683cf 0x2cd24cdc12b1139)) (q (w 0x155e2ab89c9036a 0x29420a2c1450e59 0x21224dac5530a16 0x24343cb4849888a) (w 0x27061e189c09393 0x312a542c14311f5 0x27bc5ae8073058a 0x27bc2ef8b2893df))))) (q (q (q (q (w 0x177c4f449ef881e 0x4024f7c9ef15a3 0x15403586e902ae 0x2a7e45180d3153e) (w 0xf443748b4f0e59 0x2a642398a9f072a 0x27a443b8b290eda 0x10445684a9f8bbe)) (q (w 0x177c43b4a9f953e 0x2a7c3ca89ef10ef 0x2a7e2078c6293df 0x2c22568ccd30811) (w 0x2184396406d80da 0x7a25a7c4731653 0x16432041e98722 0xf343e3439180ba))) (q (q (w 0x14743cf4ce1996e 0xf3c1e98ce38f1e 0x1ba40a2800899cb 0xe541db83bb0f2a) (w 0x34c09b8c4e8013 0x1e4438589410dd2 0x119423683bf080e 0x241c2878f0972)) (q (w 0x12da004c1c50706 0x1e5421c8395028e 0x12da004c72d0012 0x1c2c21c83950276) (w 0x1e541b28c4b08c2 0x1ba2004c009172e 0x250a09bc3d102a2 0x1e544c687950872)))) (q (q (q (w 0x148402983008277 0xf5465b89e900a7 0x17c55b80fa828b 0x117438589410292) (w 0x1e3c28e879f18d2 0x1e4c09d8ce50dd2 0x220c38540fb8f22 0x3ec1db8c4b08ba)) (q (w 0x243d183650f26 0x312a07dc13b0f22 0x32a20a8c3b700e6 0x2814204870b01a6) (w 0x5443c7851d0f3e 0x338467286e901f6 0x4ec25d84b9097a 0x338a07dc365070a))) (q (q (w 0x11646258c69076e 0x1e920e2c0fb06ca 0xe0c29083bb927a 0x243d183651896) (w 0x14743cf81c50f2a 0x24f64f48cb70f1e 0xd2c0a289470f49 0xd9421c8395127a)) (q (w 0x27bc3c981c50f2a 0x4dc43b414581f6 0x10e422f870b028a 0x3ec0e28795072a) (w 0x312c1dc8876826f 0xd9407d8145026e 0x1e54593872c81f7 0xe5462583b7026f))))))) (q (q (q (q (q (q (w 0x2a643c983650872 0x116409b4145870a 0xe5454c8793028a 0x12da0a2c3850872) (w 0xee63ca81c5931a 0x1e44042879302a2 0xd9421c8395028a 0x24ec203414581f6)) (q (w 0x54449a879282a3 0xefc374805f027a 0x5143c783850706 0x51609d84b90e5a) (w 0x21409a891d0f25 0x11743c8870b1282 0x12e40a28c4b08b2 0xd941c2872d0276))) (q (q (w 0xe540e2413581f6 0x27f4081413b8872 0x24342ac889f09e2 0x17142e483df0bfe) (w 0x9740a483ed07e6 0x1e4438589410492 0x1ba4214845908ba 0x1e541db83cf1896)) (q (w 0x10e43c5879f0276 0x3ec00487a306ca 0x1e520a2c1350f32 0xf441e686e91212) (w 0x51621c8395028a 0xf7c17382df0569 0x17c1f683f30632 0x1ba421487911282)))) (q (q (q (w 0xf4c63481e7140a 0x1e5425d84b9097a 0x10e41ca879b0276 0x4d43cc80fb070a) (w 0x2e8a0a4c1450f1e 0x54616d84f11282 0x5445848cd90f49 0x2194124825d113e)) (q (w 0x116422e87910e16 0x3ec21c878b0852 0x5143c781490f3e 0x243d181350f32) (w 0x1e943e783ac82a3 0x314c2b986e910e6 0x3ec1b281511896 0x5143c781490f3e))) (q (q (w 0x2e2c3d24151826a 0x5441ea8aad10e6 0x5140a4879f06ca 0x243d181350f32) (w 0x2425c83b88013 0x290a004c439072a 0xedc374878f0f72 0xe5422c8c4b18a6)) (q (w 0x1e4c042879106ca 0x4dc09a80fb0012 0x243c98439072a 0x1e7c2e989c88013) (w 0x224c2f5843918d2 0x222207dc0090f42 0x116422e87911282 0x3ee21c80fb026b))))) (q (q (q (q (w 0x10e422e89e10c05 0x1e3a09bc8930bd6 0x312c1db8145932e 0xd9407d8793026e) (w 0x12e425d80090f42 0x1e7c14b86e881f7 0x278425e8a3d079e 0x1e9430d826b1126)) (q (w 0x52c25d838501f6 0x243d0845d0e16 0x1e5421c8134826f 0x1ba4440878e826b) (w 0x4d46258c53076e 0x21ca09ac79506ca 0x335c3c041498706 0x4dc3c74151860e))) (q (q (w 0x312c0288b0902a2 0x1e9409a87930292 0xe143ca84b901f6 0x4ec00487a106ca) (w 0x3ee2ea87a08013 0x12ca061c0c315f1 0x240a09ac159188e 0x8bc57341378056)) (q (w 0x101416d84f08277 0x128466541518b92 0x79e3d6872c838b 0x9262ca84a7147d) (w 0x184a12ec2ad12f1 0xdfc18a42978b12 0xab624083970c1e 0x12c216fc1590535)))) (q (q (q (w 0xdfe24082e7872e 0xe0e26380090985 0xe1605c82a307d5 0x22ba1d6cb290f49) (w 0x17ac4d543b988e6 0xf56065866c87a3 0x10e4237897f0e15 0x176c5a787a288bf)) (q (w 0x6ee0dd84e288df 0x119c2ed8cd90f45 0xd3a25ccc630872 0x2a2416684370142) (w 0x4cc4f081e68977 0xe5437484c102ba 0x1e3c18b831500be 0x102402882db0976))) (q (q (w 0x12e41fb84050556 0x1d3463185db0f46 0x11bc2ea87a113de 0x8c4b7826883cf) (w 0x122c09984b9867e 0x1e5442f84c10926 0x1cb404785e9050e 0xb441628b790f1e)) (q (w 0x1e6c3c583f706c6 0x34c02883550e9a 0x176c3d1846f0812 0x311c22f408f83ce) (w 0x79c04784630f2a 0x1e8c5a78408811f 0x314c04341e78bb6 0x3f4099813d0dd2)))))) (q (q (q (q (q (w 0xf54022804b0e5a 0x21e0698345014a 0x1cb40a582550f59 0x21c2ed87a30e16) (w 0x34c5cf808f03ce 0x21e04780a503ce 0x4f624d849f1895 0x23c39680a516bd)) (q (w 0x1c2c02883d483cf 0x2af43ca813d03ce 0xa62043c08f010e 0x2a7c043408f836e) (w 0x79e1c88100810f 0x1302168c1b716a1 0xe5c58343d582ba 0x1de0f2807688bf))) (q (q (w 0x43e3cb8553021d 0xacc2a98649135d 0x8dc0e081dc83cb 0x2dc01288b48383) (w 0x139c4e841dd9326 0x35406d8c1088df 0x12ee5ba87cc81ab 0x1d9225ec3af0dad)) (q (w 0x12bc405457382d6 0x10ac47c45898ff2 0x18440e985a50702 0x17dc51382930c26) (w 0x222c2f581db06c2 0x118c14245a5849e 0xd6c461460f88b2 0xa6c14a8605039e)))) (q (q (q (w 0xc321adcb391462 0x23da178c2f10cd2 0x222c30080ad06c2 0x17ac301842b0bd6) (w 0x2b6455885f0702 0x20f4186c5e30e99 0xc36127830c8c93 0x105425f8a1319a9)) (q (w 0x1d9431583cd0942 0x1454610466982d6 0x283a0b5c16b0a36 0x5745b5466d87a6) (w 0x10c38f46d78942 0x30c443c82230046 0x13ac111471f81ca 0x19c23b2c0e51862))) (q (q (w 0xf7c4d741cb8396 0x1974330863b0b66 0xfca31dc05900ba 0x6e43004385870a) (w 0x15ca300c2530526 0x12743ae44ff89fe 0x1d762368b6c8cc3 0x2d72299c5331381)) (q (w 0x146c58d47a1882a 0x15962a2856490cb 0xbc20e3c1c1038d 0x151c54642f18086) (w 0xf661a983d890ef 0x1d02201c2dd0805 0x9cc56c47418566 0x222602f8c0a9103))))) (q (q (q (q (w 0x216a0b1c29f02c5 0x28b4539429f9682 0xb0e2d382c290b7 0xc0a27ac50d09e9) (w 0x2ec19043038c52 0x169e52088d08643 0x20da1adca2d06b5 0x1cf2468c7e70a2a)) (q (w 0x143441548f79962 0x144441b4909906e 0x3fc4fe8988921b 0x22a41ed83ed06ba) (w 0x231e463873c923b 0x240a49ac0050465 0x2474431800306fa 0x15441e540039312))) (q (q (w 0xaac1f48c490d52 0x243442643cb849e 0x12bc2f089da8d53 0x13b460d4903810a) (w 0xa481c4af1206 0xd7426c811301c6 0x289c10c82151152 0x93c05d88f5108a)) (q (w 0x12bc18380851686 0xf3c37c40039206 0xf40aa8869178a 0x10fc07f80fd00aa) (w 0x22a41f682ab06ba 0x139c481830707b6 0x218c1be82db13be 0x21464280e51312)))) (q (q (q (w 0x208c28b883a89b3 0x2e9c30586348df3 0x10e4157c43f055e 0xf3c43482ab07d6) (w 0x145c52f86fd00d6 0x11cc2f283e50956 0x10e422682ae8c6b 0xf3c43482ab07d6)) (q (w 0x1be431a86f500d6 0x2f5c080813302aa 0x2e40558b3b007a 0x11cc1be84d90542) (w 0x3944c4886305b6 0xfe425589df09ce 0xc1c1ed808507ca 0x321448185e5095e))) (q (q (w 0x2f5c31f8496855f 0x115434b803d0d72 0x2e4055844d087e 0xf6c25588a907d6) (w 0xdf415080850a12 0x180a22ac98910c6 0x171c1118101051e 0x2cec51a8043007a)) (q (w 0x8cc05c80ab07d2 0xdf415084cf08aa 0xc1c4c484e710c6 0x1f1a22ac2af1206) (w 0xc04284550bc2 0x1e6a22ac0e5055e 0xc15784550bc2 0xabe24686728007)))))))) (q (q (q (q (q (q (q (w 0xaba22ac6650f49 0x17ac5c680f5090e 0x1425787a30f36 0xb6c2398930855f) (w 0x139c22a85210eb2 0xaba22ac0030bc2 0x168c28f86c70cca 0xc1c04284cf0006)) (q (w 0xabe22a85e109ce 0xfac1f68a2d026d 0x11562a28cbe826f 0x123604285090c7d) (w 0x2a5a22bc457195d 0x10fc422865315e2 0x148226cc3db0666 0x7400c80150552))) (q (q (w 0x18ac65345219436 0x18d61298b508a8b 0x2e4c13a863f827e 0x171c5aa85f48ccb) (w 0x11345d986bf07da 0xdf43328ba9092e 0xf6c2558b8d1312 0x12bc42a88470fa2)) (q (w 0x9d43b2449781ca 0x1a5e41c8749010a 0x1ae644684af0e8d 0x26ac3b285471489) (w 0x17ac363c08504ee 0x133c18386970d72 0x247234bc005055e 0x9d45d88a650172)))) (q (q (q (w 0x2143b284eb05da 0xbb60728989171a 0x4cc5c982750c69 0x1c6c22e84c50e7a) (w 0xc1c25582ed105e 0x10a415784cf079a 0x1274001862b000a 0x10a644180e50d2e)) (q (w 0x1312276c5e109d9 0x13b41f684390d66 0xf341ed84af0852 0x1a5c24e80030c56) (w 0x18d6320827e8853 0x24d2274c4e91149 0x13b6257884309da 0xc1c31584d9092d))) (q (q (w 0x13b426780030b46 0x12ac1768838892f 0x168c26784d9055e 0x1a5e27683070006) (w 0x1a5c08682ed1885 0x14cc21482af0956 0x13b426c80850a12 0xc1c00185a3099e)) (q (w 0x303c42d410d892e 0x147c0aa86a11102 0xbb41be882f0dee 0x2140728b8d127e) (w 0xabc25584d907b6 0x168c26784ed000a 0x4340fe83070006 0x2acc5e5410d8006))))) (q (q (q (q (w 0x13ac05c80ab0442 0x21426c89890466 0x1df43bf80e507b6 0xc2d18307021a) (w 0x1427682af099e 0xabe1298bc0821b 0xc1c26780050d8d 0x43608684ed0bd6)) (q (w 0x22a407f82ab18f1 0x262416d80850a12 0x5540358b7c85db 0x319c2848c7b064e) (w 0x4fc47b442985b6 0x2cec650833e892f 0x125c080803d0bea 0xaac1f5843f089a))) (q (q (w 0xbb405c80ab0852 0x262443182a106fa 0xc1e6830707b6 0x214257810d1212) (w 0x136426b8a9685db 0x10a6042843f0ca6 0x43417680df11ed 0x236c49742ed810a)) (q (w 0x13b624682ec892f 0x20b428fc62b1225 0xbb4276810d0006 0xbb428f8002821b) (w 0x24fc3328c3485db 0xf6c25580e5171a 0x168c21487d1108e 0x215452f83070006)))) (q (q (q (w 0xbb408684af09da 0x148428d8a708007 0x70c1de83c718ca 0x182c284858f0a8a) (w 0x632086c1a70c56 0xf1c169800f0062 0x15ac626817b0b82 0x4345928bf703f6)) (q (w 0xc63158509034a 0x28e2086c16b0ea9 0x21428a873301d6 0x2c8c39e416b8006) (w 0x2c8c4ea416b82d6 0x11cc251816b00a6 0x14e042800307f2 0x185a0b5c3bd0725))) (q (q (w 0x31920bdc0530c56 0x1c6a0c6cc430a2a 0x308a176c7110a2a 0xbb41ed84af13a6) (w 0x11746374393810a 0xe4c2f08cb68947 0x16540c68bf70946 0x165c0d980530eb2)) (q (w 0x4341f2803102f6 0xc604280030c16 0xfe42f28425097d 0x14c018862b078e) (w 0x22d2086c00307ca 0x5bc0be8cb7017e 0x11ac1b482ed09ca 0x2fdc0188569021a)))))) (q (q (q (q (q (w 0x14240298759164a 0x2132018c003010a 0x338a029c7e70a3a 0x27645d780bf8bc2) (w 0x3ae0758cb2821b 0xc01882db1312 0x80c05f417b810a 0x3ac11040bf93b2)) (q (w 0x5ec281817f017e 0x21428480311266 0x41c21940318006 0x5a432c8699181e) (w 0x8742e78281099a 0x5fc5d880bf17c6 0x17ac27384cf07b6 0x24cc4ec89b1000a))) (q (q (w 0x3ae04284af00a6 0x41e5f18a930b9d 0x3ac4a58487017e 0x27642678509000a) (w 0x3d4086893309ce 0x12bc02988310bd6 0x21464683db010a 0x115c24889d480a7)) (q (w 0x139c02985a30852 0x273441885eb01ea 0x12bc04289eb0062 0xad205fc3db0006) (w 0x10fc4c48107012e 0xf6c45483ed0616 0x25e042851b01ea 0x1b6419f8487052d)))) (q (q (q (w 0x3ac2fa809681d7 0x2fc28d88230f6e 0x17ac07a83db1062 0x2144e684af13d6) (w 0xc402985a309ce 0x38c4c440978006 0x2fc04b80eb85ca 0x2fe2488732812f)) (q (w 0x17ac41880f508ae 0xf6c07587e909b2 0xc01880530b46 0x3ae04b84cf09ce) (w 0x20c407a8bc5127d 0x1f7c3f484d90bd6 0xc402985a307b6 0x3ac04b84cf09ce))) (q (q (w 0x2ac31a40538006 0x8cc16e830b0172 0x123442387d1127e 0xc404283db00a6) (w 0xc45e3405381d6 0x2342029c4af00a6 0x14c65a84af142a 0xc01880850a2a)) (q (w 0x1f7405f84e8812f 0x14c65a88d1012e 0x12bc1ed80030062 0x114c4884003810a) (w 0xcfc2f58b2d1202 0x180a018c66f0d56 0x1012029c5ed0856 0x12bc3f740978942))))) (q (q (q (q (w 0x40407085f4817f 0xe840cb40eb8206 0x9a42fa8c18820f 0x436075805d00b2) (w 0x1cf20b4c1b509bd 0x124c03a417b850e 0x4c409780590722 0x1f4c0808a0d03a2)) (q (w 0x1d609f88fb04fa 0x49a097c1f316a1 0x87a098c46d04ce 0x130a0c6c22f045a) (w 0x1420cbc4a10c4a 0x13ac51a41d18942 0x8be275893e843b 0x1fc2134c3c91885))) (q (q (w 0xbb625782878bb6 0x1f743dd80dd00e9 0x1304082873d079e 0x275c419849b066a) (w 0x200c23681971072 0x9a203ac15d095e 0x15c41b94105877e 0x241c1f588210556)) (q (w 0x219c2f88bdb0d5e 0x20bc3dd86130c2a 0x1f7413e83550bee 0x7cc1d885b084d3) (w 0x19cc46185550d4a 0x18542f8858117b6 0x20bc3dd8a550c26 0x9f441980790956)))) (q (q (q (w 0x277c18388390e7a 0x20d413483c51042 0x1cf41aa80710c5e 0x1324239849f1886) (w 0x20e403a81050982 0x45425589d7032e 0x12bc401815d08da 0x454134873c80eb)) (q (w 0x15942d5407980e2 0x7bc0f98091032f 0xe643ce8bdb0566 0x4c43cc42698252) (w 0x2cca098c0a50176 0x10bc44e86af027e 0x71441c807904d2 0x20bc3dd8833167e))) (q (q (w 0x11b42fb81150956 0xd541a084150fba 0x20d40ae80710262 0x12bc4018075082e) (w 0x1cf4572883880f3 0x1d7446784a1047a 0x12bc40180790c62 0x40c1c8867080f3)) (q (w 0x68a098c0bb047e 0x7bc0f981310276 0x4fc6138ae5141a 0x17dc08a882f0f76) (w 0x20e439e81319066 0x127c3ae84c50c4a 0x11b408280791886 0x1d420a87dd02ba))))))) (q (q (q (q (q (q (w 0x20e203cc4af1006 0x1d7439e81c50262 0x1f7403c834b0936 0x12bc4018075082a) (w 0x50c3d64075850e 0xbb44014079847a 0x20cc0fa8c26820b 0x1d437b88cf0263)) (q (w 0x128441c873d00f2 0x1e608280750dee 0x7140fa8c271071 0x12fc1e3873d1066) (w 0x1bdc236834100f2 0x20e203cc10500ea 0x5241de873d0262 0x1e4621849f097e))) (q (q (w 0x1d437b846d1182 0x2a1441c4079820a 0x18c441981f50c4a 0x1cf403a86f700f2) (w 0x4c605d8c5c80f3 0x1f7402f8a9b0e79 0x1bdc03c8105082a 0x8f4467407580ea)) (q (w 0x4ee1be882480f3 0x50e1bd83791149 0x1d1a103c2070f0d 0x32543a3426996f6) (w 0xbb60a484c6850f 0x1a6c15183910a49 0xc2e1ee83df15d6 0x1fec1b9cbcf0e8d)))) (q (q (q (w 0x224c1c9c5d506f7 0xc8c1b48ac68743 0xefe5c88a888763 0xf161d0800310a1) (w 0x19043f38bf917f5 0x15418980270886 0x40c1f680d901c6 0x210c45482ab01fa)) (q (w 0x108c28483db0f9a 0x214404283f907ca 0x29a06cc3c5103a 0x12cc02083770876) (w 0xff45ec84b510c6 0x20741ed87cd1086 0x2102053c0b9078a 0x201c08089890622))) (q (q (w 0x296c04283db0a9a 0x2ac053847b08ea 0x1f3442180d90172 0x21441e2881d07b6) (w 0x29e1e2881d0c7a 0x85c06cc24b0c41 0xbc412e800681c7 0x2ec405e898909d6)) (q (w 0x1e04283db01d2 0x29e60f8893014d 0xfb41ee83df0569 0x24427e40e987e6) (w 0x9762868a50842f 0xc4621f844d0d45 0x241a189c5f515a5 0xf16571844d0b92))))) (q (q (q (q (w 0x268a07dc0fb0f21 0x11ec23a833f13f6 0xdc42ba43fd885a 0x322418c41c98392) (w 0x1b4c36a86730722 0x18ac5d043198b16 0x108e48c872c86e3 0x27ea216c1591449)) (q (w 0xf42219c5530bde 0x29e428087a50aee 0x5fc449840105b6 0x2124449417f81ca) (w 0x40401d892c8877 0xb8c0c3445381ca 0x19c4327866700c2 0x134414c81f503de))) (q (q (w 0x1e6c22980230202 0x30bc449825301ca 0xa54072822301ca 0x88a1a6c34d13fe) (w 0x9dc07283db045e 0x14ec0bf8222845f 0x9dc07283db0f3e 0x1e6c076822f0f32)) (q (w 0x3b62ea8791069a 0x5fe2ea89490f21 0x2594117c1950e01 0x10842e983cd0f6a) (w 0x14ec31984e70f72 0xb6c2ea834d0f3e 0x114c051879888a7 0x1e940bf834d0f3e)))) (q (q (q (w 0x24ba076c76d01da 0x10142e9817f8716 0x1db431984170a76 0x224c2fb845d1896) (w 0x105c319813d097e 0x1c021a6c0ed0f26 0x25c40af857503fa 0x222c3d2861b0606)) (q (w 0xd344f0876d0ba6 0x4f41c184bf0872 0x1e4c20b88930bee 0x1baa181c63301da) (w 0x8be1b4836f045e 0x12fc23984a10759 0x18cc20b8893045e 0x3b43c9853b0606))) (q (q (w 0x3b43c98417028a 0x10da0a2c76d0c66 0x4f450f87511696 0x5141e3800918d2) (w 0x5160768793082e 0x3314385845113e1 0x1e443cb87b10dd2 0x1e4c20b85d50ba6)) (q (w 0x224c0a2879f01da 0x148c56587988607 0x1e3c66f82750f4a 0x3b43c988930606) (w 0xc0e39681450f3e 0x27221a6c5b30ce9 0xb6c4b343838bd6 0x1ba41ca8c531352)))))) (q (q (q (q (q (w 0x1e3c2e987970f62 0x5143cf80870f22 0x224c0768793082e 0xe2e18186290f4a) (w 0x43c4dc80a518b1 0x1c43c787970a32 0x5741c584c1027a 0xe0c21c84510e16)) (q (w 0x174c3cb87b10dd2 0x5143cf84170f1e 0x21c3c888930bd6 0x1e4c18186290f4a) (w 0x1f3c4d5410f81da 0x17ac08783070a46 0x1e7c18186290f4a 0x224c0768793028a))) (q (q (w 0x1ac62b86e881db 0x142c515410f865a 0x197446581770f32 0x1ba405c866f00d6) (w 0x2844560848308f2 0x17543c8891918ae 0x174c3cb878b0f36 0x1e540a383551126)) (q (w 0xb2209ec27501da 0x4f4396414580d2 0xb260778ad0827b 0xbe43cc8a170f4a) (w 0x4f42e9879705b6 0x224a181c00f0022 0x2c2400a4383936a 0x1e642f381e30b32)))) (q (q (q (w 0xca415582cd0706 0x3b43ca80690606 0x174c3cb85a30a7e 0x21843d24069827a) (w 0x78e449847319a6 0x242ea82d9021d 0xebc20480a1086e 0x78c20282fb1512)) (q (w 0x4f4034872d04ea 0x3b43ca874d0ba6 0x65419640698a7e 0x10dc2ba80090b82) (w 0x186c05082d912e2 0x334c56885d50ba6 0x14fc44985f70c4e 0x1e4422281348013))) (q (q (w 0x3b43ca8893010e 0x2409ac7a5021f 0x1a43cf874d1512 0x224a004c2fb0dc2) (w 0x4f60768795122e 0x5842e081c9023d 0x494196806b032a 0x71c3968a111282)) (q (w 0x102430d809d0142 0x3ec2e98159027a 0x241e181350c4e 0x17dc3a682fb0dc2) (w 0x3b43ca85e51126 0x26034879f0a7e 0x334c0ca83c318d9 0x17542e984051586))))) (q (q (q (q (w 0x241dd853f0c4e 0x1e7c44980ed0f2a 0x11144c1400980d2 0x1e5444980870f22) (w 0x445a2408781da 0x21e0048087001e 0x3ee00a8bab0289 0x3b43ca898d010d)) (q (w 0x3ec1a282c8810f 0x3c04387a51426 0x1a43cf80090022 0x2a1c10040098a7e) (w 0x43c3d280a30c4e 0x174c3cb898b0f3e 0x243c785d50f22 0x2644980ed0f2a))) (q (q (w 0x1e542ea84230f21 0x24239889301da 0x10ec3c840098eda 0x1a607687950baa) (w 0x12e2004c0090f26 0x10b40838109072e 0x25cc3968a110156 0x5643c7878b0f36)) (q (w 0x104c3c880ed0f2a 0x224c00480690f26 0xcfc2b0865280d3 0x10ec3ca40878da2) (w 0x1794183889b01da 0x2403484190f26 0x1a655d88a68013 0x2c2a02bc0570c81)))) (q (q (q (w 0x26bc02e863b0b92 0x36c2fa40ed8206 0x1a6c1c881030202 0x17fa06dca0d067e) (w 0x15840e681d3035e 0x230c13c8adf0532 0x1a643678a6d1672 0x41c22f80da81f7)) (q (w 0xd6c25b40db8212 0x47e2258255021f 0x37c5d280231795 0x4d623f814110da) (w 0xb0206dc14101b5 0x47a09ec42f0056 0x52c076411f82a6 0x2e4c06e863e828b))) (q (q (w 0x26004822882c3 0x2f0a0d7cc39010d 0x18ec0bb41c781c2 0x78e1a5859c839b) (w 0x3052114c415077d 0x132164c0e5181a 0xd4c544404d871a 0x1361c6804d059b)) (q (w 0x2f6425a81b70755 0x1a0c51b89f9143a 0x9f40a382990f5a 0xd161ae894e8607) (w 0x621adc0d715f5 0x8d21c1c7510e0e 0x8d62f982090502 0x2fa140c63111a5))))))))) (q (q (q (q (q (q (q (q (w 0x26cc4d040bf8bb6 0x203405387fa8717 0x11145868a4c871b 0x32c06384bc8757) (w 0x2c5c02486ea8197 0x2bba024c3cd11ba 0x118c45b435f86be 0xd5c0708c28875b)) (q (w 0x40c1ef83dd004e 0x27cc4be80fd096e 0x53422380b50c5a 0x5361bc84b6804f) (w 0x2cea1ddcaa11545 0x2f641bb803d026a 0x11fc59b886d096a 0x4d60a080230202))) (q (q (w 0x2fb21b7c36f0ae9 0x13221dfc0091282 0x1c4a1efc4c7086a 0xd4a211c7150006) (w 0x126c5b14435943e 0x114e2958cd08877 0x1ffa1d6c41b0759 0x2fc4004457999e)) (q (w 0x81611f8204817f 0x121e31784171181 0x66a246c553126d 0xbfc439419b954e) (w 0x128e1e484c885ff 0x254a25cc2530ced 0x154c48244cd8aa6 0x11ac22e801489a3)))) (q (q (q (w 0x137e222898489b3 0x13a62578921014d 0x13ae2578727014d 0x1ff2276c2250011) (w 0x11d464c44fd8baa 0x2f7401d810088eb 0x1460082730442 0x2a4101815901ca)) (q (w 0x3945a984e7016e 0x1cd2280c4ed0077 0x12bc39b451f84ea 0x89e2eb82268a43) (w 0x5400c801d075d 0x1342292c4690a47 0x13462a98a6909b6 0x1dd226dc2751255))) (q (q (w 0xaa2299c7730566 0x2b1226cc4d91692 0x11c194454d98ea 0x24c3c3404785fa) (w 0xbf612a87148127 0x11742b2c01912b1 0x15922b5c46b1692 0x5742514565803a)) (q (w 0xf261e483d48947 0xf563738cdd0e55 0x2f522b8c5d70011 0x129c30b458b81ba) (w 0x10643f344a78b32 0x104c3eb45e7871a 0x10643f545f3883e 0x1f9a2f9c5f30faa))))) (q (q (q (q (w 0x323a2f3c5e7083e 0x6c44764621841a 0x18d64b087f68c5b 0x15c231ecc070fd9) (w 0x13a43ff463f91d6 0x255c3f546598fda 0x15c41c6803b0ccb 0xee2b886590ba2)) (q (w 0x3e00782d9008d 0x62c023c1910a05 0x14bc2e985d5001e 0x44478803a8317) (w 0x1754007818b1586 0xea007c52f0ba6 0x3e2ea800f05f2 0xe82008c6650ffd))) (q (q (w 0x644465418b8ba2 0x3c2ea803b16b6 0x13a439a400f844e 0x1faa01dc5710e1e) (w 0x15c4127803b10e2 0xee2ea85d10742 0x175456180470015 0xbe42e980730a9a)) (q (w 0x2e007852f0076 0xffc1be82f1043d 0xc1c10184e70802 0x42007c0e50ae2) (w 0x179c20c841f0842 0x15c418385d10016 0x39400782208023 0x3e2b882030022)))) (q (q (q (w 0xf6c3f685010ee9 0x107c210800f0022 0x255c2b8400b8016 0x15c2008c18b001f) (w 0x442ea851f107a 0x21c438940118316 0xee2b8824f0baa 0x24ac21c81330985)) (q (w 0x11e12782771116 0x17ac02384731159 0x11e20b85710c66 0x93c4908a290fed) (w 0x15c42e883a1008e 0x9ac099892a808f 0x28c2b5861b0986 0x13e431484a105fe))) (q (q (w 0xec20b8571008e 0xee2ea85d10742 0x20440058c1d0fb1 0x17441d08571049e) (w 0x442e9803b10ea 0x2484406400b8c7e 0x2c3f585710ba2 0x93c588400b8baa)) (q (w 0x1c3c43889288023 0x2e0058571049e 0x159201dc70f0e69 0x128c2618b73093a) (w 0x28e3878732808f 0x2e2e8800b0741 0x89400485d50075 0x646112800909d2)))))) (q (q (q (q (q (w 0x22178cae70e6d 0x85217fc2251242 0x2d8c4cc84d9077e 0x12842e9840505f6) (w 0x1fac2f987d50eae 0x17441d082ff049e 0x242ea82030322 0x1f5a0c8c629044a)) (q (w 0x17543ea841709d2 0x167217fc2250012 0x1f5c25084050136 0x2c3ea82ff09d2) (w 0x18a411280090baa 0x24843f542ff8322 0x64466f84e9077f 0xe8411280090baa))) (q (q (w 0xefc01d82ff0ba2 0x64466f85d10742 0xbfc2ea82250012 0x256c397856a8323) (w 0x2217fc4210c52 0x64429f82250146 0x1284314861a8147 0x101404d8200877f)) (q (w 0x4fc495818a8137 0xefc13584ed0e66 0x64429f80a30fae 0x646250809a8147) (w 0x2e2c4f088910e35 0x8941d080090016 0x89449c8008877f 0xe8405183bf0e4a)))) (q (q (q (w 0xefc457884e877f 0xefe1d084730146 0xe8405183b9109d 0x80c5cd8a688773) (w 0x2c41c850b0aa6 0xd6444f441f849e 0x13f21acc5ad0b62 0x20b2261c8af083e)) (q (w 0xee427684c30ba6 0x13e605184730742 0x29405d855b0fe1 0x13e45c588e51042) (w 0x2c276824f0986 0xefc1d084730146 0x2e2c3ee43bf8772 0x28c1df87e90016))) (q (q (w 0xee62e883b90742 0x2b1c3da81951385 0xf341a08389071e 0xd4c5448048832b) (w 0x13241ef822f0762 0x2cc2024c195079a 0x23640ef81a50aea 0x6561e68ac7125e)) (q (w 0xe841278b1109f5 0x89400480a30ba2 0x10842e980490266 0x2c1dc853b0c66) (w 0x2dec39940498baa 0x28c3f482250012 0xaac66440498092 0x80c5738732834b))))) (q (q (q (q (w 0x13a427641df89da 0xe3e49083a08713 0xee611284870012 0x17543fe8389101e) (w 0x108429f832d1882 0x26a2196c0a303be 0xe821dfcc41063a 0x20b425f862f083e)) (q (w 0xee450d82c706d2 0xefc1128009109e 0x8bc0ca43b98842 0x18cc2e885d316c6) (w 0xefc19582f50772 0x1ff4210853f0016 0xe261c4880e8773 0x77c02487fd0772))) (q (q (w 0x286a1dcc32d0146 0x2e8422c846502fe 0x14fc31983cd0f6a 0x18bc458417f8842) (w 0x20e421089b50742 0xda1dfc84f0016 0x26d41d040378c5e 0x213c2108c41006e)) (q (w 0x5fc1df800b1072 0xee416282cb105a 0x77c024832d0556 0x2ec07c40378146) (w 0x894204800901a6 0x15421080490712 0xdc035870302aa 0x28c27e80a303be)))) (q (q (q (w 0x65411784be806f 0x14fc0058633079a 0x17441c740f98842 0x1fda0cac4ed02ff) (w 0x1fc42e980f91716 0x6542e883a10016 0xdc0ef80490146 0x11ac25140378baa)) (q (w 0x22fc4db82850093 0x12842ce40a3882e 0x15c34d40f99426 0x42450684830766) (w 0x5045588a2501b6 0x3740808a8b0046 0x178c00440578282 0x17fc26b8136832b))) (q (q (w 0x88207ac3db01ea 0xac07a85c7043a 0x137c27580071312 0x4d2003c445010a) (w 0x19d207acba501be 0x6141a640b18162 0x17a439541358302 0x111c5418b32826f)) (q (w 0x1dfc3848b1313e6 0x8962958504843b 0x25a2117c0730a99 0x2ec2e585c909aa) (w 0x19cc36982968597 0xc0a14bc397095a 0x1a404c4303890a 0x3d623f80f480d3))))))) (q (q (q (q (q (q (w 0xcb63be800b0f09 0xc7c18e8cad1131 0x37445c431d85b6 0x58613a8160863f) (w 0x28a066c0cd0011 0x127c5ab40a382ba 0xe261e38280869b 0xe3e2508249050a)) (q (w 0xcc62cb83310c31 0x1dd422285d712a9 0x29fa1dcc7870baa 0x10e432143bf84ca) (w 0x107e127864287bf 0x1b61a584a500d9 0xa62242c43d0965 0x176c3f9448798e2))) (q (q (w 0x145430644a39086 0x2cc30344ad85c6 0x6d410944c38296 0x92c55d829b03b6) (w 0x35c0108646836b 0x3f4081811901c2 0x8612a814b0caa 0x342067c20d019d)) (q (w 0x21ac00440d1841a 0x32606480088233 0x22062c0c50011 0x178400442138bba) (w 0x5f60be800889ab 0x22133c2670011 0x98400444eb912e 0x2652c800884c3)))) (q (q (q (w 0x250227cc20d0c99 0x83445044fb841a 0x14061068abe89fb 0x2e3a106c20d08a9) (w 0x9dc4858a1904a2 0x235458f42518296 0x2c3f842bd857a 0xe0444e44558ff2)) (q (w 0x14162f5861110be 0x147e0608c170431 0x266a295c42f1139 0xd8c272442f885e) (w 0xc821b1c5690b82 0x28cc510432188da 0x2fcc2d683d7045a 0x18dc45288ab114e))) (q (q (w 0x12bc39a422d8bd6 0x148439a44e58bb6 0x105417c80968a43 0x189420a80f8812f) (w 0x176c2c4809701f3 0x202297c18b10a2 0x24c35a4081876e 0xc1c01b85f7076f)) (q (w 0x32745ac452f8a5e 0x4cc0ae87830e56 0xc1c01b852f05fe 0x230c15c89b485ff) (w 0x1e120ecc1d90b1a 0x105454e42b985fe 0x20403981e285ff 0x78e25084c7167a))))) (q (q (q (q (w 0x284a25cc2430971 0x12841b8452f8822 0x2d9406383428a77 0xbc4d480808a7f) (w 0x2b943a2402f882a 0xf622adc8530a9b 0x4cc00843d98a46 0xf3429d84c11072)) (q (w 0x148e039849b082a 0x31240ba835d057d 0x1a2c2a98b7f1632 0x96412381d50cea) (w 0x20cc2a988850442 0x80c41b852313be 0x10240ca85db01a6 0x20bc1f28415060e))) (q (q (w 0x175441a85df1042 0x22120eac0730936 0x218439e417b82f6 0x5ec06989bd08e6) (w 0x5ee0ca85db106e 0x74429f88e70e35 0x654052817b1072 0x10542ed83ad106e)) (q (w 0x7541ec417b8ebe 0x5ee0bd81d58472 0x27419280450979 0x1e8453b82f9005e) (w 0xf0416283ad02f6 0x102a017c41503aa 0x3ba0bdc2fb1592 0x5ec1d6809d813a)))) (q (q (q (w 0x75620a83c1058a 0xe2c42a88e70e49 0x214458a88528443 0x91c4ef8220848f) (w 0x21843a1422189ce 0xb6c110884f109a 0x10c44de840b08e6 0x177c2b9853f03aa)) (q (w 0x6542ea85db005e 0xb140bd83ad014a 0x1c12017c4150782 0x9a443088e504b6) (w 0x215449c872483ab 0x11c436241d583aa 0x176c5b280c70d92 0xf04162817b075a))) (q (q (w 0x886017853b082a 0x2940ca85db03a9 0xbe1d6802f0a76 0x31c11080ef1379) (w 0xf04162817b005e 0x26f2017c3ad082a 0x5ec0178473013a 0x10541e082c5075a)) (q (w 0x287c166840a805f 0x105411c838301de 0x28421b409d805e 0x27400e849b0812) (w 0xbe20a802f0472 0x82404ec5eb1811 0x7454489a6818f 0x118c22c84150036)))))) (q (q (q (q (q (w 0x8e42b2417b805e 0x756017846308b2 0x1ed43c483d10f0d 0xbc23280ef008a) (w 0x223c0ea852f02f6 0x3ba022c41505ea 0x1142bb816b0096 0xbd424f888f02f6)) (q (w 0x14f4307404583aa 0x5415482a70646 0xf3402280190d62 0x1164231817b03aa) (w 0x2a22017c415005e 0x16a2022c45b08d2 0x3be44588a700a6 0x185a0b4c1b902d1))) (q (q (w 0x284092416b894a 0x1fcc0b087348143 0x10e41a341258f56 0x29e25780a682f7) (w 0x1c820eac4a105d9 0x29ac3a042218846 0xd842b042398566 0x91e127860303b6)) (q (w 0x9c212cca631185 0x2bbc3294269913a 0x7042dc42718666 0xf2c58141c18c32) (w 0xafe222841f049e 0xf7a151c2a316dd 0x1ce212dc25b0166 0x20543d982cd82c2)))) (q (q (q (w 0x58439b42ed903a 0x81e0538206864b 0x802034c0690529 0x58439543338936) (w 0x81c1aec76f0efe 0xb7401888f8840f 0x124414482831946 0x26fc47f89271792)) (q (w 0xa0e181872a8063 0x10f40dc8a6704b1 0x56415d829b0892 0x17ac127888b03b6) (w 0x96623b848483b7 0x12dc08f83791569 0x47e22586030bda 0xa261ae85db0f0d))) (q (q (w 0x1de2141c2830f11 0x21843954137826e 0x20425f42bb88e6 0x1cac64e8c268707) (w 0x30ec395438b82ba 0xf2e11e8cb88783 0xf4664285d30f09 0x30da1aec35d0f0d)) (q (w 0x69612780bb034a 0x2faa1ecc3910205 0xe642d5427b84f6 0x1026005822a87bf) (w 0x9460a5887b04a1 0xa52199c4170665 0x124c19f408f811e 0x18c45b1441f8916))))) (q (q (q (q (w 0x874223814c8863 0x53614487750e12 0x267407dc14701f5 0x2c1a58332828f) (w 0x23f401f8884843b 0x11e424180fa807f 0xcce45d84b081f7 0xd2e1f983571665)) (q (w 0x1dd43848093077d 0x2c0a1abc5f70512 0x11141278c490d76 0x233c1988262877f) (w 0x112e14283c30ada 0xeca22cc5d10771 0x12dc53e8afd0212 0x1dd43b7877f18ce))) (q (q (w 0x1dec3be84cb0512 0x188c22543b387a2 0x3ea225c74b0492 0x1df41d98c670a9e) (w 0xf442228ab114ba 0x1e240ac85a3060e 0x1dd422c87850606 0x3ee3bf876f0512)) (q (w 0x129421b81110f79 0x188c22583b388c2 0xc0c3c480fb0f0e 0x3ee3b7877f0e56) (w 0xa14467823d15c9 0x128424f872b0f12 0x11b421886310936 0x107a181c0fb0ef2)))) (q (q (q (w 0x297c14a86130972 0x17ac47d88ab03a6 0x1dfc0e9c27d027e 0x1dd41e8877b0ede) (w 0x1e2418187870512 0x2a2443943038e56 0x11ac22e8285083f 0xc0c250862b097e)) (q (w 0x3ec3bc8415079a 0x179415c40fb8e96 0x2a2451d83b10a82 0xa243a5846b08ba) (w 0x128420a80fb07a2 0x1fd40ec85ac8573 0x29b414c82af0ca6 0x1e143958553163a))) (q (q (w 0x1b9c64e81330f0e 0xd1c26086250c52 0x1dbc3bf82b9097e 0xf443bd82890eea) (w 0x105430580fb0f06 0x142c55541d98942 0x1cc330877d0f0e 0xe541e78081193a)) (q (w 0xf443bd841503b2 0x1de20ecc0fb0f06 0x2b1a0ecc1d908b2 0xf441448a3b0a82) (w 0x8aa15cc2f50682 0x1dbc14181d983b2 0x26043c3422b8efe 0xf443bd843908da)))))))) (q (q (q (q (q (q (w 0x1e1458e822c8507 0x1df434c800b0afe 0x1dbc3bf8b1515ba 0x1e0c1e8877b0aa6) (w 0x2c74285832c845b 0xbd63c183d10ef6 0x8b447d87611139 0xd1c3738c9d02aa)) (q (w 0x194c5cc844d0576 0x1dbc3bf89810e1a 0x10541fc82890eea 0x154c17a822b0ef2) (w 0x3ec3c183d10ef6 0x1e1c0ec87890bd6 0x1e2407d87830506 0x8b6115877903b2))) (q (q (w 0x32741ca8155090d 0x11cc1a384c10dce 0x17c440b41558716 0x169c43381a30afe) (w 0x1eb404786150c26 0x9ec3958c6b04fa 0x17dc236815514aa 0x1de420a82f5045a)) (q (w 0x1e0c0ec87890456 0x1dec3b7877f01f6 0x454144877507a2 0x1dd405d821281f7) (w 0xea41d141558512 0x8ae31d8b0a83b3 0x27a116c0c10579 0x1dd42e887870aa6)))) (q (q (q (w 0x1df43b9877b0512 0x1e1407d83d10016 0x8f46634283990a 0xecc14242bb8e56) (w 0x188c12482bb119e 0xb9a15dc2830f06 0x197433781298252 0x1d04129802902ee)) (q (w 0xefc5818a5f07e6 0x282415d8787088a 0x1dfc22c87851906 0xf443bd85330ede) (w 0xa243ba80fb0ee6 0xa41088ad68577 0x1d0450483f3067e 0xdfc641855d0abe))) (q (q (w 0x11143c289111116 0x1dbc3bf87870772 0x1dcc1e8877b0a66 0x6ea15ec2890eea) (w 0x30f43a041bb837e 0x1b2c2e182ac837f 0x1372173c4e309c2 0x17142e482ad0d96)) (q (w 0x110c173821107de 0x17dc0dd8213037e 0xa5c57441bb9412 0x91426e868f0b86) (w 0xa5e22186cb0ce6 0xb842b180af0d99 0xe5c2e1831509ba 0xa5e2218297055a))))) (q (q (q (q (w 0xdfc3658a7d0665 0x1d4c0b882970c96 0xfe43b7877f13ea 0x1dd41e8877b1412) (w 0x320c0dd82130512 0xf443bd85330ede 0xa243ba87730506 0xaec3c482bd0bee)) (q (w 0x174415e417181f6 0x1e240b8878501f6 0x6fc61b41718576 0x14cc3b9877506c2) (w 0xf443bd828901f6 0x1a540b289ae8377 0x137401e8ae90b92 0x29f418a831b048a))) (q (q (w 0xfe43ba876f0376 0xa2407d85330ee6 0xf619783d10ef6 0x9742ae82130f0d) (w 0x1dec14480fb0a66 0x28c1ea416587a2 0x5943c280a38c66 0x1dcc01e84090efa)) (q (w 0x1de4141878301f6 0x143c196403d82e2 0x1dcc1e8877b1906 0xf607d803d02cb) (w 0xa0c3c180a30ee5 0x28e07d81710ef2 0x6ee05c85b31849 0x9163df8c5d13ca)))) (q (q (q (w 0xfbc07b83dd1759 0x21f44f281bb01da 0xc2a076c4cb15d6 0x3de1f780ff004a) (w 0xc2c3c3865f04fd 0x3dc05c815502ee 0x1dbc3bf824501da 0x2bac01e81710506)) (q (w 0x21f40de87730996 0x14cc12e877502ca 0x28c3c2828901f6 0xfba051c3d10ef6) (w 0x28c05d822d0616 0x1dcc3ba876f0efe 0x132c01e82890a66 0x3ec0b283d10ef6))) (q (q (w 0x9417988648147 0x198c3478b0b0002 0x2cbc1ee833f0ce6 0xddc43240ed8b92) (w 0x940e640f78636 0x13740de80ed01ee 0x1dbc3bf85c9165e 0x14cc3b983f90eea)) (q (w 0xf41e8877b0512 0x28c3be800b0f0a 0x8aa07fc0fb02ca 0x26bc01485330ede) (w 0x1dd40b283d10ef6 0x55607d87730512 0x5542e1886f0399 0x84c3c380290ede)))))) (q (q (q (q (q (w 0xf443bd80ff135e 0x3ec3b982890eea 0x5dc2e1886e82ab 0x3dc19f86631616) (w 0x84c3c38c3302aa 0x14cc3b7877f0052 0x1dec07f89af007a 0x1df4005878507a2)) (q (w 0xa243ba81650146 0x1efa014c0fb0ee6 0xc4434882f30082 0x99c3044041981e) (w 0x1f458041558c62 0x1f4020886480fb 0x1a443528ae9076a 0x1066198c0f0ce6))) (q (q (w 0x187428381e11775 0x1e24250862b0b1e 0x1e2203ec2db0276 0xe6c0a186e70dae) (w 0x8e4020807d17a6 0x138c2a881550f0e 0x3fc1f584390052 0xfe43ba876f0efe)) (q (w 0x1dec14485330ee6 0x1de4141878307a2 0x2c3c2803d02e2 0x3ec0b280a30efa) (w 0x83c1f385ce8053 0x27d44af84d30bf2 0x1dd41278a690ea6 0xf443bd82890a66)))) (q (q (q (w 0xf601480fb02ca 0xf43c386310641 0xa2429987750052 0xa0c3c183d10ef6) (w 0x3ec0b281710ef2 0xf62fe83f28053 0x1dd400182270f09 0x10601487770512)) (q (w 0x394431847b000d 0x11145fe4007814e 0x1ddc05380410ef2 0xa614487750052) (w 0x11a42b683cb0c11 0x223c1db88c1050a 0x2c4c0a580fd01a6 0xa438482890eea))) (q (q (w 0x1061038777082a 0x1e241ae88c1071d 0x81c3bb84150082 0x47405a81448083) (w 0x1dcc299816500fb 0xf443bd876f0082 0xa438482890eea 0x1dd40a68b0e8083)) (q (w 0xa438481530512 0x10602087790147 0x1e1c04980f10f11 0xa243ba86310c56) (w 0x3c602080290e12 0xd5c3c340fb826e 0x111c07d87890c46 0x1dd402080f10ef2))))) (q (q (q (w 0x10601487090512 0x285c2bc837d042d 0x132c1e0855715be 0x81c1e8877b0efe) (w 0x1e1402082f50f06 0x228c3be40f1844e 0x52c63b80f101a6 0x1c2414487751626)) (q (w 0x1de420a83070052 0x3ee10387770146 0x1dec3c3809311d1 0x1043c1802907a2) (w 0x1ddc1c382b88127 0x3fe0208227040e 0x3fc0408525097d 0x24c5c286250cc2))) (w 0x1e0c07d87890942 0x1ddc0518779082a 0x49c041040e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,123703179010133),(2,67),(3,299613529620355536299294785602),(4,8322187316),(5,2040039),(6,207993875794555023565875363844),(7,136897587060821),(8,69827377405984),(10,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(16,37783101304549962533806100),(17,2147663877),(19,477434892520013853),(20,1376413),(23,123709488275657),(24,21104029996758301699434112847670951967),(25,515042602433362833698198765704),(26,108312969494662),(27,136904298537032),(29,116554071703605),(30,4612176957520579371028),(31,4161183751),(32,1974440),(34,76472860120872193237770402),(35,5192928280498714375092290679185553),(36,9445746394416463192209),(38,8486484176836352336015),(39,72845344589573134576918664),(40,122060287959175),(41,68725852823612),(43,37783064411064565169143839),(49,70126220870269782511984775),(50,9150490364358582894712),(51,8301940153461960220805),(52,14905541237436584525856),(54,9408875425917187055816),(57,1040455223679312073),(58,1139537164662710374),(59,113262516625542),(60,9445872508949924913213),(61,77380661308244735987212496),(62,31435797935129352936636445),(64,1080987620258488521),(66,66527433515093),(67,67793163363561775000773786327532978220),(71,4161118240),(72,8523726907),(73,13490258012),(74,10404368998033204142103),(75,1148544913673740489),(76,1819524075560099884),(77,77380661330763833635692744),(78,2576175535806227546357594954498079),(79,486445391383535689),(80,61964717119177838510112915),(81,1376353),(83,8322211925),(86,314474553042897657137050665020),(87,14647097636781151133702),(88,262463237744553761984366157830),(94,5838979091),(95,139103523487844),(97,468430992672440327),(98,86321663205428),(99,2576175535806227546357594484736031),(100,86321663090740),(101,1080981019094589574),(102,117108525670452),(103,702643465285042229),(104,954845044417790005),(106,32038969473756370651242500),(108,10810269442293295915054),(109,3911146639524423548959),(113,2150183024433192951147304811921412),(116,32039928803546089866297350),(117,1842018981268160520),(118,90552633044049017132931872906778024399339608181588020),(119,21104029996758301994582019126065594396),(120,756674563299409952),(122,4612163453320042184735),(123,299612925304997159177395142664),(124,77078356133924276428005577),(130,139103657705574),(131,436895898267099168),(132,436899197338517535),(133,3837386693622570016800),(134,1842018981738201120),(135,309514329667076999896671682592),(137,2028451431934945550567630908325894),(139,12819243040),(140,112163407560756),(141,116553870180384),(143,4612122903879153352733),(146,14228103252),(148,3837359667078278750276),(150,9150598491985956544632),(151,34156065411128564165902358),(152,46734143561745),(154,262474421304599456974683562005),(157,69827377619015),(158,802215372107708032169250717765),(163,94295812858018884861547229632622614216053833354281026),(164,1148536666665394383),(168,67103352950386161726840915),(176,68726590816287),(177,30226281747635774693720070),(179,1153061708514517182),(180,468429893160804397),(181,1153061708313092311),(185,3984965149814423920645),(187,1315079681447600132),(188,1315106069726666756),(189,68010268680579649086038109),(190,125905424130100),(191,16710803509),(193,153825244228833980577620628319598318878757),(195,1324114368627269638),(197,2039932),(198,4094124054),(200,77380661330765482903134408),(201,5838544903),(202,1744948),(203,20605326119329653072569700807524859948),(205,2576145826152753955805151369797664),(209,307041168527758110209454997532),(210,1044961016020639797),(212,1179681),(213,1044962115666501694),(215,555361594274298058086255763462234984431660),(216,32040297616812779986280454),(217,102266259734690),(218,68723033874464),(221,25692108871239971985596422),(223,257522056942888122233301475381),(224,633902378027517763355500060834),(225,9445818464106941382829),(226,77078356133924276428005582),(227,4899110919),(228,138554371768461),(229,1783521666820161580),(232,1148541614534877319),(233,38388006936219995228094495),(234,77380661308242536896782496),(236,2515298597341651348065471051612188),(237,4686036002956273795125),(238,3557031941),(239,136902620815432),(241,77380661308242536896733344),(242,37783101295547712356818964),(243,14647043593584213409810),(244,16040190086),(246,2271773491464582780496249394085892),(256,8486502191785355886792),(258,5704736821),(259,1376343),(262,68727664894005),(265,2072628),(270,1121520016971981000),(272,9150598488138068492316),(274,8892402627247341117606),(276,4564091872093458728512109260570781),(279,574474001996506921287833665669),(281,477429394961874964),(282,69823015378970),(291,110016861820450416187842604),(292,1148557009375387855),(296,38387305811307161349931014),(299,55528894382125),(300,572025878663094304),(301,121504423911453),(304,851275997957562420),(305,1139514621251829917),(306,68725651431484),(307,139100905775156),(308,1416263395516112257508691222076352946025889822),(310,222108462866476),(312,2535578529251761908807683696590852),(317,69826572435503),(320,76473450434700799750308045),(323,16912449589),(324,1745064),(334,80273342496835),(335,72544035688024499699752981),(337,2150185507567564412954014323359748),(338,9445881440825787473993),(339,887298196832829572),(340,896305396087570564),(343,8388976657),(344,4649047937567345533001),(346,262470492295739760873408970758),(347,2271810634803806764752605657825289),(351,8560320643241886785589),(352,11953940561512800755716),(353,6571810230749138735093132105924657),(356,69826438160422),(357,55531981676597),(358,1008875043122053186),(360,32038969469262118080741398),(361,954875284611965060),(362,1026932878649892996),(363,1026937276696404100),(364,1026937276964839556),(367,6510051376),(372,4169432591651232735311),(374,16913268832),(375,807170154911494033511581073480),(376,14362001458),(378,16107503721),(382,963856090553565245),(383,70126220946838673564442760),(384,963883583378350214),(386,1035945575865442438),(388,7583686688),(390,117108928127037),(393,252565763055637102945328340998),(396,1405099412452998472800808536927540671334957074),(398,4888645082934460398743382972489829),(399,253972),(402,963839046848266306),(408,9445881516151260446895),(410,1139534415481462938),(413,69827377897532),(415,15053020595190753755202),(417,923326993851793540),(418,68727664648261),(419,68010268698602296885616785),(420,932334193106534532),(421,32039928803547739469381652),(422,75264524615085071064031439),(423,986377388634980484),(424,6510067760),(425,119860593524899),(428,18777536198221792527885992874081648684),(429,2150190453584585924434242635489284),(431,33853944789817235360546820),(433,77380144830940816575168676),(435,9445818464106941358256),(439,1135037413527888044),(440,77077913344508114606137545),(441,138546787295285),(445,138552693194805),(449,633897843965326331746319007945),(450,32039928803546090068017158),(452,9335137992517187469517),(454,138552828133500),(456,1787969188669833225),(457,138555176222773),(464,16913473660),(466,508960090381459488),(469,309517050082244055185573969926),(470,1013427027905683604),(471,80273342496881),(472,574473095154568256077478568134),(473,9445881522747189420189),(477,32040260898990309553471508),(482,4612154448319676522569),(484,68010268698602297154052241),(488,1876136),(491,68726725271643),(492,14647043593584213393426),(495,4169459615997977288777),(496,8214690355266556165292224770646037),(504,77380661380308926557970608),(509,38387564205356126589927447),(510,1010196855158174857030407831584),(513,436896997912944662),(527,631415314462674765064131125410),(529,8301998720048258031644),(532,37783396479476191304785992),(534,68725986992208),(535,144295676237469191225163156114291038543892),(537,1010196855158174859230102298690),(538,68010047315149916877381782),(541,77380144799410672321093833),(553,1085494517279514710),(554,116556286443604),(555,139103255052384),(559,436892599463444511),(567,20937612818534210775861838628795260994),(570,53332421566486),(578,563003286044237856),(580,119860593524766),(582,4612194980716792684617),(587,633901471333153050184327495877),(593,8322375764),(595,1153061707843297487),(596,1842030525804879918),(598,572023680042459209),(599,16979255381),(604,1842040974185308206),(605,8322187331),(606,131951194325124),(609,3557138461),(614,563012082606710804),(616,534854477731978015660810477628),(618,1876020),(620,68010231742054406217244806),(621,68723033767967),(623,563003285574426692),(626,16979255326),(628,5839167541),(629,8322482228),(630,16711491636),(634,4464575992131244785671),(635,4058752127208035762239),(636,1008859098793811989),(637,85767611654165),(638,1080925488924762133),(639,127558852305022),(640,1744949),(642,21104029996758301810123584488713207838),(655,46733271146501),(656,139102583947294),(659,136347495702615),(660,9335137996365679403184),(661,17614218290706688381977924330357768212),(665,954873083440439365),(667,563012081533165641),(673,17614238573116594006839822205619388460),(674,1148550411634614491),(678,136347965653052),(679,563003284902903825),(682,279807395833728110513388732462),(685,139654620708924),(689,13429788193594314162220),(691,9335137996365947764900),(693,1080987620459790493),(696,2039860),(698,1135037413527748780),(702,508963939410526255),(708,1139547059529613432),(709,253960),(718,9445881515601102094542),(719,5387052824447534465111),(720,1144045712428351662),(722,4686036000755170132021),(729,1824004582758588422),(730,11879309372),(756,8523620383),(759,68726725288027),(762,1842018981268070406),(765,563017579627978772),(768,68727664525357),(771,29140078297108),(784,2072629),(790,314468810276103404803521347590),(794,8855391971834075971657),(798,123159530176565),(800,1787965337157812228),(802,1751958533056086060),(804,959356339216982078),(807,3252489),(808,3350793),(809,68726725238869),(810,1819516378978680864),(811,122604070322238),(813,3350811),(815,3252517),(816,1148557008301678808),(817,3350821),(819,3252519),(820,9408852905719019888797),(821,1315106072478261252),(822,77380144799411771899355281),(823,14352044320389790793794),(824,1783483730447679532),(825,14499618272979467206722),(826,1819512527466643500),(827,1842030525603495980),(830,4094124070),(832,3219773),(834,80273342496875),(835,10939785303),(836,3252549),(837,3318085),(838,5387052824446863056925),(840,3252551),(841,3837377684773577949189),(844,14942340130748496445506),(846,562996686692261908),(847,9408924968811891458255),(851,1148541614803345562),(852,9298240003512342618217),(854,1116978477548609557),(862,1026900988382969956),(864,900800198816596040),(865,954843394345042004),(866,1134987379439861884),(868,1143994578694602878),(869,307042983687519092713074475052),(877,963850593599782998),(878,1035908187637710950),(879,1008886589873487968),(882,657604719426961424),(886,309519165997544756919897989124),(893,2031669),(902,68727664943149),(911,391859351230611484),(920,80273342496798),(935,544994385696727110),(940,1148550411634614494),(942,9335137992517186986129),(945,53332018634781),(952,2150098844208105591415719610859524),(960,1035942826683719814),(966,1117012568181407864),(974,508963938873499696),(976,8892371098751414640836),(980,5838880799),(984,563012082606874641),(992,7583809553),(993,2150168177918503742550628840783876),(997,1116972980930379896),(1001,62126567981073),(1008,1148557008301646014),(1058,68725584339004),(1067,4026794015),(1068,8523235350),(1069,1783494178089844768),(1070,46732801212438),(1071,69827377741886),(1074,4464566976134219612168),(1079,68727664844845),(1080,5704745013),(1083,33854018585804027250196524),(1084,5838733332),(1086,468430992873914404),(1087,8523620439),(1090,4161183766),(1091,9408956494009484279928),(1092,40134254968849),(1093,69827377725500),(1095,1013428127551529110),(1098,382851049645481989),(1100,495453140528439366),(1103,279808000370424893023302664236),(1107,69827377856572),(1109,69827377872958),(1111,8523849822),(1113,8486529217774857560160),(1114,3557064724),(1118,139104864895060),(1120,9445872500154771898583),(1121,262470492037476332793191841836),(1122,7933005284632488460420),(1123,1080990362527146014),(1124,1026930677142986857),(1126,9445872508950931939516),(1127,9445872508949925167261),(1128,9298194951023394496617),(1131,8389001245),(1135,8523538463),(1136,46732801359901),(1137,3557007380),(1138,4026966036),(1141,434205),(1142,8523235366),(1143,69827377725493),(1145,508960090515644448),(1146,68725651447861),(1147,1035953266741813278),(1148,2271904730338006202848682145497134),(1149,69822209851423),(1151,6107619359),(1155,454914145604223049),(1156,9298194966416557285481),(1157,8523218976),(1159,57181517258799),(1160,69827377856604),(1162,68727060545581),(1164,563003286044188703),(1165,454914145604149268),(1167,8389042196),(1168,8389304373),(1169,508960090381426720),(1170,8855464086055177527368),(1177,1080990367828877417),(1181,10133700616),(1186,50583239548948),(1190,10133700628),(1192,5704687652),(1193,68726724927508),(1195,68725986992181),(1198,37783101295547712356819004),(1200,62128917282889),(1201,454914145604149301),(1205,544988887400505429),(1206,33853833920188962826453008),(1207,4899209223),(1208,1564845),(1210,311327),(1211,69825297104947),(1213,8523137055),(1219,5704687645),(1223,10939785276),(1224,6912925703),(1226,130857454854231),(1228,77078319244940828349309135),(1230,2555846082063747991168796903096350),(1231,1026889442101403678),(1234,131948576833616),(1237,8523825262),(1238,314470321470415540720478142508),(1245,16643981345),(1250,563009332753956893),(1251,1148541614534877334),(1253,69827377668125),(1255,72846082459336082153635976),(1260,1080989268317249641),(1262,2576175536713622981926657091674158),(1265,77380144799411771899838671),(1267,13422362687),(1270,8388861981),(1273,53332018757661),(1274,382843355748802580),(1275,218257487486980),(1277,123314603042287727034376258),(1280,62129588469808),(1281,34088216174613),(1283,507923),(1284,53332421550148),(1285,572010485097603104),(1288,2147737620),(1289,1148536666665377993),(1292,8523227183),(1297,4612231016111485501508),(1299,16912310332),(1301,37783101295547713162223652),(1302,8389484636),(1303,68726054076475),(1304,8389361723),(1305,69827176046639),(1315,563007134804615245),(1316,468430992873758767),(1317,544994935452770340),(1319,3837386691975785865248),(1320,486445941273698372),(1321,468429892825489444),(1322,8523595835),(1323,3837377684776262672452),(1326,1148550411634532553),(1327,68726255427661),(1328,72846340826363998915141768),(1329,572024229395554336),(1331,69827377455136),(1332,4612172464368527114300),(1334,68723436421151),(1335,468427692459982865),(1338,77078319276465475716628670),(1340,9408924972108949561510),(1341,1026937276494618756),(1344,58830852235332),(1347,1153061708514443471),(1349,563003285440143392),(1351,69822209974304),(1352,8389091360),(1354,2576128491365168170659189658861612),(1362,1153061708514517214),(1363,122408425186410819356295234),(1364,119688342092277903713206338),(1367,1010196854899879905402200621122),(1368,563003286044188704),(1372,37783101295547713162223684),(1376,68727060406304),(1379,574473094970082798742581878982),(1382,4624924243810295344893577338617988),(1383,508963389319012425),(1386,3837359659931050475552),(1389,68723637854240),(1391,468430992873742368),(1392,16643981375),(1393,4612154448320548937801),(1394,8523317279),(1395,409631),(1397,3837386691974577856580),(1398,16643981350),(1401,1117003217701371920),(1402,563003285440184340),(1403,6912622639),(1407,896273505820680260),(1410,32988368994321),(1414,55531511914501),(1415,53332622876701),(1417,92369446412309),(1424,16912310364),(1429,262473816140686350512724017158),(1433,32039928803546090067722260),(1434,508966138433806372),(1436,68725651120160),(1438,77380144799411771564171424),(1441,5704802357),(1443,6308945982),(1446,563012082338537545),(1448,3911007015289644908566),(1449,6509740052),(1451,75264524615086170844102863),(1456,68723637747741),(1457,77380144799411771899830473),(1459,4161241119),(1460,8389115933),(1464,508960089911697440),(1467,5839167517),(1472,1153061707239088283),(1473,123314344747336099095494722),(1474,1148557009174143191),(1475,6509953055),(1476,72846340682231216505757705),(1477,69827377897575),(1480,68010268680581851062206621),(1481,491551),(1482,56630687899667),(1484,8389492795),(1486,16979525732),(1489,54432000286740),(1497,563017029335531597),(1498,1035953269560516713),(1499,901257829432703996034072281156),(1500,20771479616321144268780476713712910342),(1502,77380144799411770892746909),(1503,4612194982366664106037),(1510,8523726870),(1511,5704687647),(1512,2576128491667288936085707345477676),(1518,30830043577577798159613956),(1519,69827377233949),(1520,21763099804354644795244548),(1521,7181320242),(1522,572019280922140734),(1523,1008926177124515936),(1524,262470492037476332790507159556),(1527,116558701961237),(1528,2150173130585465956269840052797468),(1530,657599221734236180),(1531,1035953272043544681),(1535,657599221734563900),(1537,1148550411634647206),(1538,1787969188669947924),(1545,70125999545369695016329352),(1550,454910296508039221),(1555,8523218975),(1557,21103786620225480697436294949256937516),(1558,393247),(1559,47833453936662),(1560,5839044670),(1561,68725584339012),(1563,46733808074805),(1567,2535563671855448907461402672087084),(1570,7583793169),(1576,71939646596741221290393732),(1578,109956867620917),(1581,270245116848013317),(1583,9150666049822886010953),(1584,8855464099249048592480),(1593,14905478176593488027680),(1595,1946337300),(1598,89620667342869),(1599,6510067772),(1600,1842034377115516977),(1603,508963937866588197),(1605,1026935627428962436),(1608,15033172001),(1609,8191345273908451582099),(1610,434207),(1611,16643981365),(1613,69825095983126),(1615,4161183773),(1617,51682885550111),(1618,1117002668415320073),(1621,671116617820700759),(1629,32038969464750270773895174),(1630,1080922741421121609),(1632,481942341511979081),(1633,69827377405983),(1635,6510051359),(1638,116554742792225),(1640,1044962120633180246),(1642,1013431426018992285),(1645,1148540514956050595),(1646,4899201041),(1647,9408961005855583166665)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2715732 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x128431286610705 0x3c43be40fb882a 0x2043738073029e 0x3ec3c48307079e) (w 0xa243ba84510f0e 0x24c21c80290e12 0x1ddc02080a30ef2 0x2c4c63b4073840e)) (q (w 0x1df417c840701a6 0xc1c260813301e2 0x1e1c07d8789082a 0x1c24144877508a2) (w 0x1de404984390052 0x81c3bb80410146 0x30ac30a407380e6 0x1cac09c827d011e))) (q (q (w 0x1cc2398a5504f6 0x113c3c380fb0f12 0x24c21c844108a2 0xa243ba876f0efe) (w 0x81c3bb80290e12 0x28c3bc80410f06 0x1dcc299807c80e7 0xf443bd876f00e6)) (q (w 0xa438482890eea 0x2332014c04105ea 0x77c3b9404188d2 0x2a0452b82a280e7) (w 0xacc1658175037e 0x1f7c660882280fb 0x25bc50382508127 0x1f2051c2770296)))) (q (q (q (w 0xacc60e895115d6 0x1f610184cb0186 0x84c078c20305e1 0x176c3d4852081ff) (w 0x3fe109820301fe 0xd1a08ec5350051 0x12843ac4137882a 0x1f3406d87468273)) (q (w 0x203a0a1c7e71086 0x13b20a2c7fd095e 0xa2078c02901e2 0x14f4014414d8a5a) (w 0x12e45198a8e829f 0x96434c833f00d2 0x1a62f5815b0a9e 0xa20aac17d0051))) (q (q (w 0x267425941658312 0x137c0534171820e 0x5f62c7899482eb 0x45e30c811706cd) (w 0x2f820c4c5930449 0x3f408180d701c2 0x7361c08876837f 0x77e2e389771356)) (q (w 0x16dc2e081f90b41 0x130c0e7877083c3 0x3f414d8039052a 0xe6059824d0206) (w 0x20d2103c0b50d39 0x1c8a107c5130a3a 0x564648421798ee 0x1bfc00186f0844b))))) (q (q (q (q (w 0x176c21142278de6 0x16144ee80ee8457 0x17ac308885f0b0e 0x127c467848881df) (w 0x8b63ae86310936 0x65a020c6310081 0x2b541c081ef0566 0x66c4ce823f0f3a)) (q (w 0x56425a860711ca 0x36c05d80850752 0x127c1a941978a3a 0x223c21a419b8936) (w 0x12840f04239882a 0x7861a086310502 0x128439881d30d91 0x226211fc29d0d0a))) (q (q (w 0x299c13489ad0276 0x4cc36485eb03a6 0x8fc5b184c10c56 0x6f40f086c51866) (w 0x1a1429e887d09ba 0x105425582ab053a 0xd5435e84cb079a 0x1b7416c836b06d2)) (q (w 0x114c5da802f0d86 0xa415383f9097a 0x12fc25085a08277 0x18cc2e88539092e) (w 0xd041b4813b0ece 0xfe422981ad05b2 0xf3420a802f054e 0x31f44a6413b897a)))) (q (q (q (w 0x78c33482390266 0x4620e9c4150c56 0xabc04e411991ea 0x299c39886e504fa) (w 0x130400f8133068e 0x46421c8451089a 0x1b140cd81d30d92 0x1b0c09d85d9058e)) (q (w 0xbc20a83cd0dba 0xa9c14e84bd08a6 0x177c169409d87f2 0x69426a4119813a) (w 0x1b1408c82cf0d86 0x46625e811d0bb2 0x263a03dc62b00f5 0x1ec36482a7061a))) (q (q (w 0xb5c20782d508c6 0x12f404e81191916 0x4ec2ed87688277 0xa9c04e811905ae) (w 0x12ac0188728813b 0xd5414e868507ca 0xb1436080ff0d8a 0xc6153809d0db6)) (q (w 0x29e436e850f0549 0xd04180816d0052 0x27436d82c50d82 0x1dac31582cf0d7a) (w 0xc625e82a70062 0xa9c04e86870db5 0x1a7c24e83528233 0xa9c25e83f506e2)))))) (q (q (q (q (q (w 0x1b2209dc41b0062 0xc416a813b0232 0x174c3b340318bbe 0x1b6c01886c30006) (w 0xcaa08cc2a7013a 0xc1426481ff0106 0xda41b580370b82 0xf3421085390682)) (q (w 0x46416b82d9060e 0xc3b3800b0c66 0x27436d80310d86 0xa9c0d681a7097a) (w 0x174400786c48063 0x3e36180310dbe 0x13d436581bb0755 0x6f42658159149e))) (q (q (w 0x4cc52786ca806f 0x8f41f98127088a 0xdc61b80d10176 0x21f4528801f037a) (w 0x2ed426589f31412 0xebc25e84530dba 0xa9c155829d0d0a 0xda41aa86bd05ae)) (q (w 0x3c3e582d906da 0x3e36180310dbe 0xc436f82ab02e9 0x176c007c00f0d86) (w 0x2ed201bc2a70ed2 0x20e28488c919a2 0x1b940148b89062d 0x12f42818a6f05b6)))) (q (q (q (w 0xa9c0b680350556 0x1b040a680310dbe 0xa9c04184bd08a6 0x14e0298484813b) (w 0xa6c0fb867b0ce6 0x3460ac8adf061a 0xa9c14e8685075e 0x157443e81bd001e)) (q (w 0x29bc2658aeb14a2 0x1af436e82ab0d82 0x101208cc0310dbe 0x1a418e876b19b6) (w 0x293c14d80d103d6 0xb142088159061a 0x6f42a8855d0232 0x1b74265887d14a2))) (q (q (w 0x12f401b8083013a 0xaac14e8685075e 0x1af401886df054e 0x3a01bc00f0db6) (w 0xa9c01b87670baa 0x298c12c8a94806f 0x1f0a034c5eb08fa 0x37c23f88ff0046)) (q (w 0x2bac237409d8282 0x14f436e86c10996 0x40402a81990a5a 0x157403480e508ea) (w 0x29a40f581b9039e 0x564186864905be 0xebc25e85db0d8a 0xd4155829d0d0a))))) (q (q (q (q (w 0x3c35e82a702da 0xa401b80310dbe 0x2ed42ea8766806b 0x1b7a034c50909fe) (w 0x1a401b803110fe 0x3e153800f006a 0x2ec26a40358bbe 0xd4361844507e6)) (q (w 0x1b1401886df0556 0x1b12007c00f0bb2 0x8441f740318bb6 0x9b42718bb7052a) (w 0x2b5434c86cb0d9e 0x95c1598a09020e 0x2f3c39840358406 0xc4034c6c3006f))) (q (q (w 0x34605384ba8063 0x128a025c04b00ed 0xf340404077814e 0x46628582e88103) (w 0x136209dc54b0419 0x11ac1e4416d99aa 0x66620a81e282eb 0x29d20cdc00b0b39)) (q (w 0x10a405341a78016 0x6e61508312835b 0x11a0ddc54711f1 0x14644ae404782ba) (w 0x70631181c083a7 0xa7a07bc51b01ed 0x156416141e18006 0x7fe26584f483c7)))) (q (q (q (w 0xa20fdc1fb0051 0x7f4014420d8a62 0x7e60fc802883fb 0xa20c7c18f0051) (w 0x151c18c402980d6 0xa64168829480d7 0x1b1401882128423 0x105404083228063)) (q (w 0xaa449d840a8103 0xaa449d840c8473 0x10443618ab108e6 0xe54193832300aa) (w 0x2045f38031096e 0x53c1a18349069e 0x3c15486c1097a 0x53c0148a60847f))) (q (q (w 0xca402a8238848b 0x8fc22286c30822 0x2f9c12286e502ae 0x3c360814f0102) (w 0xd0c1548031097a 0x146c0418349069e 0x3142040c6bd07f2 0x1b2425e858f09fe)) (q (w 0x27c01e8c1c8107 0x1b0a01ec0bb0566 0x20a0abc0370baa 0x2fa2041c4bd029a) (w 0x2cac08780a90892 0x132c0ff8a4f0d26 0x73c02980830dba 0x1af4040829b18fe))))))) (q (q (q (q (q (q (w 0x56412781db0bbe 0x1b0c0188685053a 0x14e0ab87cb006e 0x103c017862b0321) (w 0x2045ff86c88103 0x1b0c02986df097a 0xde018824f006e 0x93c01b8bff0105)) (q (w 0x96c1fb40378062 0x3c01880cf003e 0x119c65583f680a7 0xdc36d800f00a6) (w 0xdc5fa86da801f 0xb7457187c280a7 0x11cc1ff8ca30b92 0x23fc44486e50cda))) (q (q (w 0x12f4342829d01be 0x146c01b86db0062 0x1b042ef86bd0e62 0x2cc00f80b70836) (w 0x3c20e87cb00a6 0x26407785a4801f 0x93c44588a706c2 0x21bc2ef86bc8103)) (q (w 0x229c1b083e10102 0x18ac36485eb1116 0x14c059824f001e 0xc425e8685053a) (w 0xdc36d84ab07ca 0x119c346801e801f 0x3e01b86db001e 0x1b7c01b859f0db5)))) (q (q (q (w 0x50422f401f801e 0x112439880f5013a 0xc4342829d003e 0x3c36f80370db6) (w 0x584398400f80d2 0x7e0188685053a 0x88c10481d703bd 0x24444ce4031843e)) (q (w 0x190442d40378bde 0xc2029c1ff15be 0x17ac13b89ab10de 0x7f40ae89ce8063) (w 0x2061e682fe80d3 0x2cc1268c5b0071 0x1ab401040398296 0x6ca010c83f0e42))) (q (q (w 0x82041c1fb03f2 0x8639087c908a2 0x4cc2638b3d0f01 0x11cc02884050022) (w 0x2c2b8818b115e 0xd32028c4170c66 0x15ec1ef4099882e 0x33e5708294813b)) (q (w 0x182206fc26b034d 0x75c0d840ef86ca 0x9dc19d80ac81eb 0xb401588b4821f) (w 0x10041be83fe8283 0x16dc0e080ee82af 0x163c2528be70ada 0x534253875b154a))))) (q (q (q (q (w 0x158c04f87d881df 0xcc405786cd0786 0x1fb411e826311ca 0xd542ed856d119e) (w 0x30c12b83b317ce 0x1d6c3d987170406 0x204c26582490b46 0x23ac40e845701de)) (q (w 0x27e40e85d91022 0x5400c801d003d 0x66234845b002b 0x2ec1f78a0702c5) (w 0xb6c27888990b92 0x221401f80d3081a 0x127c4f1401d8406 0x1fec03e882a807f))) (q (q (w 0xef400a40af906e 0x4c00b800e8187 0x127400a400f8036 0x1fc406d873c81df) (w 0x1f7a0b1c7bb0fba 0x1a6463941a7997a 0x73e640833e8383 0x941ee81d90635)) (q (w 0x50445a83f307de 0x65a012c0050182 0xea447984b70856 0x1902060c107000a) (w 0x2bdc303867101ae 0x8144b781dd10ba 0x14060883309fa 0x24cc0d382250406)))) (q (q (q (w 0x2174125835a8183 0x21c40ac820503ba 0x80c00287dd15ee 0x35c49080c081af) (w 0x1cd2060c933034e 0x38a060c0c1192a 0x2484102807d004a 0x13e44708af710e2)) (q (w 0x1fb440987d91032 0x24cc10180c1102a 0x101c15a8afe8183 0x6340c280d301ce) (w 0x58c0f981a30cfa 0xc245c38cc708be 0x111c479842b08e6 0x802071c3a9096e))) (q (q (w 0x182c071899d06ea 0x3042f28427000a 0x11cc0838085034e 0xea425b88f30856) (w 0x84c1c640e39266 0x38e11280c101c6 0x1407180db0e85 0x21a071c933034e)) (q (w 0x2ce41bc83850566 0x25bc558842d020e 0x11145a68159021a 0x24cc0d3800501c6) (w 0x9d406e8210810f 0x56439980e3800a 0x30ca073c933034e 0x39a083c0b90582)))))) (q (q (q (q (q (w 0x3740974087810e 0x5640028b8704ea 0x17f4345865481cf 0x1e741be809d03c6) (w 0x112431c82a5133a 0x10ac07380090bee 0x1fdc4b0815911e6 0x69c04387d50fe2)) (q (w 0x179400289330c16 0x38c39c40878182 0x21c060c225102a 0x39e4f38294810f) (w 0xd438c807910e1 0x17dc2d185d90126 0x5643b18b430c46 0x1e63ef80d6806b))) (q (q (w 0x92403680350029 0x1764400403580f2 0x1e401a880300fa 0x2142f28427010e) (w 0x6bc0b840358426 0x2142d18057021a 0x2ce45458a2d000a 0x111425b84b306f2)) (q (w 0x2e4029835e80f3 0x2ccc61986530156 0xde403c87dd028e 0x2a2c59c84b70966) (w 0x28b400280850b46 0x182c0a18225088a 0x2fda01ac087006a 0x142415f88d10bb2)))) (q (q (q (w 0xd45fb84d517ee 0x1fcc0718734806b 0x27a01ac03502b2 0x69203cc81d0c46) (w 0x1e401e8811023a 0x84c17640798a2a 0x204c3ec807900fb 0xd604380350fda)) (q (w 0x2e1423683870989 0x1e62508625038a 0x81443880d90cd5 0x17644268843004a) (w 0x72012c987099e 0x1f845c2826b0aee 0x2bdc2508025015e 0x1c6a00ec9330406))) (q (q (w 0x261c00e883700ea 0x11b4023401d806a 0xe411540258c4a 0xe340988227004a) (w 0x179400e8425100a 0x765a180350006 0x19bc3688acf048d 0x172c0bc865d0cc6)) (q (w 0x85410c844d037a 0x2ec47a89530bf6 0x93c422851f1686 0x160c2d74025807a) (w 0x19bc322839903de 0x8640de81790cba 0x14dc05d820512a6 0x21145a1883303a6))))) (q (q (q (q (w 0x93c28f8025049e 0x76499801d0276 0x2b3c04e85fd1745 0x1bbc0ae8078804b) (w 0x1f8c64f87c10e22 0x1f5c3f387e104d6 0xbac27840398006 0x1bb42e58113113e)) (q (w 0x85410c844d037a 0x81447a8c3712a6 0x2efc3d3851f0176 0x24cc12788450fc6) (w 0xd400e80390fba 0xe609f80e2803b 0x11e109803d8e8e 0x1d3c187858b0e7d))) (q (q (w 0x11e4998047134a 0x740238213106d 0x7cc02e80d4808f 0xa5414d810301fa) (w 0x79c3384075827e 0x135439d408781aa 0x17dc513803903a6 0x17dc51380390e86)) (q (w 0x20bc18784f0813b 0x162c2a38549134a 0x301204fc00502c2 0x280413686710b66) (w 0x9cc147828d12de 0x16cc1ec40af800a 0x25bc06ac6750ce2 0xd6206bc0050612)))) (q (q (q (w 0x945dc80e90ca6 0x88a012c005038e 0x9406cc0f3026a 0x281c06b8291000a) (w 0x1cfc1298243015e 0x96499809f0e7a 0x25bc14c890f01a9 0x1d0a06aca07000a)) (q (w 0x24cc04e809f004a 0x1cca00ec047003a 0x11e3ef80258072 0x4cc08d401d803a) (w 0x3a65b38734813b 0x21a086c7e104d6 0x9e40da80a9016e 0x1cd409f807504de))) (q (q (w 0x1fdc3d587f30faa 0x1d6074810d0ff6 0x4cc0ae87d30de1 0x1c4c3f0807904d6) (w 0x1d4127824d0ff6 0x27c39a40758fee 0x24cc01a80750012 0xac2004c01d0faa)) (q (w 0xd43f884ab0c16 0x743ea80090fd6 0x6430440099266 0x6631582490ade) (w 0x540d9823b0669 0x92402080190b2e 0x8f41b987e1170a 0xd4004800f10e2)))))))) (q (q (q (q (q (q (q (w 0x3c07f838c801f 0x210c01e400f9242 0x3c00ec2130033 0x1284315861a80eb) (w 0x165c5c0828a80f3 0x18ac22e816b0d4e 0xef41f840878942 0x4740aa8363002a)) (q (w 0x16542de409f8c56 0xf4c04f84890aea 0x4cc0d481eb177a 0x9ac04382950526) (w 0x2a6250862b0c36 0x1c14054897100f1 0x3c0048b93040e 0x3e03a85f7006a))) (q (q (w 0x67c02e805903d9 0x5842c58cdd185a 0x2a1c2444059800a 0x1763158133177a) (w 0x1cfc02e80d50e79 0x9ac0438a0700b2 0x18ac30d84a10b46 0x1c740b040598942)) (q (w 0x90c00280590e0a 0x24007825304aa 0x260238075006a 0x6c0098017003d) (w 0x20bc01c873c801f 0x4c28a80468027 0xe439b40098012 0x2400dc805002f)))) (q (q (q (w 0x1cd2004c0350006 0x2401ac7f30072 0x11e2f286fa8013 0x84a02cc255040d) (w 0x97c63f405d808e 0x3f424c821b161e 0x1a042fa86b7063e 0x61434786950d22)) (q (w 0x152427982ef02b2 0x6840ce833d0a8e 0x1d600280850672 0x182c03a805d0079) (w 0x3040238009060e 0x40c44a81be80eb 0x1d40094079800a 0x230c09e8c3280eb))) (q (q (w 0x12dc42d83790d12 0xc245b884b31582 0x28c42fb8b21000a 0x21e1838225088a) (w 0x2a626581831445 0x56432f830910b5 0x2ae4016825302ee 0x21c51585530c0a)) (q (w 0x2403a80c1088a 0xe43a14075808e 0x9c205bc83b010f 0x26741a58c330056) (w 0x2ac45458b3906f2 0x182c0ac8039085a 0x2c840028085060e 0x1cf2015c5f7088a))))) (q (q (q (q (w 0x2c341dd80ab00a6 0x2c8401581590072 0x1400e85f7088a 0x11c00480750182) (w 0x1d6042801a8057 0x8a206ac0f90011 0xd1c0ae832b08ba 0x105400783cf0052)) (q (w 0x154c0bd860481d3 0x1284622873b0dc6 0x2a452540f9882a 0x90c009873b0aa6) (w 0x1e2054c03901f2 0x54414881f507d2 0x280441788231502 0x1e62a38a2d144e))) (q (q (w 0x1e401c80a90e09 0xc1c00c805909aa 0x35400484150942 0x1e6023802b0b46) (w 0x20ec42681610e85 0x107c00a40a98f8a 0x1054007846b08ba 0x356250862b16c6)) (q (w 0x2d410b80d3138d 0x58438240b58e46 0x1405a8a2d00b2 0x18ac5b1843901aa) (w 0x105403c805d0152 0xae01580090942 0x179411082fd1389 0xae015807480b3)))) (q (q (q (w 0x1d601585110025 0x210c0ac80e30e8d 0x208c02b4079903a 0x2a626a88b311ee) (w 0x267401b84d71865 0x12cc02b842d06f2 0x22cc4178159088a 0x2a4267850d14be)) (q (w 0xfe4305800500f2 0x11c01580750426 0x11141328af480eb 0x584288883a80f3) (w 0x1aa400288c70026 0x28b40b088f68027 0x10e400284d51212 0x11c009862b16c6))) (q (q (w 0x17400484a10056 0x1444404401380ea 0x25aa03ac4af020a 0x204c40180a9888a) (w 0x20ec0f08232816b 0x1405a85111012 0x4c0158075071a 0x2d6286880080eb)) (q (w 0x34e25781050bb2 0x200a003c1ad000d 0x11145168007016a 0xc1c26a80051166) (w 0x24069838d0b46 0x1d4009802b008e 0x34c192838c8013 0x2400188050f5e)))))) (q (q (q (q (q (w 0x2601a802b0026 0x52009cbcf0e85 0xe439d402b878e 0x9b403f829880eb) (w 0xe7c19f869901d6 0x1fe1d38159000a 0xda00cc05d0031 0x2ac4545839d124a)) (q (w 0x564216896102c2 0x1114590800507f2 0x4a407640378bee 0x209c1e289070566) (w 0xfe44ec80370fc6 0x17dc2228b21000a 0x1a242198106806f 0x216c33b834b1186))) (q (q (w 0xc245458b39073a 0x28c40028159085a 0x2d62fb84451642 0xc1c05a80570e85) (w 0x139c59084d5006e 0x17dc00280470012 0xb3201bc019088a 0x1400c8037102a)) (q (w 0x7ac06f8350806f 0x267432985510b76 0x2a2c1ca847306f2 0x56421680570966) (w 0x163c2d180050c16 0x15e2228b21029a 0x11c00e821307f2 0x1f200ec009006e)))) (q (q (q (w 0x6a00ec01d008e 0x1f5a00dc01d014e 0x2764042880912c2 0x202201bc44509aa) (w 0x17dc2228b21000e 0xdc0028307016a 0x1e00e80470036 0x1ffc04284d518c1)) (q (w 0x1e00e8047000e 0x1c2fb80a900ad 0x1ffa00dc01b0012 0x1c0a6801b02fa) (w 0x1d2003c009003a 0x6e04b89d90126 0x2ac2e58a0301ad 0x288c1298243015e))) (q (q (w 0x6c15981d303ca 0x21c04b89d90126 0x9404b89d90126 0x135404b89d90126) (w 0x1c02380090032 0x20143d783248033 0x1c001805d071a 0x63c04f40198032)) (q (w 0x16200dc5451806 0xc08b81330246 0x18ac1e385b70aa2 0x59c0e4823b046e) (w 0x70c2db808306de 0x266400a83c706ce 0x4e4109838d0036 0x163c0a685450c56))))) (q (q (q (q (w 0x11c004800f0032 0xe92001c035000e 0x17c15b40078892 0x54c12a811e8013) (w 0xc02381948033 0x103c017809a8037 0x1cd200ec1390c56 0x151c4d54025888a)) (q (w 0x5640e040358a96 0x73c254829a806f 0x15e0ac839d13f6 0x159a02ccbcf0e89) (w 0x20a4155816f023a 0x2ec60e89f50432 0x17e2e88c9680bb 0x21440ac824f019d))) (q (q (w 0x317c268407d80be 0x136a041c5df1052 0x1f42ea8445199a 0x21c2ea8024810f) (w 0x1f402f839300fa 0x17e127811a804b 0xdc13c826f00ad 0x10ec10e4037873a)) (q (w 0xae01580578c66 0x1ec0d480110ff9 0x15c00a83c70092 0x1fb420b80990c66) (w 0x2b9439a40118baa 0x66a03ec24f0093 0x18a425084bf0292 0x105c03e87fd010f)))) (q (q (q (w 0xe8400885d50fda 0x4601284390ba2 0x1f65c58cc30e85 0x42043c417010d) (w 0x2f7c3fe401182fe 0x15c00a83c700f6 0x1ff202bc4170132 0x52c02b80870092)) (q (w 0x62c12787ed0e26 0x238c38b40498baa 0x2d5c015405789f6 0x18a42508087097e) (w 0x144392402b882e 0x1f421c802b08a2 0x62c228871b0e4a 0x10e402480570056))) (q (q (w 0x46008800b004a 0x22f2024ccc30e89 0x12442840578022 0x212a024c01100ae) (w 0x74400e80cb0106 0x93c02488530942 0x103c3f2805710a2 0x9440d87f9005e)) (q (w 0x12600880590022 0x1c8412684a10ab5 0x230401f801480af 0x153201fc6310712) (w 0x440248721049a 0x1fe400e885300b3 0x1c8401f885108a2 0x9440d804900ae))))))) (q (q (q (q (q (q (w 0x214200ec4390022 0x1f94228824d00ba 0x7420784150ff2 0x9440d80490e42) (w 0x30745ce401d8022 0x176c07d87f90fca 0x13344144057849a 0x214422887f90bbe)) (q (w 0x212c02c885300ae 0x206c21c80b3003a 0x440248721004a 0x542a2806c8023) (w 0x1ec34f83cd078e 0x960088922803b 0x2dc425b8109006d 0x3c0d9403782b2))) (q (q (w 0x15e00782608093 0x2312022c00f0089 0x1141d8400f801e 0x16617c822e808b) (w 0x18d202ec59b0091 0x564009c0250026 0x9637d84130022 0x1e9c00880370e65)) (q (w 0x104c3ea87e30fbe 0x18f2012c0250df6 0x1bec01284170826 0xde0088960804b) (w 0x440ac85db0025 0x93c42b87428027 0x4c01b884d02b2 0x176c62a87d48027)))) (q (q (q (w 0x93c0ac80e6806f 0x4e00980370fce 0x1fb401bc4f91235 0x1ff44b1882c80db) (w 0x1f647a87f080f7 0x1f45c588f50ff9 0x188400883a10016 0x1fda03ec5010df6)) (q (w 0xe84008807d11ea 0x1f628086fb0c42 0x2042041c8f50fd9 0x75201bc7ed006e) (w 0x2ec5f7856b013a 0xac314824f123e 0x140403e85d3006e 0x1bec00886210742))) (q (q (w 0x1bec0398013004a 0x960148c128027 0x5641bd895700bd 0x2072015c5d50ba2) (w 0x174466f802b0106 0x4c03e80110baa 0x215c3a440138df6 0x1fa201bc24f11de)) (q (w 0x1b43ec405f80f6 0x1443f6406d9022 0xe84477805e80a3 0x442e985d50ba2) (w 0xac37d405f8df6 0x2c20b81908057 0x174c2ea806d0c4e 0x4c02f80110056))))) (q (q (q (q (w 0x1744143400b8df6 0x1ff201bc159006e 0xe842ea88f500a2 0x4c00885d1006e) (w 0xcc01240118df6 0x12c4b8802903fa 0x6644e3861b02be 0x189c06a83cd0942)) (q (w 0xce20c8a130a72 0xcc2ea802b0c79 0x1bec009800b0022 0x4623383708017) (w 0x187a009c14f0049 0x17430f40258b32 0x96012878d0222 0x2e64b800b01e1))) (q (q (w 0x2c01d85d5192d 0x2e023800b09d2 0x152c2a389ab108d 0x16b41cc81ce8057) (w 0x6c3a440338b56 0xee00d881e806f 0xfe2078465007d 0x211a023c3c70185)) (q (w 0xe401b404b8036 0x17603b880480a3 0x1ff202fc0030289 0x112455740038006) (w 0xd142ae8a5080db 0x4434f80ee80e7 0xeb420d84670e92 0x324a008c7430e0a)))) (q (q (q (w 0x8f42da407b82da 0x6ea020c0410a52 0x2c26a407d83ae 0x2e5423a806a8107) (w 0xb8c618827309ee 0x1ae07284030a2a 0x142043c00b0329 0x17400b40518096)) (q (w 0x1760058570802f 0xde0028161006d 0xff434c84b90ca9 0x82c1f18be302ae) (w 0x4040118193001a 0x645a98309000e 0x39423a800502b2 0xb9407a40078016))) (q (q (w 0x180411185470412 0x9dc4d58859185e 0x6607285eb095a 0x1c7a049c5150561) (w 0x27b404cc13f04ea 0x3e007832a8137 0x7da04ec5e90e69 0x3ac0c3805b0af2)) (q (w 0x2e0c33386410cfe 0x19f45318aa9154e 0x68c1188a550122 0x2c0db84450886) (w 0x27ec33f81f6813f 0xd2c03f85f50b66 0x27c25984b70902 0x9c50c81b701c2)))))) (q (q (q (q (q (w 0x282c1088295140e 0x56413b80351216 0x1fe06d8744804f 0x33204fc0a701e1) (w 0x2c0bb40a78016 0x2be00582128153 0x13aa059c00b04cd 0x2c02b40b58016)) (q (w 0x2ee00581a280af 0x312006c00b0019 0x2c06440c38016 0x90c12981cc8017) (w 0x2b6056885f1156 0x3162f8842b0c25 0x2c0618065001d 0x94c09a897a8017))) (q (q (w 0x4fc4458a1114da 0x30e4e58720801f 0x326652858b0e89 0xfb200fc07b003d) (w 0x1ee0c08135187e 0x2d1c1ed848f15b6 0x3941118a9104ea 0x151c28240cb84ea)) (q (w 0x1f44bd40cd9156 0x184c45580cd0702 0x174425407d8bd6 0x196c04a8858819b) (w 0xcfc1048243046a 0x27c2c440959186 0xc3fc409f871a 0xee01d881a8007)))) (q (q (q (w 0xca065c13f0195 0xcbc19b857b0bfa 0x94c09a807b128a 0x25d457385cd1726) (w 0x20d43a2813f1522 0x27a019c83f041e 0x27202fc38d00be 0x40a03dc0c1010e)) (q (w 0x19e465d81f700b6 0x19c432280e113ee 0xd40db824116a2 0x9dc48582951432) (w 0x9e002802680b7 0x19f404884ef0371 0x2ec432810301ee 0x23c4b78a190012))) (q (q (w 0x9dc503890b052a 0x2615980350146 0x9e03d80270181 0x137201ac1650311) (w 0x143c15984cb0bfa 0x141203dc277052a 0x10fc226807b027e 0x2fc415407b84ee)) (q (w 0x1145b1408f8106 0x18c420a83cd029e 0x16a01fc083007e 0x208c03a40458296) (w 0x2ecc217405b8106 0x23b411180f30b9a 0x12ac50c81d70532 0x22bc1c08277004e))))) (q (q (q (q (w 0x1ca03ac5eb1356 0x10400a40738a1a 0x2b403988c28083 0x217c51983810916) (w 0x299c13e88fb1156 0x24602d85eb10de 0xc410f8073018d 0x17ac43780910256)) (q (w 0x1ce02d88af04ee 0xe6305802b0071 0x1d1a01fc03f0079 0xfc24f849b0082) (w 0x182c013802b029e 0x8b40d4403f8072 0x1c1439980b30012 0xfc02287350e8e))) (q (q (w 0x16c01c8087000a 0x3640294009804e 0x31426580b9145e 0x254056852b07ba) (w 0x12ac5b4807514be 0x1cc42f8381004e 0x180400288ab0a8e 0x9dc02d8a070bd6)) (q (w 0x1060438124807f 0x90c43b403f807e 0x180403e8337108a 0x22ac2a38a5f00ea) (w 0x9dc02d80270956 0x143402085eb000a 0x2602d8009007e 0x1cc39b4017802e)))) (q (q (q (w 0x2400b88050f5e 0x5e05a8009816e 0x28201fc05d1015 0x194563840b00ae) (w 0xbe404087a1006a 0xf34005802f00b2 0x2e041814f082a 0x2bb461381f10269)) (q (w 0x28443a2883f000a 0x2a4432b80e90dfe 0x53c13b87451376 0x1fe4061800b106a) (w 0x2e2f58027005e 0x9c255807b001d 0x482007c00500b6 0x15c02480150222))) (q (q (w 0x1bc2dd85930b22 0x534034804f0392 0x20c0ae81fd07a6 0x4b42c885ba802b) (w 0x15403480150392 0x7f407e80a50b16 0x20d40a680c907a6 0x9c04387f9001e)) (q (w 0x2c3f2883f0bee 0x243a280dd1376 0x1c82005c083002e 0x244dd800b16c2) (w 0xfc02e8277002e 0x24066400b8012 0x13bc61840098016 0x2f3413b82c90062))))))))) (q (q (q (q (q (q (w 0x2e00480e500b6 0x237c00584e50e8d 0x2bc01e40098012 0xf5a005c60b0056) (w 0x1afc0b08495133e 0x16042bf810f0972 0x2e2c42f88ab0a8e 0x2401384ab04ee)) (q (w 0x2e041800b000a 0x3e322865d0151 0x2c5e6827707f5 0x23c00485790a2e) (w 0x2200ac00b07f2 0x5ca00bc00b17ca 0x8240d88bdd0aaa 0x88c02185810b96))) (q (q (w 0x30c464d8bcd10b2 0x5403b80d101ca 0x2428b8017017a 0x9dc00583f9011e) (w 0x172c000862c802b 0xd1452984dd001e 0x94c2a3858117a2 0x229c455885f0486)) (q (w 0x2c2a985171222 0x540048b8b0bd6 0x8343ed400184ee 0x441081ab0032) (w 0x540048b8b0016 0x6002808304ee 0x17400080390e89 0x20c5c88acc8003)))) (q (q (q (w 0x2e0418a7a8013 0x20c414801b1059 0x402840158002 0x214200cc0b5002f) (w 0xdc00dc017015e 0x4d2013c0010096 0x2844548897515b6 0x143a2815904ea)) (q (w 0x9c0438003107e 0x132015c0010036 0x4dc045800908ba 0x19c0ae83cf02ea) (w 0x1f040f586ff15e6 0x139c0438275185a 0x35442584150942 0x202c429802b0076))) (q (q (w 0x9c3a28001004e 0x95435680788013 0xae00080030e42 0x17040f481c90111) (w 0xa400981fd092e 0x20c1e6814f02be 0x741d8819905f6 0x10540a7862b079a)) (q (w 0x8442540138106 0x24015803b0026 0x6c2fb80870006 0x4013880b10a6) (w 0x3374524896c8013 0x20fc6168b9304a6 0x243f280150a1e 0x9c00d813f1522))))) (q (q (q (q (w 0x139c00d80330e8a 0x21c00180090fca 0x260008027000a 0x1b446184b91609) (w 0x2ce42a14013887a 0x293c2a780130966 0x14342658a9115be 0x1b442d401382b6)) (q (w 0x4c03086510c9e 0x3410583e317c6 0x2b7c080802300d6 0x5640038a4f16a6) (w 0x264407280850996 0x302003c0010a1a 0x21404c80a70022 0x14340028115000e))) (q (q (w 0x291c5f8400d8002 0x1c3464386050bda 0x154c5cc800f04a6 0x4642be802d0e7e) (w 0x342a98a23166a 0x143404280990996 0x1ccc0028115000e 0x45404c80070126)) (q (w 0x42868085000a 0x2a440b480b0800f 0x235c63b8a270216 0x17dc26582550296) (w 0x1c04d87050a1a 0x21400280e51322 0x143404280030a1a 0x400480150036)))) (q (q (q (w 0x20fc00280ca800f 0x6c00480870006 0x1c3a28001000e 0x297403f87e48007) (w 0x21c22a883f000a 0xc41a81390076 0x400b88531016 0x2a440e78c2c800f)) (q (w 0x246423c848302b2 0x1400c8b710e8a 0x5640018455107e 0x21c00b80071096) (w 0x79405583908013 0x24540f786710202 0x9d406e8a91185a 0x1f9462f87451376))) (q (q (w 0xec057809710a2 0x1404384550012 0x20d44298829107e 0x1c425880b0006) (w 0x1e0008083002e 0x30b2004c0170a4e 0x11c3a285bf03d6 0x5342c7862b0a8a)) (q (w 0x206c4298003106a 0x3600080170012 0xc9c03182f7003d 0x234038800b110e) (w 0x2bcc1e7815d00ce 0x30b40f581f50dfe 0x20d442987e5041a 0x2ddc39080091036)))))) (q (q (q (w 0x1c001808708aa 0x5c3a2800d1096 0xe440e5400b8002 0x9411d81010516) (w 0x4840378071110e 0x21e405280ab024e 0x1ec421c86ff02ba 0x2b6c11e800b091a)) (q (w 0x26ec13a82951522 0x214c41f80050e8a 0x17c004881b106a 0x2ddc39080e507f2) (w 0x20a4001808708aa 0x5c006884b000e 0x2e80010106 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h12 h20 h27 h28 h32 h44 h58 h59 h64 h79 h92 h96 h122 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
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
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2715732 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4125,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1232 u96 96),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z395,(R u27 Z1566 27),Z2390,Z3599⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1813,(R Z2643 u113 113),Z3916⟩,⟨(R u27 Z954 27),(R u37 Z1972 37),Z2815,(R Z4029 u20 20)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4141,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2266,Z3291⟩,⟨(R u65 Z443 65),(R u37 (R u1 Z1672 1) 37),Z2414,Z3670⟩,⟨Z720,Z1851,Z2674,Z3958⟩,⟨(R u21 Z1057 21),Z2022,Z2858,Z4047⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4157,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u32 Z1503 32),Z2336,Z3321⟩,⟨Z479,Z1735,Z2483,Z3769⟩,⟨(R u12 Z784 12),(R u101 Z1889 101),Z2695,(R Z3976 u79 79)⟩,⟨(R u85 Z1104 85),Z2048,Z2911,Z4092⟩⟩,⟨⟨(R Z164 u20 20),Z1532,Z2365,Z3495⟩,⟨(R u27 (R u12 Z520 12) 27),Z1772,(R (R Z2565 u58 58) u178 178),Z3872⟩,⟨(R (R (R Z828 u76 76) u79 79) u96 96),(R u37 Z1913 37),Z2776,Z4007⟩,⟨(R u85 Z1166 85),(R u57 Z2076 57),(R u122 (R u121 Z2981 121) 122),Z4109⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4129,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u57 (R u27 Z1248 27) 57),(R (R Z2219 u105 105) u123 123),(R Z3208 u125 125)⟩,⟨Z402,Z1573,Z2395,Z3635⟩,⟨(R Z640 u5 5),Z1819,Z2647,(R Z3943 u20 20)⟩,⟨Z969,(R u101 Z1995 101),Z2829,(R Z4033 u20 20)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4145,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R u92 (R (R Z1443 u76 76) u91 91) 92) u96 96),Z2276,Z3296⟩,⟨(R u12 Z462 12),(R u101 (R u65 Z1698 65) 101),(R Z2430 u79 79),Z3696⟩,⟨Z730,Z1868,Z2678,(R Z3962 u79 79)⟩,⟨(R u85 Z1062 85),Z2028,Z2875,Z4080⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4161,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1510,Z2343,Z3327⟩,⟨Z502,Z1751,Z2487,Z3795⟩,⟨(R u12 Z788 12),(R u101 Z1894 101),(R u37 (R u21 Z2719 21) 37),(R Z3980 u79 79)⟩,⟨(R u85 Z1112 85),Z2052,(R u57 Z2926 57),Z4097⟩⟩,⟨⟨Z183,Z1546,Z2369,Z3505⟩,⟨(R u27 Z528 27),Z1782,Z2600,Z3901⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1936 101),Z2791,Z4014⟩,⟨(R u85 Z1171 85),Z2135,(R u122 (R u92 Z3093 92) 122),Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4133,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1305,Z2251,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z408 1),(R u32 Z1620 32),Z2401,Z3645⟩,⟨Z654,Z1828,Z2652,Z3949⟩,⟨(R u92 Z1023 92),(R u101 Z2000 101),Z2838,Z4039⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4149,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1456 21),(R u37 Z2290 37),Z3304⟩,⟨(R u12 Z470 12),Z1725,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3747⟩,⟨(R Z747 u143 143),(R u37 Z1874 37),Z2683,(R Z3968 u79 79)⟩,⟨(R u85 Z1073 85),Z2033,(R (R Z2885 u64 64) u184 184),Z4084⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4165,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u32 Z1514 32),Z2348,Z3359⟩,⟨(R Z509 u76 76),Z1756,Z2547,Z3817⟩,⟨Z792,(R u101 Z1901 101),Z2753,Z3991⟩,⟨(R u21 Z1132 21),Z2056,(R u122 (R u121 Z2973 121) 122),Z4101⟩⟩,⟨⟨Z288,(R u32 Z1557 32),Z2375,Z3521⟩,⟨(R (R (R Z563 u76 76) u79 79) u91 91),Z1788,(R (R Z2615 u59 59) u179 179),Z3907⟩,⟨Z901,(R u101 Z1941 101),Z2796,(R Z4021 u20 20)⟩,⟨(R u32 Z1196 32),(R (R Z2142 u58 58) u170 170),(R u57 Z3117 57),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4137,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2257,(R (R Z3259 u123 123) u125 125)⟩,⟨(R u1 Z421 1),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2408,Z3663⟩,⟨(R Z697 u142 142),(R (R Z1843 u44 44) u164 164),Z2659,Z3953⟩,⟨Z1038,Z2017,Z2849,Z4043⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4153,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1481 85),Z2329,(R Z3316 u96 96)⟩,⟨(R u12 Z474 12),Z1729,Z2472,Z3754⟩,⟨(R u32 Z780 32),(R u37 Z1880 37),Z2690,(R Z3972 u79 79)⟩,⟨(R u21 Z1080 21),Z2043,Z2907,Z4088⟩⟩,⟨⟨(R u12 Z150 12),Z1518,Z2356,Z3447⟩,⟨(R u12 Z516 12),Z1763,Z2557,Z3825⟩,⟨(R u32 (R u12 Z796 12) 32),(R u37 Z1907 37),Z2767,Z3998⟩,⟨(R u21 Z1144 21),Z2060,(R u122 (R u121 Z2977 121) 122),Z4105⟩⟩,⟨⟨Z353,(R u32 Z1561 32),Z2386,Z3545⟩,⟨(R (R (R u12 Z586 12) u28 28) u140 140),Z1799,Z2630,Z3912⟩,⟨(R Z906 u20 20),(R u37 Z1960 37),Z2811,(R Z4025 u20 20)⟩,⟨Z1215,Z2170,Z3166,Z4121⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4126,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u57 (R u27 Z1239 27) 57),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z396,Z1569,Z2391,Z3602⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1814,(R (R Z2644 u113 113) u123 123),Z3917⟩,⟨Z955,(R u101 Z1985 101),Z2816,(R Z4030 u20 20)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4142,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R Z2272 u76 76),Z3292⟩,⟨(R (R Z455 u89 89) u105 105),(R u37 (R u1 Z1677 1) 37),Z2416,Z3689⟩,⟨Z721,Z1865,Z2675,Z3959⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2023,Z2859,Z4048⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4158,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u32 Z1504 32),Z2340,Z3322⟩,⟨Z484,Z1737,Z2484,Z3773⟩,⟨(R u32 Z785 32),(R u101 Z1890 101),Z2700,(R Z3977 u79 79)⟩,⟨(R u85 Z1106 85),Z2049,(R u57 Z2923 57),Z4093⟩⟩,⟨⟨Z174,Z1536,Z2366,Z3496⟩,⟨(R u12 Z521 12),Z1773,(R (R Z2567 u58 58) u178 178),(R Z3897 u79 79)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1932 101),Z2777,Z4008⟩,⟨(R u85 Z1168 85),(R u57 Z2080 57),(R u122 (R u121 Z2982 121) 122),Z4110⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4130,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u57 (R u27 Z1251 27) 57),(R (R Z2220 u105 105) u123 123),Z3211⟩,⟨Z404,(R (R (R Z1600 u79 79) u91 91) u96 96),Z2398,Z3639⟩,⟨(R Z642 u5 5),Z1821,Z2648,Z3944⟩,⟨(R Z983 u91 91),(R u101 Z1996 101),Z2830,Z4036⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4146,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R u92 (R (R Z1445 u76 76) u91 91) 92) u96 96),(R u37 Z2278 37),Z3298⟩,⟨(R u12 Z463 12),Z1712,Z2435,Z3742⟩,⟨Z731,Z1869,Z2679,(R (R Z3963 u20 20) u79 79)⟩,⟨(R u85 Z1064 85),Z2029,(R (R Z2880 u64 64) u184 184),Z4081⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4162,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u32 Z1511 32),Z2345,Z3328⟩,⟨Z503,Z1752,(R u57 Z2490 57),Z3810⟩,⟨(R u32 (R u12 Z789 12) 32),(R u101 Z1895 101),(R u37 (R u21 Z2720 21) 37),(R Z3982 u20 20)⟩,⟨Z1129,Z2053,(R u57 Z2927 57),Z4098⟩⟩,⟨⟨Z186,Z1553,Z2370,Z3506⟩,⟨(R u27 Z531 27),Z1784,Z2604,Z3904⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1937 101),Z2792,Z4016⟩,⟨Z1182,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3106 57),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4134,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2252,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z414 1),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2402,Z3649⟩,⟨(R (R Z665 u69 69) u79 79),Z1834,Z2653,Z3950⟩,⟨(R u92 Z1026 92),Z2009,Z2839,Z4040⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4150,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1461 21),(R Z2299 u173 173),Z3307⟩,⟨(R u12 Z471 12),Z1726,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3749⟩,⟨Z777,(R u37 Z1875 37),Z2685,(R Z3969 u79 79)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2034,Z2888,Z4085⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4166,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u32 Z1515 32),Z2351,Z3384⟩,⟨Z512,Z1760,Z2548,Z3820⟩,⟨(R u32 Z793 32),(R u101 (R Z1904 u69 69) 101),Z2764,Z3992⟩,⟨(R u21 Z1133 21),Z2057,(R u122 (R u121 Z2974 121) 122),Z4102⟩⟩,⟨⟨(R Z298 u69 69),(R u32 (R u27 Z1558 27) 32),Z2382,Z3522⟩,⟨(R u12 Z566 12),Z1791,(R (R Z2616 u59 59) u179 179),Z3908⟩,⟨Z902,Z1957,Z2802,(R Z4022 u20 20)⟩,⟨(R u32 Z1197 32),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z3118 57),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4138,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u27 Z1358 27),Z2260,(R (R Z3260 u123 123) u125 125)⟩,⟨(R Z429 u137 137),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2409,Z3665⟩,⟨Z698,(R (R Z1844 u44 44) u164 164),Z2661,Z3954⟩,⟨(R u21 Z1044 21),Z2018,Z2850,Z4044⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4154,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1487 85),Z2330,Z3317⟩,⟨(R u12 Z475 12),Z1730,Z2475,Z3755⟩,⟨Z781,(R u37 Z1882 37),Z2691,(R Z3973 u79 79)⟩,⟨(R u21 Z1081 21),Z2044,Z2908,Z4089⟩⟩,⟨⟨(R u12 Z152 12),Z1519,Z2358,Z3449⟩,⟨(R u12 Z517 12),Z1765,Z2560,Z3854⟩,⟨(R u32 Z797 32),(R u37 Z1908 37),Z2768,Z4000⟩,⟨(R u85 Z1156 85),(R u57 Z2067 57),(R u122 (R u121 Z2978 121) 122),Z4106⟩⟩,⟨⟨Z359,(R u32 Z1562 32),Z2387,Z3546⟩,⟨(R (R (R u12 Z587 12) u44 44) u140 140),Z1800,Z2639,Z3913⟩,⟨Z922,(R u37 Z1961 37),Z2812,(R Z4026 u20 20)⟩,⟨Z1221,Z2188,Z3168,Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4127,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u57 Z1242 57),(R (R Z2217 u105 105) u123 123),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z399,(R u27 Z1570 27),Z2392,Z3613⟩,⟨Z618,Z1817,(R Z2645 u123 123),(R Z3940 u79 79)⟩,⟨(R u27 Z956 27),(R u101 Z1986 101),Z2823,(R Z4031 u20 20)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4143,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u92 Z1435 92),(R Z2273 u76 76),Z3293⟩,⟨Z459,(R u37 (R u1 Z1678 1) 37),Z2420,Z3690⟩,⟨Z722,Z1866,Z2676,Z3960⟩,⟨(R u85 Z1060 85),Z2025,Z2863,Z4049⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4159,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1506,Z2341,Z3323⟩,⟨Z491,Z1749,Z2485,Z3774⟩,⟨Z786,(R u101 Z1891 101),(R u37 (R u21 Z2710 21) 37),(R Z3978 u79 79)⟩,⟨(R u85 Z1109 85),Z2050,(R u57 Z2924 57),Z4095⟩⟩,⟨⟨Z177,Z1543,Z2367,Z3500⟩,⟨(R u27 (R u12 Z522 12) 27),Z1774,(R Z2590 u113 113),Z3899⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1933 101),Z2778,Z4010⟩,⟨(R u85 Z1169 85),Z2117,Z3052,Z4111⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4131,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1288,(R (R Z2222 u105 105) u123 123),Z3231⟩,⟨Z405,(R u32 Z1608 32),Z2399,Z3641⟩,⟨(R Z643 u5 5),Z1822,Z2649,Z3947⟩,⟨(R Z988 u91 91),(R u101 Z1997 101),Z2832,Z4037⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4147,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1449 21),(R u37 Z2284 37),Z3301⟩,⟨Z466,Z1723,Z2437,Z3745⟩,⟨Z734,Z1870,Z2680,(R Z3964 u79 79)⟩,⟨(R u85 Z1065 85),Z2030,(R (R Z2881 u64 64) u184 184),Z4082⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4163,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u32 Z1512 32),Z2346,Z3351⟩,⟨Z504,Z1753,Z2511,Z3813⟩,⟨(R u12 Z790 12),(R u101 Z1896 101),(R u101 (R u85 Z2736 85) 101),Z3984⟩,⟨(R u21 Z1130 21),Z2054,(R u57 Z2928 57),Z4099⟩⟩,⟨⟨Z284,(R u32 (R u27 Z1554 27) 32),Z2371,Z3517⟩,⟨(R u27 Z532 27),Z1785,Z2610,Z3905⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1938 101),Z2793,(R Z4017 u20 20)⟩,⟨(R u32 Z1190 32),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z3111 57),Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4135,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2254,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z417 1),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2404,Z3651⟩,⟨Z671,(R (R Z1839 u44 44) u164 164),Z2655,Z3951⟩,⟨(R u92 Z1032 92),Z2011,Z2840,Z4041⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4151,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1470 u157 157),(R u101 Z2304 101),(R Z3312 u96 96)⟩,⟨(R u12 Z472 12),Z1727,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3752⟩,⟨(R u12 Z778 12),(R u37 Z1878 37),Z2686,(R Z3970 u79 79)⟩,⟨(R u21 Z1077 21),Z2035,Z2905,Z4086⟩⟩,⟨⟨⟨Z141,Z4167,Z141,Z141⟩,(R u32 Z1516 32),Z2353,Z3385⟩,⟨(R u12 Z513 12),Z1761,Z2551,Z3821⟩,⟨(R u32 (R u12 Z794 12) 32),Z1905,Z2765,Z3994⟩,⟨(R u21 Z1140 21),Z2058,(R u122 (R u121 Z2975 121) 122),Z4103⟩⟩,⟨⟨(R Z323 u5 5),(R u32 (R u27 Z1559 27) 32),Z2383,Z3524⟩,⟨(R u12 Z567 12),Z1796,(R (R Z2618 u59 59) u179 179),Z3910⟩,⟨Z903,Z1958,Z2804,(R Z4023 u20 20)⟩,⟨(R u32 Z1202 32),(R u122 Z2160 122),Z3129,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4139,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2261,(R Z3261 u125 125)⟩,⟨(R u65 Z434 65),Z1659,Z2411,Z3666⟩,⟨Z700,Z1845,Z2664,Z3955⟩,⟨(R u21 Z1048 21),Z2019,Z2855,Z4045⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4155,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1500,Z2332,Z3318⟩,⟨Z477,Z1732,Z2476,Z3756⟩,⟨(R u12 Z782 12),(R u37 Z1885 37),Z2692,(R Z3974 u79 79)⟩,⟨(R u21 Z1083 21),Z2045,Z2909,Z4090⟩⟩,⟨⟨(R u12 Z156 12),Z1520,Z2359,Z3488⟩,⟨(R u27 (R u12 Z518 12) 27),Z1770,(R (R Z2562 u58 58) u178 178),Z3866⟩,⟨Z818,(R u37 Z1910 37),Z2770,Z4002⟩,⟨(R u85 Z1157 85),(R u57 Z2070 57),(R u122 (R u121 Z2979 121) 122),Z4107⟩⟩,⟨⟨Z371,(R u32 Z1563 32),Z2388,Z3547⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z1801,(R (R Z2641 u113 113) u123 123),Z3914⟩,⟨Z924,(R u37 Z1969 37),Z2813,(R Z4027 u20 20)⟩,⟨Z1227,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3178,Z4123⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4128,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u57 Z1245 57),(R Z2218 u105 105),(R u122 Z3196 122)⟩,⟨Z401,(R u27 Z1572 27),Z2394,Z3632⟩,⟨(R Z639 u5 5),Z1818,(R (R Z2646 u113 113) u123 123),Z3942⟩,⟨(R Z959 u20 20),(R u101 Z1987 101),Z2824,(R Z4032 u20 20)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4144,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R u92 (R (R Z1441 u76 76) u91 91) 92) u96 96),(R Z2275 u76 76),Z3295⟩,⟨(R u12 Z460 12),(R u101 (R u65 Z1692 65) 101),Z2425,Z3694⟩,⟨Z723,Z1867,Z2677,(R Z3961 u79 79)⟩,⟨(R u85 Z1061 85),Z2026,Z2872,Z4079⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4160,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1507,Z2342,Z3325⟩,⟨Z492,Z1750,Z2486,Z3794⟩,⟨(R u32 Z787 32),(R u101 Z1892 101),(R u37 (R u21 Z2716 21) 37),(R Z3979 u79 79)⟩,⟨(R u85 Z1111 85),Z2051,(R u57 Z2925 57),Z4096⟩⟩,⟨⟨Z180,Z1545,Z2368,Z3501⟩,⟨(R u27 Z524 27),Z1775,Z2594,(R Z3900 u20 20)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1934 101),Z2790,Z4012⟩,⟨(R u85 Z1170 85),Z2124,(R u122 (R u92 Z3091 92) 122),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4132,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1296,Z2250,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z406,(R u32 Z1609 32),Z2400,Z3644⟩,⟨Z651,Z1825,Z2650,Z3948⟩,⟨(R u92 Z1020 92),(R u101 Z1998 101),Z2837,Z4038⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4148,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1452 21),(R u37 Z2287 37),Z3302⟩,⟨Z469,Z1724,Z2439,Z3746⟩,⟨(R Z745 u143 143),(R u37 Z1873 37),Z2681,(R Z3967 u79 79)⟩,⟨(R u85 Z1068 85),Z2031,(R (R Z2884 u64 64) u184 184),Z4083⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4164,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u32 Z1513 32),Z2347,Z3353⟩,⟨(R Z506 u76 76),Z1755,Z2541,Z3816⟩,⟨(R u32 Z791 32),(R u101 Z1898 101),(R u101 (R u85 Z2742 85) 101),Z3989⟩,⟨(R u21 Z1131 21),Z2055,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4100⟩⟩,⟨⟨Z287,(R u32 Z1556 32),Z2373,Z3519⟩,⟨(R (R (R Z559 u76 76) u79 79) u91 91),Z1787,Z2613,Z3906⟩,⟨Z883,(R u101 Z1939 101),Z2794,(R Z4020 u20 20)⟩,⟨(R u32 Z1191 32),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z3112 57),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4136,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2255,(R (R Z3258 u123 123) u125 125)⟩,⟨(R u1 Z420 1),(R (R (R u32 Z1630 32) u64 64) u160 160),Z2406,Z3661⟩,⟨Z681,(R (R Z1842 u44 44) u164 164),Z2658,Z3952⟩,⟨(R u92 Z1033 92),Z2016,Z2841,Z4042⟩⟩,⟨⟨⟨Z87,Z4152,Z87,Z87⟩,(R u85 Z1475 85),(R (R Z2325 u105 105) u125 125),(R Z3313 u96 96)⟩,⟨(R u12 Z473 12),Z1728,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3753⟩,⟨Z779,(R u37 Z1879 37),Z2689,(R Z3971 u79 79)⟩,⟨(R u21 Z1078 21),Z2042,Z2906,Z4087⟩⟩,⟨⟨(R u12 Z146 12),Z1517,Z2354,Z3417⟩,⟨(R u27 (R u12 Z515 12) 27),Z1762,Z2553,Z3823⟩,⟨(R u12 Z795 12),(R u37 Z1906 37),Z2766,Z3996⟩,⟨(R u21 Z1142 21),Z2059,(R u122 (R u121 Z2976 121) 122),Z4104⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R u32 (R u27 Z1560 27) 32),Z2385,Z3525⟩,⟨(R u12 Z570 12),Z1797,(R (R Z2619 u59 59) u179 179),Z3911⟩,⟨(R Z904 u20 20),(R u37 Z1959 37),Z2806,(R Z4024 u20 20)⟩,⟨(R Z1205 u20 20),(R Z2165 u105 105),Z3158,Z4120⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4140,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2263,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u65 Z437 65),(R u37 (R u1 Z1666 1) 37),Z2413,Z3668⟩,⟨Z718,Z1847,(R Z2670 u20 20),Z3956⟩,⟨(R u21 Z1052 21),Z2020,Z2856,Z4046⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4156,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u32 Z1501 32),Z2335,Z3319⟩,⟨Z478,Z1734,Z2482,Z3757⟩,⟨(R u32 (R u12 Z783 12) 32),(R u37 (R Z1888 u5 5) 37),Z2693,(R Z3975 u79 79)⟩,⟨(R u21 Z1085 21),Z2046,Z2910,Z4091⟩⟩,⟨⟨(R u12 Z159 12),Z1525,Z2362,Z3491⟩,⟨(R u12 Z519 12),Z1771,(R (R Z2563 u58 58) u178 178),Z3868⟩,⟨(R (R (R Z824 u76 76) u79 79) u96 96),(R u37 Z1911 37),Z2771,Z4004⟩,⟨(R u85 Z1159 85),(R u57 Z2074 57),(R u122 (R u121 Z2980 121) 122),Z4108⟩⟩,⟨⟨Z372,(R u27 Z1565 27),Z2389,Z3550⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1808,(R (R Z2642 u113 113) u123 123),Z3915⟩,⟨Z936,(R u37 Z1970 37),Z2814,(R Z4028 u20 20)⟩,⟨(R Z1229 u96 96),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4124⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
