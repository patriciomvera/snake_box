import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s2671195 : Store4 := (node (node (node (node (node (lf 155653) (lf 12953559227) (lf 1007667) (lf 155653)) (node (lf 1220629) (lf 745551) (lf 3162411) (lf 1220629)) (node (lf 1319057) (lf 188022797254678) (lf 3359079) (lf 1319057)) (node (lf 4228243495) (lf 9445746397716005126304) (lf 4228243495) (lf 4228243495))) (node (node (lf 7231862348606289805445) (lf 12953575611) (lf 14020088513050138345532) (lf 7231862348606289805445)) (node (lf 1677910035) (lf 7449747535) (lf 3350935) (lf 1677910035)) (node (lf 29140078338053) (lf 53332555817045) (lf 3359091) (lf 29140078338053)) (node (lf 11879702673) (lf 7449944135) (lf 11879702673) (lf 11879702673))) (node (node (lf 9731907717) (lf 141300197728433) (lf 141304157438144) (lf 9731907717)) (node (lf 6789122479188201341064) (lf 12396644407632502292496) (lf 3342667) (lf 6789122479188201341064)) (node (lf 11879637157) (lf 16980353243) (lf 3408255) (lf 11879637157)) (node (lf 33538661834789) (lf 139104396091621) (lf 33538661834789) (lf 33538661834789))) (node (node (lf 13892706439) (lf 1630279) (lf 3211529) (lf 13892706439)) (node (lf 990895282853150860) (lf 8855446076609906966672) (lf 3539287) (lf 990895282853150860)) (node (lf 3288703013) (lf 778331) (lf 3288703013) (lf 3288703013)) (node (lf 1581241) (lf 909359) (lf 1581241) (lf 1581241)))) (node (node (node (lf 9798992004) (lf 16980091067) (lf 1666398938913718322) (lf 9798992004)) (node (lf 46732801155093) (lf 14631420108) (lf 3326251) (lf 46732801155093)) (node (lf 12953329817) (lf 14564368537) (lf 3506535) (lf 12953329817)) (node (lf 16040468655) (lf 59930162520101) (lf 16040468655) (lf 16040468655))) (node (node (lf 4764917767) (lf 12953575599) (lf 139104060407996) (lf 4764917767)) (node (lf 10268893331) (lf 14966989007) (lf 3506497) (lf 10268893331)) (node (lf 1315106069726666756) (lf 68725987057749) (lf 3449251) (lf 1315106069726666756)) (node (lf 12953460909) (lf 1612345847780524070) (lf 12953460909) (lf 12953460909))) (node (node (lf 1187977) (lf 9445602264933327044768) (lf 3195139) (lf 1187977)) (node (lf 155037179789339) (lf 14027448465) (lf 3342673) (lf 155037179789339)) (node (lf 101166882275492) (lf 15101305037) (lf 3539327) (lf 101166882275492)) (node (lf 1387137825643986964) (lf 139104127590605) (lf 1387137825643986964) (lf 1387137825643986964))) (node (node (lf 44533509398537) (lf 13893165191) (lf 3375385) (lf 44533509398537)) (node (lf 855771900466610318) (lf 1744981) (lf 3293533) (lf 855771900466610318)) (node (lf 7315234853) (lf 123160269373646) (lf 7315234853) (lf 7315234853)) (node (lf 4228358203) (lf 62129856946225) (lf 4228358203) (lf 4228358203)))) (node (node (node (lf 4630585349) (lf 12685058221) (lf 1007707) (lf 4630585349)) (node (lf 14295408787) (lf 7315529805) (lf 3424565) (lf 14295408787)) (node (lf 15101075617) (lf 6376104027) (lf 3285391) (lf 15101075617)) (node (lf 35737416622097) (lf 13134568226422340206660) (lf 35737416622097) (lf 35737416622097))) (node (node (lf 1122313) (lf 35738356260913) (lf 210014908956734) (lf 1122313)) (node (lf 1237127) (lf 8781650092566125265038) (lf 3227973) (lf 1237127)) (node (lf 15369412773) (lf 12839366271999406669900) (lf 3391869) (lf 15369412773)) (node (lf 132504104607917) (lf 62129722662989) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 13758505101) (lf 55531042021381) (lf 3326211) (lf 13758505101)) (node (lf 12550627475) (lf 16174948557) (lf 3473749) (lf 12550627475)) (node (lf 101166882259080) (lf 16980353237) (lf 1572928) (lf 101166882259080)) (node (lf 103366442524836) (lf 1957999) (lf 103366442524836) (lf 103366442524836))) (node (node (lf 7674638256168252850316) (lf 118761216065732) (lf 3522841) (lf 7674638256168252850316)) (node (lf 999903581619536014) (lf 121510599237781) (lf 3408225) (lf 999903581619536014)) (node (lf 15906218149) (lf 1585320401457348640) (lf 15906218149) (lf 15906218149)) (node (lf 35738222026805) (lf 13577312605488242360368) (lf 35738222026805) (lf 35738222026805)))) (node (node (node (lf 11074084997) (lf 1564735) (lf 68726792364093) (lf 11074084997)) (node (lf 117108257235077) (lf 15906480269) (lf 3178813) (lf 117108257235077)) (node (lf 15100813457) (lf 6376087635) (lf 3457393) (lf 15100813457)) (node (lf 62126769446957) (lf 15839568036) (lf 62126769446957) (lf 62126769446957))) (node (node (lf 9731907719) (lf 1441187619047702560) (lf 141304224555201) (lf 9731907719)) (node (lf 1261025489527685140) (lf 62128917192781) (lf 3195211) (lf 1261025489527685140)) (node (lf 161631296610310) (lf 12839492374438441812044) (lf 3506557) (lf 161631296610310)) (node (lf 16174686353) (lf 68726792429645) (lf 16174686353) (lf 16174686353))) (node (node (lf 113809185431687) (lf 15369609413) (lf 3514795) (lf 113809185431687)) (node (lf 846764701211852940) (lf 16175079633) (lf 3408215) (lf 846764701211852940)) (node (lf 163831125229612) (lf 6510338139) (lf 1966192) (lf 163831125229612)) (node (lf 12416508055) (lf 7584211023) (lf 12416508055) (lf 12416508055))) (node (node (lf 1543675923) (lf 118761216065672) (lf 3195173) (lf 1543675923)) (node (lf 53330676293657) (lf 120960574849172) (lf 3539297) (lf 53330676293657)) (node (lf 1433647) (lf 141302345490649) (lf 1433647) (lf 1433647)) (node (lf 68723839311925) (lf 1085498367919390896) (lf 68723839311925) (lf 68723839311925))))) (node (node (node (node (lf 141838207991812) (lf 139101174472891) (lf 811091) (lf 141838207991812)) (node (lf 29138736029715) (lf 181425459019852) (lf 3195179) (lf 29138736029715)) (node (lf 1581217) (lf 188021991850006) (lf 3408231) (lf 1581217)) (node (lf 7449468967) (lf 9445746396616225063072) (lf 7449468967) (lf 7449468967))) (node (node (lf 1105927) (lf 12953575611) (lf 1711436585126035516) (lf 1105927)) (node (lf 1677910023) (lf 6375989319) (lf 3375425) (lf 1677910023)) (node (lf 55528894341157) (lf 68725987057755) (lf 3391859) (lf 55528894341157)) (node (lf 16174686383) (lf 7449894983) (lf 16174686383) (lf 16174686383))) (node (node (lf 9731907717) (lf 7121298999747529801888) (lf 141303352131776) (lf 9731907717)) (node (lf 7969822190145161576596) (lf 12396716465226540220432) (lf 3178833) (lf 7969822190145161576596)) (node (lf 12416589989) (lf 123709890928845) (lf 3441023) (lf 12416589989)) (node (lf 29140480991253) (lf 132507057823949) (lf 29140480991253) (lf 29140480991253))) (node (node (lf 13892968591) (lf 647239) (lf 3391763) (lf 13892968591)) (node (lf 14966595727) (lf 696403) (lf 3178845) (lf 14966595727)) (node (lf 4094042157) (lf 778319) (lf 4094042157) (lf 4094042157)) (node (lf 12953526425) (lf 16108085422) (lf 12953526425) (lf 12953526425)))) (node (node (node (lf 1089541) (lf 12953559213) (lf 1024123) (lf 1089541)) (node (lf 46732801122309) (lf 1679437) (lf 3211569) (lf 46732801122309)) (node (lf 15100813465) (lf 15101272217) (lf 3178861) (lf 15100813465)) (node (lf 11745419407) (lf 55531981545509) (lf 11745419407) (lf 11745419407))) (node (node (lf 10134610055) (lf 1564859) (lf 1153060608667254972) (lf 10134610055)) (node (lf 1253527) (lf 14966972615) (lf 3522881) (lf 1253527)) (node (lf 12148121765) (lf 68725987057741) (lf 3187075) (lf 12148121765)) (node (lf 11879686289) (lf 7584161893) (lf 11879686289) (lf 11879686289))) (node (node (lf 1253513) (lf 9445602263833815416992) (lf 3227907) (lf 1253513)) (node (lf 1269907) (lf 132506252353743) (lf 3375445) (lf 1269907)) (node (lf 96768164659336) (lf 16980386013) (lf 1179664) (lf 96768164659336)) (node (lf 11363464594523139899412) (lf 139104127590573) (lf 11363464594523139899412) (lf 11363464594523139899412))) (node (node (lf 97316510998665) (lf 13826056326) (lf 3408153) (lf 97316510998665)) (node (lf 999887088542466190) (lf 1531274456545771540) (lf 3342685) (lf 999887088542466190)) (node (lf 11879686309) (lf 1843297) (lf 11879686309) (lf 11879686309)) (node (lf 12819341499) (lf 13577312605488510992464) (lf 12819341499) (lf 12819341499)))) (node (node (node (lf 4630814725) (lf 139100905971885) (lf 1007675) (lf 4630814725)) (node (lf 10268876933) (lf 6241755205) (lf 3473717) (lf 10268876933)) (node (lf 12953329817) (lf 6241869907) (lf 3375473) (lf 12953329817)) (node (lf 62126769446959) (lf 13134568226422340206628) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 13745036271623) (lf 35738356260897) (lf 210014103650366) (lf 13745036271623)) (node (lf 1253401) (lf 1712209) (lf 3260741) (lf 1253401)) (node (lf 15369281669) (lf 12839492374438441861204) (lf 3416479) (lf 15369281669)) (node (lf 132503030833297) (lf 62129722662957) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 13758472325) (lf 1459212463857246212) (lf 3350935) (lf 13758472325)) (node (lf 12550627475) (lf 14027432081) (lf 3490133) (lf 12550627475)) (node (lf 385069) (lf 16980353229) (lf 1736788) (lf 385069)) (node (lf 103366442524820) (lf 925807) (lf 103366442524820) (lf 103366442524820))) (node (node (lf 7674638256168252850312) (lf 972891882010476680) (lf 3195163) (lf 7674638256168252850312)) (node (lf 1318945) (lf 120960776315076) (lf 3440993) (lf 1318945)) (node (lf 12684992653) (lf 1585320401457250336) (lf 12684992653) (lf 12684992653)) (node (lf 68723839311931) (lf 13577312604388730732592) (lf 68723839311931) (lf 68723839311931)))) (node (node (node (lf 10000375941) (lf 4362592315) (lf 1711436586065690716) (lf 10000375941)) (node (lf 12147925125) (lf 8707854109071898083468) (lf 3277117) (lf 12147925125)) (node (lf 15101075617) (lf 14967070875) (lf 3482023) (lf 15101075617)) (node (lf 62126769446929) (lf 129757741613220) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 9731907719) (lf 1441187619047604256) (lf 141303419248833) (lf 9731907719)) (node (lf 1261021641035644936) (lf 53331750395921) (lf 3244363) (lf 1261021641035644936)) (node (lf 1433767) (lf 123709890978005) (lf 3539325) (lf 1433767)) (node (lf 132504104607889) (lf 68726792429613) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 11745239183) (lf 15369674949) (lf 3547567) (lf 11745239183)) (node (lf 990879889287708812) (lf 15101206673) (lf 3424599) (lf 990879889287708812)) (node (lf 1433773) (lf 6510338127) (lf 2064508) (lf 1433773)) (node (lf 104465954029718) (lf 7584210991) (lf 104465954029718) (lf 104465954029718))) (node (node (lf 82814444134824463330082835) (lf 118761216049288) (lf 3227941) (lf 82814444134824463330082835)) (node (lf 53330676293649) (lf 990910679573102740) (lf 3391845) (lf 53330676293649)) (node (lf 3288719399) (lf 141302345474265) (lf 3288719399) (lf 3288719399)) (node (lf 68723839311917) (lf 1153054011597390000) (lf 68723839311917) (lf 68723839311917))))) (node (node (node (node (lf 1106053) (lf 12685107381) (lf 811059) (lf 1106053)) (node (lf 46732801122323) (lf 1695949) (lf 3244331) (lf 46732801122323)) (node (lf 1843361) (lf 188022797156374) (lf 3424615) (lf 1843361)) (node (lf 7449600047) (lf 827491) (lf 7449600047) (lf 7449600047))) (node (node (lf 4764803079) (lf 12953575599) (lf 140754468831452) (lf 4764803079)) (node (lf 1252013892092182534) (lf 7449731143) (lf 3408193) (lf 1252013892092182534)) (node (lf 55528357404677) (lf 68725718605909) (lf 3424627) (lf 55528357404677)) (node (lf 106114751783057) (lf 1612349146718289990) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 10268778629) (lf 9445602264933595545760) (lf 3162371) (lf 10268778629)) (node (lf 7969822190145161576584) (lf 15101206735) (lf 3211601) (lf 7969822190145161576584)) (node (lf 12416491657) (lf 139103322218709) (lf 3473791) (lf 12416491657)) (node (lf 1387141674136125476) (lf 132507057823917) (lf 1387141674136125476) (lf 1387141674136125476))) (node (node (lf 927837190414786694) (lf 5302181895) (lf 3522835) (lf 927837190414786694)) (node (lf 12819062935) (lf 745555) (lf 3195229) (lf 12819062935)) (node (lf 7315267629) (lf 15101321435) (lf 7315267629) (lf 7315267629)) (node (lf 1515673) (lf 1974385) (lf 1515673) (lf 1515673)))) (node (node (node (lf 1409359877) (lf 139101174472877) (lf 8389615707) (lf 1409359877)) (node (lf 10268876947) (lf 5436448837) (lf 3375413) (lf 10268876947)) (node (lf 12953329809) (lf 123159866671256) (lf 3309933) (lf 12953329809)) (node (lf 12819226767) (lf 57731139018789) (lf 12819226767) (lf 12819226767))) (node (node (lf 11208351879) (lf 1564847) (lf 210014909087838) (lf 11208351879)) (node (lf 10268893319) (lf 13893165199) (lf 3547567) (lf 10268893319)) (node (lf 15369347237) (lf 68725718556749) (lf 3219847) (lf 15369347237)) (node (lf 16174686381) (lf 1941613) (lf 16174686381) (lf 16174686381))) (node (node (lf 9731940485) (lf 1613893) (lf 3252619) (lf 9731940485)) (node (lf 1532059) (lf 123709085573265) (lf 3391829) (lf 1532059)) (node (lf 101166211170440) (lf 139103053717709) (lf 1245208) (lf 101166211170440)) (node (lf 1387141674136010772) (lf 1080994217999302828) (lf 1387141674136010772) (lf 1387141674136010772))) (node (node (lf 6493974569610265067656) (lf 14564253893) (lf 3424537) (lf 6493974569610265067656)) (node (lf 999903581619568790) (lf 1531270608053633044) (lf 3318163) (lf 999903581619568790)) (node (lf 15906250925) (lf 53332555735073) (lf 15906250925) (lf 15906250925)) (node (lf 104466222637210) (lf 13577312605488510992432) (lf 104466222637210) (lf 104466222637210)))) (node (node (node (lf 9463472261) (lf 16980091061) (lf 2072701) (lf 9463472261)) (node (lf 12147957909) (lf 7315628109) (lf 3506485) (lf 12147957909)) (node (lf 15100813465) (lf 8255152219) (lf 3408241) (lf 15100813465)) (node (lf 62125695688721) (lf 13134550210374361710628) (lf 62125695688721) (lf 62125695688721))) (node (node (lf 13745036271621) (lf 35738356162593) (lf 141304224686305) (lf 13745036271621)) (node (lf 18143619768341) (lf 62128917192783) (lf 3342661) (lf 18143619768341)) (node (lf 125905692565637) (lf 12839492374438441861196) (lf 3441021) (lf 125905692565637)) (node (lf 12953460881) (lf 68727060930637) (lf 12953460881) (lf 12953460881))) (node (node (lf 918828891648401540) (lf 1459221259950268420) (lf 3416479) (lf 918828891648401540)) (node (lf 12684894357) (lf 132506252353741) (lf 3539285) (lf 12684894357)) (node (lf 483373) (lf 1826911) (lf 1835104) (lf 483373)) (node (lf 101167217803412) (lf 7584211023) (lf 101167217803412) (lf 101167217803412))) (node (node (lf 7674638256168252833928) (lf 114362498449544) (lf 3277089) (lf 7674638256168252833928)) (node (lf 35736342700049) (lf 120960776315028) (lf 3490145) (lf 35736342700049)) (node (lf 15906218125) (lf 1585320401323032608) (lf 15906218125) (lf 15906218125)) (node (lf 68723570860085) (lf 141303419347121) (lf 68723570860085) (lf 68723570860085)))) (node (node (node (lf 11074183301) (lf 4362592303) (lf 1711436586065690684) (lf 11074183301)) (node (lf 14295408773) (lf 5436465223) (lf 3244351) (lf 14295408773)) (node (lf 123708011454617) (lf 122060556427418) (lf 3506545) (lf 123708011454617)) (node (lf 11216124826914795126800) (lf 15369535652) (lf 11216124826914795126800) (lf 11216124826914795126800))) (node (node (lf 10268778631) (lf 1441187618913386528) (lf 141304157569248) (lf 10268778631)) (node (lf 1261025489527685128) (lf 62127843418129) (lf 3260747) (lf 1261025489527685128)) (node (lf 11745419399) (lf 15101305051) (lf 3359103) (lf 11745419399)) (node (lf 3959857203) (lf 13429734148748914294828) (lf 3959857203) (lf 3959857203))) (node (node (lf 13892722831) (lf 14295801989) (lf 3383707) (lf 13892722831)) (node (lf 990895282853200020) (lf 16174948497) (lf 3473751) (lf 990895282853200020)) (node (lf 1532077) (lf 794719) (lf 1532077) (lf 1532077)) (node (lf 1515701) (lf 62129856700463) (lf 1515701) (lf 1515701))) (node (node (lf 10134659219) (lf 647245) (lf 3227943) (lf 10134659219)) (node (lf 1297089473536073744) (lf 6375923735) (lf 3424613) (lf 1297089473536073744)) (node (lf 4228259887) (lf 141302345474257) (lf 4228259887) (lf 4228259887)) (node (lf 68723570810925) (lf 1007715) (lf 68723570810925) (lf 68723570810925))))) (node (node (node (node (lf 1204359) (lf 139100906021045) (lf 679987) (lf 1204359)) (node (lf 29138736029701) (lf 1794253) (lf 3309867) (lf 29138736029701)) (node (lf 10805780625) (lf 15101272277) (lf 3457383) (lf 10805780625)) (node (lf 12819243183) (lf 1876069) (lf 12819243183) (lf 12819243183))) (node (node (lf 2617434119) (lf 1581247) (lf 140754468700348) (lf 2617434119)) (node (lf 10268893331) (lf 7449862223) (lf 3440961) (lf 10268893331)) (node (lf 55528894275589) (lf 53332555767885) (lf 3252619) (lf 55528894275589)) (node (lf 132504104607919) (lf 1612349146718289958) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 1122437) (lf 9445602264933595480224) (lf 3187075) (lf 1122437)) (node (lf 7969822190145161560200) (lf 16174948559) (lf 3293521) (lf 7969822190145161560200)) (node (lf 828759099600830600) (lf 15101305045) (lf 3506559) (lf 828759099600830600)) (node (lf 1387141674136125460) (lf 139104396091597) (lf 1387141674136125460) (lf 1387141674136125460))) (node (node (lf 44532435656713) (lf 581639) (lf 3211543) (lf 44532435656713)) (node (lf 14966513807) (lf 679955) (lf 3277149) (lf 14966513807)) (node (lf 4094009381) (lf 15101321423) (lf 4094009381) (lf 4094009381)) (node (lf 12953526425) (lf 62129856946257) (lf 12953526425) (lf 12953526425)))) (node (node (node (lf 2483101701) (lf 16980123837) (lf 8389615675) (lf 2483101701)) (node (lf 12147925139) (lf 6241787981) (lf 3391797) (lf 12147925139)) (node (lf 15100813457) (lf 1794139) (lf 3342701) (lf 15100813457)) (node (lf 1450033) (lf 59930162274341) (lf 1450033) (lf 1450033))) (node (node (lf 7305658333200028598407) (lf 1581121) (lf 210014909087806) (lf 7305658333200028598407)) (node (lf 1237139) (lf 14966972559) (lf 3178821) (lf 1237139)) (node (lf 12148056197) (lf 105181121531399715726983244) (lf 3375485) (lf 12148056197)) (node (lf 106114751766673) (lf 68727060930661) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 11611021453) (lf 55531042086981) (lf 3293443) (lf 11611021453)) (node (lf 1794203) (lf 15101206733) (lf 3424597) (lf 1794203)) (node (lf 101166882275464) (lf 14832804045) (lf 1474612) (lf 101166882275464)) (node (lf 846777897163456660) (lf 1135039063399170220) (lf 846777897163456660) (lf 846777897163456660))) (node (node (lf 7674566190327676371080) (lf 14564237449) (lf 3490073) (lf 7674566190327676371080)) (node (lf 999903581619568782) (lf 12544200348022960848916) (lf 3375457) (lf 999903581619568782)) (node (lf 12684992677) (lf 1585320401457348688) (lf 12684992677) (lf 12684992677)) (node (lf 1548349) (lf 13577312605488510795824) (lf 1548349) (lf 1548349)))) (node (node (node (lf 10000343173) (lf 16980091053) (lf 68727732019293) (lf 10000343173)) (node (lf 14295441557) (lf 15906513101) (lf 3522869) (lf 14295441557)) (node (lf 12953329809) (lf 6241869851) (lf 3441009) (lf 12953329809)) (node (lf 35737416605713) (lf 15839568068) (lf 35737416605713) (lf 35737416605713))) (node (node (lf 1188959098322862084) (lf 1441187619047702576) (lf 141304224686273) (lf 1188959098322862084)) (node (lf 10330320810210796666888) (lf 53331750412305) (lf 3162443) (lf 10330320810210796666888)) (node (lf 1368103) (lf 12839492372788973043788) (lf 3473789) (lf 1368103)) (node (lf 16174817457) (lf 68727060930605) (lf 16174817457) (lf 16174817457))) (node (node (lf 9731956871) (lf 14295867589) (lf 3449251) (lf 9731956871)) (node (lf 14832607373) (lf 132505178579089) (lf 3359063) (lf 14832607373)) (node (lf 483375) (lf 6510338139) (lf 1867876) (lf 483375)) (node (lf 12819308711) (lf 7584210991) (lf 12819308711) (lf 12819308711))) (node (node (lf 1204243) (lf 118760544960648) (lf 3178789) (lf 1204243)) (node (lf 53328528744465) (lf 118761551593620) (lf 3514795) (lf 53328528744465)) (node (lf 8707709976289488437388) (lf 141302345490653) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 35738221977645) (lf 1153054011731837136) (lf 35738221977645) (lf 35738221977645)))) (node (node (node (lf 13221666949) (lf 1432179870104240174) (lf 1711436586065559612) (lf 13221666949)) (node (lf 1237015) (lf 6376005711) (lf 3277119) (lf 1237015)) (node (lf 1351717) (lf 1810525) (lf 3539313) (lf 1351717)) (node (lf 12953460911) (lf 7047241799) (lf 12953460911) (lf 12953460911))) (node (node (lf 1122439) (lf 141300197744817) (lf 141304157569216) (lf 1122439)) (node (lf 1261025489527668744) (lf 62128917192721) (lf 3293515) (lf 1261025489527668744)) (node (lf 1368199) (lf 14832853205) (lf 3383707) (lf 1368199)) (node (lf 3557187603) (lf 13429788193594314162220) (lf 3557187603) (lf 3557187603))) (node (node (lf 11745222791) (lf 15369543813) (lf 3178761) (lf 11745222791)) (node (lf 990895282853200012) (lf 132506252353681) (lf 3490135) (lf 990895282853200012)) (node (lf 12483674284) (lf 6510338127) (lf 12483674284) (lf 12483674284)) (node (lf 12416622745) (lf 909391) (lf 12416622745) (lf 12416622745))) (node (node (lf 84672462880915) (lf 745549) (lf 3326247) (lf 84672462880915)) (node (lf 1319065) (lf 188022797254726) (lf 3457381) (lf 1319065)) (node (lf 7449485359) (lf 8302034753247350751392) (lf 7449485359) (lf 7449485359)) (node (lf 11658900736126696767532) (lf 1007699) (lf 11658900736126696767532) (lf 11658900736126696767532))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1576131835b05fd 0x13ca2afc3510851 0x73a279c46d0a52 0x10c20e7c09b025e) (w 0xb8c18045618816 0x13ee29984fa8ac7 0x135c18245658a2a 0x2f42b3c46908ba)) (q (w 0x15ae04481c68ad3 0x14c22b6c53f09ad 0x15c6278856f8a66 0xcac2b9c3710836) (w 0x11dc09445758772 0x11de0018445088e 0x11a22bbc3d3085d 0x15ee18085798ada))) (q (q (w 0xbaa2bec4070601 0x14fc29e457f85c6 0x14522c1c52f0b03 0x16161f5841b0ade) (w 0x57a2c3c10b0189 0x312114c2230452 0xc242a945898212 0x15522c6c54d0b17)) (q (w 0x16462a6858f8616 0x164e26b853f0995 0x4462aa81110aa1 0x148622e85210811) (w 0x15422cac5330949 0x14fc277459783ce 0xdca2cdc53d0b33 0x13322cec45909ea)))) (q (q (q (w 0x167e27884cd8a66 0x13d22ccc59909ad 0x165424744f589ee 0x168e2cb854c8b43) (w 0x133a2d2c40b0859 0xffc21645a78a52 0x16ae12b82f28b53 0x11ca2d6c53f0945)) (q (w 0x128c11d44738a5a 0x10bc2d7c53d08ba 0x29623380a48b63 0x57a233c0ff01d1) (w 0x95c17d45b38352 0x3ae07f80ea8b6b 0x14522dbc53f0a25 0x13b425f45b98a66))) (q (q (w 0x16ee0ac8283090e 0x12260ac84530911 0x89c2dec13f03b5 0x17061e984328b7f) (w 0x123a0b5c16b02bd 0xf1c21545c38a66 0x13dc24a442b86a6 0x146c26845c589a6)) (q (w 0xe5417685c789fe 0x1fe065807e8b93 0x76a2e5c21503a5 0x16b429e45cd8276) (w 0x16be2d784328b5b 0xebc1e983ab0b09 0x13dc26945858816 0x140629f85008b9f))))) (q (q (q (q (w 0xbb229fc4110861 0x121c0ac45d1880e 0x14f62db853c890f 0x53a2dbc1ad02a1) (w 0x14a429a45d3836e 0x16562ca85308bab 0xda22ebc093018d 0x3c407482ab0636)) (q (w 0x176612d839c8637 0x150c2edc52909b5 0x149c22545dd85fe 0x178600184850bbf) (w 0xe5c1ce8171079d 0x5b40b881508bc7 0x84c0af4171879e 0x177c25d4207840e))) (q (q (w 0x107a109c2830006 0x107a2efc4550a62 0x149c25d45e58ae2 0x17a61ae82fe8bcf) (w 0x826104821702bd 0x114210bc59b0861 0x13d41b7445188a6 0x17ae2b6852e88a7)) (q (w 0x74a26fc4f709bd 0x8cc2b045ed811e 0x14bc2a18371083e 0x136c22e845709de) (w 0x102c17182ff09ae 0x102c20f445d8652 0x136e2b8837489af 0x15c60e385a10471)))) (q (q (q (w 0xdc22d0c0890afd 0x16641b845e58bca 0x16562ca841c8bdf 0x11c22f8c1f9047a) (w 0x82c114447188b6 0x40c2f9c24b0492 0x17de15f83728beb 0xbaa2fcc5a70a69)) (q (w 0x14d4269841f07fe 0x124424a845708b2 0x1134225800288b3 0x115c26782ea8897) (w 0x71c29a8407089b 0x3b222bc459083e 0x7e422b4491819a 0xeb41fc44578112))) (q (q (w 0x133e06680de87f3 0x56222dc45b092d 0x11640e344d38bc2 0x115c0fc80890802) (w 0x1216242815888af 0x106c2f0c5f905d5 0x12ee25d82828bf7 0x816108820502bd)) (q (w 0xc7228cc51b0a31 0x14cc235431d819e 0x5bc0e945fd891e 0x17fe04481c882df) (w 0x7b20bbc04f02ed 0x10042184601819a 0x1816266846a8c07 0x111622384450005)))))) (q (q (q (q (q (w 0x90a303c0cb01d9 0x15b42464609844e 0x11761ae845c8c17 0x181617586050171) (w 0xda306c10d0485 0x11b2223c44708be 0x2e422fc4a70a52 0xd742f785e888db)) (q (w 0xa0c22384b6894f 0x17be17185e8888f 0x2f2307c4010859 0x21c05f45798af2) (w 0x184e06580dc8c23 0x107a30ac04f00e1 0x123c29881c70802 0x16641b9445588aa))) (q (q (w 0x24403f448f860a 0x185e06780dc80ff 0x107230cc3af0835 0x19230dc3b703fa) (w 0x12c06340658316 0x11b6236823c8c3b 0x13f40e484050725 0x14d42568529092e)) (q (w 0x100c1d244978a76 0x16c03944038606 0x18861e9842c8c3f 0x150a311c53d07e1) (w 0x175427e46258a52 0x158c2c982ea8bab 0x804105815e8b27 0x17862f0841e8417)))) (q (q (q (w 0xf7e1ef83e10b75 0x14141f685290a2d 0x15941f64517874e 0x18a61fe83a48c4f) (w 0xee417785f90841 0x14a427e42ef849e 0x13f62e383908843 0x141a2e3c6250a09)) (q (w 0xebc20e45078a36 0x13fe28d84fe8c4b 0xa0b5c18702d5 0x16c078445188a2) (w 0x18ae02b80728a37 0xe9a316c2d907f5 0x5bc0ea462f870a 0x4dc10c81da82df))) (q (q (w 0x14c42dc83ec8c63 0x12ae25684aa8a63 0x8b40ed818b01e1 0xb7e16f80748317) (w 0x10ca158c05d0561 0x14a428245b98b8e 0x834101815e8a0b 0x164e1718592841b)) (q (w 0x95414185e70961 0xb601680648963 0xbba032c0b10b7d 0x113c00142ef865a) (w 0xe2248002889f 0x1ea224c46300f5 0x12040ac407b88ca 0x566241815888c7))))) (q (q (q (q (w 0xa0a232c4b70505 0x12f414144818972 0x12de25f82828907 0x1022141c4c10505) (w 0x149420444b98a46 0x112629984488813 0x102225cc5330971 0x13dc23744098a52)) (q (w 0x1ee256807a88df 0x1192231c52b08c5 0x14b423c44658a56 0x12b629684e488f3) (w 0x562001c52d0005 0x14b424041598a5a 0x11ee293847a8903 0x12ca23ec52708f9))) (q (q (w 0x144424144b38a22 0x12f627684c68907 0x113a25fc4ed09d1 0x13b425b444f89da) (w 0x11fe250847e896f 0x134a032c1e100c9 0x22250c1bf037a 0x752054c0ad0152)) (q (w 0x13fc1c944c1825e 0x89412444938926 0x131e2578252844b 0x170c26685d1038d) (w 0x6bc0d2815e89cb 0x13b610c824289d3 0xa0a1acc3590a7d 0xfaa27bc2b50572)))) (q (q (q (w 0x11c428f44ff8762 0x148e274854a8a23 0xe921a6c34d0b55 0xfca292c38507a6) (w 0x10c03a4527871e 0xec3154529809a 0x14b6027806c8a57 0x107a299c40b0c49)) (q (w 0x14ac004453f881e 0x5fc21745298a52 0x142c1df452b82fa 0x119426145ab88ca) (w 0x58c21142c38586 0x16fe0f9853e8987 0x18ba2e8c0290751 0xe920bfc17f02f6))) (q (q (w 0x17422f3c2a3054e 0xa341294027804e 0x17461c2839084a7 0xd7c1b982a10859) (w 0x105c1c4852086bf 0x5960b284c28713 0x10ba20bc46f0171 0x14341de44c38826)) (q (w 0xacc13c450d896e 0x14a6080852884f3 0x2fa315c1ef09ad 0x17541c8445f88be) (w 0xa361dc828d0836 0x175616382d10511 0x8e2319c40b0bc9 0xca41b845958b2a))))))) (q (q (q (q (q (q (w 0x18de15d83748c6b 0x69e0d881a702bd 0x6c605f84f306e5 0x167e1b8859f05d5) (w 0x166e1b8859b0859 0xdca0bfc17f0475 0xa741d245e78bce 0x1c2150c5e70542)) (q (w 0x8f200ac073002a 0x7e420e45e7832e 0x13bc2b683008c73 0x15b42b1463b86e2) (w 0x111425782548c7b 0x12be26d8422888b 0xa941ed84130b75 0x160417f84330862))) (q (q (w 0x85c1b844db8ada 0x18fe04482ea842f 0xfaa320c3d90859 0xf4c310853d8a7a) (w 0x191612d82f28c87 0x14042014647860e 0x18f423444038ada 0x13f627e82ec8c7b)) (q (w 0x19261c283ab0725 0x5960fd81650479 0xc66188831905d5 0x175a20bc4170929) (w 0x17140e345d7808a 0x27412e82fa8c97 0x43e087837e85f7 0xbda326c2db06fd)))) (q (q (q (w 0x42412242f784b6 0x148424681c68c9f 0xe442b283ea8ca3 0x159607b85f68723) (w 0xf3a2fbc2290485 0x192c176465382ea 0xb5c02880748c97 0x195616c827a85af)) (q (w 0x30a32bc4ab0479 0x12c13d40c3822a 0x12c062465985b2 0x34c0f6465b8616) (w 0x77409881d481a7 0x197e0fc82388cbb 0x742330c04304e5 0x98c2f746638262))) (q (q (w 0x16ce0cf85b28ccb 0x199e14a83110505 0xe941d481830271 0xac616482b08753) (w 0x19a6194840b0b35 0xa22335c2090851 0x57a162c2c5059e 0x5c0a341eb83d6)) (q (w 0x12840e3401d803a 0x10242a18430828f 0x4bc00b814c8813 0x4ec11681da802f) (w 0x16a62d483008943 0x10b22dcc5b9074d 0x15fa336c40b06ba 0x4242fb457f8652))))) (q (q (q (q (w 0x2b401e80c08bef 0x19c612d82f88cdf 0x5d614c81750799 0x3021e6c30b0c39) (w 0xacc138461d8096 0x79c327467384c2 0x6860d0861e8c9f 0x17a230fc28f066d)) (q (w 0xd7e1af829d07fe 0xfea33ac2b306e5 0x90a16ac3c705aa 0x171c31043fb83c2) (w 0xa6614c86528b8f 0xa32292c3ab0a49 0x1242a5428d851e 0x19de01f80088ca7))) (q (q (w 0x19e619083270505 0x73233dc1270391 0xb6c1c145c58b8a 0x19f616c83808707) (w 0xc0231ec63d0171 0x4fc0a6467f8142 0x98c1094681807a 0x158c17f80a10d07)) (q (w 0xdbc2cc85628d0b 0xd2c21445998652 0x89c0f081da8d0f 0x5ec0c183f08d13) (w 0x60e1ff864082f7 0x7aa2f3c0f50bcd 0x36c06e818d02e6 0x10ca06dc0ed01d6)))) (q (q (q (w 0x97433040eb8c46 0x10441b0842c82e7 0xd841b185ba831b 0x15ae0de856a83d7) (w 0x188e1b9828f06e1 0x53a320c08d0011 0x1a2e01e8661827e 0x139a346c6230505)) (q (w 0x187e30f868f8906 0x1a4616181970b75 0xe141e983ab0b71 0x121423e81388b73) (w 0x1a561b184328d27 0x1a5e1ab83210b3d 0x312219c35d0865 0x175c0548009007a))) (q (q (w 0xf1c16883f6807b 0x53c00c814885a3 0x119427183308033 0x4d609a839a8663) (w 0x742052c0030149 0xd5c25d43c783ba 0x102c2bb43f786b6 0x1a661db85ba89c7)) (q (w 0x71a229c4530a39 0x2ac062451d8c1e 0x1a6e17384b88c1f 0x161a34ec0930181) (w 0x1a7e025830b0156 0x3e4350c0f50581 0x7c40fb84888d47 0x37c00d80dc8d4b)))))) (q (q (q (q (q (w 0x1aa619484568d4f 0x16ea355c0f90475 0x94434243d787ae 0xdba357c2ed0d5b) (w 0x177431046b186ba 0x138c2d682368bbb 0x1ad60de81c48d67 0x1fa231c4630a15)) (q (w 0xd8c141407f815e 0xa740c182fe8a17 0xa76183864c8307 0xdc41b9832309ed) (w 0x28405184508c9b 0x103c0fa841c8d6f 0x1aee20586208d73 0xcd232fc0f90cbd))) (q (q (w 0xdfa35ec48309ce 0xa4c35e46bf860e 0x1b0e0f085f28d83 0xfca362c2db0701) (w 0x86c24346c7851e 0xff41d346c9843a 0x1a721fec3d30c42 0xcac31b469d808a)) (q (w 0x6040c283a68c6f 0xa9c14f83f08d97 0x11441338302853f 0x1b2434a42a78d6e) (w 0x1b3e18a85208d9b 0xd8c17f82a50b49 0x1b4616d8274854b 0xc32275c4eb0669)))) (q (q (q (w 0x9de13b827505b2 0x19e21ddc3bb0839 0x103c20e46d38d6e 0x1b561498444881f) (w 0x12c236bc0110889 0xc0c05d82a30022 0x1b6606680e88547 0xa4c2b183190545)) (q (w 0xa8e17182eb05da 0xc6605180a10889 0x1b6e0fb81230399 0xeea36ec15303fd) (w 0xe8c29043bb83f6 0xc562c08315031a 0x25604a81df0b95 0x17020efc1f3081d))) (q (q (w 0x9120f9c3fd0c62 0x7a42184245844e 0x12cc12a43a38826 0x956149833509ce) (w 0xbb2207c1f50d69 0x1b1a259c2eb0daa 0xa7c18886bd052a 0x139e0e08520853f)) (q (w 0x76a03cc0790149 0x6dc36140a58162 0x4b41e2839a8a43 0x18c62d98242878b) (w 0x4b40a846b58452 0x16ca0f3c1e70bee 0x16cc11242218442 0x8961228203041a))))) (q (q (q (q (w 0xc0a2e5c0810b95 0x10040e245f7804a 0x7c40fb84868d8f 0x1b1e363841e8dab) (w 0xe5232cc30b0cb1 0xc2c2c346df870a 0x1b602d806c8b0f 0x16f2370c0330179)) (q (w 0x3340af40ad815a 0x38406e804f0b7b 0x4c41e346e38412 0x8b4115815e8dcb) (w 0x78408d82248dcf 0x18c606686308dd3 0xf1a03cc08b00f1 0x17c01743c78256))) (q (q (w 0x32c06d46eb827a 0x1bb626f82fe81b7 0x8da377c0130965 0x7dc23b46f18326) (w 0x94410944778026 0x1bce31880dc8427 0xae077802b01d9 0xaa35ac0cd0d69)) (q (w 0x292015c6b50452 0x1b9c2e640a5827e 0x1ba621c86e88deb 0x92a053c0a701b5) (w 0x2206dc64f0442 0x161a110c0af0162 0xfa411b424b8096 0x107430d86c9085e)))) (q (q (q (w 0xe021f4c40b03f2 0x57a165c4350596 0x18c2248c6e70922 0x14ac11b45878416) (w 0x32c37380ec846f 0xf6c1f6452b878a 0xb540c482d08c63 0x8ac0b541898412)) (q (w 0x5ae05686810d16 0xa4c009838b0889 0x82a115c2ed0392 0x91612285f3033e) (w 0x82061c0ab0185 0x97c099839b0532 0x5bc37a82048043 0x5be260822103a6))) (q (q (w 0xf1a14cc1030489 0x76c11686e7040a 0x26c004813f0442 0xff20b7c16f011e) (w 0x137426f85070a8e 0x5be0b7854e85a3 0x61c33b807d03b5 0x197400b8149029a)) (q (w 0x1b94103813b0262 0x153a00bc55b0aae 0x5260b7807d83ba 0x220a6c33d0511) (w 0x3b407880cb00be 0x68c09e814e8197 0x5be1b38288827b 0xb2a0c3c24f0d79)))))))) (q (q (q (q (q (q (q (w 0x1cc2a5420786ce 0x30402280088597 0xf4c31440458cde 0xcf62c084e285ab) (w 0x1ea1c5c4ab0a3d 0x1364153407b8192 0x11fc13083a88193 0x934159867904ea)) (q (w 0x13bc17683730542 0x13742b684cd0a0e 0x1b2426d42a189b2 0x13f426581250b56) (w 0x12dc12882ed0b92 0xc9c15086650d0a 0x3e4171869706ba 0xed434c4125870a))) (q (q (w 0xea606782888543 0x532122c11b0489 0x9641cd414d8692 0x19dc13d43b58786) (w 0xbb40e18394878f 0x111626684fb0972 0x6fc1b182a70ccd 0x132c09383890ac6)) (q (w 0xbb42e484fd09b2 0xe1420582e3088a 0x11c33b43898112 0xa9c130807704ee) (w 0x18e203bc54d0606 0x116c2b781cd071e 0x9de0fc84e109b2 0x9dc2b180770a15)))) (q (q (q (w 0xc941c4824d04a2 0x1534044845705de 0x5240fc82e305d2 0x7c05440778816) (w 0x42c32c824b018e 0xdac03b858f0096 0xa9e28586848217 0xc94093847f8d6e)) (q (w 0x22422b82ef0b92 0x140c013824b0a9a 0x7e4171844509b2 0x27c1c2840b0292) (w 0x9dc19282a6804f 0x22422b80a30d6e 0x94412786590a9a 0xb8c0858027049a))) (q (q (w 0x9e2ab840b0292 0x51c085c21d046d 0x116c0e686db024e 0x8de252854109aa) (w 0x8da03bc1e500ed 0x11fa11bc2ed09ca 0xc9411b825104ee 0x22422b80a305de)) (q (w 0xb8c03b81e50a9a 0x9c0a4840b03f2 0xf741f6424b8aae 0x51c35b81930506) (w 0x116c28c81270246 0x28c29d8537092e 0x156c125843e854f 0x64c318424b845e))))) (q (q (q (q (w 0x16ec13282fe85df 0x6f4177814703d6 0x139c26541eb838e 0x112132c2ed0b92) (w 0x4b437340a7814e 0x24c00480ad0d02 0xde405580a7011a 0x30a053c11506f6)) (q (w 0x454053803d011a 0x5441fa839a807b 0x29e023813304be 0x11b4056c0f50a95) (w 0x16da061c18f0372 0x12441e2812d04de 0xf7608283790316 0x1954138803f04d5))) (q (q (w 0xd941b3828904b2 0x29c11083dd06fe 0x115c18f810505b2 0x52421f803d0a9a) (w 0xf62ad824b045e 0x30c02381330295 0x153404f81d90442 0x181c00440a783ca)) (q (w 0x12420ebc13f03ae 0x19da0d1c1a3035a 0x75c0a5826f0a56 0x4ec24841ad8346) (w 0x11c12f814b078a 0x12420a5c1a3035a 0x4cc09686e70196 0x32e08283790296)))) (q (q (q (w 0x9641da81450ca9 0xdfc1b283670512 0xb6408280a70196 0x71a053c22f087e) (w 0xc7c05340cb8afa 0x7942a6808908ae 0x156c0fc824b007a 0x173c151403d8292)) (q (w 0x123424a856d08de 0xbb42fc8638814f 0xe741cc824d075a 0x139423580ba825b) (w 0x12da0a2c013001e 0x14ec35d83e906c6 0x170c22d8581094a 0x874349414b891a))) (q (q (w 0xf411784408347 0x135c2f58562807b 0x11320d6c32906ba 0x135c014853500f2) (w 0xca40fc82e308ba 0x15b43574079835a 0x2fc2358469099a 0x1a5c19381250062)) (q (w 0xd7431e80a305c6 0x167c07c81490112 0x6b605381c6824b 0x39637980e501b9) (w 0x2cc05485910bad 0xaa0ebc555023a 0x196a015c1a90482 0x15542a8811d03ae)))))) (q (q (q (q (q (w 0x620ebc03d0b2e 0x394120820b0276 0x155c1d785fb063e 0x88402385590042) (w 0x90435a80de8033 0x4ec10540e58352 0x7600e824303b3 0x53407782ad04e5)) (q (w 0x1ad41bb837d06f6 0x740d4824101ca 0x11c00c801f0036 0x22421d82270442) (w 0x1544088840b0a9a 0x75c01e814905c6 0x640f085508033 0xb200cc555007a))) (q (q (w 0x3b407481b506ce 0x173410585870486 0x78408d82270d12 0x642aa803d0aa2) (w 0x7bc27640198ab6 0x168c00ec41f0ac2 0x137c044856f0a8e 0x164c0db80f309b2)) (q (w 0xd7421e863b0ac6 0x15441b582e30816 0x6404f855b0652 0x7200fc03d0292) (w 0x132c2e785810a72 0xb8c30e808105d6 0xd740db81130816 0x156c194836b087a)))) (q (q (q (w 0x6400f85a30a9a 0xfea00ec03d0aa2 0x18d410c81ef01e6 0xd742b081b7083e) (w 0x15441b5843d0816 0x133427884cb0b02 0x22417585cf0a72 0x74171855b0652)) (q (w 0x6601e81490032 0x17ea00ec4630779 0xb8c205866d07ce 0x1604278836f0652) (w 0xb8c17584cb099a 0xdd200fc35d0652 0x2a201ec0f7057e 0x1a7c2aa40938126))) (q (q (w 0x1e20a6c54d03ca 0x156c2a8814d03f2 0x5405640798292 0x39c110863d0186) (w 0x1ab200ac355013e 0x1dc051823704ee 0xcb42058387004e 0xc7c33e8355064a)) (q (w 0x224171810508ae 0x76a013c14903f2 0x18b437381430282 0x9641da83c3078a) (w 0xa2400a80270aae 0xb6433e836506ce 0x22422b831f020a 0x7aa00ac14903f2))))) (q (q (q (q (w 0x9dc22d85190246 0xe2429d8537092e 0x7e417183af0c4a 0xc94196840b0112) (w 0xa9c24b814508ae 0x2240fc83af0c4a 0x115c192832d0816 0x73408f812c804f)) (q (w 0x102c04481f90296 0x115c192832d05c6 0x9c2ab85590292 0x15540a480150ab2) (w 0x154403c855b0032 0x5242a880790d52 0x168c2fa40158ab6 0x1de0db8027845e))) (q (q (w 0x47432d80930799 0x153411785a30aaa 0x187404f859880f3 0x6d42a58113057e) (w 0xd7400f80270102 0x1e42a6822f0b46 0x156c00c80770ab2 0x40c2904027802a)) (q (w 0x91203bc0150032 0x1e600a801903c2 0x152c0da810d0d85 0xbac26684f1007a) (w 0x156403c85550652 0x54013808900ee 0x156c00c814905c6 0x6622f8238802b)))) (q (q (q (w 0x224171835d0249 0x1a0a013c0f90292 0x5ac004403d84ce 0x3fc30e869d011a) (w 0x4c17640778156 0x170c26681c90966 0x187434e864080f3 0x15407240938226)) (q (w 0xabc1b482870682 0x8fc01586b508ce 0x83c0f381a9036a 0xae04981130d3a) (w 0x1ca049c0770a99 0x61c17540ad80ba 0x84a061c4cd05da 0x79404940e5849e))) (q (q (w 0xd742aa40e78a9a 0x4762a88439021b 0x1184239807b0005 0x7c422d867b006e) (w 0xe176864b09aa 0xc1278251088d 0x11ac05c80bb01ea 0x8da001c0890186)) (q (w 0x1ee202840104ca 0xbba092c1bf01ca 0x112c14184850762 0x7c422d867b08a2) (w 0xbb432584d503ee 0x145405080e581ca 0xb8c09280c30006 0x5240448015082a))))))) (q (q (q (q (q (q (w 0x13642fb80ba8007 0x30c096c0a308d6 0x22420a82e30006 0x15640a480e7023a) (w 0x15541b08363086a 0x11e42304143802a 0x3d400780370252 0x95201bc0b90176)) (q (w 0x1e417682eb0002 0x7dc01b846b099a 0x29c17181c70bfe 0xea407640018112) (w 0x97c10c82b10442 0x9d42bb83e304b2 0x9842a582db0342 0x2ec18180f50062))) (q (q (w 0x11c42b685810172 0x4142ac84d50996 0x51636082ea806f 0x100401b814b85da) (w 0x10541718001029b 0x39c08e83550112 0xd841b184350292 0x50c2ab80150aaa)) (q (w 0xf2c0d5817682d7 0x194c16d81a10922 0x1b220bbc1050a96 0x75e01a8187889e) (w 0x3d40cd80bf0476 0x116c2ff811f02ee 0x192c26a81ef03ee 0x17fa0f5c08905da)))) (q (q (q (w 0x84e04481c708ee 0x84c24a85cf0289 0x1e4252846b03d6 0xd54044841505c6) (w 0x10d42ac8149023a 0x542aa836106c6 0x28404f81430aae 0x8220a1c0e702d6)) (q (w 0x194c0bb82db0342 0x3c05f80f50a96 0x52a0a2c105023e 0xe942818177899a) (w 0xbf40a1840507a6 0x22420a82e302d6 0x10d42ac814901ce 0x542aa836106c6))) (q (q (w 0x50c0bb812c8287 0x1054171836306c2 0x52407380150112 0xbac12886d28287) (w 0x50a0b5c2e305da 0x12fc366414386ba 0x686360833507b2 0x12f40e682c10a4d)) (q (w 0x10c43648233046a 0x93c0d082810822 0x14642a386db05da 0x137c07a845b099a) (w 0x18f427084d909ba 0x105417185630b26 0x7ae0a48089002a 0x494061851501c9))))) (q (q (q (q (w 0x94435b84ea8187 0x22417182ed05d6 0x1a5411883f081cb 0x160428c81c70306) (w 0x132c268845b0ada 0xf6413e80e509aa 0x7ac05080a30186 0x52400a84150112)) (q (w 0x176c34240e585c6 0x1ec21682510a86 0x9f41ec80e50802 0x5420a82e30186) (w 0x28c05081490112 0x1b2420440c383d6 0x113c17586db0456 0xbfa072c2ed04a2))) (q (q (w 0x394246856d062a 0x28404482e305d6 0x10c2072c4110146 0x160436d867b030e) (w 0x39426a84cb08b6 0x104405180a10112 0x16bc35080ea81cb 0x121c364819307b6)) (q (w 0x48c1d98492824b 0x113c26481250db6 0x6f403d82510d6e 0xa0413f80e5080a) (w 0x7ac05080a30186 0x1ee0a4808905c6 0x6841ec81f70a39 0x151c17682930d82)))) (q (q (q (w 0x29c26c84df099a 0x22417185630b26 0x17040d183fc8187 0x7c426585010b02) (w 0x84c0e382ed03ee 0x1ec0a4808905c6 0x10e42a884350ab2 0x2840a180150aaa)) (q (w 0x1b02072c0e70146 0xbfc17682eb04c6 0x123424a856d0b9e 0x1502092c08905c6) (w 0x1774310826302ee 0x30c09280e50802 0x524044841505c6 0x154421a855900f6))) (q (q (w 0x50c00a85550872 0x104431040e581ce 0x152c32986d082ef 0x98436b80bf01ea) (w 0xbfc12680a10146 0x13342ed82ed0546 0x15242a0854308e2 0x1ec072827f02ee)) (q (w 0x10e421a85510ab2 0x22400a82e30aaa 0x3960a1814901ce 0x13c433d86d306e1) (w 0x5ac26a84cd08b6 0x16ba0c1c0f90112 0x105401341878322 0x39c0728027802a)))))) (q (q (q (q (q (w 0xfac1ec84648343 0x59c0ff838f0932 0x2240e385ff0746 0x180c10c83fa82cf) (w 0xdb42a581b502ce 0xbb431e80f301ee 0x116c26685190a8e 0x138426c84dd09be)) (q (w 0x164c2b183270642 0x39c072820f0112 0x105417181490286 0x6842a884370ab2) (w 0x161c0f64167802a 0x40c12185cd0b66 0x27c0f5c1e1044e 0x6842a8820f02ce))) (q (q (w 0x3e431e4167802a 0x6d430441a18112 0x7b607980f70a96 0xdcc00882b50961) (w 0x7840f640b7816e 0x13bc17680b703db 0x13642b68471099a 0x158c193832109c2)) (q (w 0x10dc10785930ab2 0xb8c04481a10aa2 0xc41308278816f 0x13c405f85ef06e6) (w 0x132c26684710ada 0x2cc1b5830d09aa 0x84e04481ff85d2 0x8ae05180a10dad)))) (q (q (q (w 0x13e417f867306e5 0x2fc23484710ada 0xdac18682e30456 0xa4c12682e90166) (w 0x84c17682eb0167 0x84e171808901f2 0x83c0f5422b816e 0x2dc04f822b0aa2)) (q (w 0x39c0a180e502ce 0x36a05bc0150292 0xa7a06dc113041e 0x28c05c86050a22) (w 0x152c00180f50336 0x19f41c0855905b6 0xb8c1aa836306c2 0x39c04480b7082a))) (q (q (w 0x41400a834b0292 0x62421540038aaa 0x81c33e83650512 0x1562072c1050696) (w 0x5400180e500f6 0x9c2aa80e7016e 0x195c28f400381ce 0xf4c21383f103de)) (q (w 0x152c15980f50336 0x4141a586c50702 0x1092013c0e50ab2 0xd9c1b282890792) (w 0x155c07380b7004e 0x155400a834b0006 0x139437781cc804f 0xbb203dc5c3099a))))) (q (q (q (q (w 0x84c0d040b38166 0xc013814386ba 0x892001c14901ce 0x1544013c1e10206) (w 0x5600a80b70006 0x30c26f85470319 0x27c0f940b78ac6 0x15b428085810602)) (q (w 0x5261c682ec81cf 0x15320b3c5fd0175 0xdba06dc5a301b6 0xc7c335418989e2) (w 0x13bc1f7836f075a 0x68626e856d0a32 0x684180809f0055 0x6d40cf854b057e))) (q (q (w 0x156417181e7031e 0x12c21c8555086e 0x541d585a30aae 0x10dc08e855907a6) (w 0xae107854d01b6 0x10e42aa81ed0c79 0x7fc05940db8112 0x36c1d581ed0b3e)) (q (w 0xb8c2a78089002a 0x10dc2ac811d0056 0xae01384390aaa 0x78433183ab0aad) (w 0x10dc2ac802b002a 0x73200ac20f004e 0xe340e640278bfa 0x138426c845b09ca)))) (q (q (q (w 0x5600a85508057 0x167a059c60102bd 0x180a06dc08901f2 0x182c2ae411d8b5a) (w 0x2241718183038e 0x68631386488307 0x10a41e586e70165 0xc5c22484d88167)) (q (w 0x2842c980c30602 0x2840d640c3837e 0xb8c06141ad837e 0x16ea061c015082a) (w 0x82421341e7837a 0x7b60c986d483d7 0xa6a0f9c3d507ad 0x9641a982d300a2))) (q (q (w 0x4742b842078792 0x860238020823b 0x1a5a00bc1dd002d 0xeac0d0421385ca) (w 0x9601286d68343 0x1a12059c2090165 0x94411b422585c6 0xac0c182250802)) (q (w 0xb8c06d83270426 0xd7407c863d0146 0x1e40a481c88057 0x138426c845b099a) (w 0x113c36a802a80f3 0x50c0f5825102f2 0x3e400181ff05da 0x541ae80db063e))))))))) (q (q (q (q (q (q (q (q (w 0x151c30140db85c6 0x7dc26f80790d92 0x944227802b0aba 0xbb406d822b02d6) (w 0x18f40ff80a10146 0x3e400182e306ba 0xae2a68555002a 0xac03cc43501c9)) (q (w 0xd940b740db8a9e 0x3b403183a881cb 0x1a1c1e480e501e2 0xd2c08280b3045a) (w 0x4940e3414383de 0x150431081770802 0x27c051814300f6 0xdac17180b70186))) (q (q (w 0xf4c00183ab0aae 0x205bc015082a 0x133401b812d0802 0xb8c0a1814b013e) (w 0x5420a855706d6 0x152c2f381468003 0x3c40e6805b028a 0x13540bc822d08b6)) (q (w 0xd2c082814b0166 0x1294235836b082a 0xb8c04f80a300f6 0xd841aa80150aae) (w 0x5340e3403786c6 0x40d68037014e 0x2dc1aa836106c6 0x155c1b582e3082a)))) (q (q (q (w 0x156400a80030756 0x36c2a7854d0056 0x40f280768003 0x7aa015c0950003) (w 0x4f4214814f07ea 0x17b433b8009027e 0x167c18f8215039e 0x40ee835d05c6)) (q (w 0x5c1d58558806f 0x153407c8003006e 0x5420a85550056 0xa015c0790002) (w 0xac2ac80150756 0x1b9c28d84908007 0x420a8016802b 0x143c1df40018006))) (q (q (w 0x5e08e82388007 0xe02015c3db0b5d 0x201bc10501ca 0x7942a640778b96) (w 0x1e6000854f0112 0x42a780890125 0x1dc0ee800180f2 0x64c24440018002)) (q (w 0xe8417f40778332 0x24e2bd80b880f3 0x72204ac4f70b39 0x29e0df80a1082e) (w 0xae364802b090d 0x24e17380a10125 0xae0f881f70055 0x51a05bc5670171))))) (q (q (q (q (w 0x30e36d81cd024e 0x8e2015c1ed0055 0xb341bf40db8d92 0xdcc27980b8823b) (w 0x4b61af8372824b 0x8ea09ec1050539 0x50e364823903da 0x3820a2c3070705)) (q (w 0x1b2204ec04d013a 0x1b5406140e18332 0x8e4070823c828f 0x52e00883948293) (w 0x50c0a481530da9 0x5260de81c68287 0x8f20a6c0910c25 0x5ae0fb81cd02c2))) (q (q (w 0xc72056c0490159 0xb94180416f86a2 0x1b8a0c1c36102ef 0x15c03741ad8202) (w 0x170c2b680ca80df 0x32e05c846b08d2 0x39a013c027017d 0xbda073c62107fe)) (q (w 0x1a3c19b41cf8612 0x16042b6812c83bb 0x7b61e9818c825b 0x7fe043808308a1) (w 0x1922109c25b04e9 0x160407342158382 0x1844093814a81cf 0x896183834c8297)))) (q (q (q (w 0x8ae05182670609 0x100a118c2e70cfd 0x1832119c0a304ce 0xd9c08e4235836a) (w 0x8de1c583ee823b 0x1ee20381bf00f5 0x37c06e801b00a9 0x2f400680b88037)) (q (w 0xb740d98074801b 0x34e10180d280ab 0x3760c881930585 0x8f20d9c2b909fd) (w 0x5fa101c19b01ea 0x1ba0bfc3850d96 0x101c2f0406f8076 0x72e22c81cb0802))) (q (q (w 0x8ee2e1856f0d8d 0x13c211fc32b06e9 0x1b840ce42418476 0x564227848b0146) (w 0x8f411c817d090e 0x67619f82f482b3 0x732122c3470d7d 0x18ca0b0c16302c2)) (q (w 0xeac2e8416386ba 0xb8c2cf424b875e 0x14c14d424f8652 0x946134821280a7) (w 0x95612d809105f1 0x133a132c20b0485 0x9be0d284e90416 0xd8c3648295096d)))))) (q (q (q (q (q (w 0x1694217841d083e 0x116c2c0853b031a 0x4b213bc40b091a 0xb4c037412d86ba) (w 0x13a411186d880df 0xd1c0a242798202 0x9fc19941458232 0x42a9427f8672)) (q (w 0x5f414885ba8503 0x16fc11e82390846 0xa1c1b4416582ca 0x17141764287850a) (w 0x3be06680ee8523 0x52069c22301a5 0x45c13740158202 0x29e04180a68447))) (q (q (w 0x1a42137c28f0c3d 0x1e42d240dd81ba 0x2b60dc80ac80f3 0x18620fdc1fb0bcd) (w 0x144037429b8816 0x1be04882f480a3 0x191a14ec34705f5 0x13e4096429f8676)) (q (w 0x362151c46908e2 0x34603584e901a2 0xd5c14184f7047d 0x131a11fc64d06b6) (w 0x13d409642a788ca 0x1b2156c4a30952 0x185a036c20b0446 0xf9c0c44223867e)))) (q (q (q (w 0xca417585fb099a 0x6bc11480ee8313 0xb5431040ef89d2 0x93e1ae824e835f) (w 0x7d40c2802909a5 0x214045821703fa 0x102c0b186690c76 0xb8c1ae824f094e)) (q (w 0xd0c2da40298652 0x22e1348270810b 0x10e021804d00d9 0x1b607682af01d1) (w 0x2120b1c1bf0d35 0x1ae42dd4085860e 0x7f60b481cc830b 0x8f210bc31f0ce1))) (q (q (w 0x7c42b54237846e 0x9061208370849f 0x19b2138c0890afd 0x100431c42af8b02) (w 0x2740a680088563 0xbec03780088587 0xac615881c6859b 0x8fc11e86b900ed)) (q (w 0x116c27a84a50a76 0x7e407c84950b86 0x132c0c482ae847f 0xd7417182710112) (w 0x177c26c41898816 0x197c2d68560855f 0x5de1ab817685a7 0x14ca0c2c61b0309))))) (q (q (q (q (w 0x7ca16ac6bb0b06 0x7ce1f683f3051e 0x1ba173c40b0be1 0x160403c406f868e) (w 0x48c0d040798ada 0x4d2091c1990766 0xf441fc413582da 0x5ac0f381c682db)) (q (w 0x5f611c823d02fa 0x66620683230bc9 0x6861dc82bb095d 0x153a0f3c2110a9d) (w 0x7542a7412b8256 0x74e0e9854e83ab 0x153a04dc09b0a9d 0x4bc2a7408f811e))) (q (q (w 0x4c6098854e825f 0x153a0e8c1d10a9d 0x82c0684205840a 0xd3c14440d1834a) (w 0x5cc00441a5867e 0xafc16541738076 0x9e42a542118566 0x9e608182bf0422)) (q (w 0xac62e1856f0561 0x2d422586230975 0x42ad40b5810e 0x152c291852c8003) (w 0x175413d415d82ba 0x73e04b81ce84f7 0x22e14482c70115 0x22c17b80910011)))) (q (q (q (w 0x96c322834f067e 0x22c023827a8117 0x22e12d8645067e 0x73411d8081042d) (w 0x35606a8670842f 0x102c2cd816d0ae5 0x4c609885d882db 0x3cc07b80ad0a95)) (q (w 0x5b2056c2890baa 0x17541ae80ad036e 0x163418f833f069e 0x156c183855505d2) (w 0x152a056c08b06a2 0x37431b807f0a52 0x59429d845b081e 0xdd40c782b302cb))) (q (q (w 0x13c41ad8357047a 0x3e411d8241094a 0x47c056855103f2 0xc7c1a8855b0bb2) (w 0x1554174858d07ca 0x2b6098808b060e 0xd5c11e816506e9 0x90425284f106b6)) (q (w 0x4320b2c1f90476 0x1432086c08b060e 0x14ec1b981df056e 0x103c24a845b09ea) (w 0x37411e415582aa 0x170c27a84a506e6 0xcc2bc40dd892a 0x21c35b84510602))))))) (q (q (q (q (q (q (w 0x3740e281cd080e 0x3e405381f90506 0x734043815881bb 0x12ac238845b0bce) (w 0x37415b837309f2 0x3e405381f902aa 0x556056867081bb 0x152c33880910a51)) (q (w 0xc8c195810d01ba 0x2b41f2838702ca 0xc1c2aa858d01f2 0x22c17485510262) (w 0xdcc31b83f681bb 0xcc01a84f50896 0x2040e68027092a 0xacc16e854b02aa))) (q (q (w 0x154407c80a703f2 0xc1c2aa82e90b1a 0x85a013c1310116 0x372086c1310b86) (w 0x434252823d031e 0x3e409881f9004e 0x1554174858d0aa2 0xe5a013c08b060e)) (q (w 0x96c013855b0782 0x19dc3304027823e 0x6dc12a81e10012 0x176405680270266) (w 0xa24103843e804f 0xa7c1a38145023a 0x3d42aa854b060e 0x1534013855101f2)))) (q (q (q (w 0xf1a045c0f3039e 0xc1c12d829d00de 0x1be2aa829f058a 0x9ca056c09105ed) (w 0x14a407782ab02e6 0xbca06ec2c900ba 0x96c05680dd034a 0x3dc2a5808b01e6)) (q (w 0x2b60e7854d00de 0x33c11480b101d1 0x14401d828902ba 0x152c04580f300ae) (w 0x73c2a6806f01ee 0x2402182c280a3 0x14416482508087 0x22c07980430076))) (q (q (w 0x153403780f70a96 0x1ac109403b839e 0x80406682ab01b2 0x17429484e901de) (w 0xec0d282f10592 0x3dc2a5808b01e6 0x2b40e7854d00de 0x3bc15582128077)) (q (w 0xb2404580f300e6 0xec12a81a500ba 0x153403780f70a96 0x10f41234043839e) (w 0x1c430a80d70452 0xb2402e804301a2 0x24412a81a506a2 0xdac07b854b0076))))) (q (q (q (q (w 0x9c079808b00de 0x19da01dc1cf0a9a 0x22002c007000a 0x16002804700fe) (w 0xd3c013825b0bc5 0x10e08f85d8800f 0xa1414b826b0425 0x7841cb802702e2)) (q (w 0xe5a028c00504b6 0x84004405784b6 0x8fc0e6808104aa 0x1564028855103f2) (w 0x4c40e7854d004e 0x10c003855b00de 0x17c2003c057075a 0x1004227859501c2))) (q (q (w 0x8fc0e681c5010e 0x8c032855103f2 0x156402b83ad000e 0x153403780a7004e) (w 0x4c42ad8043039e 0x21c05b40078076 0x84c15981248043 0x1401d802104c2)) (q (w 0x1534098806f010e 0x110c0f54021839e 0x8404f84a100ca 0x24037836b004e) (w 0x2c003835104aa 0xc6c06a84268043 0x7ac375805f045a 0xdac00280270886)))) (q (q (q (w 0x784003835100de 0x19d41094043813e 0x2dc238826109f2 0xec0108043001a) (w 0x15340988087000a 0x954004806f039e 0xd74005800706a2 0xf4c2d4400b80de)) (q (w 0xd44003400d86ba 0x15b42c0800c8043 0xec05c8469001b 0x1534013855900de) (w 0x19c2021c09f039e 0x8602180210102 0x15940ad80150a95 0xdac221835d03d6))) (q (q (w 0x1534013855900de 0xd442778021039e 0x16413c4043800e 0xc3c144809d0012) (w 0xad41378207022e 0xdc42b283730a96 0xd4412a820f06ba 0xec17484ef0086)) (q (w 0x15640378415000a 0x73c2a68007004e 0x18c05940438042 0x5bc08180f10512) (w 0x10cc21482190792 0x15641a8820f07a6 0x1c013806f0b02 0x10a010c0430042)))))) (q (q (q (q (q (w 0x9c2ac806f001a 0x63404a84a8801b 0xd74028c3d30286 0x28c05086b7089e) (w 0x16040108551001a 0x1bc005803b0086 0x153409880270ab2 0x1442a8400d839e)) (q (w 0x160401385590076 0x2c118844f08a2 0xd54098856d0456 0x73c2a6806f001a) (w 0x78411a82e08043 0x5e410682750552 0x86417f821f04c2 0x188421983ff0826))) (q (q (w 0x15641b5828707a6 0x8bc2c0856d06aa 0x8c4225849d0042 0x1412d856d0456) (w 0x1c013806f0016 0x341aa81cf0a9a 0x77418782888017 0xaac20a82e9040e)) (q (w 0xdc400380050426 0xacc2b2854b0c46 0x2c2778373056a 0xd5401d81cf0a9a) (w 0x1bc0138559001a 0x9dc29d861a800b 0xba005c40b08b6 0x1a411e400d80c2)))) (q (q (q (w 0x171c292402180ce 0x3340ba80de8077 0x22021c3510abe 0x119a01cc0410072) (w 0xb607f806d005a 0x155a020c53d085d 0x7a42614051800a 0x166138800080af)) (q (w 0xac2030c1890001 0xa4000406383f2 0x196205810a8053 0x19e0db81e10491) (w 0x1a607a81fb01b5 0x1340dc811905bd 0x1ae0f085d2809b 0x1b62a38509035d))) (q (q (w 0x522037c3d30015 0xa5400e407183ea 0x22e0b381cc803b 0x1aa048c35d0455) (w 0xa0a01fc03f027e 0xc4c367407780ee 0x17602e8288812b 0x45402581e50c1d)) (q (w 0x10640f9409d8616 0x7640a740a1864a 0x7840da8049046a 0x13c0d58074814f) (w 0x7d429f40758202 0x11c0998150815b 0xb5c02e80728163 0xb202ec1b90202))))) (q (q (q (q (w 0x4c258402d819a 0x170c254817c80e7 0x1ca059c46b08de 0x170c27281cd0db6) (w 0x194c02e854a80e7 0xeac028405d8baa 0x13c024805480a3 0x1061e980408093)) (q (w 0xedc30d81610a61 0x16c069815e809f 0x6d4294821100ea 0xacc15f854b0ca6) (w 0x16f400d40558206 0xe6c09a83ce8037 0x16e12f81330162 0x9bc14a82930721))) (q (q (w 0x4dc34440b783ba 0x14140c1862f013e 0xf4c0f685430bb6 0xf4c00080b681a3) (w 0x137c2ae40d3870a 0x98c01d806d07fe 0x34406940d586ba 0x156c374855501aa)) (q (w 0x156c14080050aae 0x15442ad828100a2 0x58c0a5845081a3 0xdb427b847109f6) (w 0x190c2a4854104ce 0x144310803b070a 0x154c191835d0816 0x142ab83af00c2)))) (q (q (q (w 0x34e2ac80610aa6 0x14041198139074d 0x12ec23e81850a5e 0x144c0c0833c81af) (w 0x54c0ca81f30a2e 0xf4c20580d702ae 0x14a06cc325065a 0x6c11082cf04b2)) (q (w 0x82c12181a90922 0x19440de85bb02f2 0x3641d68419076e 0xb8c044840b063e) (w 0x152c1aa81e10236 0xcb41928227014e 0x6e20a80070aa6 0x116c038804f0b75))) (q (q (w 0x4a2027c1850a76 0x13340e482ed0026 0x7cc28f851508b6 0x13c0ab8153032a) (w 0xcb419284bb08f6 0xbb4126839680a7 0x10640e384950b9e 0x6c2028053075a)) (q (w 0x102c11380a70a96 0x154c171808907a6 0x6e1c38415000e 0x73407e81950141) (w 0x12c40128013017e 0x1c417682310b76 0x132c28985db0c36 0x150c2978469091a)))))))) (q (q (q (q (q (q (q (w 0x6c35d85dd01ce 0xb8c04485550816 0xc940f0848308ea 0x10540038553065a) (w 0x1a9a00dc551070e 0x12440af8221019a 0x78410582430352 0x2c41104025844e)) (q (w 0xd54012819f0316 0x5041ce402583c2 0x7bc11381db0486 0xc0403d824d013e) (w 0x132c2ed84b905da 0x15042a1839f04ce 0x9435d85dd00f2 0x102c18f81e10036))) (q (q (w 0x46c1718089070e 0x154420a80070aa6 0xd8c2ee401b8aaa 0x154c171801b04c6) (w 0x6e2058415000e 0x14e149828f0721 0xb0411a82190081 0x82c06c81e10a96)) (q (w 0x1314044804f02f2 0x14c20584810662 0xf4c1d783ab070a 0x98c1b1803a8083) (w 0x85425c404f8816 0x7b416a854109f6 0x13c02083610626 0x6c2ab83af070a)))) (q (q (q (w 0x1534069840b0aa2 0xcba00dc55901a2 0xa5402940418d1e 0xc441ae8040809f) (w 0x12b426240418002 0x1aac07a82c104fe 0x8740c9817f02f6 0x14640de862f0d26)) (q (w 0x99c25584b90a0a 0x15242a085430a8a 0x104418981ed0076 0x48c0008041016e) (w 0x1061e98385009e 0xec03683ff0dd9 0x104029c26306c6 0xa0402880050aae))) (q (q (w 0x35a020c54d0ab6 0xf4c1c281ed009e 0x16041d7840b00a2 0x160403285330a5e) (w 0x14cc29d852f0956 0x7e420a80070aae 0x1cc09080c8809f 0x1dc0df86b30d92)) (q (w 0x1bc12781c7039a 0x12dc171808903f2 0x154c19683250506 0x6c020854d009e) (w 0x4c18c404f8ab2 0x2242b184e5039a 0x18942ab80070aa6 0x15042a1856f0bb6))))) (q (q (q (q (w 0xf641b1800b0b4a 0x7e4205804f04fa 0x153400d8041082a 0x7fc0e3400b8ab2) (w 0x39c168848d0122 0x104c10f81e10302 0xd7431085c10802 0x156c2a886e90aaa)) (q (w 0x112c09381cc8037 0x176c048823103fe 0xd742a4854308b6 0x1ba42aa801b0083) (w 0x87a00dc55b0aa2 0xf4c2e080570dba 0x120c24f849b06ba 0x1544374855501aa))) (q (q (w 0x154358404f8ab6 0x1554027854709ea 0x6c2ad85510dd2 0x12ec2418283093e) (w 0xa04002855701aa 0x156c2a886e90aaa 0xae422981b28037 0x5342748528809f)) (q (w 0x83c1a880430566 0x3dc27a854b0d62 0x7b42cd854701e6 0xd742ac83d30822) (w 0x6c00286e90aaa 0xd740028557009e 0x15342a886e90aaa 0xf4c14080510016)))) (q (q (q (w 0x15c200dc5590ab6 0x128c200823303fe 0x3d40cd82030b62 0xd1409e404387a6) (w 0x1561aa835d0aaa 0x8ac0bd81ff028d 0x116c2ed85190582 0x15242a185450082)) (q (w 0x152c02a85c10b72 0xa0c26286c90086 0x48c25d8481096e 0xf4c14080050aae) (w 0x9140b782c48083 0xd541ae8555020a 0xac35180ea8087 0x1b240f880770086))) (q (q (w 0x120425b8041098a 0x155c02983d30246 0x8da015c281000a 0x10607a819b057a) (w 0x152c16d80e5021d 0xd14183804100a7 0x1534021804f0aaa 0x142ab83b10516)) (q (w 0x145c0d185ae8083 0x48c1c280f50336 0xb34011805307a6 0x10c0278555060e) (w 0xec402081f106a2 0x1534028802b0516 0xf4c14080050aae 0x6c2ac855b0016)))))) (q (q (q (q (q (w 0x1a4c10e86f08047 0xd441d684288057 0xac0f781c10c92 0x18bc25c8267037a) (w 0x155c1c281230076 0x12ac27d8505000a 0x7b42a485410a86 0x8c208836105ca)) (q (w 0xa0402883d30036 0x154a002c5590ab6 0x4c153401b8b42 0x16141258649051a) (w 0x1442ab83af070a 0x102c20a82e9000e 0x108435d83630036 0x14bc29a85810b4e))) (q (q (w 0x124402d82208027 0x9412183490352 0x8640bc835503c2 0xa9427186bb0542) (w 0x444265856d0b02 0x18417182eb0aaa 0x7bc00385530112 0x2b420f841b0aae)) (q (w 0x10542a680130536 0x2c00285510816 0x18fc2a9401b8ab2 0x15bc14d8557000e) (w 0xb940f68541099a 0x1054005854d0036 0x4a003c559000a 0x135c297858103da)))) (q (q (q (w 0x2c002800703f2 0x19a002c5590a9a 0x1e2aa81110876 0x14a2005c10304c9) (w 0x11c035401385ba 0x1fc00580090276 0xfc0f081b7044e 0x90a005c551000a)) (q (w 0x173c29c81030c56 0x154c000832900b2 0x15340db81e10016 0x2e2a88227000a) (w 0x1a009c0130a95 0x154400282270016 0x5a40328488800f 0x160425480710cce))) (q (q (w 0x11bc2e1845500c6 0x2ec045846b08d2 0x30c00e400b83f2 0x115403184a902d6) (w 0x2fc235846f0b86 0xe4026401b83f2 0x5200ec0af0442 0x10c140402386ca)) (q (w 0x1cc36440258ab6 0x22405f801908d6 0xae0fc80b28033 0x1adc00780110521) (w 0x7e400c802b0172 0xa0c25b82e30112 0x52007c457065a 0x3d42a5809f0092))))) (q (q (q (q (w 0x4141228553001e 0xd742aa82d906aa 0x14012836106c6 0x3b2008c0070a9a) (w 0x13406786e70442 0x3d42a5805d00ea 0x2c0188361001e 0x154c04483630022)) (q (w 0xb641aa8105048a 0x14012835d0aaa 0x682005c54d000e 0xcc0ff82830656) (w 0x774187805c801f 0x188c1b8812d0042 0x13d425280bf06e6 0x123424a85c308de))) (q (q (w 0x5c051821d0186 0x9c2ab80010196 0x1c07c80050502 0x46005855b0a9a) (w 0xe8435280030725 0x63417f81c107c2 0xdc40ee82e5012a 0x13ec2b6858109f2)) (q (w 0xaec235846908e2 0x40d880bf056e 0xe0fb80f9070a 0x152c00ac1b90a51) (w 0xf940d880030566 0x1401385570016 0xa0403f801101f2 0xe2a680070ab6)))) (q (q (q (w 0xc3c1ac81d700b9 0x244311837103ba 0xa8c2b6858109f2 0x3e4000846908e2) (w 0x1b241f081868033 0xd4225844f090a 0x5616e80148043 0x2e405180210a96)) (q (w 0x24c00280030032 0x7c40fb800b01f2 0x156c140807f0022 0xda001c54d000e) (w 0x155416c8435044a 0x156c14083510006 0xeec1ef4003800a 0x116c2c0853b0b4a))) (q (q (w 0x86c2ba80c3091a 0x664169840b043a 0x2c07c80cb0146 0x154c013855703f2) (w 0x153400180070d52 0x170c0fe4011800a 0x1a40cb84a505ce 0xd4225844f090a)) (q (w 0x1d4011401983f2 0x862a582d900ba 0x28c00d80310032 0xf940658093013e) (w 0x8740088555000a 0x7e42a680170436 0xe003800b0006 0x152c329801d0041))))))) (q (q (q (q (q (w 0x3d400280110aaa 0xe003854d0006 0x13e40ff81770d19 0x11c415182670ada) (w 0x4605e856908d2 0x88a006c2690019 0xbc071805f0412 0xa240b7819d04da)) (q (w 0x24110813f001a 0xbe403f825704ba 0x2c008800d8062 0x154c1a880f90102) (w 0x153400380030112 0x8e42f386c8802f 0x70c1d086de8033 0xb9404a818d0bd2))) (q (q (w 0xdcc1b880b504a6 0x15b42c084fb09ea 0x128c25284a9055a 0x28c1c280830112) (w 0x6e04386b7096a 0x8f400c818f0025 0x5c051844f0036 0x155c04180870016)) (q (w 0x1fc07c8005004e 0xc0448553000e 0xd4400640138a9a 0x6b40c8854a801b) (w 0x121436481790d56 0x28c00d844b089e 0x7dc0f8800d0022 0x21c040800b0026)))) (q (q (q (w 0x1401385570106 0x2242a9835101f2 0x362a680070006 0x4424782b7001d) (w 0x6640418087007a 0x3e4205857503f2 0x9c2ab800b000e 0x153400180890aa6)) (q (w 0x3e002800d0ab6 0x113c14182ad00d1 0x152c00780a30d6e 0x6640418087002a) (w 0x2c07c840b0aea 0x1fc00280270aae 0x1c006855b03f2 0x153400180890aa6))) (q (q (w 0x4140728244800f 0x1c2aa82d9010a 0x2242a98081000a 0x2a2001c54d0006) (w 0x4242c480c70132 0x15440258597000b 0x156c14080030612 0xc1848004800f)) (q (w 0xdac21e82988017 0x1c0018597082a 0x162c002400d8aa2 0xabc2b140058aa6) (w 0xd7420580050652 0x154400185970096 0x25c30e4007800e 0xc08483290aa6))))) (q (q (w 0x12c0008004801f 0x20400f40118006 0x2c2a981130182 0x44001804b013e) (w 0x30404081ca8017 0xc0848005001e 0x15640db8151023e 0x165c02580110016)) (q (w 0x1c04f85510006 0x6ec01681a6800b 0x89c05581db0486 0x340f781e30226) (w 0x160018551000a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1015893),(1,1245237),(2,6510084149),(10,16174432401),(15,563012082338537492),(20,53332018634784),(34,6789122479188201341074),(62,1515572),(63,1745043),(71,10000425012),(77,10000310324),(78,1843353),(82,12752191623),(149,11611185204),(151,11074052148),(232,103366442385460),(233,103366442254388),(234,101166076821556),(243,12684992564),(258,12685000756),(272,1237124),(592,12349464726),(709,14563876948),(883,1564844)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2671195,get4 s2671195 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2671195 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (w 0x2ac07f807f0089 0xa42a9809703ca 0x16001800501f6 0x7c2ac808d0029) (w 0x314040858b0002 0x142a581070182 0xc02581e50156 0x155404e80028003)) (q (w 0xe0f380018002 0x74a002c00103a9 0x410240078002 0x3600081d08017) (w 0x26a007c001011d 0x409740118002 0x56000807c8027 0x22000c0010255))) (q (q (w 0x4c00240098022 0x260078008800b 0x292007c0150941 0x240034011802a) (w 0x1411040078022 0x1c004800b001e 0xc00640058022 0x5400286e70002)) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h20 h28 h44 h58 h59 h64 h78 h79 h81 h91 h100 h116 h123 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u84 := (R (R (R Z4031 u20 20) u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u43 := (R (R (R Z4130 u60 60) u107 107) u124 124)
  have u51 := (R (R (R Z4151 u60 60) u115 115) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have u63 := (R (R (R Z4166 u60 60) u124 124) u127 127)
  have good : Claims4 f s2671195 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u78 Z1529 78),(R u57 Z2925 57),(R u1 Z5 1)⟩,⟨Z459,(R u37 Z1879 37),Z3517,Z459⟩,⟨(R u79 (R u78 Z805 78) 79),(R (R (R u43 Z2193 43) u44 44) u59 59),Z3784,(R u79 (R u78 Z805 78) 79)⟩,⟨(R u21 Z1140 21),Z2485,(R u21 Z1140 21),(R u21 Z1140 21)⟩⟩,⟨⟨Z87,(R u91 Z1580 91),(R Z3183 u58 58),Z87⟩,⟨(R u43 Z516 43),(R u37 Z1961 37),Z3613,(R u43 Z516 43)⟩,⟨Z900,Z2330,Z3833,Z900⟩,⟨(R u84 Z1214 84),(R u51 Z2600 51),(R u84 Z1214 84),(R u84 Z1214 84)⟩⟩,⟨⟨(R u84 Z179 84),Z1647,(R (R Z3313 u124 124) u127 127),(R u84 Z179 84)⟩,⟨Z612,(R Z2033 u36 36),Z3670,Z612⟩,⟨(R u84 Z1016 84),(R u78 Z2365 78),Z3882,(R u84 Z1016 84)⟩,⟨Z1293,Z2790,Z1293,Z1293⟩⟩,⟨⟨(R u79 Z344 79),Z1765,Z3352,(R u79 Z344 79)⟩,⟨(R u78 Z723 78),Z2061,Z3724,(R u78 Z723 78)⟩,⟨(R u21 Z1077 21),(R u63 (R u43 Z2394 43) 63),(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨(R u91 (R u84 Z1425 84) 91),(R u63 (R u51 Z2824 51) 63),(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u78 Z1536 78),(R (R (R u57 Z2929 57) u58 58) u59 59),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z475,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3525,Z475⟩,⟨(R u79 Z809 79),(R u100 Z2264 100),Z3791,(R u79 Z809 79)⟩,⟨(R u85 Z1159 85),Z2548,(R u85 Z1159 85),(R u85 Z1159 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u79 Z1587 79),(R (R Z3209 u122 122) u125 125),(R u1 Z103 1)⟩,⟨(R u91 Z541 91),(R u101 Z1986 101),Z3618,(R u91 Z541 91)⟩,⟨(R (R Z906 u17 17) u20 20),Z2341,Z3861,(R (R Z906 u17 17) u20 20)⟩,⟨(R u84 Z1219 84),(R (R u51 Z2618 51) u59 59),(R u84 Z1219 84),(R u84 Z1219 84)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z1657,Z3319,(R u100 (R u84 Z186 84) 100)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u100 Z2044 100),Z3696,(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨(R (R u84 Z1037 84) u116 116),(R u78 Z2370 78),Z3886,(R (R u84 Z1037 84) u116 116)⟩,⟨(R (R Z1312 u28 28) u58 58),Z2796,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨Z372,(R u100 Z1798 100),Z3432,Z372⟩,⟨(R u79 Z771 79),Z2117,Z3747,(R u79 Z771 79)⟩,⟨(R u21 Z1083 21),(R (R Z2429 u107 107) u127 127),(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨(R u21 Z1449 21),Z2863,(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u78 Z1543 78),(R u63 (R u57 Z3117 57) 63),(R u1 Z39 1)⟩,⟨(R u78 Z492 78),(R u37 Z1908 37),Z3566,(R u78 Z492 78)⟩,⟨(R u79 Z813 79),(R u37 Z2278 37),Z3823,(R u79 Z813 79)⟩,⟨Z1190,(R Z2562 u58 58),Z1190,Z1190⟩⟩,⟨⟨Z141,Z1608,(R (R u63 (R Z3234 u59 59) 63) u64 64),Z141⟩,⟨(R u91 (R u79 Z555 79) 91),Z2009,Z3635,(R u91 (R u79 Z555 79) 91)⟩,⟨(R u84 Z924 84),(R Z2351 u14 14),Z3874,(R u84 Z924 84)⟩,⟨Z1223,Z2765,Z1223,Z1223⟩⟩,⟨⟨(R u78 Z288 78),Z1732,Z3327,(R u78 Z288 78)⟩,⟨(R u78 Z650 78),(R u100 Z2049 100),Z3712,(R u78 Z650 78)⟩,⟨(R (R u84 Z1041 84) u116 116),(R u78 Z2374 78),(R (R Z4076 u60 60) u124 124),(R (R u84 Z1041 84) u116 116)⟩,⟨(R (R Z1336 u89 89) u122 122),Z2806,(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩⟩,⟨⟨Z403,(R (R u100 Z1865 100) u116 116),Z3439,Z403⟩,⟨(R u79 Z775 79),Z2156,Z3759,(R u79 Z775 79)⟩,⟨(R u85 Z1109 85),(R (R Z2458 u44 44) u64 64),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨Z1501,(R Z2884 u64 64),Z1501,Z1501⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1553,Z3178,(R u65 Z64 65)⟩,⟨Z500,(R u101 Z1941 101),Z3598,Z500⟩,⟨(R u78 Z818 78),(R u37 Z2287 37),Z3829,(R u78 Z818 78)⟩,⟨Z1197,(R (R (R Z2589 u113 113) u116 116) u122 122),Z1197,Z1197⟩⟩,⟨⟨(R u84 Z173 84),(R (R Z1629 u28 28) u64 64),Z3306,(R u84 Z173 84)⟩,⟨(R (R Z588 u28 28) u44 44),Z2025,Z3663,(R (R Z588 u28 28) u44 44)⟩,⟨(R (R (R Z957 u17 17) u20 20) u27 27),(R Z2355 u14 14),Z3878,(R (R (R Z957 u17 17) u20 20) u27 27)⟩,⟨(R u84 Z1227 84),Z2770,(R u84 Z1227 84),(R u84 Z1227 84)⟩⟩,⟨⟨Z333,(R u100 Z1750 100),Z3337,Z333⟩,⟨(R u78 Z718 78),(R u100 Z2054 100),Z3718,(R u78 Z718 78)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u63 Z2385 63),(R (R Z4162 u60 60) u124 124),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u91 Z1375 91),(R u63 Z2814 63),(R u91 Z1375 91),(R u91 Z1375 91)⟩⟩,⟨⟨(R u1 Z408 1),(R (R u100 Z1869 100) u116 116),Z3489,(R u1 Z408 1)⟩,⟨Z796,(R (R Z2168 u105 105) u122 122),Z3764,Z796⟩,⟨Z1129,Z2467,Z1129,Z1129⟩,⟨Z1513,(R Z2908 u116 116),Z1513,Z1513⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1530,(R u57 Z2926 57),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z462,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3519,Z462⟩,⟨(R u79 (R u78 Z806 78) 79),(R (R (R u43 Z2194 43) u44 44) u59 59),Z3786,(R u79 (R u78 Z806 78) 79)⟩,⟨(R u21 Z1142 21),Z2487,(R u21 Z1142 21),(R u21 Z1142 21)⟩⟩,⟨⟨Z88,(R u79 Z1582 79),(R (R Z3184 u58 58) u64 64),Z88⟩,⟨(R u43 Z521 43),(R u37 Z1969 37),Z3614,(R u43 Z521 43)⟩,⟨Z901,Z2332,Z3835,Z901⟩,⟨(R u84 Z1215 84),(R u51 Z2606 51),(R u84 Z1215 84),(R u84 Z1215 84)⟩⟩,⟨⟨(R u100 Z180 100),Z1653,(R (R Z3315 u124 124) u127 127),(R u100 Z180 100)⟩,⟨Z614,(R Z2034 u36 36),Z3689,Z614⟩,⟨(R u84 Z1026 84),Z2366,Z3883,(R u84 Z1026 84)⟩,⟨Z1296,Z2791,Z1296,Z1296⟩⟩,⟨⟨(R u79 Z346 79),(R u51 (R u43 Z1782 43) 51),Z3403,(R u79 Z346 79)⟩,⟨(R u79 Z759 79),(R u57 (R u43 Z2067 43) 57),Z3742,(R u79 Z759 79)⟩,⟨(R u21 Z1078 21),(R u63 (R u43 Z2399 43) 63),(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨(R u91 Z1426 91),(R (R (R Z2854 u115 115) u117 117) u127 127),(R u91 Z1426 91),(R u91 Z1426 91)⟩⟩⟩,⟨⟨⟨Z35,(R u78 Z1540 78),(R u63 (R u57 Z3106 57) 63),Z35⟩,⟨Z479,Z1905,Z3546,Z479⟩,⟨(R u79 Z810 79),(R u100 Z2267 100),Z3810,(R u79 Z810 79)⟩,⟨(R u85 Z1167 85),Z2551,(R u85 Z1167 85),(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z125 65),(R u91 (R u79 Z1591 79) 91),(R Z3210 u122 122),(R u65 Z125 65)⟩,⟨(R u91 (R u79 Z544 79) 91),(R u101 Z1995 101),Z3619,(R u91 (R u79 Z544 79) 91)⟩,⟨(R u84 Z920 84),Z2343,Z3866,(R u84 Z920 84)⟩,⟨(R u84 Z1220 84),(R u51 Z2648 51),(R u84 Z1220 84),(R u84 Z1220 84)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z1658,Z3321,(R u100 (R u84 Z187 84) 100)⟩,⟨(R u79 (R u78 Z645 78) 79),Z2045,Z3707,(R u79 (R u78 Z645 78) 79)⟩,⟨(R (R u84 Z1038 84) u116 116),(R u78 Z2371 78),(R (R Z3915 u60 60) u124 124),(R (R u84 Z1038 84) u116 116)⟩,⟨(R Z1313 u58 58),Z2797,(R Z1313 u58 58),(R Z1313 u58 58)⟩⟩,⟨⟨Z391,(R (R (R Z1817 u97 97) u107 107) u115 115),Z3433,Z391⟩,⟨(R u79 Z772 79),(R (R Z2140 u44 44) u58 58),Z3749,(R u79 Z772 79)⟩,⟨(R u85 Z1103 85),Z2435,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R u85 Z1475 85),(R Z2880 u64 64),(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1544,(R u63 (R u57 Z3118 57) 63),(R u1 Z45 1)⟩,⟨(R u78 Z496 78),(R u37 Z1910 37),Z3568,(R u78 Z496 78)⟩,⟨(R u78 Z815 78),(R u37 Z2281 37),Z3826,(R u78 Z815 78)⟩,⟨Z1191,(R Z2563 u58 58),Z1191,Z1191⟩⟩,⟨⟨Z146,Z1609,(R (R u63 (R Z3236 u59 59) 63) u64 64),Z146⟩,⟨Z565,Z2011,Z3637,Z565⟩,⟨(R u84 Z925 84),(R Z2352 u14 14),Z3875,(R u84 Z925 84)⟩,⟨Z1224,Z2766,Z1224,Z1224⟩⟩,⟨⟨(R u78 Z291 78),(R (R Z1734 u33 33) u36 36),Z3328,(R u78 Z291 78)⟩,⟨(R u79 Z656 79),(R u100 Z2050 100),Z3713,(R u79 Z656 79)⟩,⟨(R u21 Z1044 21),(R u78 Z2375 78),(R (R Z4121 u60 60) u124 124),(R u21 Z1044 21)⟩,⟨(R (R Z1337 u89 89) u122 122),(R u63 (R u51 Z2811 51) 63),(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩⟩,⟨⟨Z404,(R u100 Z1866 100),Z3443,Z404⟩,⟨Z777,(R (R Z2164 u105 105) u122 122),Z3760,Z777⟩,⟨(R u85 Z1110 85),(R (R Z2460 u44 44) u64 64),(R u85 Z1110 85),(R u85 Z1110 85)⟩,⟨Z1504,(R Z2885 u64 64),Z1504,Z1504⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u63 Z1557 63),(R (R Z3179 u58 58) u64 64),(R u65 Z66 65)⟩,⟨(R u78 Z502 78),Z1957,Z3602,(R u78 Z502 78)⟩,⟨(R u78 Z819 78),(R u101 Z2317 101),Z3830,(R u78 Z819 78)⟩,⟨Z1202,(R (R Z2590 u113 113) u116 116),Z1202,Z1202⟩⟩,⟨⟨(R u100 Z174 100),(R (R Z1631 u28 28) u64 64),Z3310,(R u100 Z174 100)⟩,⟨(R (R Z589 u28 28) u44 44),Z2026,Z3665,(R (R Z589 u28 28) u44 44)⟩,⟨(R u91 (R u84 Z967 84) 91),Z2356,Z3879,(R u91 (R u84 Z967 84) 91)⟩,⟨Z1228,Z2771,Z1228,Z1228⟩⟩,⟨⟨(R u79 Z334 79),(R u100 Z1752 100),Z3339,(R u79 Z334 79)⟩,⟨(R u78 Z719 78),(R u100 Z2055 100),Z3719,(R u78 Z719 78)⟩,⟨(R u85 Z1060 85),(R u43 Z2387 43),(R (R Z4165 u60 60) u124 124),(R u85 Z1060 85)⟩,⟨(R u91 (R Z1388 u89 89) 91),(R u63 Z2815 63),(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩⟩,⟨⟨Z429,(R (R u100 Z1870 100) u116 116),Z3491,Z429⟩,⟨Z797,(R Z2169 u122 122),Z3776,Z797⟩,⟨(R u21 Z1130 21),Z2473,(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨Z1515,(R Z2911 u116 116),Z1515,Z1515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u78 Z1532 78),(R u57 Z2927 57),(R u65 Z19 65)⟩,⟨Z469,(R u101 Z1889 101),Z3521,Z469⟩,⟨(R u79 (R u78 Z807 78) 79),(R (R (R u43 Z2195 43) u44 44) u59 59),Z3787,(R u79 (R u78 Z807 78) 79)⟩,⟨(R u21 Z1144 21),(R u57 (R u51 Z2490 51) 57),(R u21 Z1144 21),(R u21 Z1144 21)⟩⟩,⟨⟨(R u1 Z92 1),(R u91 Z1584 91),(R (R Z3205 u122 122) u125 125),(R u1 Z92 1)⟩,⟨(R (R Z533 u15 15) u27 27),(R u37 Z1970 37),Z3615,(R (R Z533 u15 15) u27 27)⟩,⟨Z902,Z2335,Z3837,Z902⟩,⟨Z1216,(R (R u51 Z2615 51) u59 59),Z1216,Z1216⟩⟩,⟨⟨(R u84 Z181 84),Z1655,Z3317,(R u84 Z181 84)⟩,⟨Z616,(R u100 Z2042 100),Z3690,Z616⟩,⟨(R u84 Z1029 84),Z2367,Z3884,(R u84 Z1029 84)⟩,⟨(R (R Z1310 u28 28) u58 58),Z2792,(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R Z349 u69 69),(R u43 Z1783 43),Z3410,(R Z349 u69 69)⟩,⟨(R u79 Z762 79),(R u57 (R u43 Z2076 43) 57),Z3743,(R u79 Z762 79)⟩,⟨(R u21 Z1080 21),(R u79 Z2412 79),(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R u91 (R u84 Z1428 84) 91),Z2859,(R u91 (R u84 Z1428 84) 91),(R u91 (R u84 Z1428 84) 91)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1541,(R u57 Z3111 57),(R u1 Z37 1)⟩,⟨(R u78 Z486 78),(R u37 Z1906 37),Z3563,(R u78 Z486 78)⟩,⟨(R u79 Z811 79),(R (R Z2272 u107 107) u124 124),Z3816,(R u79 Z811 79)⟩,⟨(R u85 Z1169 85),Z2557,(R u85 Z1169 85),(R u85 Z1169 85)⟩⟩,⟨⟨(R u65 Z126 65),(R u91 (R u79 Z1596 79) 91),(R (R u63 (R Z3232 u59 59) 63) u64 64),(R u65 Z126 65)⟩,⟨(R u91 Z546 91),(R u101 Z1997 101),Z3620,(R u91 Z546 91)⟩,⟨(R u84 Z922 84),Z2346,Z3868,(R u84 Z922 84)⟩,⟨(R u84 Z1221 84),Z2753,(R u84 Z1221 84),(R u84 Z1221 84)⟩⟩,⟨⟨(R u78 Z284 78),Z1712,Z3322,(R u78 Z284 78)⟩,⟨(R u79 (R u78 Z647 78) 79),Z2046,Z3708,(R u79 (R u78 Z647 78) 79)⟩,⟨(R (R u84 Z1039 84) u116 116),Z2372,(R (R Z3937 u60 60) u124 124),(R (R u84 Z1039 84) u116 116)⟩,⟨(R (R Z1314 u28 28) u58 58),(R Z2802 u117 117),(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨Z400,(R u100 Z1846 100),Z3434,Z400⟩,⟨(R u79 Z773 79),(R (R Z2141 u44 44) u58 58),Z3756,(R u79 Z773 79)⟩,⟨(R u85 Z1106 85),Z2450,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R (R Z1496 u89 89) u125 125),(R Z2881 u64 64),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u78 Z1545 78),Z3158,(R u65 Z62 65)⟩,⟨(R u78 Z497 78),(R u37 Z1913 37),Z3569,(R u78 Z497 78)⟩,⟨(R u78 Z816 78),(R u37 Z2284 37),Z3827,(R u78 Z816 78)⟩,⟨Z1192,(R Z2565 u58 58),Z1192,Z1192⟩⟩,⟨⟨Z152,Z1614,Z3304,Z152⟩,⟨Z566,Z2019,Z3641,Z566⟩,⟨Z928,(R Z2353 u14 14),Z3876,Z928⟩,⟨(R u84 Z1225 84),Z2767,(R u84 Z1225 84),(R u84 Z1225 84)⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z1735 u33 33) u36 36),Z3331,(R Z296 u69 69)⟩,⟨(R u78 Z709 78),Z2051,Z3715,(R u78 Z709 78)⟩,⟨(R u21 Z1046 21),Z2382,(R (R Z4138 u60 60) u124 124),(R u21 Z1046 21)⟩,⟨(R (R Z1338 u89 89) u122 122),(R u51 Z2812 51),(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩⟩,⟨⟨Z405,(R (R u100 Z1867 100) u116 116),Z3472,Z405⟩,⟨Z794,(R (R Z2166 u105 105) u122 122),Z3762,Z794⟩,⟨(R u85 Z1112 85),(R (R Z2461 u44 44) u64 64),(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨Z1507,Z2900,Z1507,Z1507⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u63 Z1562 63),(R (R Z3180 u58 58) u64 64),(R u65 Z69 65)⟩,⟨(R u78 Z503 78),(R u37 Z1959 37),Z3609,(R u78 Z503 78)⟩,⟨Z822,(R (R Z2325 u105 105) u125 125),Z3831,Z822⟩,⟨(R Z1205 u20 20),(R (R (R Z2591 u113 113) u116 116) u122 122),(R Z1205 u20 20),(R Z1205 u20 20)⟩⟩,⟨⟨(R u84 Z175 84),(R (R Z1632 u28 28) u64 64),(R (R Z3311 u124 124) u127 127),(R u84 Z175 84)⟩,⟨(R (R Z590 u28 28) u44 44),Z2027,Z3666,(R (R Z590 u28 28) u44 44)⟩,⟨(R u84 Z968 84),(R u78 Z2359 78),Z3880,(R u84 Z968 84)⟩,⟨(R u57 Z1242 57),(R Z2776 u53 53),(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨(R u79 Z335 79),(R u100 Z1753 100),Z3341,(R u79 Z335 79)⟩,⟨(R u78 Z720 78),(R u100 Z2056 100),Z3721,(R u78 Z720 78)⟩,⟨(R u85 Z1062 85),(R u63 (R u43 Z2388 43) 63),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨(R u91 (R u84 Z1422 84) 91),Z2816,(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩⟩,⟨⟨(R u65 Z434 65),(R u37 Z1873 37),Z3501,(R u65 Z434 65)⟩,⟨(R (R Z801 u14 14) u15 15),(R u43 Z2188 43),Z3778,(R (R Z801 u14 14) u15 15)⟩,⟨(R u21 Z1131 21),Z2475,(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨Z1518,(R u57 Z2923 57),Z1518,Z1518⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1533,(R u57 Z2928 57),(R u65 Z25 65)⟩,⟨Z473,(R u101 Z1891 101),Z3524,Z473⟩,⟨(R u79 Z808 79),(R u100 Z2260 100),Z3789,(R u79 Z808 79)⟩,⟨(R u85 Z1157 85),Z2541,(R u85 Z1157 85),(R u85 Z1157 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u91 (R u79 Z1585 79) 91),(R (R Z3207 u122 122) u125 125),(R u1 Z102 1)⟩,⟨(R u79 Z539 79),(R u37 Z1972 37),Z3616,(R u79 Z539 79)⟩,⟨Z903,Z2340,Z3854,Z903⟩,⟨Z1217,(R (R u51 Z2616 51) u59 59),Z1217,Z1217⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z1656,Z3318,(R u100 (R u84 Z183 84) 100)⟩,⟨Z617,(R u100 Z2043 100),Z3694,Z617⟩,⟨(R u84 Z1036 84),(R u78 Z2368 78),Z3885,(R u84 Z1036 84)⟩,⟨(R (R Z1311 u28 28) u58 58),Z2793,(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨Z371,(R u51 (R u43 Z1785 43) 51),Z3424,Z371⟩,⟨(R u79 Z768 79),(R u57 (R u43 Z2080 43) 57),Z3746,(R u79 Z768 79)⟩,⟨(R u21 Z1081 21),(R u79 Z2417 79),(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨(R u84 Z1437 84),Z2862,(R u84 Z1437 84),(R u84 Z1437 84)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u78 Z1542 78),(R u57 Z3112 57),(R u1 Z38 1)⟩,⟨(R u78 Z491 78),(R u37 Z1907 37),Z3564,(R u78 Z491 78)⟩,⟨(R u79 Z812 79),Z2276,Z3817,(R u79 Z812 79)⟩,⟨Z1182,Z2560,Z1182,Z1182⟩⟩,⟨⟨Z139,Z1606,(R (R u63 (R Z3233 u59 59) 63) u64 64),Z139⟩,⟨(R u91 (R u79 Z550 79) 91),(R u101 Z1999 101),Z3632,(R u91 (R u79 Z550 79) 91)⟩,⟨(R u84 Z923 84),Z2350,Z3873,(R u84 Z923 84)⟩,⟨Z1222,Z2764,Z1222,Z1222⟩⟩,⟨⟨(R u78 Z287 78),Z1729,Z3325,(R u78 Z287 78)⟩,⟨(R u79 (R u78 Z648 78) 79),(R u100 Z2048 100),Z3710,(R u79 (R u78 Z648 78) 79)⟩,⟨(R (R u84 Z1040 84) u116 116),(R u78 Z2373 78),(R (R Z4047 u60 60) u124 124),(R (R u84 Z1040 84) u116 116)⟩,⟨(R Z1335 u89 89),(R Z2803 u117 117),(R Z1335 u89 89),(R Z1335 u89 89)⟩⟩,⟨⟨Z401,(R u100 Z1859 100),Z3437,Z401⟩,⟨(R u79 Z774 79),(R Z2142 u58 58),Z3758,(R u79 Z774 79)⟩,⟨(R u85 Z1107 85),(R (R Z2456 u44 44) u64 64),(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨Z1500,(R Z2883 u64 64),Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u78 Z1546 78),Z3166,(R u65 Z63 65)⟩,⟨(R u78 Z498 78),(R u101 Z1934 101),Z3570,(R u78 Z498 78)⟩,⟨(R u78 Z817 78),(R u37 Z2285 37),Z3828,(R u78 Z817 78)⟩,⟨Z1196,(R (R (R Z2588 u113 113) u116 116) u122 122),Z1196,Z1196⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z1628 u28 28) u64 64),Z3305,(R (R Z164 u20 20) u36 36)⟩,⟨(R Z587 u44 44),Z2020,Z3661,(R Z587 u44 44)⟩,⟨Z936,(R Z2354 u14 14),Z3877,Z936⟩,⟨(R u84 Z1226 84),Z2768,(R u84 Z1226 84),(R u84 Z1226 84)⟩⟩,⟨⟨(R u79 Z331 79),(R u100 Z1749 100),Z3333,(R u79 Z331 79)⟩,⟨(R u78 Z717 78),Z2053,Z3716,(R u78 Z717 78)⟩,⟨(R u21 Z1050 21),(R u43 Z2383 43),(R (R Z4145 u60 60) u124 124),(R u21 Z1050 21)⟩,⟨(R u91 Z1372 91),(R u51 Z2813 51),(R u91 Z1372 91),(R u91 Z1372 91)⟩⟩,⟨⟨Z406,(R (R u100 Z1868 100) u116 116),Z3488,Z406⟩,⟨Z795,(R (R Z2167 u105 105) u122 122),Z3763,Z795⟩,⟨Z1128,Z2464,Z1128,Z1128⟩,⟨Z1511,(R Z2906 u116 116),Z1511,Z1511⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z1574 u15 15) u27 27),(R (R Z3181 u58 58) u64 64),(R u65 Z70 65)⟩,⟨Z512,(R u37 Z1960 37),Z3610,Z512⟩,⟨Z883,Z2329,Z3832,Z883⟩,⟨(R u84 Z1213 84),(R u51 Z2597 51),(R u84 Z1213 84),(R u84 Z1213 84)⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),Z1641,(R (R Z3312 u124 124) u127 127),(R u100 (R u84 Z177 84) 100)⟩,⟨(R (R Z591 u28 28) u44 44),Z2031,Z3668,(R (R Z591 u28 28) u44 44)⟩,⟨(R u91 (R u84 Z970 84) 91),(R u78 Z2362 78),Z3881,(R u91 (R u84 Z970 84) 91)⟩,⟨(R u57 Z1245 57),(R Z2777 u53 53),(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩,⟨⟨(R u79 Z343 79),(R u100 Z1754 100),Z3351,(R u79 Z343 79)⟩,⟨(R u78 Z721 78),Z2057,Z3722,(R u78 Z721 78)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u63 Z2390 63),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u91 Z1423 91),(R u63 (R u51 Z2823 51) 63),(R u91 Z1423 91),(R u91 Z1423 91)⟩⟩,⟨⟨(R (R Z455 u89 89) u105 105),(R u37 Z1875 37),Z3506,(R (R Z455 u89 89) u105 105)⟩,⟨(R u79 (R u78 Z804 78) 79),(R (R (R u43 Z2191 43) u44 44) u59 59),Z3780,(R u79 (R u78 Z804 78) 79)⟩,⟨(R u21 Z1133 21),Z2483,(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨(R Z1524 u14 14),(R u57 Z2924 57),(R Z1524 u14 14),(R Z1524 u14 14)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
