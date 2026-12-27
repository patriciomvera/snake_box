import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s2721147 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1925187) (lf 286725) (lf 286725)) (lf 12953460911) (lf 188022327492678) (lf 3178765)) (node (lf 113810124972175) (lf 139100906021021) (lf 53332690001951) (lf 3490135)) (node (lf 85837127663781805736230924) (lf 125908377247941) (lf 136904835670185) (lf 123154966773776)) (node (lf 125906229436549) (lf 7449747535) (lf 136905574121688) (lf 14362001443))) (node (node (node (lf 4630683653) (lf 136352864600136) (lf 4630683653) (lf 4630683653)) (lf 1466515) (lf 1117015867454570696) (lf 3309863)) (node (lf 10403094675) (lf 69823350956091) (lf 140202699612319) (lf 3424613)) (node (lf 10671579279) (lf 113812943986823) (lf 15906676909) (lf 15301640216)) (node (lf 128104984289445) (lf 53331750395977) (lf 1711436586065559612) (lf 15033761888))) (node (node (node (lf 1122439) (lf 15772336214) (lf 1122439) (lf 1122439)) (lf 1564839) (lf 51133398294557) (lf 3350935)) (node (lf 99516339626131) (lf 17114325167) (lf 59930430971973) (lf 3391859)) (node (lf 53330676293661) (lf 8560226109437932765320) (lf 1908945) (lf 117658213859356)) (node (lf 4094042157) (lf 8265082710607389065360) (lf 17114833121) (lf 12080431156))) (node (node (node (lf 110512261111941) (lf 139653278580836) (lf 110512261111941) (lf 110512261111941)) (lf 35738222026805) (lf 123709890928845) (lf 3260747)) (node (lf 1761415) (lf 1728707) (lf 13208337187768711561254) (lf 3506557)) (node (lf 303139) (lf 5436448837) (lf 1859763) (lf 116558836432926)) (node (lf 4228243495) (lf 12544200348022960848916) (lf 16711950529) (lf 136352327729216)))) (node (node (node (node (lf 1106053) (lf 16644595832) (lf 1106053) (lf 1106053)) (lf 12953460909) (lf 123709622509781) (lf 3227925)) (node (lf 44531361882121) (lf 106115557073053) (lf 69825364451415) (lf 3178845)) (node (lf 6936696433977169445004) (lf 8412670172895966150788) (lf 1007723) (lf 10469212184)) (node (lf 1368103) (lf 7449731087) (lf 8389615675) (lf 876579))) (node (node (node (lf 13221568645) (lf 123159530176596) (lf 13221568645) (lf 13221568645)) (lf 3557072917) (lf 8255168603) (lf 3309867)) (node (lf 1728659) (lf 69823216705567) (lf 53332690051153) (lf 3408231)) (node (lf 1318945) (lf 44535120453701) (lf 69826438291503) (lf 16643981336)) (node (lf 1044928033423917192) (lf 14027448521) (lf 16980484285) (lf 1925288))) (node (node (node (lf 1630343) (lf 125359358771296) (lf 1630343) (lf 1630343)) (lf 8120606745) (lf 68725987057741) (lf 3227973)) (node (lf 117108525670533) (lf 4362592317) (lf 13134568226422339960868) (lf 3408249)) (node (lf 53330676293649) (lf 647245) (lf 1007699) (lf 10469859356)) (node (lf 7315365933) (lf 5704933395) (lf 17114800321) (lf 138550545711156))) (node (node (node (lf 42333143965709) (lf 16912449638) (lf 42333143965709) (lf 42333143965709)) (lf 35738221977645) (lf 121510330736797) (lf 3178833)) (node (lf 32437673631771) (lf 55530505183301) (lf 66527500755017) (lf 3408255)) (node (lf 1351717) (lf 6241755205) (lf 16712114405) (lf 10604036126)) (node (lf 11879702695) (lf 121510599237829) (lf 3187075) (lf 13423370312)))) (node (node (node (node (lf 1597575) (lf 17047249022) (lf 1597575) (lf 1597575)) (lf 11879653521) (lf 136904298930391) (lf 3326235)) (node (lf 7674566190327676371080) (lf 139100905971869) (lf 52232641437727) (lf 3375457)) (node (lf 8117414157133615890572) (lf 56630687899719) (lf 2056427) (lf 12080021528)) (node (lf 11342766215) (lf 14966972615) (lf 16980598971) (lf 17046683683))) (node (node (node (lf 13221666949) (lf 15772319828) (lf 13221666949) (lf 13221666949)) (lf 134702322458773) (lf 14832853147) (lf 3277107)) (node (lf 15944596496389) (lf 106115691405471) (lf 1585320401457250336) (lf 3178861)) (node (lf 35736342749209) (lf 12101532530700077023240) (lf 17114718383) (lf 10469269532)) (node (lf 876591) (lf 14027448465) (lf 1720444884832075838) (lf 105565196386356))) (node (node (node (lf 13745036271621) (lf 136354475212896) (lf 13745036271621) (lf 13745036271621)) (lf 4094124083) (lf 51132995575837) (lf 3375433)) (node (lf 954848892909928580) (lf 869299194305052832) (lf 9003074085041039229124) (lf 3506553)) (node (lf 106113677910161) (lf 1695949) (lf 2056437) (lf 139648446742556)) (node (lf 12684992677) (lf 14698586323) (lf 2072825) (lf 109964048269376))) (node (node (node (lf 112710479126669) (lf 16912449643) (lf 112710479126669) (lf 112710479126669)) (lf 68723570810925) (lf 9298167940976811278492) (lf 3424597)) (node (lf 102815008792731) (lf 55531042021381) (lf 15638241481) (lf 9663873040)) (node (lf 99517413531813) (lf 14027432133) (lf 16980549845) (lf 139648580960286)) (node (lf 8781505959783715618958) (lf 8117540287063797563540) (lf 3293443) (lf 14362894422)))) (node (node (node (node (lf 872488965) (lf 125357748158536) (lf 872488965) (lf 872488965)) (lf 1482931) (lf 136903762026697) (lf 3227941)) (node (lf 1204243) (lf 9298023808194401632412) (lf 105785658223678075989245982) (lf 3514795)) (node (lf 10551960982613844549658) (lf 56630687883271) (lf 13429720636300764741676) (lf 13422362648)) (node (lf 92919941079177) (lf 1712209) (lf 2072701) (lf 1597608))) (node (node (node (lf 2617319431) (lf 123159664394326) (lf 2617319431) (lf 2617319431)) (lf 1098977826827436180) (lf 53332555817045) (lf 3178813)) (node (lf 46732801155093) (lf 106115691307167) (lf 6913040483) (lf 3309935)) (node (lf 53330676293663) (lf 119310502109321) (lf 1958065) (lf 10469531676)) (node (lf 1532077) (lf 14027432081) (lf 17114718399) (lf 116560312827956))) (node (node (node (lf 92918464454791) (lf 15301697636) (lf 92918464454791) (lf 92918464454791)) (lf 12819325083) (lf 105181121517887267174711324) (lf 3490121)) (node (lf 1761427) (lf 680003) (lf 9003074085041038983332) (lf 3375485)) (node (lf 123708011454621) (lf 1794255) (lf 2056419) (lf 105563719991326)) (node (lf 1433647) (lf 51132995510293) (lf 2072769) (lf 125357211287616))) (node (node (node (lf 43432789811215) (lf 138555109113976) (lf 43432789811215) (lf 43432789811215)) (lf 106115557187765) (lf 69825498701915) (lf 3359063)) (node (lf 1286173) (lf 125907840344261) (lf 128108474212521) (lf 105562780467216)) (node (lf 125906229469349) (lf 13758931085) (lf 16443416757) (lf 548899)) (node (lf 1369129474381430828) (lf 9003002018649834291348) (lf 3449251) (lf 15302418532))))) (node (node (node (node (node (lf 155655) (lf 1597547) (lf 155655) (lf 155655)) (lf 11879702673) (lf 188022797295686) (lf 3293455)) (node (lf 927837191354310790) (lf 106115557138605) (lf 69825498701903) (lf 3539287)) (node (lf 121506840682651) (lf 117111747289221) (lf 893035) (lf 15771762704)) (node (lf 810742502202318980) (lf 6375989319) (lf 2056315) (lf 15033172003))) (node (node (node (lf 9463472261) (lf 138551887888456) (lf 9463472261) (lf 9463472261)) (lf 1482805) (lf 1794139) (lf 3326247)) (node (lf 12013707411) (lf 35738356146207) (lf 122609976598687) (lf 3457381)) (node (lf 12819095707) (lf 118210990497927) (lf 139104127590573) (lf 835608)) (node (lf 792726454291169416) (lf 53331750395921) (lf 14020088513050138345532) (lf 15302197348))) (node (node (node (lf 11208302727) (lf 136353804124246) (lf 11208302727) (lf 11208302727)) (lf 12752142502) (lf 53332555767885) (lf 3522881)) (node (lf 117108525670547) (lf 17114325151) (lf 13134568226422340206660) (lf 3506547)) (node (lf 35736342700049) (lf 8560262138234951729288) (lf 1712305) (lf 123155772080156)) (node (lf 7315267629) (lf 1728595) (lf 17114833089) (lf 12080472116))) (node (node (node (lf 110512261177481) (lf 876646) (lf 110512261177481) (lf 110512261177481)) (lf 68723839311931) (lf 139103322218709) (lf 3293515)) (node (lf 117658348568710) (lf 1859779) (lf 1908841) (lf 3539325)) (node (lf 319523) (lf 6241787981) (lf 1728691) (lf 117658348077086)) (node (lf 7449468967) (lf 1531274456545656852) (lf 1843393) (lf 138551351017536)))) (node (node (node (node (lf 1204357) (lf 16912449603) (lf 1204357) (lf 1204357)) (lf 11879686289) (lf 119311441764553) (lf 3375385)) (node (lf 44533509398541) (lf 139101174472861) (lf 52232909938719) (lf 3277149)) (node (lf 8117288054694580748428) (lf 1630279) (lf 1941739) (lf 10603446296)) (node (lf 1324083581831888902) (lf 100949364644900102929432590) (lf 8523833435) (lf 1925155))) (node (node (node (lf 11074117765) (lf 125358553464916) (lf 11074117765) (lf 11074117765)) (lf 33538661720085) (lf 104576584825608357357961242) (lf 3326251)) (node (lf 1220629) (lf 69823216607263) (lf 1585320401457348688) (lf 3424615)) (node (lf 18144022470681) (lf 44535120437257) (lf 13503516619794991923246) (lf 16912449560)) (node (lf 1044931881915957384) (lf 114912858284177) (lf 9335178535360133824700) (lf 16644374648))) (node (node (node (lf 13356032135) (lf 15033221216) (lf 13356032135) (lf 13356032135)) (lf 8120705049) (lf 53332555702301) (lf 3342661)) (node (lf 117110136348821) (lf 35738356260897) (lf 130307497681061) (lf 3424633)) (node (lf 88521357631633) (lf 745551) (lf 811091) (lf 15771861020)) (node (lf 7315234829) (lf 6107619411) (lf 2089185) (lf 139650057355316))) (node (node (node (lf 9887797121270329483268) (lf 17046683750) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 68723839311925) (lf 139103053717661) (lf 3293521)) (node (lf 50029859676187) (lf 55531042054213) (lf 66527500738633) (lf 3441023)) (node (lf 55528894341157) (lf 7315497029) (lf 16712114389) (lf 10604077086)) (node (lf 12819243183) (lf 121510599237781) (lf 3227907) (lf 14227767363)))) (node (node (node (node (lf 1597587) (lf 116561655005256) (lf 1597587) (lf 1597587)) (lf 12953460881) (lf 136903762043081) (lf 3522845)) (node (lf 7674638256168252850316) (lf 139100905906333) (lf 69825364418591) (lf 3408225)) (node (lf 1302559) (lf 47833655336967) (lf 1941613) (lf 12885426200)) (node (lf 11745419399) (lf 16040714439) (lf 17114816731) (lf 12080971828))) (node (node (node (lf 13221798021) (lf 136353669906516) (lf 13221798021) (lf 13221798021)) (lf 846776247694688404) (lf 14967070931) (lf 3309875)) (node (lf 46731190542357) (lf 12953575599) (lf 1585320401323032608) (lf 3309933)) (node (lf 53328528793625) (lf 12101532530700077006856) (lf 16040714415) (lf 11275567132)) (node (lf 876603) (lf 14027432137) (lf 1720444884831944766) (lf 12080144436))) (node (node (node (lf 40133852209157) (lf 138553498501216) (lf 40133852209157) (lf 40133852209157)) (lf 12819341499) (lf 68725718556701) (lf 3408201)) (node (lf 954862087049461892) (lf 1597507) (lf 9003074085041039229092) (lf 3539321)) (node (lf 123708011454623) (lf 1679555) (lf 2007267) (lf 10603487262)) (node (lf 11611185293) (lf 14295916691) (lf 16980582625) (lf 116561118134336))) (node (node (node (lf 95118293049477) (lf 16913358972) (lf 95118293049477) (lf 95118293049477)) (lf 68723570810909) (lf 9298167940976408625308) (lf 3473749)) (node (lf 120407194837147) (lf 97926090784102505085681668) (lf 15638241449) (lf 85771570872336)) (node (lf 95119098552453) (lf 14832771277) (lf 16980549813) (lf 1376291)) (node (lf 1450033) (lf 9003002018649834406036) (lf 3326211) (lf 15033172035)))) (node (node (node (node (lf 4630585349) (lf 13422608456) (lf 4630585349) (lf 4630585349)) (lf 12550840499) (lf 136904298930377) (lf 3309861)) (node (lf 1812111379) (lf 9298010295745849426076) (lf 123710025195735) (lf 3539297)) (node (lf 10551960982613844549646) (lf 98530627489893313900199942) (lf 13429788191944845393964) (lf 14227767320)) (node (lf 128104447402149) (lf 53331750412361) (lf 68727732019293) (lf 13423149128))) (node (node (node (lf 4764803079) (lf 125358687682646) (lf 4764803079) (lf 4764803079)) (lf 1098981675319459988) (lf 68725987057755) (lf 3309885)) (node (lf 46731190509573) (lf 12819325087) (lf 128658163130562) (lf 3342703)) (node (lf 35736342732825) (lf 119311039013001) (lf 1941713) (lf 13087506460)) (node (lf 1925295) (lf 15101206729) (lf 1148555359906676926) (lf 117659824472116))) (node (node (node (lf 110512261111943) (lf 15772450916) (lf 110512261111943) (lf 110512261111943)) (lf 16845889723) (lf 123709890978005) (lf 3162443)) (node (lf 1302663) (lf 811075) (lf 61029942616135) (lf 3391869)) (node (lf 123708011454609) (lf 1794243) (lf 2056403) (lf 10603749406)) (node (lf 3288719399) (lf 1531274456545771588) (lf 16980385985) (lf 12885737536))) (node (node (node (lf 9961593105863934074886) (lf 139654620758136) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 106115557187741) (lf 53332690034719) (lf 3408215)) (node (lf 33537319477275) (lf 125908377215173) (lf 16712016073) (lf 9664225296)) (node (lf 125905424130181) (lf 1695823) (lf 2039929) (lf 1597475)) (node (lf 1369121227842879504) (lf 1761367) (lf 3547567) (lf 835651))))) (node (node (node (node (node (lf 286727) (lf 1925315) (lf 286727) (lf 286727)) (lf 106114751766697) (lf 14564384979) (lf 3326223)) (node (lf 1187857) (lf 106115557138589) (lf 53332689936415) (lf 3391835)) (node (lf 121508719763613) (lf 125908377182341) (lf 909419) (lf 136349106503696)) (node (lf 1026915284316102788) (lf 7449731143) (lf 8523849851) (lf 15301640227))) (node (node (node (lf 10000343173) (lf 139651399532616) (lf 10000343173) (lf 10000343173)) (lf 4094074931) (lf 6376104027) (lf 3162411)) (node (lf 14161191059) (lf 69823350956079) (lf 9371954918371161129118) (lf 3506533)) (node (lf 14966579355) (lf 963883583311200390) (lf 1957999) (lf 876568)) (node (lf 1044931881915957412) (lf 53331750363153) (lf 1711436585126035516) (lf 1376358))) (node (node (node (lf 13355786375) (lf 138552827412566) (lf 13355786375) (lf 13355786375)) (lf 4362510361) (lf 68725987057749) (lf 3547567)) (node (lf 117110136283283) (lf 9371810785588751483038) (lf 13134568226422340206628) (lf 3252619)) (node (lf 53328528744465) (lf 8560262142083443769480) (lf 1071986469257216176) (lf 125354795368476)) (node (lf 4094009381) (lf 5839167571) (lf 2089209) (lf 15772057652))) (node (node (node (lf 15944059559941) (lf 1925222) (lf 15944059559941) (lf 15944059559941)) (lf 68723570860085) (lf 123709890928797) (lf 3342667)) (node (lf 1261025489527668744) (lf 1613893) (lf 66527500755045) (lf 3359103)) (node (lf 417827) (lf 7315529805) (lf 1126034062429536434) (lf 123155906297886)) (node (lf 7449600047) (lf 121510599237843) (lf 1144052860462039232) (lf 139650862661696)))) (node (node (node (node (lf 1597573) (lf 16913031292) (lf 1597573) (lf 1597573)) (lf 106114751733905) (lf 136903762043093) (lf 3408153)) (node (lf 82209907429036952849072140) (lf 103915996946589) (lf 69825364451359) (lf 3211615)) (node (lf 8117414157133615939732) (lf 47834058006599) (lf 1958123) (lf 286744)) (node (lf 11745435815) (lf 14027448519) (lf 8523833403) (lf 16643981347))) (node (node (node (lf 13221601413) (lf 14227914836) (lf 13221601413) (lf 13221601413)) (lf 11363464594523139899412) (lf 14967087323) (lf 3211569)) (node (lf 46730922074131) (lf 11732417495893935505438) (lf 1585320401457348640) (lf 3457383)) (node (lf 18144022470673) (lf 12101532530700077023300) (lf 13503584176538449985582) (lf 17046683672)) (node (lf 1044931881915941000) (lf 15101206735) (lf 2089087) (lf 16912810108))) (node (node (node (lf 1122313) (lf 15033262176) (lf 1122313) (lf 1122313)) (lf 171531867422744) (lf 68725987057693) (lf 3162439)) (node (lf 117110136283269) (lf 4362592289) (lf 128108474179749) (lf 3449251)) (node (lf 106113677910173) (lf 745539) (lf 679987) (lf 136349911810076)) (node (lf 11879686309) (lf 5839151123) (lf 2089153) (lf 12885450816))) (node (node (node (lf 86321394720901) (lf 16643981419) (lf 86321394720901) (lf 86321394720901)) (lf 68723839311917) (lf 9298167940976811344076) (lf 3375445)) (node (lf 10404369013426501148690) (lf 55530236715013) (lf 1621361843598295112) (lf 3506559)) (node (lf 55528894275589) (lf 7315628109) (lf 16712114357) (lf 136350046027806)) (node (lf 16040452263) (lf 119311307415701) (lf 3252619) (lf 14228676692)))) (node (node (node (node (lf 106662426886276) (lf 117661166649416) (lf 106662426886276) (lf 106662426886276)) (lf 3959840787) (lf 123709622493385) (lf 3522847)) (node (lf 7674638256168252850312) (lf 9298023808194401697964) (lf 69825364353055) (lf 3440993)) (node (lf 34636831121435) (lf 56629748359175) (lf 68726792429645) (lf 548888)) (node (lf 95668787273862) (lf 13893165199) (lf 17114816699) (lf 12886278208))) (node (node (node (lf 1105927) (lf 138552693194836) (lf 1105927) (lf 1105927)) (lf 1098981675319574692) (lf 9224371956933029675162) (lf 3391797)) (node (lf 29138736029701) (lf 12953575583) (lf 15101305041) (lf 3211631)) (node (lf 35736342749201) (lf 114912455614601) (lf 1144045712696787118) (lf 98966515908636)) (node (lf 10994736881380318609442) (lf 15101206733) (lf 1720444884026638398) (lf 13087703092))) (node (node (node (lf 40133852274697) (lf 139653010145376) (lf 40133852274697) (lf 40133852274697)) (lf 12685107379) (lf 105180088500219139439820828) (lf 3424585)) (node (lf 1302675) (lf 565315) (lf 8707908163813707907236) (lf 3187075)) (node (lf 106113677893777) (lf 1794253) (lf 2007251) (lf 11275583518)) (node (lf 15906218149) (lf 8043744303020015894674) (lf 16980582593) (lf 117660629778496))) (node (node (node (lf 918828891648401540) (lf 17046683755) (lf 918828891648401540) (lf 918828891648401540)) (lf 68723570745373) (lf 1826911) (lf 3490133)) (node (lf 102814874558611) (lf 97926681079912863791333380) (lf 136904835899593) (lf 11275468816)) (node (lf 125905692598437) (lf 14832738501) (lf 16443547861) (lf 12080021539)) (node (lf 35737416622097) (lf 9002984002601856041108) (lf 3350935) (lf 15033983072)))) (node (node (node (node (lf 2483134469) (lf 13422649416) (lf 2483134469) (lf 2483134469)) (lf 12148170899) (lf 1008925627905638600) (lf 3326245)) (node (lf 3422724115) (lf 9298023808193998979228) (lf 123710025162959) (lf 3375461)) (node (lf 12819112095) (lf 98531217821735768159698950) (lf 16980484325) (lf 14362001432)) (node (lf 128104984289447) (lf 44535523123217) (lf 1711436586065690716) (lf 14228455508))) (node (node (node (lf 2617368583) (lf 14362132566) (lf 2617368583) (lf 2617368583)) (lf 1564851) (lf 53332555816989) (lf 3211583)) (node (lf 46732801187861) (lf 17114325179) (lf 1876069) (lf 3482023)) (node (lf 53328528777241) (lf 8560262142083443769540) (lf 1941681) (lf 109961632350236)) (node (lf 1925307) (lf 14027399313) (lf 17114833145) (lf 123157382692916))) (node (node (node (lf 92918464454789) (lf 136354743648356) (lf 92918464454789) (lf 92918464454789)) (lf 9224227824150620029082) (lf 139103053766869) (lf 3195211)) (node (lf 14429708423) (lf 1614019) (lf 13208364209916567371846) (lf 3416479)) (node (lf 1008894837821505680) (lf 1925339) (lf 2056371) (lf 13087522846)) (node (lf 4228259887) (lf 1531274456545771540) (lf 2040033) (lf 12885778496))) (node (node (node (lf 87420906365063) (lf 139654889193596) (lf 87420906365063) (lf 87420906365063)) (lf 103916399665309) (lf 53332690001999) (lf 3424599)) (node (lf 85837127537679366701088780) (lf 117111478853765) (lf 16712016041) (lf 13087408144)) (node (lf 99517413499013) (lf 5436465223) (lf 25233924200) (lf 13422362659)) (node (lf 106114751783081) (lf 1540282755446358086) (lf 3383707) (lf 1597542))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16643981379) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879686313) (lf 999917878962176198) (lf 3522833)) (node (lf 44531361898505) (lf 139101174472885) (lf 69825498701855) (lf 3440987)) (node (lf 121508719730829) (lf 8412634141899923931268) (lf 876643) (lf 138548129792016)) (node (lf 1026919682631049348) (lf 7449862223) (lf 8389615707) (lf 835619))) (node (node (node (lf 11074084997) (lf 117661971955796) (lf 11074084997) (lf 11074084997)) (lf 4094074901) (lf 6241869851) (lf 3195179)) (node (lf 1269907) (lf 69823350956063) (lf 1843297) (lf 3359079)) (node (lf 8191210140627843104910) (lf 1646665) (lf 69826438291535) (lf 1925144)) (node (lf 8560081976655523119240) (lf 12396576851988690042896) (lf 16980598973) (lf 1376363))) (node (node (node (lf 1368199) (lf 139652339056726) (lf 1368199) (lf 1368199)) (lf 8120705077) (lf 53332555767837) (lf 3178821)) (node (lf 99516339626117) (lf 1581121) (lf 13134550210374361710628) (lf 3375481)) (node (lf 53330676293657) (lf 8560262142083443753096) (lf 1007715) (lf 10469818396)) (node (lf 7315234853) (lf 6107603027) (lf 17114800353) (lf 136351522422836))) (node (node (node (lf 24740957921293) (lf 16643981414) (lf 24740957921293) (lf 24740957921293)) (lf 68723570860061) (lf 139103053717709) (lf 3490127)) (node (lf 17044376608787) (lf 46734412161093) (lf 57731273498697) (lf 3383707)) (node (lf 811043) (lf 5436448781) (lf 16980582645) (lf 125354929586206)) (node (lf 7449468943) (lf 119311307530389) (lf 3162371) (lf 13422362691)))) (node (node (node (node (lf 1204359) (lf 17046683715) (lf 1204359) (lf 1204359)) (lf 12953460905) (lf 123709622509769) (lf 3522841)) (node (lf 6493974569610265067656) (lf 139100905971885) (lf 69825364418639) (lf 3318163)) (node (lf 8117414157133615939724) (lf 56630151028807) (lf 1925347) (lf 1376280)) (node (lf 96218610196615) (lf 14966989007) (lf 17114833147) (lf 16912449571))) (node (node (node (lf 11074183301) (lf 14227955796) (lf 11074183301) (lf 11074183301)) (lf 103915996881045) (lf 16846135515) (lf 3326257)) (node (lf 46731190509587) (lf 12953575611) (lf 12986944728738600452128) (lf 3342697)) (node (lf 53328528793629) (lf 12101532526851584983048) (lf 17114718415) (lf 86871887822876)) (node (lf 483375) (lf 123709085573265) (lf 1720444884832075870) (lf 17047027838))) (node (node (node (lf 40133852209159) (lf 15772418144) (lf 40133852209159) (lf 40133852209159)) (lf 4228358203) (lf 68725718556749) (lf 3227975)) (node (lf 810733704834072708) (lf 11806208975238779502624) (lf 130307497435301) (lf 3473785)) (node (lf 123705863954589) (lf 12175328519692063703106) (lf 1666398938913718322) (lf 138548935098396)) (node (lf 12685025453) (lf 14430150867) (lf 17114603713) (lf 13087801408))) (node (node (node (lf 95118293082253) (lf 16644923512) (lf 95118293082253) (lf 95118293082253)) (lf 68723839311901) (lf 9298167940976811344028) (lf 3391829)) (node (lf 87421711769747) (lf 55531042086981) (lf 16712016101) (lf 3539327)) (node (lf 10773132750418740527108) (lf 7315496973) (lf 16980549861) (lf 138549069316126)) (node (lf 16040583343) (lf 9003002018649834406084) (lf 3260675) (lf 14362001475)))) (node (node (node (node (lf 1089541) (lf 123158724870216) (lf 1089541) (lf 1089541)) (lf 11289668610479358230546) (lf 136904298930389) (lf 3178789)) (node (lf 7674638256168252833928) (lf 9298023808194401697948) (lf 105785658228184424664121374) (lf 3490145)) (node (lf 34636696870927) (lf 56630687948871) (lf 68726792429613) (lf 1597464)) (node (lf 97318121824421) (lf 16040714383) (lf 9372081034554964132026) (lf 1376323))) (node (node (node (lf 1006706695) (lf 139652204838996) (lf 1006706695) (lf 1006706695)) (lf 1098981675319574676) (lf 1810525) (lf 3227961)) (node (lf 46730922074117) (lf 17114341567) (lf 8302034753247350751392) (lf 3285391)) (node (lf 53328528793617) (lf 128107668906181) (lf 1958121) (lf 105563585773596)) (node (lf 1433773) (lf 123709085556881) (lf 17114816703) (lf 109963242962996))) (node (node (node (lf 9740205138888510980100) (lf 15301656676) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 16845873339) (lf 105181121531399715726917660) (lf 3457353)) (node (lf 14429708435) (lf 581699) (lf 9003056068993060733092) (lf 3219847)) (node (lf 123705863938193) (lf 1695939) (lf 2007219) (lf 98966650126366)) (node (lf 8707709976289488437388) (lf 1744981) (lf 2072801) (lf 123158187999296))) (node (node (node (lf 25840603766799) (lf 17047576702) (lf 25840603766799) (lf 25840603766799)) (lf 95507501207548606221221916) (lf 53332690034775) (lf 3539285)) (node (lf 120409073901723) (lf 117111747322053) (lf 136904835899561) (lf 98965710602256)) (node (lf 99517145063557) (lf 15906480325) (lf 16443547829) (lf 12885426211)) (node (lf 35737416605713) (lf 9003002017000365523092) (lf 3416479) (lf 15301640259)))) (node (node (node (node (lf 2483200005) (lf 15772221512) (lf 2483200005) (lf 2483200005)) (lf 1532083) (lf 1117015867454570708) (lf 3260711)) (node (lf 1220755) (lf 1564735) (lf 122610245099679) (lf 3391845)) (node (lf 14966595743) (lf 118211393167559) (lf 15906676941) (lf 15033171992)) (node (lf 97318121808009) (lf 53331750412305) (lf 1711436586065690684) (lf 14362673238))) (node (node (node (lf 4765048839) (lf 14362173526) (lf 4765048839) (lf 4765048839)) (lf 1466535) (lf 68725718605909) (lf 3309887)) (node (lf 83418980840616371454885892) (lf 12819226783) (lf 59930162520133) (lf 3359091)) (node (lf 53328528777233) (lf 7969930299079227113608) (lf 15906513073) (lf 116558702215196)) (node (lf 128655344124076) (lf 15101206673) (lf 2089213) (lf 125356405981236))) (node (node (node (lf 110510650499205) (lf 138553766936676) (lf 110510650499205) (lf 110510650499205)) (lf 1548349) (lf 121510733455517) (lf 3244363)) (node (lf 1761439) (lf 1630403) (lf 13208364209916567371814) (lf 3441021)) (node (lf 1008911880453079184) (lf 1053962173398220994) (lf 1859795) (lf 109961766567966)) (node (lf 3288719375) (lf 1531270608053633044) (lf 2040001) (lf 15772155968))) (node (node (lf 96217938927759) (lf 139100906021045) (lf 69825498701911) (lf 3473751)) (node (lf 85837127663781805736280084) (lf 125907571875973) (lf 15638012073) (lf 117657408552976)) (node (lf 125906229502117) (lf 6376005711) (lf 16712016089) (lf 14227767331)) (node (lf 11879702697) (lf 188022797295698) (lf 3178761) (lf 876611))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xff243fc31107f9 0x8ea440c31708fa 0xa34119c2330aae 0x8ca0bec0c702fa) (w 0x16ca11dc0c702ee 0xf141ff48838b0a 0x7440e98108910b 0x16742a483da910f)) (q (w 0x222e2a485b29113 0x1d2446c6dd0d3d 0x1204201407586f2 0x22463738678911f) (w 0x1a4c449c6dd0db5 0x225e256859d112b 0x136244cc5150892 0xffa26ac4d50aa6))) (q (q (w 0x15541f844d98a9a 0xf141ee43f187f2 0x153637386e487f3 0x16842d9889b8db2) (w 0xfd244ec5850926 0x187a44fc0cd05fa 0x15cc43c461f8d6e 0x54c3b748a18ada)) (q (w 0x6fa451c8530fc6 0x1372158c2b10572 0x10643dc42b98972 0x1f4a452c7c70f6e) (w 0x229e3f087d10832 0x1ca438c84190e35 0x1b9437386c69153 0x19e4373866c9157)))) (q (q (q (w 0x17f435f854e915b 0x22be36b865c8d7f 0x1b94458c6e70d21 0xff245ac4b11167) (w 0x1af433f48b78a96 0x152c26348b98d5a 0x22f636e866e9177 0x22c433c48bf8d26)) (q (w 0x17dc34984b29163 0x22c41fe48c18cde 0x17f437285b49187 0x1a6434b46e58d22) (w 0x23162c285ae8d2f 0x16ba338c6cd0ce1 0x22d42d948c78a92 0x232e2c285b09193))) (q (q (w 0x5c40bc885b037d 0x233e2c8825c919b 0x6fa468c4e51091 0x8140df48d382e2) (w 0xbde17b83f091ab 0x161446bc5d10fc5 0x159c3e448d98b66 0x14042c048db8ada)) (q (w 0x18a4347866291bb 0x6fa46fc1b5069e 0x8da298c50d0a62 0x238e06288e1843a) (w 0x18aa472c1710465 0xfca315c1b50bea 0x86411b48e7879e 0xd0c1b8834491d3))))) (q (q (q (q (w 0x23b60e681be91d7 0x5231ac6dd0c69 0x1af433948099012 0x23be26383df0d46) (w 0x6fa478c291046d 0x23041f142bd857a 0x19d634c86749183 0x1b2a479c4450e55)) (q (w 0x22f436448f58d9a 0x1a9e37386a691ef 0x6d247cc58b0b65 0x73c0df46298c52) (w 0x23f647b857c91f7 0x6b247fc2070359 0x52102c20502e2 0x15cc478475d8eba))) (q (q (w 0x83c0d548f18432 0x1b3436f490189fe 0x241622685a09207 0x167a17bc46905ed) (w 0xbec26b489b9136 0x15ac20c8580920f 0x242e09c870a9213 0x14ac1a788af0d69)) (q (w 0x243e366867c921b 0x1b3432a49118dd6 0xcc4489c6950cab 0x17aa48bc4b1122b) (w 0xa3c0df49198d8a 0x246432f491b84fe 0x167a48cc34f000e 0x1b6c2d0491d8a26)))) (q (q (q (w 0x22542d0491f8bee 0x8e2491c4b31243 0x1b1432f48d391a6 0x249e10c8238924b) (w 0x6b2494c47f07f9 0xa4c0df492b80ba 0x22cc2d942818502 0xa9c24388c8925b)) (q (w 0x17ce2fa85f29193 0xd3c30086d50cb5 0xf6c2a584c28beb 0x18062fb866f0d3e) (w 0x1a0234fc8910db1 0x30447046818d32 0x24be06088f091c3 0x220a498c0c711e1))) (q (q (w 0x1bac25685a10596 0x17f42fc86910db2 0xf141fe86790cfa 0x1672165c4450b0a) (w 0x16142d045f98b0a 0x230e46184ac8cfb 0x24ce3ec82eb0fa1 0x12b2490c9210959)) (q (w 0x16540df49359162 0x24e620c879a926f 0x183a32cc6990cb1 0xbac1ed45fb8bf6) (w 0x24ee05987348c1f 0x1b7a49ec3990965 0x15241ee493f8ce2 0x17ac00349418b42)))))) (q (q (q (q (q (w 0x15a426845eb8bda 0x250e12f85a08bdb 0x25163db82eb0f7d 0x16724a3c5130a89) (w 0xe642a2494986d6 0x253610c82349297 0x25324a7c5df0f29 0x244c259417f82fe)) (q (w 0x254e49f83dc92a3 0x1b641ee85490b39 0x197c1a749558cda 0x255e13c81be8cbf) (w 0x6fa4acc28511d1 0x1cdc4adc28d04fa 0x95c469495d8fbe 0x1682469c5110aba))) (q (q (w 0x1b6c1ed895f8a92 0xcb236dc5f70cde 0x21f2489c4b31226 0x23024b0c5c50ba2) (w 0x22343294963888e 0x259e017823692cb 0x195a4b4c1d1046d 0x2e449d46578d7a)) (q (w 0x17dc33783e29277 0x148e29184d28bef 0x19be0a3813d0e6d 0xf6a4b5c8bd0c19) (w 0x179c003496d8886 0xad416845e78bd2 0x25be05485648bd3 0x12b24b8c4470959)))) (q (q (q (w 0x11fc1654973827a 0x24de28889368597 0xb424bac96b07b9 0x19e4200497782a2) (w 0xf742fec66d0bfa 0x11fc49a892892f3 0x25ee18284d69253 0x12c24bec2c30b75)) (q (w 0xfc24bfc4031162 0x11fc3d74981860a 0x8842b249838f3e 0x10342c0498587a6) (w 0x9cc0978920930f 0x262e2b485809313 0x12641a788af0d19 0x22be2b685808933))) (q (q (w 0xa624abc28312ad 0x2a41ea498d83a2 0xa5c0dc829c931f 0xa76373869c852f) (w 0x1b9e24982a70b65 0x261a4c8c93f0b41 0x263c2b249878ad6 0x14441ae850f100a)) (q (w 0xc442498402931f 0x10042a584dc9327 0x2cc22983f8932b 0x266604f80d0932f) (w 0x237a4cdc45307b9 0x392074c0e901d6 0x6e4162496b92d6 0x24071499d836e))))) (q (q (q (q (w 0x155c121499f8016 0x268e48186a09343 0x259c4a649a58b3e 0x20224d3c21912cf) (w 0x22b41ee49a981b2 0x21cc4ab48ad910a 0xa240df49ab850e 0x17ec072427b84f6)) (q (w 0x25d64ba80e48513 0x16824d6c93307bd 0x16144a9c45312a6 0x8d24d8c0b3135f) (w 0x6e60dc821b030a 0x26ce293852911bd 0x25e24dac18909bd 0x168a4bcc3c50622))) (q (q (w 0x1a824dbc3e1127e 0x3ac07f46a18d9a 0x1ab635e86ac9373 0x220a03bc07701d1) (w 0x124c3b749bb853e 0x1a8a4dec84510fa 0x94c4c646a38d7a 0x7c235ec239046e)) (q (w 0x240c36541f180fe 0x240e2be85a10d97 0x2244363498d8b0a 0xc442be8403137f) (w 0x22ae455857c9383 0x26fe2be89bf07fd 0x3c412e49c3878a 0x2716172833e81e3)))) (q (q (q (w 0x90a4e3c9111109 0x22ac44149c9856e 0x9401382329397 0x15f447b83dc939b) (w 0x273e24989ca91ef 0x1004263829d0cf1 0xa7625c831105d6 0x167233cc1eb11d9)) (q (w 0x158411a48ed927e 0x158411c49d18aa6 0x17cc00349d38aa6 0x40403380e88be7) (w 0x15f2033c12d01fe 0xa9c44e46cb8d96 0xaf616082bc93ab 0x275e2bb81810471))) (q (q (w 0x137a0f6c1ed0485 0x23f44cd49d98972 0x8e24eec3c513b7 0x1b242be496992d2) (w 0x27164e2882093bf 0x2786137845313a9 0xb3c321c6450c85 0xefc04b49e38dde)) (q (w 0x279e25c84e093cb 0x24441ff49e98622 0x1614488c4930dce 0x27b617d818493d7) (w 0xf8a4f7c23907ea 0xf144d8496b92d6 0x27c602382429363 0xfca355c6cd0d55))))))) (q (q (q (q (q (q (w 0xf14456446388c6 0x22b618888668d9b 0x278c37349f387fa 0x18524fac2a70b0a) (w 0x226c44146158c8a 0x27de2c286e69137 0x27e6434826f0e8d 0xbd41a789250c91)) (q (w 0x208c175885e8c93 0x27ee2498882924b 0x165a03ac02d00e9 0x143429a45978a22) (w 0xc9616f83248a6b 0xf5225dc2e30975 0xb7418443d585c2 0xc1e16e83068613))) (q (q (w 0x249a4fec56d1299 0x140c28d49278ada 0x146628185188a37 0x85a0c5c1630315) (w 0xb5417a421782ca 0xc6e16b831a85eb 0x5ba18ec2d70639 0x1414296416f82c2)) (q (w 0xbce16a82f28a5b 0x241a295c5050a55 0x15bc29149078aea 0x15be2ba897a8a47) (w 0x234a4bdc4e713d1 0x11344c448d38aa2 0x26ce28289b29313 0x1a2f8c5f1000d)))) (q (q (q (w 0x18940da40078bde 0x6d631381b48bdf 0x85a312c631042d 0x196c1a742178c66) (w 0x18c632e834e8c4f 0xd3a319c661069d 0x19941a7465b8cc6 0xe2e333838a869f)) (q (w 0x10aa32ec6850855 0x1b042a7442b8d0e 0x153e361854e8cc3 0x198232ec6dd0cb9) (w 0x1a641c546618dba 0x184e32286128717 0x1932303c6450c0d 0x1b542f746458daa))) (q (q (w 0x189e36a86268bdf 0x18c20dac6d70369 0x1b1430446318dae 0x186636286188c13) (w 0x193a31bc6c50c6d 0x1adc003464d8d8a 0x18ce35b8632800f 0x19aa301c68f0c05)) (q (w 0x1a3c2f8464f8d1e 0x196e347865a8be3 0x1872302c6410c09 0x1904308461d8c82) (w 0x188e32086228c23 0x52317c6410c5d 0xd5c00a4641900a 0xb86170801486af))))) (q (q (q (q (w 0x5216ec2dd0029 0x200c00a46638ef6 0xb4e16980148ccb 0x5216fc2df0029) (w 0xd4c00a42e385c6 0xd6e1ad801486a7 0x52333c7990029 0x1fa400a466b8ff2)) (q (w 0x1a1e3f680148d0b 0x52347c7cf0029 0x204400a4699901a 0x1b063f880148d6f) (w 0x52361c7fd0029 0x1fd400a46c58e2e 0x1b5e3da80148dab 0x5236ec6fd0029))) (q (q (w 0x4c1af40158e76 0x36006835e8027 0x269a008c01106bd 0x4e4464435f8ada) (w 0x1c5e27489c08dfb 0xd1a14ec4e70539 0x1cee1dd84f105f6 0x3400880131011)) (q (w 0x1af4121477b90de 0x25a414c82368f33 0xd123dac55d0b2a 0x237a1a2c3bb09fe) (w 0x131c28181c306d6 0xc443e047cf898a 0xbac41247e98f6e 0x5dc11c47ed90c2)))) (q (q (q (w 0x15cc3fac2190fe3 0x13ac272881a8ff3 0x1ed62a887b48ffb 0x200e135826f0e69) (w 0x1e408c80770235 0xb941fb40778236 0x86c0178234900b 0xf1c48c41b98372)) (q (w 0x2cc1f1480d8792 0x111c05988c09023 0x24664a883329193 0x152c1198169098d) (w 0x22341f183db0156 0x6e411b4951917a 0xa7c16841b98436 0x23e623c88f8934f))) (q (q (w 0x12b24e0c0c10d0d 0x22cc25649e988f6 0x10e423c88f913ff 0x280e06f876c9403) (w 0x27a2502c4790959 0x222c1ee49e98872 0x1a4c34888bd0a9a 0x12fc35f4a07895a)) (q (w 0x282e04080929413 0x1cda502c43d1409 0xb4a506c6f90296 0x1a3a507c0c5019a) (w 0x284600680110026 0x284e036805f012d 0x17c00683ab012d 0xaa42d9405f80da)))))) (q (q (q (q (q (w 0x59c26287848757 0x37c3ac4a1582c2 0x286607086b6942f 0x286e37786150231) (w 0x21c250ec4450965 0x287e28185090b3e 0xfca510c63904ed 0x1682511c0cb0816)) (q (w 0x289613385898b12 0x26a244fc579113d 0xb541ed49a981c2 0x1ac428d4a2785b2) (w 0x19a228dc5030c4e 0x192a334c3a70c4e 0xb5401082f30be6 0x7c615f81f08c97))) (q (q (w 0x28a607080d90d31 0x1802128c2510cc1 0x1622300c51505de 0x1a8c367458984c6) (w 0x28ae1c384dc8d9f 0x28b614382850e9d 0x28be2b9828711d1 0x2532518c4b90985)) (q (w 0x16ba519c573050e 0x1f9251ac5090a0a 0x192a51bc5bf0bb2 0x173443e464b87b2) (w 0x46a51bca370fc6 0x20d20eec1dd03be 0xf3c1fb41df8af2 0x28ee1de83409473)))) (q (q (q (w 0x120c25883810b5d 0x145c0e0859e947b 0x15e41e78a228383 0x28fe01982dc9447) (w 0x272a520c3a50665 0x15cc0ef4a43890e 0x2916066869883bf 0xfda523c6590da1)) (q (w 0x2842524c3cf0196 0x284c1844a118fbe 0x292e00982de9427 0x29361b083651111) (w 0x293e32d86b30a31 0x19f2528c6bb0a55 0x15642dd4a5384be 0x3144b489ee94ab))) (q (q (w 0x27be44f8579043a 0xf6a48ac9150965 0xbb41974a57878e 0xa1406588e894b3) (w 0x268c2614a5b8af2 0x297628a83610b3a 0x297e1d483b30ef5 0xfcc1fa8375060d)) (q (w 0x2e00580c514c3 0x298e1ed84c10b39 0x21f24ffc9ff1105 0x2482532c76f090e) (w 0x29a62438a678b0a 0x29ae24184790cb5 0x29b624184790cbd 0x29be22380b3140d))))) (q (q (q (q (w 0x29c61e7840d07e5 0x12b2539c4450959 0x8040df4a75889a 0x97c36d4a778412) (w 0x33400a4a7992a2 0xa141194a7b8196 0xc7c1918a4a94fb 0x29fe10180929497)) (q (w 0xd0a540c3cf113d 0x29ea475c8eb0612 0x143c25d4a7b818a 0x2a0e06283f48977) (w 0x12b4542c8bf07b9 0x2a262a685b0950f 0x2762545c6970959 0x22cc2d74a8d8a4a))) (q (q (w 0x256c11b4a8f895a 0x22cc4414a918196 0x290602a8a409527 0x130a54ac0b31335) (w 0xc6a54bc2e90a2a 0xbbc4444a99807e 0x222644988bd0a2a 0x137254dc4c1112d)) (q (w 0x14b254ec38106fa 0x12142584a9f8d6a 0x2a8e0c682429543 0x6b20b7c1c702dd) (w 0x2dc1f14aa582ee 0x149426f4aa785e2 0x16842c185470b76 0x240e2a489029553)))) (q (q (q (w 0x2aae34a88f50af9 0x9ac2cf4aad895a 0x16dc12d8596955f 0x16de05483d484b7) (w 0x11be239835508dd 0x12c2239c6970da1 0x25c2558c145074a 0xe441924ab38282)) (q (w 0x2ad62b583f48723 0x90a47bc3c511ed 0x13a42be4ab7832a 0xbac53c89de9573) (w 0x151c2a589b693bf 0x1a9433a83e0936f 0x26dc2d184c30a92 0x26de175832e8b47))) (q (q (w 0x1a4453cc89107fd 0x2af618884029577 0x16144c44abf9122 0x225644a84ae9313) (w 0x12b2560c54907fd 0xe944bf4abb9576 0x262624389889587 0x220c2c2891f0dd1)) (q (w 0x160248fc44d04e6 0x17143d74ac589de 0x25fa563c9210b0a 0xc442004ac98622) (w 0x25c655589709597 0x612566caab0965 0x2aea266c033099a 0x27b2567c9210a92)))))))) (q (q (q (q (q (q (q (w 0x274c26b49ed85fa 0x14641a4852a95a3 0x2b4e363857c8693 0x277a56ac4371559) (w 0x7a404749df89d6 0x27b455a408f80fe 0xffc3cd83c30832 0x25a420187a50622)) (q (w 0x1e7439980cb124e 0x51c2568445089a 0x9143c9856d0432 0x19ec387824b0f56) (w 0x28fc1fb4ab58d26 0x1d541e180d501b6 0x1ebc2c286e707fe 0x29c455a879e95af))) (q (q (w 0x10dc22687330196 0x1a4c539879d095a 0x9143c9856d028e 0x2ad6387824b0f56) (w 0x1e8a0f6c1ef03d9 0xa844d981810a2e 0x16bc44187a50cce 0x1a043aa86ed01aa)) (q (w 0x1e5c3b983ff13d6 0x80c2a241ef8b0a 0x13343cd8ab10dea 0x249c1f983f70832) (w 0x36c3aa42038ada 0x80c1e189eb03de 0x1ebc2c2859f0a26 0x112421d8ab51126)))) (q (q (q (w 0x8dc12f8969124e 0x8643d48a9103da 0x29c43cf84b10732 0x10dc22687330196) (w 0x1eac12287930ada 0x7be38781470496 0x49408f802b0215 0xf4c2dd80e30cce)) (q (w 0x17140f7411f8ab6 0x496387824b0f56 0x47c188893907e5 0xb0412181930f4a) (w 0x32c538879f124e 0x15b43d48a9103da 0x1eac12287930432 0x100c56b870f0496))) (q (q (w 0x49434888910a9a 0x32c4938a710f3e 0x15b421b844d0e66 0x92c3d582450f26) (w 0x294c11b411f8e1e 0x92c3d5856d0432 0x1ebc38782450f26 0x1ccc137867c824b)) (q (w 0x1e4c3d781250196 0x1eac2e2870f048a 0x2ad4449870f0496 0x25a415e411f823e) (w 0x27ec1ee87af0156 0x90c3aa83c5053e 0x38402380db0f3e 0x1e4c2b682190f52))))) (q (q (q (q (w 0x22f412587ab048a 0x1a442a68445156a 0x51c08f879d14e6 0x97c56341258e1e) (w 0x1e4c2b68219046e 0x111412587ab048a 0x1c3c0a3811f0f3a 0x15244a1835e8327)) (q (w 0x2ac04f83dd0cce 0x1eac12287930326 0x2ad444988bd0496 0x47c3ce84450e1e) (w 0x17443d6411f824a 0x1c3c12587ab023e 0x49610c89f0823f 0x1bf4348854914f1))) (q (q (w 0xbac40841938962 0x92452d879283df 0x11c0ca42038e1e 0x13360998aac832b) (w 0x1e7e08f85cd0f29 0x11343ce82030e65 0x24b42564203888a 0x47c2ec87948f4b)) (q (w 0x1bb40998a8a9023 0xa7c15a88830eaa 0xb4410986f4925b 0x12b449cc129028a) (w 0x80c49686ed0d2e 0x1e7c3d788110f5a 0x27c6387811f0f2a 0x1eb4101892d1271)))) (q (q (q (w 0x1e7c3d787ab1022 0x24e6387811f0f2a 0xe7c28c84e50a55 0x15e43ce43a38746) (w 0x12f426081b91192 0x45c07e41b98e1e 0xdbc474808d0156 0x6e43d185190aee)) (q (w 0x84c53b86f50746 0x1c3c12487930f52 0x13a41a4408d83ca 0x5741de879b09d6) (w 0x7e404682d10a8a 0x9dc271811301f2 0x18e4358857d055a 0x23d4316863d0d6a))) (q (q (w 0x6d42f786130c0e 0x724127869b0d2a 0x225c49084ad0a26 0x16bc0f285251272) (w 0x80c49689f11106 0x1dcc40887ad0b0a 0x47c3ca84a70f4e 0x1eac3cf87af0492)) (q (w 0x4f4490408d8e1e 0x1eb439985850406 0x23412f8287050a 0x1c3c3d582490f26) (w 0x1e7c3d7811f0f2a 0x3f60e3851a811b 0x45e20188b909b9 0x236046811f129d)))))) (q (q (q (q (q (w 0x47e27a84130b01 0x1e5412585c50f55 0x24f41a041b98e1e 0x49410c8ab6838f) (w 0x80e17588ee83f3 0x260c24380df0ea9 0x2340dc83498f5e 0x2342e683488373)) (q (w 0x1024473408d8372 0x224435389948373 0x253415786788747 0x146e024840689eb) (w 0x181e04685e30f41 0x17f61e285fd07bd 0x2ac49381690539 0xc441e282eb0bfa))) (q (q (w 0x18b606389d68bfb 0x1e5412585dd0f55 0x1c3c04687a10c0e 0x181e17583e2811b) (w 0x11dc31cc3cb1575 0x13943fd46f58876 0x22f4364857d0f3f 0x11142f187f28f47)) (q (w 0x1fcc3d183da8fe7 0x1fdc40582d505b2 0x6940c689568f47 0x138c1078179129a) (w 0x22f4364857d011a 0x1fcc3d183db0aee 0xb5416c88011016 0x1e8e2ec82490f66)))) (q (q (q (w 0x15ac1f7803107e5 0x6ac10686fa8fe7 0x28fa37dc04d00aa 0xfdc1198237043a) (w 0x2cc22383e29023 0x239e23f8ab29193 0x24b606482fd07e1 0xcba49cc1790465)) (q (w 0x1b3c263493d948e 0x253e0ea81828d9f 0xfd2367c6cf0af9 0x15c4231498385f6) (w 0x265609c84ac88c7 0x8da4f8c1330959 0x14044844a478ada 0x260e2ba898294a7))) (q (q (w 0x24e2538c3a9068d 0x13942be4a79850a 0x2ace1e983f29517 0xb5416b893d0af9) (w 0x2ad645a85b4927b 0x1c61dc8071012d 0xea427882fb0679 0x120425643b9863e)) (q (w 0x111447e83da956f 0x2b5e275857c958f 0x134256cc4e90ff5 0x253c2684adb8abe) (w 0x253e2aa855f09ae 0x14b256ec3bb068d 0xd542524adf83c6 0x8642bb823886ab))))) (q (q (q (q (w 0x2b8620087ee894b 0x6243fd84e909c1 0x1292571c2db05ae 0x3d412e4ae582f2) (w 0x2ba6125871495cf 0x15f21f6c3ed09ad 0x13a449e4ad995b2 0x2b8c27987fb0df6)) (q (w 0x1e5c56c86c70d4e 0x1bee57487cd0e2a 0x283c0c8805b0351 0x9243d98ae502f2) (w 0x1f9c3cb871509f2 0xa1439c46fb8df6 0x1bec3d187ea8f2f 0x1bee57487cd0e2a))) (q (q (w 0x1b3a3d1c7a30e29 0x2b82367c2db05aa 0x224411c8a0f01c2 0x15f436786c702d2) (w 0xb5c10c85790f3e 0x1e8c3f587f705b2 0x1b3c12487b28d9f 0x1c5457487cd0df6)) (q (w 0x1bee03081a88d9f 0x1e7e0bc821b0469 0x16023d1c1fd11a9 0x11419245678ace) (w 0x1fde19e83470726 0xdb61b68425069d 0x10962228585112d 0x62a3fdc2910e6d)))) (q (q (q (w 0x235626e84e103c6 0x24f62228585151d 0x1b6a485c1471215 0x4c3624a0f888a) (w 0x2b66393800d0022 0x8e01580230345 0xae01780250345 0x24162c282731209)) (q (w 0x2b861d281370961 0x153c571c6811109 0x59c0b283c508fe 0x2ba62228aba8a9f) (w 0xf1414e4aeb878a 0x25ec45c8402853b 0x13ec4844aed8622 0x1dfc576877d15df))) (q (q (w 0x17743c1847f0a9e 0x15122a7c1630b0a 0x24821b8c30706e2 0x1cc2578c44d04de) (w 0x153c3c34af39522 0x1cc40658ae50f0a 0x12b4539844d0efe 0x153e046814708fe)) (q (w 0x90c226818d15e5 0x1dfc14f82c90cfa 0x22442a688851106 0x153c34986911126) (w 0x11fc2b682190f16 0x2bb43c3454f811a 0x140424987850efa 0x3840d5878109ee))))))) (q (q (q (q (q (q (w 0x1dca579c1630082 0xaf4146823502e2 0x1e041e289eb0f22 0x36c09280e10ea6) (w 0x32c063877f0cc6 0x1e3c2b682190f16 0x1e4257ac09f0ba2 0x5c40d082bd15e6)) (q (w 0x1d4c02381250f16 0x7ac47d41a181b6 0x6844fe81a304a6 0x15b43c58581011a) (w 0x1d4e09280470082 0x5c44fe81cf0345 0x153c3c8808d057a 0x1e043a984170f06))) (q (q (w 0x104070804701a2 0x27c3c58009024a 0x1d4e2e8878f15ea 0x135247dc1cf0055) (w 0x10142b284bb0a7a 0x2bce3c389790f02 0x1e0c2a785c50f21 0x1df4209841b0f02)) (q (w 0x73c14c825715e6 0x86427e8581035a 0xd7c05582c70ada 0x114c012802f0062) (w 0x1d4c33180cd0efe 0x1cc42e8878f013e 0x1dca398c77315ea 0x12ec4b7475389fa)))) (q (q (q (w 0x11c0c6866311a6 0x2b942b68219046e 0x198a4b7c92702ee 0x153c020878101b2) (w 0xaf433c87910356 0x5dc4b7824304a6 0x25a43c58753011a 0x86411b85dd0f06)) (q (w 0x15b42e8878f124e 0x13d40d5454f8e62 0x49402080470342 0x8dc11a809f0cc6) (w 0x15b410c878b06be 0x1cc61598aa28343 0x1ddc3b981a112ae 0x68610c878b0a9e))) (q (q (w 0x59c0b1831109c1 0x6860d0870c8a9f 0x1dca3a9c4ff0ee5 0x1d4c3be478389e6) (w 0x1e0c3c284c705d6 0x5842be86c9111a 0x1d4e3c684e302ce 0x149c31383cb0635)) (q (w 0x19143c384df09c2 0x131c28a82f30c8e 0x19843538785142a 0x1b243638783111a) (w 0x14000816502c6 0x1e243bc816702c2 0x15f4193858509c6 0x6843a9878d09c6))))) (q (q (q (q (w 0x15e406687f08003 0x3640708662800b 0x1e1c2a78781000a 0x15f436386a70ee6) (w 0x1d4c3bf80010efa 0x6843c684e30432 0x58612587768003 0x198a0b1c40b1501)) (q (w 0x92c38641658322 0xbce0d0878d02cf 0x1e4417985cd0eed 0x17643c740018002) (w 0x59c3bb40018002 0x60d0878d0002 0x59e0bb80250351 0x8c411784f502c1))) (q (q (w 0x198c02081a90356 0x1e343c5824102ce 0x27c38680010342 0x92c107877682c3) (w 0x198c0bb8025035a 0x27c0b08243008e 0x40d0878d0432 0x29c0b240018e1a)) (q (w 0x6fc157825d0486 0x8cc2a8817702e2 0x8643c58957046e 0x1cc417987770002) (w 0x1dcc10c82f30eee 0x58646383fe8003 0x5961e7840b1305 0x6862c2847f0b5d)))) (q (q (q (w 0x12ca118c44507f1 0xf4c4f742f3874a 0x15dc13c879e8637 0x4122877484f3) (w 0x15d417d83f687f3 0x13d60998ab689c3 0x1c322a7c2490e19 0x5cc0d643f987f2)) (q (w 0x11661b184588c8b 0x1dda2a7c54f0f19 0x1dd42a783f90bbe 0x105439d40018002) (w 0x153e2bc8a4887f3 0x2762331c4e513cd 0x102c1dc470d89ca 0xdb6281836c8773))) (q (q (w 0x1ed239dc5770f3d 0x15e400547538b1e 0x1dce22788888017 0x2a423bac36314b9) (w 0x15e440847778af2 0x1df609e8a6e8ef3 0x2a0c9c47f0325 0x113c300400b87a6)) (q (w 0x1dfe2278a4c8c03 0x1e061a1803111d5 0x1e0e3d5805b1011 0xdd61ba8379021d) (w 0xde618883cd0801 0x13723c2c4f70349 0x1e2625c87878622 0xff419683c31009)))))) (q (q (q (q (q (w 0x1b4432c86c71122 0x1e362c785648f17 0x1e3e23b83cb07fd 0x125e318868d092d) (w 0x22f4227894907b5 0x864002468d9126 0xe9409f8acc8f23 0x1204423479f889a)) (q (w 0x11fc3b847b5890e 0x215a3dac7b50ec6 0x22c420147f189d2 0x12ac4588884900b) (w 0x9b42d04811888a 0x162c24485ae9113 0x58624981609163 0x237a463c48b07fd))) (q (q (w 0x23ae0008489091e 0xebe1db83af0019 0xede2a9855f07ed 0x154e25883630959) (w 0x19a074c00101d1 0x44d940678002 0x1f3e00087ce92df 0x1a2f3c0010bcd)) (q (w 0x440640078002 0x17ce00085f2901b 0x17c22f5c0010bd5 0x431445f18002) (w 0x1de00080768c53 0x17ba315c0010c55 0x40da45ef8002 0x237e00088de836b)))) (q (q (q (w 0x237a000c0010c95 0x103438e464b8736 0x6440d549b38e52 0x27be2e8883493cf) (w 0x2324d9c9b30e35 0x17443954a1589fa 0x121c44182451493 0x9143944a4d854e)) (q (w 0x29361238a4d14bb 0x116622c86330d15 0x237a04dc09b0231 0x26ca0fbc66903ee) (w 0x76c4bd49b38af6 0x1acc38e81fb0a32 0x196c0e189870c5e 0x10ec2cf871b069e))) (q (q (w 0xe6c5248585088a 0x121c258855315c2 0x29220edc7250e2a 0x1c64484871b088a) (w 0x1aac374889303b6 0xb3c37686970dd6 0x1bbc3218245142a 0x1c8c09c82a7149a)) (q (w 0x1bb434b8245095a 0x76e2438139149a 0x293641183a50e0d 0x91c12281db0e51) (w 0x7540e6854483b7 0x15c2f385fe94df 0x17fe27b898a80af 0x2a1a4c5c47f140d))))) (q (q (q (q (w 0x80a540c4770872 0x17cc1a742038972 0x29d60a08a749523 0x2ade0d580270349) (w 0x1156313868908a9 0x972344c2bd0b75 0x16c2579c5590ac2 0x9243e24af592de)) (q (w 0x47e2b4811e95ef 0x15920cac1950485 0x8642878511079e 0x83c3d44af98af2) (w 0x216c46684d295f7 0x143c28581bd0376 0x2336125872689a7 0x1f7a57ec5430681))) (q (q (w 0x90a466cafb119a 0x15dc2694aff8432 0x7242624b0190b6 0x79446f4b03838a) (w 0x2c1e1228726960b 0x2c2646685c510dd 0x10144c780050c81 0x90c05482c501b6)) (q (w 0x1f1410c856d0aca 0x6ec2888727048a 0x2bec3ef850f037a 0x6ee58488cd10de) (w 0x22442a6888b10fd 0x15b412287c4837b 0x6ec3ef85810c83 0x1c9c57d88cd10de)))) (q (q (q (w 0x263e13688de8377 0x21ba0ddc1bb0f51 0x6ec3d488cd09fa 0x2c2627e87a88377) (w 0x1ea21a2c4150689 0x10141ea4b0b9602 0x249c2b283e7014a 0xd7428885810432)) (q (w 0x21bc2b681970a1e 0x2960dd819d119a 0x1f1457d8b070fbd 0x167a052c7a9014a) (w 0x224456541978b0a 0x6ee2f88620833b 0xe64564435d91aa 0x51c2a2847f10ca))) (q (q (w 0x24244278841103e 0x142c2868417130e 0x1c9c2ef87df014a 0x280457a43d590ee) (w 0x162433e88890592 0x1a4444987730a9a 0x15141cc84b30d26 0x142c2868147088a)) (q (w 0x21dc2c280a51002 0xb2643987df10ca 0x104440f85fd1081 0x20c4164884f0836) (w 0x1f14269886507aa 0x1f7c2c082450f52 0x171439385d10bbe 0x1c9c2ef87df0c82))))))))) (q (q (q (q (q (q (q (q (w 0xf5621d896e8593 0x1e1a164cb090591 0x243c355887f0a96 0x101623f81a10dd6) (w 0xcb2208c47f0955 0x183a269c4c312ca 0x13fc3d4450f927e 0xb24124886e8a23)) (q (w 0x1d2c51188408bfb 0x1114226847f1062 0x51456684b1086e 0xb2443783bd0e06) (w 0x21bc2be84730732 0x139458544738592 0x1514164886f08e6 0x2bdc285850d014a))) (q (q (w 0x296164886f10ca 0x1c5a239c44513bd 0x11cc418450b88fe 0xb244378b0115f2) (w 0x2194285884115ee 0x207c3d482c910de 0x213c2e68877014a 0x1f7c2ec88730bc6)) (q (w 0x142c57c8840814b 0x130a286c2c910de 0x20c20b7c4c702de 0x17f43e284730a1a) (w 0x21cc279886510b6 0x213c2e688770bb2 0x1ea4164886f0bc6 0x16ba286c7df014a)))) (q (q (q (w 0x207a2fec4830a4e 0x1c9c052850d0a22 0xbac21f8a56814b 0xf2c24483fc8a1b) (w 0x17bc35845118622 0x1ac618c86628c83 0xb24437824b0149 0xf342f540a58e4e)) (q (w 0x1c0e22689728593 0x18a2393c4430965 0x1a32314c2a50542 0x3244c0468d878a) (w 0x7840f284de8e97 0x1e1e17588ba83c3 0x10023d4c4451319 0x1afa3e2c5f30632))) (q (q (w 0x189628481b30c4a 0x1f7e44283171455 0x197a400c3851189 0x1c2f586250fbe) (w 0x1e3538891078a 0x115e319868b08ad 0x2541ca807d0649 0x141c312407d8682)) (q (w 0x189628b859e872b 0x342319c2870ff5 0x1a2e5178a33005e 0x2cc0b487970465) (w 0x1f341ef84c70156 0x223445e82d505b6 0x17a42ed876485b7 0x5643b24797850e))))) (q (q (q (q (w 0x17c410b47df829a 0x1614346834e8ff7 0x2b3240fc489091e 0x9b43124831828e) (w 0x11042288a909083 0xb9c1a7484f8176 0xeae2c683aa90b7 0x16ca432ca2f0e21)) (q (w 0xaf2437c58d049e 0x10fc32f42bd814a 0x13c426a4873889e 0x216c1ed48778a3a) (w 0x175c2ec87d690b7 0x23362ed88549177 0x17062e185c10fad 0x17062e088cd0fc9))) (q (q (w 0x1ef24b9c3830801 0x260642987d71466 0x1ec2427c0af109d 0x6fa511c7cb0b86) (w 0x29415841bf814a 0xa0605282808563 0x255a4adc0a512b5 0x29413d4957814a)) (q (w 0x19e6052867884f7 0x3248dc0a51235 0x294008400d814a 0x4e05280128023) (w 0x1dda02fc0a500bd 0x29453b4777814a 0x292e0528a4a9457 0xeba3d1c0a50f45)))) (q (q (q (w 0x29434443af814a 0x1a264ab8232814b 0x1d0a53bcacb0c91 0x111447b495992b2) (w 0x2bd600686d69593 0x2bde3eb85cd10a9 0x28822cdc59b1411 0x288c3e445ef8bde)) (q (w 0x2940f6891a9413 0x163c510c969046e 0x4c34c4a238432 0x1b140bb868895f3) (w 0x90c05580d5031a 0xad456480db0432 0x234389872b0e16 0xbbc3e2834e8d13))) (q (q (w 0xf741ed8a27015a 0x1f6a57dc3c5154e 0x5343794b018b9a 0x2c02379ca0d02a2) (w 0x1b1c45e889115f6 0x11dc23e857d0d92 0x2bec43546898d12 0x1b2436388bd1122)) (q (w 0x11f4344872d0afa 0x173c38f468988ee 0x2c1e389872d141b 0xf6c1778973092d) (w 0x1b1c45e82db1122 0xb6e1e2857d0d92 0x1fec31081af0315 0xae426f83190be2)))))) (q (q (q (q (q (w 0x1ac43fd44978972 0x125c29681af03c6 0xf7404e87c50d76 0x22f433086a7154e) (w 0x12e41e286c90d8e 0x88c2be86c71122 0xd2c1a684291602 0x178c3f241af85b6)) (q (w 0x2c1c0d782db90aa 0x283438941af8d12 0x22f44488afa8697 0x15f442586c90d8e) (w 0x26d21a5c34b0b9e 0x1f5a1a6c1a50a4a 0x1244240834b0b96 0x120416d81af0916))) (q (q (w 0x9243e441af835e 0x1ec438980b91592 0x1ef216dc1af0b9a 0x283447b80b90b9e) (w 0x1c4a16dc2db035e 0x1cb21a5c7b10492 0xb6c214c7cb0492 0x2b420d7c1af0696)) (q (w 0xb6e0bc84f30aee 0x2b1c56482e50156 0xf142e6887d10c2 0x1cba248c08d035e) (w 0x54e3ef874302a6 0x2cc4248a790e85 0x2342e780ab0e3e 0x24e41428750892f)))) (q (q (q (w 0x2ac39688610166 0x124404681af092e 0x125e0c689568923 0x10a2248c49111ed) (w 0x2bd2248c4910b9a 0x1352296c0130022 0x1a2627981750a42 0xd2c3ca80ab15c9)) (q (w 0x23dc0d784910fb2 0xb42248c5c3035f 0x86c0a682b10f46 0x8cc11b875102e2) (w 0x1ed447b80ab0166 0x15cc14388cd07f6 0x6bc248872d0852 0x23c439b4429811a))) (q (q (w 0xd2c38980ab0166 0x6be0d7842911ee 0x1f12214c17b0351 0xf1438887c1015a) (w 0xef427f83468923 0x183c378871900c6 0x20c425987210292 0xf6c17286d10d2e)) (q (w 0x1ac62be86c9117a 0x233640d89d90c91 0x16ec1a383290a4a 0x6240cc819b0802) (w 0x23a415e82430aa2 0x1ac41cc83610432 0x11d411982db02e2 0x2244055847708fa))))) (q (q (q (q (w 0xb9451386c70d4e 0x1b2445e83db0042 0x23447b83c50afa 0xf5c2bd83fb083e) (w 0x91c2484939894e 0x12460108361069e 0x1c8c2d2836b14ed 0x1cac38884bd04d6)) (q (w 0x11f424888310d62 0x1b1c448889308ee 0x22f41ed8021144e 0x23dc1e2857d0d92) (w 0x15ec1fd841f011a 0x2332248c4a707ae 0xca429285370fee 0x63446984010b76))) (q (q (w 0xb941fd82430312 0xca610c83610732 0xca4161824b0e15 0x124416d89390d62) (w 0x11dc23e848108ea 0x1b1c35388910156 0xf6c01082e5144e 0xf142be86c9117a)) (q (w 0xfec20f808d11ee 0xca625383d70af6 0x6ba1b0c26b0b49 0x6bc125872d0652) (w 0x124612387ca8653 0x14de006801115f1 0x1ac638f85cb0e59 0xca4358824b035d)))) (q (q (q (w 0x92c12387108653 0x1fde12587108d63 0x63434c895b0475 0xb0c12180db01aa) (w 0x147426a48318432 0x2ac51048cd89e6 0x15cc396858f11ee 0x6bc23a824b0432)) (q (w 0x12e4263458f8652 0x1c2405e87109273 0x16fc19440bd9276 0x6be0d7858f0922) (w 0xca63b788310e9d 0xca2248c5731445 0x1114240808d0b7e 0x6aa194c1af088e))) (q (q (w 0x2bda2c7c21109fe 0xca6194871f0496 0x2a8a418c24b0d1d 0xa344ae8973857a) (w 0x81c0d1428d8432 0x90c02082bd02e2 0x172c19449b58322 0xaf44ad88e48653)) (q (w 0x1fdc50448e58582 0x276619481af088a 0x173c504c24b0f61 0xca44ec87bd0e22) (w 0x2766124871e8653 0x28360d784450652 0x28860ff8207037d 0x1c4a0d3c4ff034e))))))) (q (q (q (q (q (q (w 0x1cac2e18a23848e 0x283650683290492 0x1dbc513c0db0d31 0x53c0ac875894ef) (w 0x2b1e2e7871294f3 0x2b1a564c2490651 0x28341948ac9048e 0x15dc0bc894c8653)) (q (w 0x2b1e2f18854941b 0x2b2619481af088a 0xaee15f82bb037d 0x2b243f2824b0e59) (w 0x24bc35b4ac98652 0x1ed422380db0ea2 0x15cc10c828712ce 0x2bd604f868a95a3))) (q (q (w 0x21f43e58ad10b81 0x6bc1fd82490fca 0x92c194872d1592 0x6be4e183290e5a) (w 0x52194c1711299 0x170600680130022 0x1c2406080c70d89 0x2b462c3865c9593)) (q (w 0x6fa57bc0410345 0x111c3a84af9855e 0x1c4c432872a95f7 0x6bc23f89c290cb) (w 0x2c1e2f1871e9603 0x145c25f825104ed 0xf6c2fc898d05ea 0x1b2444988bd0b0a)))) (q (q (q (w 0x29c36142518afa 0x1d1c142823b021a 0xd41898251086e 0x18ec32387c50bd6) (w 0x196c313881f0cbe 0x123c24483c505ae 0x2ac36388910d1a 0x265c0a980b7015a)) (q (w 0x22f40468585160e 0x124c580857d0d92 0x22441e28401035e 0x1f6a128c57d0d8e) (w 0x207c05680b70f8a 0xf1412887cd0e26 0x15f436388910d92 0x178c3b24251835e))) (q (q (w 0xbd62f1874284ef 0xa1413b820f0bd1 0x6bc2498153011a 0x9444ee8b0105ea) (w 0x9de06d868e82a7 0x3be11d810d01de 0x23ac3ed82150f89 0x167c0ec859b0a2e)) (q (w 0xbc4077825f12ba 0x16141e28ae50fb2 0x1d6421b82d51122 0x9da077c7370926) (w 0x29e407780c1018e 0x54c3eb87590e6e 0xf744ee82d5103e 0x2341e2825107be))))) (q (q (q (q (w 0x224c45e84931602 0x1b1c2c286c90d1a 0x1b5a077c1af0afa 0x178c3d8410d813e) (w 0x2c0407787bd02a7 0x856517885281df 0x176c3b780d514ed 0x2bfa128c23302ee)) (q (w 0x9444d582b3031a 0xf5c57a4215842a 0x233a128c8a30fbe 0x5dc36a87a30142) (w 0xad410c8797050e 0x1d94429898101b6 0x3bc10a82510bc6 0x23458081af0926))) (q (q (w 0x36c06a868e8143 0x7fc01542158ff2 0x63404f80d104a3 0x27c34742f59236) (w 0x166e10c896701b6 0x8542cd829105e9 0x2843f187590ae6 0x6bc249808d07ae)) (q (w 0x176c3e440a181de 0x2c0405087bd0f62 0x6fa050c9c301de 0x17cc42d40ef84ba) (w 0x1e8c0d642f5909e 0x166e0bc827909f2 0x2be05d80af05e9 0x1b5a05dc591037d)))) (q (q (q (w 0x64448042f581b6 0x189e1598af88bd7 0x18ee4ad82bb1545 0x191e10c823b02fa) (w 0x1e5e06a80db0da9 0x1f7e05680b70be5 0x12fc35f809d042d 0xf6432485890bf2)) (q (w 0x27632d85850042 0x85e36286470e11 0x1f1436186470e8d 0x114c10b80ad016e) (w 0x22441e2809d07b6 0x27616b848f0912 0x12fe4ee824b042d 0x23444988bd013a))) (q (q (w 0x224420082d7103e 0x1b2434683c50d8e 0x6bc2c280a10afa 0x85a04ec0db01aa) (w 0xc4c25f80af0fbe 0x122404688bd013a 0x100416b881f091e 0x1b241e286c71122)) (q (w 0x3540d780a10afa 0x92c050409d81b6 0x6bc249809d0e16 0x36c06a86c4813b) (w 0x85e39587f9015f 0x27412583138e16 0x6bc249808d0142 0x1c2c06d8ac8813b)))))) (q (q (q (q (q (w 0x124c4ee824b097f 0x69a2c4c1af0156 0x259c13f891b031a 0x2640688177004a) (w 0x1c642b982190be6 0x26620d3c2d5069e 0x1c8a346c3d7002e 0x123c24481a70632)) (q (w 0x69c5658722834f 0x22441e283d70802 0x92c0d7872b0d1a 0x1b1c2c4845701f2) (w 0x122447b836908fe 0x2ac1ef82d5091e 0x15f436488bd078a 0x234050809d035e))) (q (q (w 0x1fdc050409d9386 0x286123809d813a 0x1c4a0d3c2490139 0x69e0d385898bc6) (w 0x69a346c2490d89 0x27423f89d90142 0x1c8a04ec9c3035e 0x1fea050c1890e1a)) (q (w 0x216404c84c305e2 0x97c11d8a0d0cca 0x140c229859f0e92 0x1ffc28381b30a12) (w 0x137c43140998f86 0xe5430f818b034f 0x1a9c28385050362 0x100418c8862835f)))) (q (q (q (w 0x1f720d7c891035e 0x21c40d9c5db0496 0xc05688f70132 0x1dac06d8725035e) (w 0x16bc23f8493109a 0x223444986610a9a 0xf142be86c90d8e 0x1e9c28385050a12)) (q (w 0x6240d34003813a 0x1c9204cc5070a0a 0x2644e487dd0496 0x21d42be86c70d4e) (w 0x2743e182190006 0x69e12487248007 0x1e62001c09d0006 0x25a431d409d8432))) (q (q (w 0x6be10c856d046e 0xbc606d80d51011 0x1eda1cac647035e 0x1843df86710c1e) (w 0x19f40d187850dbe 0x42421b825f039e 0x48c44380730216 0x35436b82430576)) (q (w 0x22e44bd44c381b6 0x14263db85079596 0x187e00185dd0f8d 0x18ee00180ab072a) (w 0x106e280841b0b01 0x1d9c3af829d0ed1 0x249c572841b02d2 0x19863b687570ada))))) (q (q (q (q (w 0x1c363a680b30e51 0x1a1433585070d85 0x5dc06d80d50312 0x15b4493809d0836) (w 0x18ec05e8ae50e1a 0x124c2cc82c70cc2 0x18ee1e280030156 0x1c7c0d780b30e85)) (q (w 0x18ec42887bd0eca 0x124c23f80030156 0x1e162e887c88c77 0x1e6600183950f8e) (w 0x1fee3ab88f10edd 0x2cc00a47998f32 0x5dc06d821701aa 0x2ac45082190472))) (q (q (w 0x1cbc0598312842f 0x1e6405580bd042e 0x2ac00184930c76 0x6fc053825c842f) (w 0x15440b8863b9012 0x256c47482330476 0x2394121818d0322 0x21aa3ccc21910f6)) (q (w 0xb044308825053a 0x5a44ad818d0486 0x15b449382370836 0xc10c8ae50f32) (w 0xc2e387c6853b 0xa7440fc7cb0fff 0xb043da8854909f 0x8dc4ad818d0486)))) (q (q (q (w 0x8643cc856d035e 0x221e2e287ca90b7 0x216c451c0030f8e 0x213e00183fb109e) (w 0x171c2b280a90d6d 0xa6409282570976 0x25a411b8ae50d7a 0x249c0bb82190ada)) (q (w 0x1d44059872c90b7 0xc38685c51173 0x85e0558217109e 0x23c443c83c513d5) (w 0x1982467c0030156 0x191c17848eb872a 0x1c3400188cf0eda 0x13d442946478006))) (q (q (w 0xf64492841b0e56 0x1fec42f8547098e 0x90c14f88830b66 0x23c40d7895b031a) (w 0x8642b6823715ca 0xf66055892702d2 0x494467c0d50029 0x19f435e866108a6)) (q (w 0x5dc1e2859913d6 0x86411b825f124e 0x131a47bc2c70ada 0x151c2e8885f124a) (w 0x5406a872e9303 0xc4c14f80b3024a 0x23dc4c086e70b66 0x5dc0b48ae50836)))))))) (q (q (q (q (q (q (q (w 0x1bb41ec8893124e 0x223444886910d02 0xc2b688850cf6 0x11143a148f78156) (w 0x214a4c0c67d08a6 0x26042e8874f11ce 0x1a4437683d911ee 0x2244340888d1126)) (q (w 0x8dc12f88850cf6 0x2ac10c86470ada 0x191e30f83d9842e 0x2bac47bc1470e21) (w 0x85c32387bd0f0a 0xf6600183d90f8e 0x1cb442a814715d1 0x90c160887d053a))) (q (q (w 0x15b411b895b031a 0xc1e288f10f32 0x174c42d429d8432 0xb1c05580030e1a) (w 0x111c0a08aba8c8f 0x216e1e2874d10a2 0x12ec2b280a905c1 0x1d4c15e81251303)) (q (w 0x249c4b481771172 0xa74323885b0ada 0x2ac001821915ca 0x13f42c04647858e) (w 0x16f457587c890b7 0x207c3de8711028e 0xf6432387c70f96 0x1c3210bc003042e)))) (q (q (q (w 0xe56055876d072a 0x8dc0d782850eb1 0x1d921ecc2190ada 0x125c34746478f2e) (w 0x36c15d80d50486 0x2cc385481f8432 0x5dc1ec881f0e5e 0x15b4493823712d2)) (q (w 0x8640558493072a 0x6fc57380e2872b 0xa7c121818d0322 0x221434086ed1106) (w 0x8ec2a8817105e2 0xfec14288e90466 0x26ae51788790432 0xe5405587e10e1a))) (q (q (w 0x1a0437685b29387 0x16141218885053e 0xa144ad87e3031a 0x277610c823711e2) (w 0xa7c39b84970485 0x16142d0888308a6 0x1cda53bc25f0432 0x29dc43280b3145a)) (q (w 0x19ec34088930dda 0x15b411b89dd110a 0x2ac10c83951386 0x11fc2f087bc872b) (w 0x17be0e485ee90cb 0x167412789c383ca 0x111444188c50b42 0x17543e44a778b0a))))) (q (q (q (q (w 0x2b8c37086ed14ee 0x3e443285e10f7a 0xe543e380bd0f62 0x2ac3cc870c872b) (w 0xa1414687e48bc3 0x2cc389428d81f2 0x1cc44ab48658e6e 0x8dc146886514ef)) (q (w 0x2ac10c85e10ada 0x1ec42e487ca8bc3 0x85c1ca85e10f8e 0xa844c742178006) (w 0x262c4908899054a 0x111443383171502 0x214423f82cb028e 0x161439489eb11d6))) (q (q (w 0x2b94478885d10f2 0xc4038217078a 0x1726178876c872b 0xda422b45e18926) (w 0xf7c2da8389084e 0x22f4376811b0232 0x27ac15381310c2a 0x1db4341867b0d02)) (q (w 0xf1417886cd110a 0x256c1944865900e 0x2192194c2bf0576 0x3e400184a70bc2) (w 0xf7c19589c48bc3 0x17ec45e839901ca 0x1db4341867b0326 0xbc40208049110a)))) (q (q (q (w 0x107c0a3847f078a 0x1ca440485e110a2 0xf5c1ca80c1018e 0xcae001821707f6) (w 0xf1447384471509 0x21e412f89ae872b 0xbc40bb87f90466 0xe242a387ce8bc3)) (q (w 0x1b9c1d585b50f9f 0x223437682cf0236 0x5a40ec86430c2a 0x1a0c33d868104be) (w 0x8dc11c891b0882 0x228443c86cd110a 0x1db424982a713c2 0x2174394813b0bc2))) (q (q (w 0x201c10c83c515ca 0x254a2f0c0030e9a 0xaa432c58504de 0x246c13f818d1442) (w 0x228410c82f112ce 0xc1e2886510f2 0x2a42473c0030e9a 0x6c0738389006e)) (q (w 0x46408d83df0b6a 0x185445e86ed01ca 0x1a0c33d86810bf6 0x1b3444284510882) (w 0x239c3b68493054e 0x1d342f087290276 0x201c10b83c50656 0x26d4404432b8006)))))) (q (q (q (q (q (w 0x8643cc80c1018e 0x1786001832b10f6 0x11d43538a8d0b75 0x114c4cd86cd0cda) (w 0x1fe40c488790b77 0xf1416182f10486 0x219c572885d0432 0xc6400348e78006)) (q (w 0x1694073836f0032 0x1b8407f81010802 0x19d424586131122 0x25d436686770cda) (w 0x1e1e284531336 0x159424884330b6d 0x1db400388a110f2 0x219c25d84b911ce))) (q (q (w 0x201c10c83fb07ae 0x1e0018ae510ba 0x9bc003401984be 0x1d4c00c88e91142) (w 0xc3a6813b058e 0x1a9c3708aa8800f 0x1b34336867508ea 0x246c43c84531336)) (q (w 0x6600183c504be 0x21742a885bb1141 0x219c00c8a0d12ce 0xb0c1218189031a) (w 0xf5c04f80d1133e 0x1d3410c83c507f6 0x1ca400380198006 0xc195887b0bc2)))) (q (q (q (w 0x11144c54007842e 0x1c2c3b2832b828e 0x10ce1e289eb0cc2 0xeac2da84270f9d) (w 0xb3c08c811b0dce 0x190c30a888d0dda 0x4c4341867b0d02 0x26f43fd86cd110a)) (q (w 0x10cc395885f1016 0x7640c68243053e 0x6bc0b4825f12b6 0x2b944788927046e) (w 0xc2b6821907f6 0x2bdc07141af8b5a 0x634121832903d6 0x8bc2b6821912b6))) (q (q (w 0x122e06083fb0653 0x1e5c1cc847f1021 0x80c342841b0682 0x90c0cd81990d86) (w 0xaec51f82df0cd6 0x6660b483c501b6 0x106c3af82030ed1 0x49414f832b0eca)) (q (w 0x12fc0cc80e30ece 0x8641e283fb13d6 0x66e0b881690ada 0x90c2b2818d0175) (w 0xaec171869905c2 0x17443b740bb81b6 0x64c043807a8657 0xda41a784570c0a))))) (q (q (q (q (w 0x109c0f3838905aa 0x46408d83df0b6a 0x185445e86ed01ca 0x1a0c33d86810bf6) (w 0x124c09886cd110a 0x29241958087878a 0x38c01a8125053e 0x28340b8819b0176)) (q (w 0x304063848b13fa 0x86410b83fb035e 0x66e00380f90ada 0xca20d7c84f0539) (w 0x63449b41e78182 0xb8c17082430aca 0xa7606d82bb0d6e 0x14041a085430355))) (q (q (w 0x80c477882505ca 0xaf4430886b0972 0x4940c880490082 0x5a40b8829d01c6) (w 0xfec0f389fd141a 0x3042b68219078a 0x66c0d7829d818e 0x1b9a0cdc007042e)) (q (w 0x160c1958493138e 0x15b457284bb0aca 0xfec07180a90432 0xe2416a8a90835f) (w 0xf7c2da801b01ce 0x1bb407281190236 0x1a042fd8615117a 0x114422086830cf6)))) (q (q (q (w 0x4c404386cd110a 0x6bc01a832b0926 0xa7c15d84331492 0x8644b48003078a) (w 0x6e10b80070ada 0x4660c688d31301 0x5dc00d81250486 0x8645728927046e)) (q (w 0xaea00dc0070ada 0x6b20d7c24111f6 0xd64280832515fa 0x159428385b70e7a) (w 0x1d1c1fd84bb0e8a 0x135429e81ac8653 0x23fa213c4f70657 0x95c39e82990a02))) (q (q (w 0x109c3a283290a0e 0xf141eb88650e8e 0xa662b682c70432 0xe54194c5dd10a5) (w 0x63448d82990e9e 0xc40d782430312 0xd7c4cf8177004a 0x6c04f80d10012)) (q (w 0x86410b83fb07ae 0x159200dc19b000e 0x15b410c84bb0b4e 0x27415e86b70152) (w 0x25a411b8ae50486 0x15b449381770432 0x15b411b8ae50232 0x27649381770432))))))) (q (q (q (q (q (q (w 0x140443582031049 0xaf433c88610356 0x4940c8804104a6 0x8dc4b48169013a) (w 0x8641e28ae5124e 0x6bc071409d8ada 0xaf2054c09f01a2 0xd7c4fe86b702e2)) (q (w 0x27c10c82430152 0x4661eb80d08153 0x10040d6830b15f9 0x19b441288910a02) (w 0x21ac229899b12f2 0x17141e2875110fa 0x246c08c80250062 0x2a40c6809f045e))) (q (q (w 0x6c10b82c7013a 0xf5c1fd80070336 0x2a41af81188153 0x66c00d809d013e) (w 0x2a610b82c7000e 0x46604f800901a1 0x85c1eb809d0152 0x6c0cd8007058e)) (q (w 0x1e6424989aa800f 0x90c14f89fa8037 0x90a054c2191142 0x8d40b8819b8c4e) (w 0x221434086ed0152 0x6444e4887b0926 0x1db400d80c11012 0xa1411d821905e2)))) (q (q (q (w 0x6e00187e10006 0xf64146849313b9 0x2a62b68219046e 0x221434086ed11b1) (w 0x36c14f87590926 0x2ea101c68f024a 0x189c09280e30332 0x15b410c83fb0406)) (q (w 0x27f4506829d02e2 0x31c06083fb03ce 0x1c10b801b0152 0x16144e4887a8037) (w 0x97c4ab85a1031a 0x64431d40a98432 0x5dc3138243031a 0x23a4119855102e2))) (q (q (w 0x266c33a86e10152 0x864517887908a6 0x2ee2f188508153 0x21e422986cd08fe) (w 0x27c00c868b10f6 0x1f843a680a907ae 0x26b200cc3c50006 0x19ec3eb88bd0836)) (q (w 0x124c3668885088e 0x25a40bb881f0eb2 0x2b94493809d046e 0x1cdc2b68219078a) (w 0xc2c33781c6813b 0x140420d84010fae 0x22f43e888910d26 0x114c4cd89790cda))))) (q (q (q (q (w 0x63448d87db0fc6 0x9401881af0486 0x1c4c07180d106be 0x1cdc04e809f0232) (w 0x8641e283fb07ae 0x2a8a04ec0190ada 0x291c4b489570c4e 0x29da054c56d0432)) (q (w 0xd7c06841198432 0x274054809f0232 0x1c00d801907ae 0x13f40d24007842e) (w 0x1b3200cc1d1039e 0x1ef423f801b888a 0x1ef2054c5dd013b 0x66636684450b8e))) (q (q (w 0x185407280370235 0x21c44286830bf6 0x16643ab81310926 0xa7c16382950576) (w 0x474261403784a6 0xb1c149899d0f92 0x21e2d6823d0482 0x21c0e3c5d10529)) (q (w 0x21e12982c7078a 0x21c3e580190579 0x1c00187c70482 0x1c0e387c6810f) (w 0x71e10f82c70006 0xc3e382430032 0x2720f3c087000e 0xa043e4809d8c3e)))) (q (q (q (w 0x1c10b81e7031a 0x642de829483cf 0xc3e38243043e 0xa040cc87c88033) (w 0x213c3e58019031a 0x1f1c10b808703ce 0x661638003000e 0x21e04f81af01a5)) (q (w 0x21c4ce80370e21 0xde2d682c707ae 0x71c0e7802b01a5 0x3e41eb80370486) (w 0x85c0038019013e 0xa0405487c88033 0xc3e38019031a 0x1efa00cc217000e))) (q (q (w 0xde27b85010a12 0xc3e38019110d 0x7fc55b4019800e 0x21e00187c709fa) (w 0x1ef2054c5010df5 0x1fa416581998bba 0x5cc05480030f8e 0x36c36b8087037e)) (q (w 0x1f1c1e289eb0eae 0x21e10f82210006 0x11140d7c5bd0f91 0x1f2c36685c70f7a) (w 0x2743c241c7909e 0x85c0e380030f8e 0x27600180070f8e 0x10dc3db89790f81)))))) (q (q (q (w 0x1cc0b9810f0152 0xaec091811d01a6 0x27ac04387570486 0xf1400187c7013e) (w 0x6404e878507ae 0x1c00187c7042e 0xbc05487b680e7 0x1ef422280d312f2)) (q (w 0xc3e383d70ffe 0x1f2c3e081af013e 0x1c3e3821700e6 0x2882039c09d0006) (w 0x1072043c55101e2 0x1e12054c3fb0bba 0x1ef423f86cd088a 0x21c2c080a90836))) (q (w 0x1f1c3e0803707ae 0x6b445183c50006 0x94017899f006e 0x90411f86d70f82) (w 0x27c03981890322 0xf141fd8019013a 0xc00387c7042e 0x33)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,28110329535436439895031814),(1,66527433515093),(2,959366238378991749),(3,54710128814497624928985140),(5,8412688192242479177875),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(12,418471187528056572933143273524),(13,4612122919274128515092),(17,792726454290980997),(21,792726454291046533),(43,21763099804354644795244548),(47,539803519761609985081052635269),(51,3166850113202627131669033295454382120826470417),(56,7563957791726800871560),(58,108313439240333),(59,389300641935232441916208542080817074249745),(62,38551952828461553868751357334133022856),(70,168),(71,52896666541324006669254792),(76,196823789428840),(77,86441664369572614550757395),(80,13208620924441646112792),(82,1148555359906676908),(87,10671390744),(93,136352394838112),(94,98966516178965),(116,2150128559605231334346751075393563),(119,75564874335436931207626906),(126,37480722203628425615786021),(134,810729855536627764),(139,33249297426094277889024070),(140,106115557138601),(143,136904567349449),(146,12752167047),(169,123707138244660),(176,14094852773213029195807),(177,968391031363379333),(178,1031442526463664276),(179,8560104494653659848837),(183,881501563393400308432514744324),(190,99517413433477),(191,1099004215777730733),(197,161631296610310),(201,38386973832971928358617119),(202,104465551442088),(203,1711437685778645052),(204,136901278040116),(205,106114818867366),(206,1860043276791988297),(208,14093884498193632993367),(211,8121049141),(217,1139534408903909401),(218,1769972931565568044),(220,9003024538847128756372),(221,1328598175166021636),(222,124826276812127629019258942),(223,12483674284),(224,14020088513049668231213),(237,4685909879624235917343),(238,10551960975468025610271),(239,134702322122836),(240,13208337187768711503919),(246,16040476847),(247,102762421323924269040902169),(248,8781442908838572581009),(251,144294679032498808326202026140991415001134),(252,104465752768680),(258,8560158544446727987336),(266,76471642455594051726114880),(267,51081027056883904763297813),(280,12544348973408069525524),(281,103366241058964),(285,846776247090651269),(296,788222854663676037),(301,138555311210687),(315,864778549428518976),(316,1031430430090764457),(317,106115557081245),(324,1950076232515354632),(331,1135012671898681500),(344,106115691282591),(348,13208364209916567396422),(349,12819202207),(350,17114325164),(356,14647106653327127003140),(357,38388006895679902000398401),(361,80273342496835),(365,1031432078955454612),(366,108311694327940),(367,109411205955716),(368,116008275722372),(369,124804368744580),(376,136350113235064),(377,12986944727637813362705),(378,810735353900073012),(379,7969952819276588228756),(387,1026932878649892996),(388,1026937276964839556),(393,6678482544392065499160),(397,7969952817076222886035),(398,12027736550504854511622),(402,117661570228358),(404,138555176222816),(405,8560320682279382057096),(418,8301994210404135673992),(420,139649251811423),(421,105565196853312),(422,7261694443570267976305459596157026),(423,15053020595190753755202),(425,112709740839044),(426,9371954918370355814558),(427,113809252466820),(429,120406322233476),(430,7261360160768925103073702306693124),(431,136901815607429),(432,14020088505352482988085),(438,15053034108739421585474),(440,589330793883514454853947883652),(442,7564052382712339865754),(444,1540287703248609299),(453,129661352860747545828704270),(456,122609909424262),(458,38386973832974677137661972),(465,15237506058024617959494),(469,1720444882952609823),(471,1013429776952729733),(475,1022438075987951764),(476,1031442526463713481),(490,21104030009139818081447655068085469228),(502,604184865318429941228973097109),(504,990910679573102740),(508,1031448024021803144),(514,314474552969101674194794111049),(520,12987079838376689066064),(530,38388006945224996063715360),(532,8560320667435773526149),(533,126941712488478997090025498),(554,2150173130585465956269840052797468),(556,20605184100368234344513846969725632540),(561,9335065929974743187604),(567,1135030266232471708),(569,54708505568571484302647369),(587,869298644079419559),(588,2555846082063747991168796903096350),(594,125906229428372),(605,1868003),(614,36573843403010711197311001),(617,267426484283635819374929559620),(618,1062977070777794724),(620,188022797295667),(624,8449599694789079015572),(634,12986944727638752878617),(645,4686017986908497043529),(646,12544348975607361216585),(647,14056873898312282554441),(648,12618144960200965808201),(652,1639370194458083372),(653,999917878962176135),(657,9335097462319832473764),(661,1648378493358686254),(662,981897982156111924),(664,140203773083820),(666,139654017433774),(667,1135026966690889852),(678,3383679),(679,8117535783463230546077),(681,1585320401457225760),(691,139104932921560),(695,8560320698775009263749),(708,15100018712),(711,905316444975276168),(715,1144052860663316666),(717,8449514115399096279176),(721,63140865368410444705342629295335899156),(736,981897982155915292),(740,136348301197342),(755,1751936540138848260),(756,869298093987987615),(757,905329639316062343),(758,9187541525778134745284),(759,269902967459890680502558244892),(760,1823994134176776196),(761,1842008532686258180),(762,9924825742699498405954),(763,1878051627853185044),(764,1711437685778645084),(765,3547417),(766,14093884496543895789647),(767,136904567357609),(768,15385147564608570695757),(769,3318031),(771,12544240884268099248148),(772,3252501),(775,12544240884268099321929),(776,3350811),(777,3547421),(778,3547423),(780,3252517),(782,3350821),(785,3350823),(786,14020088513049668321325),(787,12953575596),(788,14905541226988472623148),(789,1842030525603495980),(790,1031423832416821381),(791,3350833),(792,14499618272979467206722),(793,1139514621720789020),(794,3416373),(795,3252537),(796,3579091739248268337184),(800,1643872141999194156),(801,3547457),(802,8560081978854747472005),(803,123154161467422),(804,2150183033198643116711202311913476),(805,17614238560735380151456110419145769004),(806,3252551),(807,3318097),(810,3449161),(811,3481929),(812,3514697),(813,14942340130748496445506),(814,126035018123768025208995866),(815,14610298737421724516418),(817,13208413748962578186278),(818,80273342496875),(819,92368775725188),(820,262470492148165809933201719312),(821,1026900988382969956),(823,864776896871931929),(824,3449173),(826,3514709),(830,1711437685778513980),(832,3514711),(834,900800198816596040),(835,954843394345042004),(836,125907236135081),(838,657599221734514741),(839,864771401797632064),(843,3514721),(844,1134987379439861884),(847,3121495),(848,3449189),(849,3481957),(851,3383655),(853,3449191),(854,3481959),(856,12080586817),(859,1143994578694602878),(862,623995531359238162279860240532),(863,1860053722890649650),(864,963850593599782998),(865,80273342496870),(866,80273342496792),(869,25569468520),(870,423388948346871828),(871,991299),(874,1008886589873487968),(875,810728206269186100),(877,15385147558010427047996),(878,657604719426961424),(882,1589840494832894014),(883,14093884496542821785631),(889,725166955476254736),(890,563003285842878496),(894,4686022487208448499743),(897,12987070831177568067609),(902,1116978477548609557),(907,544992186069606473),(915,12986944723789992796192),(920,106114818891945),(925,1031427681311695017),(933,8449599696438547423365),(937,9408969986663605567636),(942,711649014467035166),(953,1878069770868924493),(954,37783433336941040001228877),(955,959366238379032733),(956,66498779337639292866560134),(957,1117012568181407864),(958,38386973864499874327928857),(959,14021056788617746849869),(960,574473094970082794893888102536),(961,9150490364358582894712),(962,136901278269492),(963,107598235323379625314820132),(964,108202919607636520111628361),(965,513186355233304162831088211282757472034886),(966,9408979022453182972082),(967,188022998655063),(968,117110136447109),(971,123155973701728),(975,37783396443450691880722449),(977,106115355779241),(978,38387896215219308503482400),(980,38388007003775639711555644),(986,1144031963700273247),(994,1012738319093439253098075930628),(1007,15089819494548301324294),(1012,900818887359651892),(1014,9371972920119111884869),(1016,1026887242541203529),(1017,9187469459386929922181),(1018,1098977826223325317),(1019,98964167204916),(1020,1139510222869659781),(1022,109959283810405),(1024,14093884498192559104071),(1025,810733703222796349),(1026,194070111248454),(1028,1116972980930379896),(1030,262468981064678267941168398340),(1048,7084207323526202335257),(1056,14020088513049668362285),(1069,136905573990569),(1074,38388006841633956350369812),(1079,1720444882952626235),(1081,119688268305299409180672066),(1083,1139536613296603300),(1087,12618036868861838114889),(1088,12618036870511105556559),(1089,1720444885033271358),(1090,188022797295701),(1091,136901278285876),(1092,14020088513049064382509),(1093,1720444882952806462),(1094,3416421),(1095,1540284404713701407),(1096,3383639),(1097,3416445),(1098,14056855885013754445856),(1099,37783433354953239219109920),(1100,37783433323428041827393568),(1101,38388007008281438160666684),(1102,38388006873161902319960095),(1103,7969952822025367494789),(1104,134702322122872),(1106,8006697641899207491636),(1107,8006751685094735937600),(1108,977347095474798616),(1109,25703686248),(1110,1116958684124618823),(1111,136904768684213),(1112,1720444884026613847),(1113,3137889),(1114,1724931989905735712),(1115,1540285504695230534),(1116,1144000075715485717),(1117,16979329088),(1118,3416405),(1119,2892117),(1120,29319845709414273399390228),(1121,29319919527919614859722784),(1122,1720444885033402462),(1123,1540281106178916383),(1124,12544222866020157857817),(1125,1720444885033402430),(1126,1139536612960837796),(1127,716158111652544540),(1128,8412724170455587283040),(1130,108209708009455645025157126),(1131,136902083575872),(1133,136905640345652),(1134,1121530462131003561),(1135,262470492037476332793191841836),(1136,1098981675319402643),(1137,1098995419684708499),(1138,9408699764637844086932),(1140,134153036538004),(1142,1535796200598241372),(1144,139100368904340),(1145,1134960438653132824),(1146,3449209),(1147,810701263603138593),(1148,1720444883154198590),(1150,22885113960),(1152,905329639316308104),(1153,4612231011163079073852),(1154,14020097521897922011165),(1155,8560320698775009566884),(1156,136904768659657),(1157,86867928686625),(1158,274854729019115366590001463342),(1159,3449175),(1160,4686022481711024578591),(1161,257520848017045989606124191776),(1162,257520848017045989606123896840),(1163,257520848090832965900962103304),(1164,257520848017045989605989679112),(1165,139100905971886),(1166,1711498158918287420),(1167,38388006895683748747452445),(1168,37783433305411993916112928),(1169,37783433305410893599178784),(1170,9298185943824139460677),(1171,136901345706132),(1172,38386973855493775927328800),(1173,8560081976655388745861),(1174,8117540287063193264261),(1175,139100368904339),(1176,139100368904325),(1177,8412616123095850721344),(1178,1544788004811014176),(1180,13134550211474074664996),(1181,810733700538114069),(1182,38388006954232195318456352),(1183,3121493),(1184,114860497212360430753120276),(1185,1711471770639220828),(1186,8412616116498780954676),(1187,1071984268623085677),(1188,14020088513049064480837),(1189,1071986469256953937),(1190,134153036538020),(1191,70126147096801536703266948),(1192,1032498818955718821412696924228),(1194,15200680126069894455316),(1195,106115557138606),(1196,73752740007131645353918492),(1197,103915996954781),(1198,7084401004151520624668),(1199,1711436584052219964),(1200,16711139452),(1201,29319587432472643843104788),(1202,2924873),(1203,1098981675319574661),(1204,1098977826827509908),(1205,27808430103891370167140360),(1206,12544222866021097775172),(1207,314470321470415540720478142508),(1208,36573843403010710727557149),(1209,1148515773259808937),(1210,27808430166941764950327304),(1211,7121298999746992791697),(1213,13208332683068834390054),(1214,1148555359906676895),(1215,3579091736498750930976),(1217,8449581680390569533588),(1218,1126034062429560979),(1219,136904768676053),(1220,4686035998005518393373),(1222,4686036011203080978492),(1224,1535796200598110268),(1225,12618144960200697258015),(1226,12986944728738600329247),(1227,12544348967910376710169),(1228,116558702747780),(1230,1144019871287582878),(1232,16443228326),(1233,3121509),(1234,1607853794636169276),(1235,869298093987987519),(1236,136353871331448),(1239,38388006841633956014825492),(1240,38388006850642804537008153),(1241,1121515609998917656),(1243,99135754586077220420763656),(1244,703177750965524787600768081940),(1245,1720480069539831902),(1247,544992735825420370),(1248,64079746868077093224218708),(1249,2251617368972795316747496375877660),(1252,140200686010534),(1253,4686036011203080994878),(1254,103366240837765),(1255,38388007003775639040278559),(1256,124807187701924),(1257,124806717800596),(1258,38388006873161902521286687),(1259,1031423832416747653),(1260,123153423269941),(1261,37783396443444095414935572),(1263,54708505568571483967103049),(1265,14130498728526183006240),(1266,8301827554674377588872),(1267,1044931881915711623),(1268,12986944727088862855199),(1269,4686035992509906690079),(1270,7859218307238809895077),(1271,136903425753172),(1272,12986944728738600050713),(1273,103372307702594992545087561),(1274,314474552120375782775898505247),(1275,14093884498192089227295),(1276,1134992874849968189),(1278,136901815607460),(1279,38388006895683750760792096),(1280,4685909893919564873760),(1281,136353871233054),(1282,12987079838376621506589),(1283,314466089898014508338383159316),(1284,864790092622233625),(1285,62871780364728738858016908),(1286,125906699329705),(1287,15385147560759206117436),(1288,981897982156210240),(1289,37887298265750795507885342006801834129),(1290,2040041),(1291,118210385412126),(1292,1144032512651067518),(1293,14130629332913497563162),(1294,12987070831176964505632),(1295,208924121587772),(1296,12483698857),(1297,105561236873240),(1298,1711436584052023325),(1299,1134994527070748796),(1300,138552894587004),(1301,12953534641),(1302,869298644079050780),(1303,139101174407316),(1304,13134568226422474448964),(1305,139101174407332),(1306,210015244607582),(1307,8456732736),(1308,9003002018100078477460),(1309,8560194582591139094664),(1310,115465402853049207104331808),(1311,108312969494662),(1312,99135754568056224505602065),(1313,38388007003775639711367199),(1314,76170185763930494244798588),(1316,16711122968),(1317,8043748802220925706372),(1318,9298059812248247607377),(1319,269902968788186869195566759980),(1320,1837529677708247086),(1321,136903493492905),(1322,1148548762098712766),(1323,1531274456948449348),(1324,99135754586070623149162501),(1325,117110941851805),(1326,136347495440437),(1327,1117012568382709880),(1328,604183655912936430039030988932),(1329,7708157486397782161131526119137362),(1330,9372080983420290474079),(1331,38388006895683750760775712),(1332,38388006895682649101434911),(1333,122408425186410819356295234),(1334,119688342092277903713206338),(1335,1071984268623061157),(1336,8560262141533687939208),(1337,12987070831177568526368),(1338,12987070831177568362525),(1341,959366236432547868),(1342,869294244891959444),(1343,7674633752568625479820),(1344,29319808824936074953621524),(1345,73752444949314404689027219),(1347,29319919527918515347783700),(1348,1860056473280561214),(1349,206716307038309),(1351,38387896273767753061204000),(1352,262470492037476332790507159556),(1353,1589840495839526974),(1354,12544348966810663755801),(1355,107599010100150317097787465),(1356,12027664488512367419431),(1357,2535603289564073879868234038550560),(1358,13208337187768711651407),(1359,1765480330611507246),(1360,12986944721041146249247),(1362,8560104498502151766149),(1363,12544240884268098854917),(1365,23690420328),(1366,4464580493531580956704),(1367,14020088513050138124341),(1368,12986944728737324933137),(1369,9003002018649833898131),(1370,38387453493361538668937248),(1371,1044931881915957381),(1372,206716307038281),(1373,3579091739247999860768),(1374,1540287703718486089),(1375,1860043277261791305),(1376,188024743510103),(1377,29319919505393919335858193),(1378,136905574097112),(1379,139650929770592),(1380,815233455163146264),(1382,4464580493531446640672),(1383,37782510954696409709248544),(1384,126035128804232467466305562),(1385,27649843304),(1386,8154005873315648618528),(1387,206716307021897),(1388,119860593524760),(1389,9003074085041039106244),(1390,8560302678878136598664),(1391,1648386740299874343),(1392,12986944728737324982289),(1394,125906229469332),(1398,3800484194429417627686),(1399,16711852233),(1400,37783433305411992103944221),(1401,1022421581635739802),(1405,9371648620262064889941),(1409,13134550210374361653293),(1410,2251609936497372893390938420232236),(1411,12952797208)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2721147,get4 s2721147 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2721147 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cd444383950331 0x1c00c80030f8e 0x177c3e34019842e 0x643d88003006f) (w 0x27c3c14007800e 0x2b9427c81670352 0x283448d818d02f2 0x6643c885d1042)) (q (w 0xbca039c0630b1d 0x7fc0d640878292 0x63c0d5409d89fe 0x148c0df40a983fe) (w 0x7a448d873b13a2 0xb42069c1a9035a 0x143c2d040f182aa 0x34e0bc80d2823b))) (q (q (w 0x8cc10d8171037d 0x4cc55d4123846e 0x64440441678902 0x6be45688208333) (w 0x71e28f82f909a9 0x79e003800314b9 0xd0c1a3838d0649 0x123c18b811683d3)) (q (w 0x85e122872a8407 0x1a10fc5dd03cd 0xbfc26a422f848a 0xe9a11ec4f902f6) (w 0x1a7c442423f8292 0xa06222847f0cfa 0x1c7a146c4811329 0x1c10f8293848a)))) (q (q (q (w 0xa042e2872c843f 0x87c003824504d6 0x12416f421f83ce 0x87c117872a8503) (w 0x8be06a8a26843f 0x1f5a14cc5e30fc1 0xc14c429d8bbe 0x2142179c5dd043e)) (q (w 0x87c00182f3053a 0xbce12f89a6853b 0x224c37685a11106 0x83c094867b0d02) (w 0x161423f8abb110a 0x21e422287e1078a 0xe9e11484c4871b 0xe341ecc5cd10f5))) (q (q (w 0xc10f87e1053a 0x106e3208518871b 0x11fc38980b90d99 0x1f8c22280070fca) (w 0xe342e2829d043e 0xa7623f86cc843f 0x87e1c685df043d 0xe36336889113e5)) (q (w 0x2a42085c0f30215 0x252213c319062e 0x9143f044338102 0x122e2ec87e088af) (w 0x1246001821f03ce 0xf14175838d07bd 0x12442e8821e871b 0xf7e223874c843f))))) (q (q (q (q (w 0xbfe17f818109ad 0x12461e2847f1575 0x19e080806900cd 0x219a25fc447150d) (w 0x13943ed44c389ce 0x14262ec87128a0f 0x17443f087b10492 0x141c3ec450f8bb2)) (q (w 0x17443f080030a0f 0x19bc25f45238bb2 0x2b9414886330156 0x148c0bc8713129a) (w 0x1e542878573078a 0x28dc45d847f0bb2 0x4ec3a144bf8b32 0x16bc150896e8a1f))) (q (q (w 0x13c40e345238b66 0x61b48000838f 0x203217fc57705fd 0xf2c463454385b2) (w 0x64e09c81928b1f 0x85216ac2d50c91 0xb5c2134215945e 0x109e1e58a8085af)) (q (w 0x2a203bc12d00ed 0xddc1838339066e 0x61410d81bf07e6 0x133c3bc800903aa) (w 0x15742d5856307ee 0x8cc2b9846b046e 0x1e220c2c2910196 0x91425f41d589ce)))) (q (q (q (w 0xdde1908340866f 0x17443e383370e51 0x130e2618820866f 0x1e0c40480490f01) (w 0xa44478823b11c2 0x6425e83950e9a 0x15cc1eb8599064e 0x1eac0f384e3066e)) (q (w 0x662e8886d097e 0x6bc14883df1251 0x20841c6885d141a 0x51c43d847f078a) (w 0xcdc25f85d10e52 0x214420f87ab0032 0x174443d83d707f6 0x1c2200cc5bf0bae))) (q (q (w 0x23c20d7c141028e 0x1c3419b80190156 0x21aa00cc5d10032 0x1f020f3c86109ca) (w 0x212a19bc7bf09ca 0x91c25f438d91a2 0x6425f87f70032 0x133e26d83fc87bf)) (q (w 0x1c8a2aec0db0d6d 0x92c2d3c72109ca 0x6400184bf0b6f 0xa4401889988033) (w 0x5e44668a0d15ca 0xf7c04683d70032 0x1ff43f888188033 0x4c00682e28523)))))) (q (q (q (q (q (w 0x16a426a43df8022 0x188225fca0d02f2 0xbc1f845a98c06 0x16f6182856f0b77) (w 0x4422e3c3851609 0x242088c06d0192 0x3ce0798121075e 0x48622e84670ef5)) (q (w 0x3ca0f5c1eb037d 0x10aa079c06d029e 0x53e24483cb0b16 0xebe37384931581) (w 0x10ca215c0c30dad 0x4c16e443380c6 0xc0618283010022 0xeba22bc24908ad))) (q (q (w 0x1ec22f0c8910a9a 0x1ac43e346038d62 0x1174233852c8c0b 0xb4014809088cf) (w 0x187e3158a508123 0xbec2788adb1305 0xfba31dc5710a3a 0x11762b8845d07a2)) (q (w 0x2082320c1710469 0x1592324c70500aa 0x624576425584aa 0x92450446618486) (w 0x1a2e04f80ce8cf3 0x112e1d0844b0965 0x21d237dc13d0e5d 0xaac2da473b946a)))) (q (q (q (w 0x1e061e189be8ef3 0x1e2628281d510c5 0x25ec31881e3153d 0x1d623c4c78903aa) (w 0xbec1a047958b86 0x91c284479989f2 0x34e27c80d28f9f 0x15c425d87810f19)) (q (w 0xa3c4b9891a8f03 0x28343c0478d8432 0x1e0610c808d0f1a 0x1c2a3c6c0c50d89) (w 0x22443c883af015e 0x1cb404685090a9a 0x2b4c3e787110f02 0x1f3e3588508815f))) (q (q (w 0x1e4418980db0f19 0x2bc240870b0f9e 0x924057c08d0b32 0xc4c2ec87b08627) (w 0x1e04189c0af0496 0x13405880e48f03 0x13fc20181ab05ae 0x1f441e685fb1122)) (q (w 0x1c5c4df86d30d8e 0x28840c680b18afa 0x1e362ec827f1236 0x28842c8853d0b55) (w 0x31434781910162 0x1cdc502878d11d2 0x2bc2b885d90fca 0x23418981850f22))))) (q (q (q (q (w 0x2aac25684370aa6 0x17643ee40b18f02 0x2c6057824b0162 0x1e4410a80c504ed) (w 0x1ada13bc7950b86 0x1e4410a80db018a 0x241a10ac2770f6a 0x92c10a427789f2)) (q (w 0xc4c058847f0902 0x2c605783fb011a 0x1f6a10ac0d50ab9 0x2bc12580b10bb2) (w 0x157615882d08163 0x23a439780db14f5 0x4cc1898633030a 0x2bc0588147027a))) (q (q (w 0x13a43e840af8ae2 0x176428340b18fb6 0x17640584313815e 0xf2c26788b08163) (w 0x12fc2ec834a8b87 0x23418980b105f6 0xb82058c0af09c6 0x16dc0574313801a)) (q (w 0x13a43db44bf8162 0x13a438c45b78f82 0x1ac405846338e46 0x1e060c681a48163) (w 0x283413f891b1442 0x23425f80b102f2 0xcf2057c0af09c6 0x1c7a058c347008a)))) (q (q (q (w 0x2bc45d44bf815e 0x1e3606686c4815f 0x3225fc5d7097d 0x29623cac3a90766) (w 0xc6420147cf80a6 0x1fde1e683fe8fe3 0xd76188837906b9 0x2be057824b097d)) (q (w 0xd72245c5d10915 0x1a4425fc8910d4e 0x12c43fdc04f00a6 0x1f723fec311122e) (w 0x173c3ee47ff848a 0x9243e145cf8496 0x204606689d6901b 0x92c3d381190fb9))) (q (q (w 0x1f0c10c857712ce 0x36407086650492 0x2ac3538954903f 0x21c41198099088a) (w 0x28cc08c89c9105e 0x1e9c3ee800502ee 0x199410c85030496 0x139441f80d901c2)) (q (w 0x213440f880d10b2 0x218c43a883f0b9e 0x2642e2886c8133 0x23204cc72510ea) (w 0x13fc04645cf89e6 0x101e2aa8406901b 0x19922aac0df0ed5 0x218a40fc0d901c2))))))) (q (q (q (q (q (q (w 0x213e47a857d09ca 0x20bc22985f90dbe 0x199411d87910e92 0x46450680e110b2) (w 0x92c04687c30fba 0x21b428180d90492 0x26439288710bba 0x6cc4364863907e)) (q (w 0x6ce43187250ba6 0x216451a884f0dd5 0x4643b58a0d090e 0x92c3d387dd01be) (w 0x21b41af881e8ba7 0x174450f481f8ba6 0x213e12f86e91126 0x213c39d84870aa9))) (q (q (w 0x174c43685ad103e 0x1556392884d107e 0x2642aa81a70f85 0x17543ff41a78366) (w 0x261c417842510e2 0x1dac099848709fa 0x1f0c28187a701be 0x21342aa81a710da)) (q (w 0x20fc04c87250366 0x113413989208133 0x1aa0d9c13d034f 0xdac28c406b86de) (w 0x2a741bf88b686df 0x15560a484b08a33 0x1c6c2e9c24b0fa5 0x1cee125871c8bab)))) (q (q (q (w 0x1e9e3e980af0fa9 0x1eea3ffc2490e39 0x210a40fc7b90032 0x28c2426c71d0492) (w 0x13e4046484f85d6 0x218e0d1808c90b3 0xb72451c05b0119 0x25a456c0e101b2)) (q (w 0x22a2105c3bd0416 0x274c2b748b18afa 0x10ec1a741818302 0x7d60fa86688adf) (w 0x6e62bc80cb0371 0x1134343854f0029 0x1f522a7c437088a 0x243c20148b78006))) (q (q (w 0x9ac0ed48bb8dd6 0xe8422c88c2918f 0x64c47c888b0736 0x1bb409c82a713ee) (w 0x222e24084030d02 0x1c6a466c80514e9 0x27c07148d1848a 0x107442d879c91a7)) (q (w 0x23661fd8327094e 0x2344473c5df0fa5 0x236646c856d0f72 0x236646c85dd1051) (w 0x23ae00c80af1051 0x207a091c9570245 0xcb240fc7bb015e 0x237a477ca9d061e))))) (q (q (q (q (w 0x240c1ee48f18706 0x22ae45588c491f3 0x137626f8a9909b9 0x276a26fc24b1011) (w 0x6e247dc4531206 0x10fc2d041b988ca 0x137632684dc91ff 0x9ea48bc0df0eb9)) (q (w 0x15e41f7492980fe 0x254e10c8564926f 0x1b5c4aac1191419 0xfda333c2490cce) (w 0x15e421b844d14f6 0x25e62a4840092e7 0x27224bdc1910345 0x277a4c0c219008e))) (q (q (w 0x111443e498b88a6 0x22343c383da931f 0x1f3c1ae4787917a 0x1a9444886a70cb2) (w 0xd7618884b90d3a 0x12fa34ec56b10b5 0x1ea25fc053009e 0x13c02a818b0b52)) (q (w 0x62c04d81ba80f7 0x195c01e80e50f9e 0x46c1c4807b0bf6 0x19fc14f81e30c2a) (w 0x198457681170d06 0x1dc43da8133111e 0x139c1888219042a 0x1f2c396880f0972)))) (q (q (q (w 0x215420c882510c2 0x20dc2068847082e 0x5e40bb869d10d6 0xf643d87cb106e) (w 0x1ee1d084490965 0x16ea01ec03d0f5d 0xbec4a740338066 0x5342f4409b9306)) (q (w 0x21ec2ef87e4822f 0xf601e872d048a 0x3208dc0d91431 0x2a0a0c5c46908be) (w 0x188c1b641bb8af2 0x64435b41e391aa 0x15e408c824311c6 0x5c40bb86270432))) (q (q (w 0x20dc12487af0f96 0xf4c0dd436d807a 0xdb412587e48377 0x69201ec72d007a) (w 0x117c1f9436d841e 0xf4c06283f28713 0x13ec2b344178af2 0xd6423844fb8826)) (q (w 0x11fc533456786a2 0x292c18f800c8b53 0xe3c1b9852c8b77 0x37c3ab438f885a) (w 0x1eea34ec4870c47 0x24067499581be 0xeb41da852c9337 0xed606c86d6875b)))))) (q (q (q (q (q (w 0xcba49fc93f03dd 0x24aa3efc7df062a 0xf14543499f841a 0x11140b349a7888a) (w 0x152454349ab878a 0x1cd422680bd112e 0x26b612f85a8817b 0x4324dac9e31105)) (q (w 0x4361a1806100b6 0x8f44dec53f0359 0x14b406c835b02f6 0xc8c1dc83b3066a) (w 0x8f617d8165021a 0x8f41a380610769 0xbec0b2810d0646 0xcdc27185b70f26))) (q (q (w 0x43420585b6821b 0x8f61dd85b6821b 0x19e2191c17b066d 0x6b219ac7110bb2) (w 0x267c1e0820f00c2 0x3841ad833702f6 0x11b41ac84e301b2 0x19e4046833506e6)) (q (w 0x17343e543b98e22 0x22144e2c47f0783 0x224433c83b90f76 0x10dc1cc84b30d22) (w 0xee638887b90f7a 0xad41688929024d 0x1d5c093c08d041a 0x1bdc0a387b10266)))) (q (q (q (w 0xee40948711028a 0x11bc1b9846d0862 0x8f43de8335071e 0x8f422d83ac847b) (w 0x68426d897e875b 0x15342e687cb08fe 0x1eec3de84b30d22 0x1bdc09f8603021a)) (q (w 0x117c39a87c1077a 0xcd43e484370732 0x16dc11e83ad0f7a 0x4fc1d4852c827f) (w 0x49a09fc3730b6e 0x1d5c1d8852d0862 0x51409987350dee 0xdcc1c78679027a))) (q (q (w 0xe6409f8acd0252 0x1ef2093c711086e 0x49e093813f896a 0x121c1538a93095d) (w 0xdbc2ce423d8c46 0x151c25c86b31112 0x13c02984bf0be2 0x1a4c4498915065a)) (q (w 0x22441bc86950caa 0x14e0a384b30d22 0x36c06a817b05c5 0x1efc29d85ed09aa) (w 0x223c3ab805309ce 0x22443d987c10fd2 0x15fc0a384b30d22 0x10741f487930f6e))))) (q (q (q (q (w 0x1ec409f84a707f6 0x49c3e38785006e 0x13b2029c399086e 0x1f141a786af0ee6) (w 0x2b410f87c11102 0xf6c1ee87930042 0x229423683c50846 0x1ecc02983270832)) (q (w 0x129c2cc83730f86 0x1a444488693117a 0x51c1cc84370966 0x1ec43e38785027e) (w 0x221a029c127006e 0xf6c260859d0b0a 0x15a41e2821f0f7e 0x140452985810f72))) (q (q (w 0x1e4c3c284370f86 0x12cc3498893117a 0x4fc0a38399086e 0x49c01b87b10f8e) (w 0x11fc55f405380a6 0x17143e587c1015b 0x1edc09387c7027e 0x51c259869100a6)) (q (w 0x1ec409f84370732 0x14e3888127006e 0x17143e5823d0f09 0xe6421b80370f62) (w 0x1eec09387c7027e 0x1ec409f88f700a6 0x1f1a029c127006e 0x23f447c413f8cf2)))) (q (q (q (w 0x1e1419a87c6843f 0xa9c2da423d8b32 0x128c296436f890e 0x35c36b438f893e) (w 0xeb6031808c81af 0xee624381330961 0x35a1a8c35106a9 0xb9c4b640d781ba)) (q (w 0x16bc1c2832c81bb 0x2ab21aac4830736 0xec18e43e989d6 0x16bc254832d0666) (w 0x18c432686b50a56 0x12aa01dc3550cbe 0x231218ec4830736 0x224c2a6859d1386))) (q (q (w 0x263436486c7049e 0xcce2c2857d1396 0x2de05b854307b5 0xd562a285cd0a69) (w 0x1ee2218c29f1395 0x1cd44d084471472 0x5cc51f81550c4e 0xac01181a3012e)) (q (w 0x10dc06c86d700ba 0x11342ec87c88047 0xb4421887c88057 0x1cd40aa827b0bb2) (w 0x234011818d0056 0x131c3df40238426 0x400f802b89c2 0x14436b80e50186)))))))) (q (q (q (q (q (q (q (w 0x1f043f882d7002e 0x1f0c00387b90322 0x63db84370806 0x30c05f80210055) (w 0x16c0b486d701ca 0x24040d28ab7009a 0x197c27f86090002 0x2b841be84370f6e)) (q (w 0x100c25884ad0aa6 0x17ec44688910d2e 0x1ee41e1854b079a 0x1b4c36486c70da2) (w 0x1ecc2be8007137e 0x3e401b820f0f86 0xcda000c5e30f7a 0x7e1e980c309c2))) (q (q (w 0x1b5c03083230351 0x7e2db84e3003e 0x16dc02d89010c05 0xc843cc401f803e) (w 0x14bc3e5402180b6 0x136c107854502c2 0x152444b87c10a26 0x1d5c447848102ce)) (q (w 0x138c0948679029a 0x14b408687bb0e22 0x10dc093846908be 0x1a44448854d003e) (w 0xae0308428803f 0x13d41e2801f0f71 0x30c1fb401f82ce 0x2fe2ba82fb07a6)))) (q (q (q (w 0x7c21b84450f72 0xac36b80d90f76 0x7e11e87c909c6 0xcdc00f805b1201) (w 0x5343ab81590f7a 0x10dc2898896803f 0x1ee417d84e109a2 0x36404f87bb1356)) (q (w 0x15442ad8583090e 0x173412e8af30f96 0x189c0df822101ea 0x1f240bd81750dae) (w 0x63413d8191047a 0x156431380ee8057 0x138413b86890206 0x9ec17d83d30186))) (q (q (w 0x3643dd40ef8442 0x1b5c07787b91356 0x83c01581ad00c2 0x7c0c8818d066e) (w 0x1d5c094823d0f92 0x138c0ac87bd029a 0x19e404685b7003f 0x1bd4000402b8e22)) (q (w 0x1eec40f84810f92 0x21fc164865e81df 0x237a07ac47f0a4e 0x4342be410388f6) (w 0x15ac42d8792824f 0x586064842a82b3 0x11a439a813d1559 0x13343ab4173886e))))) (q (q (q (q (w 0x4343888173071e 0x10dc23a81590f8e 0x1274230852c8443 0x88621682210f7a) (w 0x14b412ec3031159 0x8841f8849b093a 0xd4418180d684ef 0x71426442c987e2)) (q (w 0x10ec46f85170b3e 0xaa42568899147a 0xb241c787570266 0x153434b88c503ca) (w 0x1b1c368888d1126 0x1ef42be89cb0d92 0x1f243df858504ee 0xfc42b8857505ca))) (q (q (w 0x1ecc23a822107e6 0x16b438883cf0f86 0x7160ac87c7021a 0x237c28b8a310075) (w 0x12b417e843b0f6e 0x22b415582a9147a 0x22342a686590d2e 0x1b442c289cb1132)) (q (w 0x1f243df86c90d8e 0x15c42ba82e50afa 0x1f0c3d983f307e2 0x1f1c08683cf07f6) (w 0x1c44099848702b2 0x88619a87c88077 0x231424380d70ead 0x84427985450a4a)))) (q (q (q (w 0x8842fc85130f7a 0x1edc52087930dee 0x1c4408682fb060a 0x10dc17281590f8e) (w 0x1ec206bc7bd00a6 0x1d5c0a8814b1006 0x88609484ad090e 0x88404b82110f25)) (q (w 0xc1c37b8029005a 0x263417283271482 0x38417e83b4805b 0x54433c42218f6e) (w 0x121c3ab80810122 0x119c39a813d095a 0x1bdc01687c908d6 0x8841938a41060e))) (q (q (w 0x43421b805301ae 0x1b1c2a686c91126 0x49c36886970cb2 0x5643e387110f7a) (w 0xec311402d85ca 0xcca016c7bd005a 0x121c4f8403b827a 0xfc421b862300a7)) (q (w 0x49c3688697005a 0x5643e387110f7a 0x26344018152805b 0x1f1c23187c9021a) (w 0x10dc23283cf02b2 0x29c1ad4091805a 0xf3c2dd82fd086a 0x12dc0ad8678814f)))))) (q (q (q (q (q (w 0xcb402a83990dee 0x15f43688659065e 0x146c18580a70f6e 0xfc42a8840705ca) (w 0xf3c016809107e6 0x5643e3810d0e22 0x9741f8402d838a 0x1a740b94055805a)) (q (w 0xb402a84610f7a 0x5643e3810d0e22 0x12b40a3803a805b 0xee2be86d10d2e) (w 0x21bc46f826d0559 0x16142d988c503ca 0x58202ac65b0c7e 0x178c33c409181c2))) (q (q (w 0x113401d40a78e22 0xc456a83ee81af 0x3e401683cf0d16 0x35c3e48571027a) (w 0x5643e3810d0d3a 0x1cd2093c7c30e22 0xb601681270122 0x1ef2007c00f1335)) (q (w 0x5643e3802d014e 0x24622f810a805b 0xee402983990045 0x38455584870cf2) (w 0x1c4420687c7021a 0x1d5c01684090f7a 0x29e144869a8047 0x121c37b8aab1561)))) (q (q (q (w 0x1c4406f87570046 0x1ef4086840b0f6e 0xb420687c70812 0xb613d82d08047) (w 0x42e2ba83051471 0xfba086c0230781 0x15ac20687f3115a 0x43409f83cf086e)) (q (w 0xe6c55041278e22 0x54e29880a4827f 0x7aa0acc585034d 0xdf428c415b84b2) (w 0x69e545882a82e7 0x71612981cf03d5 0x50457841a38346 0xc4423f88ba839f))) (q (q (w 0x23d444288b083d7 0x298a110c6eb121e 0x139445483c5088a 0x22f423f85850442) (w 0x8860f586e91126 0x5fa12ec26f0e11 0x5fe2bb862712ae 0x9de2ba830109a1)) (q (w 0xa2641980191085 0xfd41f7845f001d 0x10fc56842c987a2 0x3143c64301878e) (w 0xc1612785ee8607 0xc1e3318adf0571 0x12b4258843b0c95 0x2dc1f143238aa6))))) (q (q (q (q (w 0x220c0f288c4816f 0x1ae0e5806a865b 0x58219ac57911c5 0xa0c32041618196) (w 0x606066818086a3 0x26da0bfc2b302fd 0x140c182437d89d6 0xe3e282861e860b)) (q (w 0x1e1a101c5270405 0xd8c22c43b585d6 0x6c60d881f486c7 0x7da033c12d00cd) (w 0x28d402a412d8362 0x256c02d80a880ab 0x92c31941b19592 0x1da4272876683eb))) (q (q (w 0x21a4272885e83ef 0x26bc0d887088773 0x2ac12f85cb0e5a 0x2342718ae5141a) (w 0x1cac2d386b10496 0xf1400c824b03ea 0x7d62c481b18006 0x8d44e680a30ccd)) (q (w 0x10c24b85770466 0x9e43d181a5035a 0x28e046817909c6 0xf0e2298991132d) (w 0xf0c4ae81ff0f01 0x1f8c2c28a0d04be 0x5e400184e30032 0x6c404680030146)))) (q (q (q (w 0x28c2f185068147 0x28e0d8800303ea 0x28c2f185cb0fc9 0x178c1a540a38362) (w 0x2312051c1b10146 0x12242e141b1899e 0xd2e108843283eb 0x205a1e1c44d1139)) (q (w 0xf3641288210f52 0x1f521fac3a10e4d 0x101e3f087d30146 0x25bc0f28381071d) (w 0x10264e588c50956 0x29fa214c0c31565 0xe0c40043bf877e 0xe041bf88c48707))) (q (q (w 0x9e43d181a48857 0x184322427982f2 0x17740518878885b 0x1f244aa83b88863) (w 0x92c124808d0fc6 0x6b2219c8790006 0x10cc395445982f6 0xe561ca874e8867)) (q (w 0x1f8a22dc5df0865 0x118621982170bbe 0xe7c2c6812d059d 0x64c15389110c86) (w 0x1dbc34184390886 0x8bc12f88851576 0x11fc1e2880b11d2 0x1cac0a385c510fa))))))) (q (q (q (q (q (q (w 0x18419388530fc6 0x116c20e80630e0e 0xf5c1fd84310f0a 0x21c400384e30b02) (w 0x1eb4219846111b6 0x2ac0608394873f 0x18402d8699073e 0xf5c1fd8581083a)) (q (w 0x1f8c438800709c6 0x1e142e2887d08b6 0x10cc23088db0f5a 0x43a1cac43110a6) (w 0x256c12c807502be 0x2674162834100e6 0xe6409281910152 0x12c434c822f0502))) (q (q (w 0x22443a78691018e 0x2aec4428437088e 0x21f423f83c5013e 0x51c3c283950b8a) (w 0x1074429845b0fc6 0x16041eb83fb0862 0x236c438800709c6 0x1d63d6843308c2)) (q (w 0xeac16783810259 0x1bb40c982a706de 0x1dbc21c84430c86 0x8bc55d86830d02) (w 0x23a43fa825f110a 0x51c20e832700ea 0xf141eb83fb1016 0x21f423f845b0fc6)))) (q (q (q (w 0x1e1421888530b8a 0x21c400384e30b02 0x1eb4219846111b6 0x1ed425640758e56) (w 0x145c5818196821f 0xcca096c893111a 0x53c256898d01f6 0x1b4434b88f50876)) (q (w 0x11fc19640fb88fe 0x64e0998710829f 0x67655c819d0d8d 0x1ee2117c1471439) (w 0x1e92093c445024e 0x1e1212cc139090e 0x49e2ee87bd024e 0x1d5c12cc2a704b1))) (q (q (w 0xb163e5858501be 0x1ec42ee87bd0b8a 0x1e14093857b006e 0x253c013890686df) (w 0x15ac46e43818abe 0x11fc54d43958f26 0x17fc3e587bf0b0a 0xdc3d881470b8a)) (q (w 0x1ef43c284450af6 0xe543dc80070bba 0x1f0c3c9836f0f76 0x15a44a287b8872b) (w 0x1e4c1ca885b0ad6 0xf6c45f8a72872b 0x1f2c22283c508fe 0x216c2b585c50f72))))) (q (q (q (q (w 0xdc3d881470f0a 0x1eec2ee87bd0af6 0x1c443c9839506de 0xe562b48ac486df) (w 0xa3624088050519 0x10721cfc69307e9 0x9643ab83d701be 0x1e142c2836f088a)) (q (w 0xdc3d885dd0f7a 0x1dcc1cf43f58af6 0x220c14f8660873f 0x8c3dd847f03d6) (w 0x17743de83f50f72 0x1efc3e087b70f0a 0xe6c18789128047 0x1944353878887eb))) (q (q (w 0x13c1ae816e8863 0x1ecc218832f0f9e 0x51c27383f50972 0x1ef42bd80370f62) (w 0x1454269435d8bba 0xf2c46144318742 0x18741ae443388ee 0x1f0c1fa8431069e)) (q (w 0x10cc27384b90f66 0xdc3d88785028e 0xd762ee87bd0af6 0xe6c25687fb1229) (w 0x10e627384b908fa 0x1a4c02788bd016d 0x110e0a3822f1232 0x5ba011c023110d)))) (q (q (q (w 0xc5430e832f12ca 0x143405b834f009e 0x12e43d987c3154e 0x51c27383f5073e) (w 0x15ec01b87b10f0a 0x151222dc5dd0f7a 0x131c2898169069a 0x19cc35386a31462)) (q (w 0x13f4108845b0cda 0xe641d286f70f26 0x25141cf83f50886 0x1f0c20681270f72) (w 0x1ef4388814706de 0x15ec01b87b10bba 0x1efc27384b90f0a 0x1521a6c7c10f6e))) (q (q (w 0x964221c47f03d6 0x10cc1ae85850b52 0x1ec40a387b30872 0x139c218857b006e) (w 0x1e142ee87bd0972 0x21044d18a3086bb 0x11fc0f585230a2e 0x10ec44384e70b0a)) (q (w 0x1e143d9843106ba 0x1ec42ee87bd0e22 0x139c25c857b006e 0x1eec3f487b70f7e) (w 0x21021aec7c1069a 0x101429180f50d3e 0x221c2c2847f03d6 0xfdc39a8161006a)))))) (q (q (q (q (q (w 0x1f0c21b843b089a 0xdc3d887bd0f66 0x1f0427387850af6 0x1eec01185630aae) (w 0xdbc2ee834d083a 0xd7417682e905ca 0x16a2011c7b70f7e 0xa3444381470886)) (q (w 0x1ecc01184390866 0x1ef438881470f0a 0x15ec01b87b10bba 0x1f041a687bb0fd2) (w 0x1edc3df835d05d2 0x1bdc108892a8047 0x25fc36b83a502f6 0x1ef423f80db01aa))) (q (q (w 0x222a07ac4ef0bba 0x3d43ab8259089a 0x17143e585850f26 0xfec3f4841d07ae) (w 0xdbc3c287b30f86 0x1ef438881470f6e 0x15ec01b87b10bba 0xb143de40238046)) (q (w 0x15ec01b87b10bba 0x1e1401187bb024e 0x136c49e40238b8a 0x1c443847f0596) (w 0x1c440a387c30f26 0xc9c45284130f76 0x17743de836f0046 0x1e142bd80370f62)))) (q (q (q (w 0xc142d040078f82 0x12c2011c5850bf2 0x84404640378736 0x49e15389ce81eb) (w 0x16720f5c0070c09 0xa3622484ab06ca 0x6440c6837b0105 0x18c0398669012a)) (q (w 0x1382031c399010a 0x1040b080e307a6 0xb4413d818d1202 0xcdc17d86890c4e) (w 0x83c03186f70002 0x7ac3d887b30f86 0x1c4438b87b70226 0x1c3e383fb0f82))) (q (q (w 0x1ee437a8553011a 0x4cc25884371356 0x13d422687350902 0xfec40f87c90e22) (w 0x3ba000c0070f8e 0x40aa86f7003e 0x1c5c22687b70e6a 0x1c44046813309ea)) (q (w 0x12040f587b10f82 0x1f1c1fd881f0f92 0xac0ae4001800e 0xf0200fc0070f8e) (w 0x15f444784db0342 0x1a54448854d11ea 0x207c3e480010d22 0x7ac3d887c107f6))))) (q (q (q (q (w 0x1e92000c0070f8e 0x16142438a6905e6 0x83c2e684450f96 0x1ee411e87930f92) (w 0x1ec400087bb021a 0x8f43e4402b83d6 0x20e24383c080c7 0xaa077c1eb0f62)) (q (w 0x6341aa402b8326 0x293c1de807306f6 0x84c3db808d09c6 0x15f40e484c106d6) (w 0x23d42d088c91572 0xf1c28988bd1126 0x2f434986950a92 0x1ecc3e184ad150e))) (q (q (w 0x4a400387c70f82 0x111c03187111276 0x1ee401581550e6a 0x1ec400087bb021a) (w 0x1ce37b80ef03d6 0x44c253801f0af9 0x21401580070f8e 0x20c256401f80e6)) (q (w 0x1b4434b8063088a 0x1ee40158129003e 0x1ec400087bb021a 0x5c17a400183d6) (w 0x17f41e0401f81aa 0xb5c1a783fd0a92 0x1fc43fb801f0be6 0x1ec43e087b30f86)))) (q (q (q (w 0x1b1c2a6889103d6 0x43ab843b0892 0x1ec44e2823d0f92 0x27143d8401f83d6) (w 0x7d407d402b83d6 0x161414685a100aa 0x1f043d987c30856 0x1b24449800103d6)) (q (w 0x1f24363854d1122 0x1b4434b84ab047a 0xac1e080070f8e 0x26540f587b1003e) (w 0x116200fc0010eae 0x35436b402b80c2 0x2ae43db820f0056 0x1e4c06d833709c6))) (q (q (w 0x1f1c3e0801f0afa 0x1ec40008757000e 0x178c3de400183d6 0x60f587b10002) (w 0xa1c000400792ae 0x1561b48948803f 0x255c09183351489 0xd440cd40638af2)) (q (w 0x18a039c5790432 0x2bc039818d0322 0x20e0628a4480e7 0x15e44e883ed0465) (w 0x2f62238834810b 0x2077c6cf100d 0x1d441a410d8ea6 0x11141ee4123908a))))))))) (q (q (q (q (q (q (q (q (w 0x22f4349805282c3 0x7ae2c2889a8327 0x12420fac47f134d 0xc8419e423d888a) (w 0x9e624b8278850f 0x5dc11d899f02b9 0xba61248000858b 0xbb6446861b02dd)) (q (w 0xbd63a080a30e7d 0xba2190c2490e31 0x45418042e98232 0x21bc256828d0812) (w 0x15342c284871396 0x72436886970d8e 0x15f436488930bf2 0x136c2014115888a))) (q (q (w 0x2180c1a10393 0x1cf4124833794b6 0x1e94222844d1026 0x121c099829f0b0a) (w 0xadc41282b50ebe 0xd342ec8822869b 0x209408a875e869b 0xa442e6814d079a)) (q (w 0x1f9c1078a0d05a2 0x296c4098285102e 0xd3640b834d0f36 0x97c01d8a0d0521) (w 0xd4600085a908fe 0x1d7c148848701ad 0xd4440a80df12aa 0x11342e688250f36)))) (q (q (q (w 0x41a6873d027a 0x1c642ec88230642 0x178c2ef881d102e 0x15141de815c8523) (w 0x234089820f05a2 0x6d4271863d055a 0x144c14f81e50076 0x141412f827504ce)) (q (w 0x248444b87a50a4a 0x3e42c282c7151e 0x9e45064113827a 0x29b435384dc82bb) (w 0x9d413386c712de 0x2b344c6857d0eea 0x20f441d84b909ca 0x11e423f85850fde))) (q (q (w 0xb1416842798906 0x38406f80d90eba 0xa7c4b78a88858b 0x1dd413a82670d8e) (w 0x26342be84b9058a 0x1d6c3b48767159a 0x9e406f82e903ee 0x161410784ff02ba)) (q (w 0x26423c8487027a 0x178c089834908fe 0x44e2d680010522 0x1d0213cc5ad0691) (w 0xb1606f85e9050a 0x8ec174c0d90eb9 0x1ed439780e1050a 0xb140a687408643))))) (q (q (q (q (w 0x9e4107832101be 0x9e62d6848708fe 0xea08bc285022d 0x1d1c3a4874509ca) (w 0x1e940f28304858b 0x4cc5348a8f112e 0x1dac19943218b0a 0x574162811703ee)) (q (w 0xc84000820f09fe 0x8040fc41f7858e 0x7e639982b5022e 0xb1c19087550002) (w 0xa44089827903ee 0x1446741138002 0x83c06d81170e7e 0x111422681f90432))) (q (q (w 0x1e7208bc0010226 0xaac46f41f7941a 0x1b244e5812d0552 0x12e40d384e50406) (w 0x20bc0fb882b105a 0x1a1a0d3c4870fd6 0x1e7411d80e101b2 0x69c52d8827050a)) (q (w 0x69e52d82850ec2 0x102c0708a7b07e5 0xb820fbc579079e 0x15e41f984170066) (w 0x7e61e980e28067 0xce44f6818d1201 0x255c01981f912e6 0x29ec4b482370472)))) (q (q (q (w 0x11340fb85790432 0x16c2f54033886e 0x69c39f80330e66 0x1114226843b022e) (w 0x414881130892 0x48c03987ac8067 0x5741dc4073908a 0x20d2089c4e30f5a)) (q (w 0x384398806312e2 0x1eb408980730432 0x8ec5144063827a 0x18c3a78a2d0f5a) (w 0xcc03980df14ca 0x1c2a019c5ad0002 0x44e38e806381be 0xb1c1998003090e))) (q (q (w 0x296c38d84450e4a 0x1c3a08bc0010e12 0xa1408b85a7141a 0x44a08bc0010e12) (w 0x10220d3c48708fe 0x224c2a68697051a 0x1b2436386d101f6 0x26342be827504ce)) (q (w 0x1c3a07dc44d0b0a 0x7de00084f102ba 0x80e07080d90d89 0x4bc4b8871b02c6) (w 0x3ec38e80df0e16 0x45c0d381f70b4e 0x1c5400082c70e4a 0x272c179898c822f)))))) (q (q (q (q (q (w 0x1114226873e82c7 0xcc08b872a834f 0xe3400140338522 0x4643d041179052) (w 0x15dc2bc811683ef 0x8640fb896684f3 0xc6c41442c584f2 0x8dc12f81191362)) (q (w 0xb1436a809f12b2 0xcd213cc2790432 0x66c02386d503ee 0x143d042c58432) (w 0xfec13c841f058a 0x8640cd80470e3e 0x83c27f8aa4800b 0x7dc4e687a104f3))) (q (q (w 0x1441c80d90daa 0x1610c819b008e 0x16c119809f0da9 0x13fc1028171085a) (w 0x143d082830412 0x177c01988530002 0x1eba002c2910bc6 0x66c4ab818d0b9a)) (q (w 0x2532019c2190506 0x11e41b803d0af2 0x138c0f3815d0f5d 0x273413c87ae82bb) (w 0x57400188470236 0x17341488033008e 0x162ec8001000a 0xf52019c8eb1071)))) (q (q (q (w 0x18f415640478892 0x5ec046411b836a 0x66e46c881282bb 0x18aa0dac9350805) (w 0x66c41341f784da 0x1cfc06389c08337 0x641188074840b 0x40658a7c8413)) (q (w 0x2160bc80848463 0x962136c3d10711 0x97c50742798b0a 0xa4622289510507) (w 0x1d02156c14112c5 0x1f52162c7d504de 0xc4a179c7d30032 0x10f431c43138022))) (q (q (w 0x103440a431b88ee 0x1b9425643218832 0xd262ef87d08667 0x6c6448854d0361) (w 0x285a1a6c3c711bd 0x37c3b34351890e 0xf1422283da86bb 0xa16142800086cb)) (q (w 0x2a3a12bc2570b2d 0x25cc00043698a92 0xdbe4b3800086d7 0x100c3c784db1219) (w 0x111408a898c86f7 0xe3629289468713 0x20dcc1b90001 0x10ec21940cb8196))))) (q (q (q (q (w 0xf0623e80368773 0x248210ec21d0001 0x3721e6c5870876 0xd7c00040dd917a) (w 0x14dc1378a1086bf 0x1b8c4a043d58b82 0x184c08043db8cee 0x21f6c45307b6)) (q (w 0x8d4000417182e2 0x8e611c8000846b 0x20bec17d0001 0x8cc0004237846e) (w 0x8ee11d80008467 0x2067c223019d 0x30400040c7818e 0x31606280008183))) (q (q (w 0x2066c0cd0001 0x15cc00043f38ada 0x10162bc800087fb 0x2204c5770001) (w 0x864000417782ee 0xa6e111829a8433 0x210dc21b0001 0x9fc000427d84fa)) (q (w 0x5e60bc800084ff 0x61a0c1c2230305 0x88c14b41878446 0xa561118294852f) (w 0x2147c28f0001 0x2534000441f9142 0x10ce4fe80008863 0x221cc9310001)))) (q (q (q (w 0x249c000443d92b6 0x111e45780008887 0x222cc9cd0001 0x1af4000445b92d2) (w 0x118e48d800088c3 0x2232c9d30001 0x77c00044678ff2 0x11ae517800083bf)) (q (w 0x2236ca330001 0x227c000400b8016 0x11ee3bb800088df 0x2248ca7b0001) (w 0x18b40004125824a 0x126e111894e892f 0x224ecae50001 0x277c000449f894a))) (q (q (w 0x12963c880008947 0x2239c4730001 0x166c00041198232 0x12be56480008953) (w 0x216dc2db0001 0x239400044b3941a 0x12de4708000896b 0x20c2c1850001)) (q (w 0xbfc00044c7925e 0x132611186b085ff 0x2069c0d30001 0x153c00041818302) (w 0x133e111868a899b 0x220bc4170001 0x254c00044d3926e 0x6ee0dd800089b7))))))) (q (q (q (q (q (q (w 0x219ac3350001 0x5fc00044dd9302 0xb2611182c882ff 0x3a181c3030001) (w 0x2044000400f8446 0xe06111838089db 0x2277c7f50001 0x1cc00044f59316)) (q (w 0x20e041800080e7 0x2102c2050001 0x88c04d4085810a 0x614880008137) (w 0x88e06d80d50d81 0xa4605780190ec1 0x13f630b80e70bcd 0x7da232c46509ad))) (q (q (w 0x225448241f784c6 0x268c2d14263889a 0x15240e745019462 0xbc41d7876c8a1b) (w 0x1d21d7c54d1122 0xbd43a640758032 0x147c27884d085eb 0x5e426a42f985f2)) (q (w 0x1e541a344f989f2 0x1a8c49c451989e2 0x147e2e687d48a37 0x11c41ef851d04ed) (w 0x260c01284ce84ef 0xeec1d4827707a2 0xbec1a1833d06e6 0x159c192437389e2)))) (q (q (q (w 0x129c1b983fb015e 0x133e01584ce8a47 0x91c0468713041e 0x13c4267452b89e2) (w 0x92429544cf841e 0x276429187ff02ca 0x941c089828a47 0x288a1c0c2fb00c2)) (q (w 0x148e29182490bc6 0x280a0cfc19f0305 0x14ec26a452d890e 0xbec012802f068e) (w 0xb7a0b2c16509e2 0x5961b9816501b2 0xc942b385e308ad 0x1ca40b28373068f))) (q (q (w 0x67c2a245318a46 0xbc1c981e914de 0x18ec28e812114be 0x13c417d853108ba) (w 0x4860b2852306e6 0x1ca40908877068d 0x594291837305f6 0x17742e885668243)) (q (w 0xdcc0b28121064a 0xbe41fc84708243 0x18ec04d855f00b6 0x2400782c91306) (w 0x13c417d85750242 0xf4c2de80ce801f 0x3c1f783f10abe 0x3e27882fb0aea))))) (q (q (q (q (w 0xbe402d8a710021 0x157c1e8849b05c2 0x15d41f7874b0852 0x26e00784f105f6) (w 0x126c17083a90041 0x13c417d83d30626 0x441d482868043 0xcf429d84d0819f)) (q (w 0x260c06182df05c6 0x117c06785750042 0x13c4007809b08d2 0xe0428c412185f6) (w 0x3c04d845f0242 0xd5a007c4f105f6 0x157c18980cf05fe 0x32c17b898304da))) (q (q (w 0x3c0dd84f10aea 0xeec13b409b85f6 0xd5c170833d09a6 0x6ec27882df06a6) (w 0x26e04d82fb001e 0x33e06783b30161 0x48617f855f08dd 0x48417d80cf0135)) (q (w 0x6aa04dc4f1001e 0x12c04684f90a7e 0x4841ad80b1008a 0x13c4007809b0376) (w 0x228c1a1404585f6 0x48404d835b008a 0xbec278800f0376 0x1160bc808c801f)))) (q (q (q (w 0x53c2fe844906f5 0x1c8c208847f0342 0x15f4124871d0e4a 0x22442a688f50d2e) (w 0x161436c86df0dc2 0x1c2c06d835a8097 0x12c41db81370186 0x1bc4384847f08be)) (q (w 0x26e48282490e3a 0x1c74391847f0601 0x153447a857d0492 0x26c34886951122) (w 0x14ec26883df0096 0xe6420584f10aea 0xbec1d483b3077a 0x5e4007841901de))) (q (q (w 0x5e2025c08d02f6 0x1c4a04dc08d0492 0x26c26480b18b9a 0x12c01e808d02f2) (w 0x26f426a404b87ae 0x23419d84f10096 0x1f8a025c00f05f6 0x1cac124824b0952)) (q (w 0x3c025808d0676 0x2bc42680d28097 0x23419d84190096 0x1f5a025c00f0816) (w 0xcec124824b0952 0x3c20a804b0e3e 0x105402587a08137 0x2762025c09b001e)))))) (q (q (q (q (q (w 0x1f5a04dc00f082a 0x26c12580850232 0x3c20a871f09e2 0xd5c02d8376810b) (w 0x33e02083408137 0x3c20a80850f41 0x34e03987e2810b 0x225a010c3d10041)) (q (w 0x3be2c28a8f071a 0x15340d081c90e45 0x97c2d086d91122 0x3bc09482d102c6) (w 0x189c396847f0b0a 0x1324389820f0b9a 0x13c438e80af0e56 0x214025800f0816))) (q (q (w 0x92417d8689086e 0x4862dc8194810b 0x2952042c0850119 0x58e29784ad08ea) (w 0xfac04282db0119 0x1b12042c00f05f6 0x59612480db013e 0x128421a80f702a5)) (q (w 0x14bc52a40f78b26 0x241c1a0800d0722 0x240178025038e 0x13c417d80f702ca) (w 0xf9c042804b0816 0x29ba07bc2c3001e 0x134426a85610242 0x15d40db86890a42)))) (q (q (q (w 0x3dc02584f105f6 0x33e02480ce81ef 0x12c090c4f105f6 0x3dc007840b11a6) (w 0xbc04f868c81ef 0x1c4a0a9c4f1120e 0x16c12484c91202 0x14840c181530322)) (q (w 0x15d448384d1005e 0xd5202dc4f105f6 0x83c39880c30136 0x2bc046852b0bca) (w 0xbc26582490e3a 0x105420c84f105f6 0x3c20580f70096 0xb8a017c05b0ac2))) (q (q (w 0x1c4c061836d0322 0x13c404684c90a56 0x14aa017c02f00b6 0xbe124802f0192) (w 0x241c17c815d0041 0x15d401783b709c2 0x8604284f105f6 0x84017c49d0119)) (q (w 0x216010804480b7 0xb8a04dc4b30119 0x3340428907019e 0x12c010805b018a) (w 0x234a010c4f105f6 0x12e24f818105e2 0x158402dc0c50471 0x2140c08808810b))))) (q (q (q (q (w 0x106401085750242 0x2162788907001e 0x30e07280ab093d 0x14fc025897b0f55) (w 0x8426a80850676 0x13c4007840b0832 0x5e43d5404b85f6 0x8400784190096)) (q (w 0x22a42ec84568097 0x106401083d7064e 0xf62042c04b001e 0x4f414b80cf8b52) (w 0x10dc421885101f2 0x151207bc25f10f2 0x115c13d82010a66 0x117c2348a5f0ef6))) (q (q (w 0x13c426580f70e9a 0x10541eb83271152 0x106401080850816 0x22a207bc04b001e) (w 0x282c3b6412188ae 0x16a40a281330e0a 0x9ec10085cd10f6 0x4140838a5f0ef6)) (q (w 0x41612f843708be 0x48408282550535 0x22a42ba80f705f2 0x105442883d7064e) (w 0x21e41f2840b1086 0x3c20c8021010a 0xa5207bc1d10096 0x165417c8471020a)))) (q (q (q (w 0x3dc2ac842f04ae 0xc9c454857503a2 0x210c20a885107ae 0x8404288790816) (w 0x3de025800f0832 0x4143a6813d019d 0x97c43c843710a2 0x21ec34b8162819f)) (q (w 0x94c2d486e10ef6 0xa540a3836108be 0x148406788a7052e 0x71c48384d50a26) (w 0x13c417d825f01ee 0x21441eb83271152 0x10dc2058843082a 0x1064010808510f2))) (q (q (w 0x1572067c04b001e 0x4cc382876d0426 0x11fc44b8129028a 0x1f842e6887b0b0a) (w 0x13542898521048a 0xc9c45484f105f6 0x210c20a885107ae 0x21443c84370816)) (q (w 0x12c00784190042 0x17c0c140cf819e 0x1c143b6834b0426 0x297c09481450266) (w 0x83c046405f8ef6 0x1d3402f80ef01ef 0x297c23f85850366 0x514049870480bf)))))))) (q (q (q (q (q (q (w 0x74c07783970252 0x1dec02f81cd14de 0x1d3422f846914be 0x21ec2c2847f0366) (w 0x22a427885cd086e 0x105442883d7064e 0x21e4025840b1086 0x3c20c8021010a)) (q (w 0xc9c4548457019e 0x3c20c802107ae 0xc9c090405f8096 0x3c20c802107ae) (w 0x1e0c4f340858096 0x6cc3a680bf1012 0x173443d858508fe 0xc9c454817b041e))) (q (q (w 0x210c20a885107ae 0x176443c804b0816 0x84278805f010a 0x843d5800f0832) (w 0x1eaa049c00f0832 0x33e00784190042 0x90c01580bf0331 0x3c20c8627099e)) (q (w 0xedc2b0804b0042 0x1354290805f120e 0x83c27882fb0126 0x232007c085019e) (w 0x834046402180c2 0x12e15a89768057 0x155202fc47f01f5 0x121c1d54085874a)))) (q (q (q (w 0x2fe0fe808c8127 0x33e4108abd1085 0xe601c803f06f9 0x19ca01fc1770119) (w 0x181c17584e70a36 0xf4c25d84da81df 0xc0c362849d021a 0x101410c82430322)) (q (w 0x1044bd40fb894a 0xaf41818171040e 0x86420280fb08c2 0x2ac17283e081f7) (w 0x1cea082c49d09f2 0x1b142d3800301b2 0x81c21681a50322 0x41e27f824702e2))) (q (q (w 0x237c23a82a300ed 0x198c2928385014a 0x90c39181890142 0x1c9438a8107057a) (w 0x145c39082470432 0x144c08287210a2a 0x16942c185490b0e 0x224c35385a1144a)) (q (w 0x1b243638615117a 0x114c13782470da6 0x2862d3821e80ef 0x23d41a28ad70e31) (w 0x27dc1e186eb0e3e 0x3ec385872d054e 0x36c02480410e12 0x2bc18180cb0e56))))) (q (q (q (q (w 0x1263898247011a 0x122052c5a70005 0x1c4c12380cb04ba 0x8dc024c0af0e56) (w 0x864052871b080a 0x91c04684b30e42 0x114c05041058e26 0xff4055872b04de)) (q (w 0xdbc38d82330e12 0x1b1425281770476 0x41439d80e101b2 0x91c10c808d0966) (w 0x1dc38440a18e26 0x15f4108843d0de2 0x13fc03081ad013a 0x2634307872d0e32))) (q (q (w 0x5dc12f890311fa 0x196c1764061848e 0x12e417584950d92 0x1c8c38c89cb0afa) (w 0xa7c16084ff0e5a 0x6340ff89a1034a 0x1c24257843d0472 0x184229844f087e)) (q (w 0x1cec07087250e2a 0x91c0bb80170432 0x23407086c50142 0x1cec06f870b01b2) (w 0x63412840618e26 0x184395846308ce 0x38406c86c50b4e 0x91c04680a50e76)))) (q (q (q (w 0x18639080a10e26 0x129405782030e75 0x12d41214077848e 0x169c2be409d8432) (w 0x1cb44fb86eb11ea 0x282052c09d0143 0x1dc39580a181f6 0x35438582030e3a)) (q (w 0x18438d84a50d8a 0x3ee389808d048e 0x3ec23d818d0149 0x1cac36280d50e16) (w 0x80c38e804900ee 0x2341238219094a 0x1c84030871b0e26 0x1cb42718126814b))) (q (q (w 0x86423d809d0152 0x10438580a10322 0x1c7402480a501b6 0x129403b872b0406) (w 0x23439080610e36 0x6a2024c713048e 0xcaa030c1910082 0x1843628031004a)) (q (w 0x12740bc84f3013e 0x1c4c123808d0092 0x1860d182428093 0x1ca42d38a43160d) (w 0x1764395829f0bbe 0xadc39682b50e16 0x1c642748a4280ef 0x1c7c2ef800f0e52)))))) (q (q (q (q (q (w 0xa7c03b87230bc6 0xad438582b70e5a 0x1bc203bc5d90e56 0x4dc13d81d700de) (w 0x2343d2870902ea 0x16145158521123e 0xa7c38d8445090e 0x1c2c31382af0566)) (q (w 0x1dc15b872d056a 0x2c1c0bf85d90e56 0x2762d3838880df 0x178c38f85df0e52) (w 0x1cac03b871b00de 0xad4396870b0bb2 0x124037c715056e 0x27e2c388fe80ef))) (q (q (w 0x286191813f0205 0x1d3a052c4e7109d 0x2a1a054c1a7017a 0x286c2d940bd86d2) (w 0x40e28f884681f7 0x232082c795067d 0x13a43614107835a 0x49e0b8808c8243)) (q (w 0x1e7a09fc4f70119 0x5434286dd0242 0x4861b28074802b 0x1e2a0a9c47f1395) (w 0x1b1c2a6848f0856 0x46608c808c82c7 0x98a0b2c29f13fd 0x23740464171890e)))) (q (q (q (w 0x5e60d4808c82eb 0x23ea0bdc9010119 0x4f4491417f8166 0x6340304183889a) (w 0x119c1b7802508c6 0x1860bb821907fa 0x242c3b281310e3d 0x6bc287871e82ef)) (q (w 0x6561e288648313 0x1b422c80f30211 0x426125804881e7 0x51c3804199858e) (w 0x52438f419f8de2 0x23c12141498286 0x1b415d843d004e 0x9e22d82370472))) (q (q (w 0x1ca425786c507e6 0x9a047c0f90432 0x21443cb83f3018e 0x36c06a808f028e) (w 0x8640bb8149033e 0xefa013c1990252 0xbc203fc07f00da 0x1fe03f808f8bba)) (q (w 0x10f404780c701e5 0x4c4394407f80fe 0x1fc2ee808f8eda 0x1fe0cc8129004e) (w 0x12bc36284ef0119 0x4d438580db01aa 0x3e439486f107e6 0x1c12079c07f0332))))) (q (q (q (q (w 0x1fc07981430bba 0x232013c0270332 0x4ec394407f8322 0x49c21840f38e9a) (w 0x6642ee80f28263 0xba2013c0270312 0x1d8c04680e100c2 0x1dbc2e8876d0522)) (q (w 0x15ac42d808c80c3 0x176434c40f3881a 0x1b142e884de826b 0x4d634c81350d1e) (w 0x88a09dc4910409 0x265c03a414381be 0x5260a4819e82ef 0x1d20c4c2cb00e9))) (q (q (w 0x269c03a419183ea 0x68e4d58074833f 0x11920d4c5030835 0xb7426641ad8812) (w 0x6ee282890c836f 0x35a0e3c503149d 0x139418340d78492 0x73611e80748393)) (q (w 0x2320e8c3cf03f1 0x7fc04641d7840e 0x17602e808c83d3 0x23202cc0590119) (w 0x63c046418d831a 0x6960d2808c831f 0x135a046c1ab0119 0x2320d5c409008a)))) (q (q (q (w 0x9240d541f581ee 0x1b142e782dd05c6 0x1a3c12281aa83f3 0xb8c40486c50bbe) (w 0x7e60fc85cf05ba 0x92c12480050d1d 0x20341d68a3a83fb 0x8060fe86c483ff)) (q (w 0x11ec1b583d50b51 0x4d42cc82dd0432 0xd5c1ad835305c2 0x1adc0a3818d048a) (w 0x177c2e286d50d1e 0x28544c386c10bba 0x54400a42039012 0x1d7415882d1029a))) (q (q (w 0x263407b848704be 0x199435b85e50076 0x202436a81350b32 0x542e68830802b) (w 0x49c100832709d6 0xdac0fc866b15b2 0xd6c1a982e105ba 0x4d440486d506ae)) (w 0x2b 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1032479775533247790653549084724),(1,66527433515093),(2,106110992842804),(3,106115557081140),(5,8412688192242478899252),(6,119860593524869),(7,15369674953),(8,119860593524871),(9,119860593524883),(10,614085967190503185195876778036),(12,16979255381),(13,4612122919274128515092),(15,139101174472756),(16,13490004101),(17,7707630123939939599821518391328796),(19,4362502177),(21,12953460881),(22,7121298993149788815517),(23,15369142324),(25,1139533865389334624),(27,12986944728737727979552),(28,99136381775375726545264647),(29,21104030033899525819792412865741619225),(30,139649050722388),(31,11074052148),(34,15369281588),(35,2576175538225075449395465035399212),(36,12885893144),(37,869298093987979409),(41,12987079838376688607257),(42,1711436586065436741),(43,21763099804354644795244548),(44,9731907719),(45,9002970472558433034292),(46,9731907717),(47,172884214037704915515739414656665107464221),(48,86869740519454),(49,14428651544),(51,386578382959305066761281567924922548912145),(53,1207024624592855044),(55,12953575448),(56,7563957791726800871560),(57,9298122889581065871412),(58,8322211925),(59,12818784280),(61,12987070831176427577376),(62,38551952828461553868751357334133022856),(63,1368199),(65,9298118361792853803060),(66,12986944728737325260817),(67,12986944727637813633041),(70,127555161342088),(71,1116979577060073505),(72,66196547657539709675143308),(73,1720444883153936415),(76,876630),(77,15369470004),(78,4624703864185955755168694620381208),(79,1711436583985127484),(80,3925101313739088668212658934113614508121653279),(81,123703179010133),(82,13134568225872584286281),(83,1589788262325714952),(84,1135023664799686749),(86,15237582618668124790857),(87,139102516093015),(88,17113284632),(91,6896281736338326593711902633959430),(93,136352394838112),(94,314470019017617731374547206164),(95,12953460911),(96,86321663205428),(97,84633256720428729542844424),(98,117107988783156),(99,86321663090740),(101,117108525670452),(102,117107988668468),(103,103372308125991633848950878),(105,9298122851647712919604),(107,2576175541247500710423878523133977),(110,15385021453372368724041),(116,2150128559605231334346751075393563),(119,31133566511757490439618580),(120,7121298999746992775313),(121,16711868629),(122,1450129),(123,1581233),(125,38387896201690913408540698),(126,37480722203628425615786021),(129,117656200593472),(130,65894427067769522454855813),(131,127555161325704),(132,12885893185),(133,8449599695888791535749),(134,9408969986661927780404),(135,106394844035934000012558368),(136,66498779238544706290983045),(137,5771608088),(138,2576175541247426891915787344781343),(139,8412724220484440031319),(140,12953559092),(141,32038895686787773401235486),(142,309521885785499995704404811836),(143,136904567349449),(144,1531277205459083332),(145,138552828133500),(146,12751790132),(147,11611185204),(150,126035202730826948493983789),(152,134153036472372),(154,80273342496892),(157,671110017394835484),(159,16712016101),(161,10671390806),(164,123154966519841),(167,14093884498192760496175),(169,38388007003775639711572030),(172,38388006895683748143300637),(173,105015240130715),(174,15369281669),(176,12544348973407935283220),(177,4204022622071227701919227094065830941015220294),(178,57730893922596551362576416),(179,3579082729299630088217),(183,881501563393400308432514744324),(184,314474552489378214395135647773),(185,108211478896886720404004943),(186,136905573990601),(187,1531271707766267929),(188,127554490237064),(189,110513871962248),(190,95118292983860),(191,37783396443444093938540569),(192,1044961021926613044),(193,37783433305404295186980889),(194,139102516387892),(195,1026915284114505781),(196,4685909891720541683777),(197,995412629462950021),(198,1433767),(199,11745419399),(200,4685909891720541372436),(201,12581251468755078471705),(202,38388006850642804872552468),(203,1711437685778645052),(204,991297),(205,1121513969188143188),(206,544992185599803465),(207,3579091736499086163988),(208,14093884498193632993367),(209,436896998315253785),(210,127555161342116),(211,954848891298914397),(212,4021840609816753848364),(213,1044961022799544372),(214,8560320682279046381620),(215,85768417058849),(216,1022576860456655824562393112658),(217,37783433305411991298613273),(218,3579091739247999762464),(219,532358347629451407802459988020),(220,1013428127953821748),(221,33551455035463848864268334),(222,124826276812127629019258942),(223,12483674284),(224,14020088513049668231213),(226,12819341489),(227,32946918338680239438708780),(228,906280312266878369298641436742),(230,572010484829167648),(231,4612235510914549817373),(232,117112149622918),(234,13208364209366677250121),(235,1450157),(237,4685909879624235917343),(238,10551960975468025610271),(239,134698496589876),(240,13208337187768711503919),(241,487302462271852093208375145450702344044550),(243,1144039658134380649),(244,1450159),(245,4686036004055584063548),(246,16040476847),(247,102762421323924269040902169),(248,8781442908838572581009),(250,127556302192776),(251,15089999660526313381934),(254,5387052824449144913945),(255,110514207752337),(257,64381461764598844277850137),(260,1531277205459083284),(261,7416370328337436999816),(266,139648648118398),(267,138546787131445),(268,1466420),(269,12550823988),(270,12013690932),(271,37783396443447943907213332),(272,7768700182563646550120300613918744),(279,106390084249001693230407705),(280,959372834509135924),(281,103365100077108),(282,1098981675118133300),(283,1098981675118002228),(284,1098976176620339252),(286,4686035998007800537120),(287,831925025839625061987854589985),(300,4686022487209253806111),(301,138555311210687),(305,314474552489441279634735104029),(316,4686035998008135917599),(317,106115557081245),(318,103916399468596),(319,139100906020916),(320,13355860100),(321,15385435806529326063684),(322,106115556941876),(324,1139547059529613432),(326,114860939934234693262360653),(327,139100905906228),(329,123151745294389),(332,136354542321728),(334,4685909894469455093780),(342,29319587432472646057697300),(348,13208364209916567396422),(349,12819202207),(350,17114325164),(354,7896071240446439505981),(361,80273342496835),(362,262473514794756239832910438404),(363,262474421489161483201370275844),(366,108311694327940),(368,116008275722372),(369,124804368744580),(376,136350113235064),(377,1139528367697559616),(378,9150598488138068492316),(385,959348643239198744),(386,32945590051500394952376348),(388,1026937276964839556),(397,436899197472735261),(398,12987079838376689000521),(400,1121515618521759816),(404,138555176222816),(406,1720444885033271343),(409,38387453493361539474243616),(410,117110606028852),(411,117110941655092),(420,136902620020800),(422,2150145892881844370974055009206316),(423,15053020595190753755202),(424,7932964712649061032000),(429,120406322233476),(430,125358754791454),(431,136901815214132),(433,2515281262251981731508037960089628),(437,527425932572828993108897931316),(439,1098981675117879348),(440,589330793883514454853947883652),(442,7564052382712339865754),(444,1540287703248609299),(449,1720444885033148487),(453,129661352860747545828704270),(455,4095636594410358423596),(458,16711983320),(463,37782658542155949306093600),(465,15237506058024617959494),(467,107598382910851810972835861),(469,1720444882952609823),(470,13490069641),(471,124830741054816000081059905),(474,126034354072506568654004260),(476,4612122917624860950560),(480,12986944724889437282336),(486,4612122919274396745760),(492,136352394887288),(493,15938549880221713530900),(500,36573732722546268940345376),(502,37782068079683264107937804),(505,16712114228),(506,257522661590296898781246423072),(510,16980549684),(514,16443416628),(515,9150598488138068787264),(516,16443547700),(523,990910679572701236),(527,134698496884788),(530,38388006945224996063715360),(531,3579078225700204052500),(536,134153036398644),(537,136901815468084),(540,139098758094900),(542,103915527053364),(545,136900204724276),(547,136904768684084),(549,12986944719391476154397),(554,2150173130585465956269840052797468),(555,136352327180313),(560,623995531359238160629116338228),(561,139100905914420),(565,139101174136884),(566,139101174267956),(569,37783396429939893804277812),(573,959364588843016244),(581,16979525696),(587,1031422181739896884),(588,2555846082063747991168796903096350),(593,37783396429937145025208372),(599,671110015247155224),(603,1098981673708707892),(605,1868003),(607,8376892688969767052955846304800777),(609,1117002666804584549),(611,139098758209588),(618,1062977070777794724),(620,188022797295667),(622,140200685658164),(630,1031441424602669108),(634,37783396429933295929032733),(637,139104932782281),(638,88556251396616849887117316),(640,20771378191899166632398626289141383188),(643,1026926276277772352),(644,16979066904),(645,4686017986908497043529),(646,4612122919273859915805),(648,12618144960200965808201),(662,9150553404306864480351),(678,3383679),(681,1585320401457225760),(695,1010196854899879905402200621122),(711,188022595969055),(723,125352446599192),(724,38388006895682650913603616),(739,2251609936497299083896645445173292),(740,136348301197342),(743,1908965),(745,954868682239672345),(746,116561118437460),(752,1860056470931382303),(756,869298093987987615),(762,9924825742699498405954),(763,1878051627853185044),(765,3547417),(766,14093884496543895789647),(768,15385147564608570695757),(771,12544240884268099248148),(776,3350811),(777,3547421),(778,3547423),(780,3252517),(786,14020088513049668321325),(788,14905541226988472623148),(791,3350833),(793,109959283810328),(794,3416373),(795,3252537),(801,3547457),(803,123154161467422),(804,9150485859658302169097),(807,3318097),(811,3481929),(812,3514697),(813,14942340130748496445506),(814,126035018123768025208995866),(816,57430543936511419664228425),(817,13208413748962578186278),(820,262470492148165809933201719312),(821,1026900988382969956),(823,864776896871931929),(824,3449173),(826,3514709),(830,1711437685778513980),(832,3514711),(835,954843394345042004),(838,657599221734514741),(839,864771401797632064),(843,3514721),(848,3449189),(849,3481957),(851,3383655),(853,3449191),(854,3481959),(859,1143994578694602878),(863,1860053722890649650),(864,963850593599782998),(865,80273342496870),(866,80273342496792),(869,25569468520),(870,423388948346871828),(874,1008886589873487968),(877,15385147558010427047996),(883,14093884496542821785631),(889,725166955476254736),(890,563003285842878496),(893,5829873742162616893465),(894,4686022487208448499743),(897,12987070831177568067609),(902,1116978477548609557),(907,544992186069606473),(925,117655865049153),(942,711649014467035166),(956,14093884489946221633567),(958,38386973864499874327928857),(959,14021056788617746849869),(964,59485508650031222213458178638443257922),(971,123155973701728),(975,37783396443450691880722449),(978,38387896215219308503482400),(979,9335016377178527531072),(986,1144031963700273247),(994,1012738319093439253098075930628),(999,99135754586070623149301765),(1007,556756452740108147897103624001679421251592),(1014,9371972920119111884869),(1019,188022797295635),(1022,141574580437472461531079393268395602608153),(1028,1116972980930379896),(1030,1908937),(1048,7084207323526202335257),(1068,15638241481),(1073,96768164659336),(1074,38388006841633956350369812),(1081,119688268305299409180672066),(1089,1720444885033271358),(1094,3416421),(1095,1540284404713701407),(1096,3383639),(1097,3416445),(1099,37783433354953239219109920),(1100,37783433323428041827393568),(1105,13490004103),(1109,4686036011203483730014),(1113,3137889),(1114,1724931989905735712),(1115,7896071221203576725568),(1116,1144000075715485717),(1117,210562785665094),(1118,3416405),(1120,29319845709414273399390228),(1122,1720444885033402462),(1123,4686035998006323879967),(1124,12544222866020157857817),(1125,1720444885033402430),(1126,37782510954693659789369373),(1128,116553870221365),(1130,108209708009455645025157126),(1131,136902083575872),(1135,262470492037476332793191841836),(1139,136903425425472),(1142,1535796200598241372),(1143,886464203882927368394676707396),(1144,2150170653798176453410861072367660),(1145,1134960438653132824),(1153,4612231011163079073852),(1154,14020097521897922011165),(1156,136904768659657),(1159,3449175),(1160,4686022481711024578591),(1163,968354193227153438),(1166,1711498158918287420),(1167,38388006895683748747452445),(1168,37783433305411993916112928),(1169,37783433305410893599178784),(1170,9298185943824139460677),(1174,8117540287063193264261),(1177,8412616123095850721344),(1180,13134550211474074664996),(1182,38388006954232195318456352),(1183,115153910974974218081640473),(1185,1711471770639220828),(1187,1071984268623085677),(1189,1071986469256953937),(1199,1711436584052219964),(1200,16711139452),(1205,27808430103891370167140360),(1207,314470321470415540720478142508),(1208,36573843403010710727557149),(1210,27808430166941764950327304),(1212,188024743452742),(1214,1148555359906676895),(1215,3579091736498750930976),(1218,1126034062429560979),(1219,136904768676053),(1220,4686035998005518393373),(1222,4686036011203080978492),(1223,9372080965826292457557),(1225,12618144960200697258015),(1228,116558702747780),(1232,16443228326),(1233,3121509),(1234,1607853794636169276),(1236,136353871331448),(1238,57126431012789236640964640),(1241,1121515609998917656),(1242,314474552378630200908149293088),(1244,703177750965524787600768081940),(1245,1720480069539831902),(1253,4686036011203080994878),(1258,38388006873161902521286687),(1266,8301827554674377588872),(1268,12986944727088862855199),(1269,4686035992509906690079),(1271,136903425753172),(1274,314474552120375782775898505247),(1275,14093884498192089227295),(1276,1134992874849968189),(1279,38388006895683750760792096),(1280,4685909893919564873760),(1281,136353871233054),(1282,12987079838376621506589),(1283,314466089898014508338383159316),(1287,15385147560759206117436),(1289,37887298265750795507885342006801834129),(1290,2040041),(1291,118210385412126),(1294,12987070831176964505632),(1298,1711436584052023325),(1304,13134568226422474448964),(1311,108312969494662),(1313,38388007003775639711367199),(1316,16711122968),(1318,9298059812248247607377),(1323,1531274456948449348),(1326,136347495440437),(1327,1117012568382709880),(1328,604183655912936430039030988932),(1330,9372080983420290474079),(1332,38388006895682649101434911),(1333,122408425186410819356295234),(1334,119688342092277903713206338),(1337,12987070831177568526368),(1347,29319919527918515347783700),(1351,38387896273767753061204000),(1354,12544348966810663755801),(1355,107599010100150317097787465),(1363,12544240884268098854917),(1367,14020088513050138124341),(1368,12986944728737324933137),(1370,38387453493361538668937248),(1372,206716307038281),(1373,3579091739247999860768),(1375,1860043277261791305),(1377,29319919505393919335858193),(1379,139650929770592),(1383,37782510954696409709248544),(1387,206716307021897),(1390,8560302678878136598664),(1399,16711852233),(1405,9371648620262064889941),(1411,12952797208)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2721147 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x181a0a8c5cf0355 0x22f41da8a0f0456 0x1a3a0d5c2eb088a 0x202436282450bbe) (w 0x63413d41f98d1a 0x2ac12f82368403 0x171435b81910b52 0x11140fc83f30432)) (q (w 0x177c3478147026a 0x81636285dd0daa 0x159412d82030485 0x1a1c10c82e106b6) (w 0x4d42cc82e3040a 0x7e440483f30d8a 0x6dc12c89168407 0x4d42e286b70b0a))) (q (q (w 0x177436a85df0d1e 0x80c360880903f2 0x1b142f188308407 0x92c10142058406) (w 0x5411a42078d8a 0x86420282030af6 0x173435b401583f2 0x1a3c00a825f14d2)) (q (w 0x37c3ae8133040e 0x4d40fc81b70d0e 0x5636282050daa 0x7f40a884730cd5) (w 0x1b1417182dd026a 0x81436a820303f2 0x97c10f4015802a 0x1f1435d41b78156)))) (q (q (q (w 0x1a9c3c481c90796 0x81644883790622 0x81428585e30da9 0x2a5c19887cf02e6) (w 0x224435384bf0cb2 0x1b2436386d1111a 0x1a3c275813505a6 0xc4433584b90496)) (q (w 0x80c36281fd0d86 0x7f456b80150d82 0x54410186c50cd6 0x4d616e82e303f2) (w 0x1b407a815713c9 0x92412580d282a3 0x5606c801481a7 0x26e20abc5cf0a89))) (q (q (w 0x1f720b9c74d0e1a 0x1f420fcc86d0bbe 0x177c3f187d509f6 0x75c0f481be8407) (w 0x114c175850083af 0x7140208862840b 0x1cac057871a840f 0x62e0c5892c841b)) (q (w 0x232107c13f130d 0x3d4083421180fe 0x88e1f98174843f 0x205a103c07f040d) (w 0x20a448789091326 0x27ac37383c50dd6 0x171442a85851096 0x1c7c1258851142a))))) (q (q (q (q (w 0x8ee01f87968457 0x1d0a128c22b0c8d 0x31c4148195832a 0x110c0558251019a) (w 0x215411587650476 0x91412588510b8a 0x1744429422b8e3e 0x1c7c12588510456)) (q (w 0x90c0e281a48457 0x87e02e821e8477 0x94615285291195 0xae446281e111e1) (w 0x161425c896f0b62 0x145c0b584c483c3 0x9c428b89a502d7 0x24e447780fc84a7))) (q (q (w 0x7d207ec4b9014a 0x956451880d00fe 0x10c0df8127020d 0x110452b4043831e) (w 0x2234353865901fa 0x1b2436386d1117a 0x96e2ed87d284af 0x1aa12ec0e10269)) (q (w 0x404075801d0bea 0x11426a401d81fe 0xc54331406b8b9e 0x180447780b70072) (w 0x1f7449987d90972 0xe645e87d109d2 0x4d2021c0430349 0x360098011001a)))) (q (q (q (w 0x122008c03f0471 0xa3c09840138492 0x22dc3e9413187fa 0x8cc172828284db) (w 0x6dc2e78045035a 0x4c0d6c4450136 0x1f8c22287130072 0x1b4435386590b7e)) (q (w 0x13a455c86c90d8e 0x4243e987db0fa2 0xe408487d68073 0x206040800c8073) (w 0x8ca05bc315016d 0x172c01c41b78276 0x840fe40398b9a 0x724185834101b2))) (q (q (w 0x432d82e50d72 0x1f641cc877f090a 0x1f8c0d68a1d14e6 0x4cc4f4880d0b7e) (w 0x224c35386970e26 0x1b2436386d1117a 0x38406f857d0eb2 0x4243e687db0fae)) (q (w 0xe419385ad0132 0x9b20d6c0030026 0x172c00181ad0e76 0x8ec0c6843c835b) (w 0x86442c80450136 0x224c4af81608393 0x30a0b0c445117a 0x12141b386690112)))))) (q (q (q (q (q (w 0x5843498a73143a 0x17ec30980ff01d6 0x97c05583ed07b6 0xbc3ac87370cde) (w 0x11406f81c90136 0x1f5c3f18507088a 0x16fc08487cd0fba 0x4c01c83270092)) (q (w 0x19a20fec5cb035a 0x1a4c50e83670112 0x5841f6897508fa 0x2ac366866f084e) (w 0x26c017871304be 0xf1422281c90e6e 0x1f543eb87e30a0e 0x4243e687dd05e6))) (q (q (w 0x6b40098039064e 0x218a01cc5cb03fa 0x17520d6c241038a 0xac07840398072) (w 0x3c4100808c81e3 0xe2015c02b075a 0x6ac3f140398b9a 0x2820d5c7d10fb2)) (q (w 0x574083407b80f6 0x169a0e2c02110b2 0x32408541c98492 0x91c12480b08217) (w 0x4d406680108163 0x101410c80e101b2 0x20da008c0390162 0x4439641fd95f6)))) (q (q (q (w 0x20604080948403 0x121c04ac0df0ec1 0x52c03880808483 0x9b606f875e8103) (w 0x3213bc5d90fa1 0x3d403880810762 0x1bc409b8062801b 0x206389806f01e2)) (q (w 0x97c145898d0e55 0x1de446f40818102 0x52c006428392de 0xe6c2938ab4801b) (w 0x174452e414b8906 0x297407988d0850f 0xa4c1438217088a 0x239a10bca5d0bba))) (q (q (w 0x1f8a143c21701e6 0x177c145c7d7088a 0xa1e10b85d1050e 0x392147c28b0fa5) (w 0x23cc38d42918c1a 0xa562e287e48527 0x12c214bc98f106d 0x85c24540a7814e)) (q (w 0xe6c45a85fc8537 0x42e08589a88547 0x25c0c6854103e9 0x444036805d04f6) (w 0x78204bc0f702aa 0x12e427383ab04a6 0x219c2a686a70b0a 0x25c3828ab10d22))))) (q (q (q (q (w 0x208412e880710da 0x25e42e80df0eda 0x102c49682550269 0x42c06c8851012e) (w 0x10dc29688791066 0x10ec22482170fc2 0x21e4222844d0e9a 0xa1c14d872910a2)) (q (w 0x42e2e687e0812f 0xa1c04b887b042e 0x85c3f085e3012f 0x122a04bc0970bba) (w 0x26241ec4111858e 0x44443c80df0eda 0x19a210bc74d10a2 0x17f4075836700ce))) (q (q (w 0x153415580ff0202 0x1b64131891f0c26 0x24142c284870dc6 0x121c053406784e6) (w 0xe9406f876d0266 0x173443d87050c92 0x59407840a79042 0x21ec06f876d090e)) (q (w 0x297c2a240f18b9a 0x2a3c14185250846 0x217444c88670bfa 0x99407b880710da) (w 0x225c2898a6904e2 0x203424380970b0a 0x5940e289a882cb 0x1a442a680f7014e)))) (q (q (q (w 0x29a412f80f100a6 0x1db409985cd10f6 0x29a4113809701be 0x37c3b68133012e) (w 0x412053c5cd10f6 0x8417e8359063e 0x29c43c40f18316 0x214439482170222)) (q (w 0x71a053c72908ae 0xf8c2ce83c705ce 0x41645e889307ba 0x21ea053c299014d) (w 0x28fc56e41118b96 0x203409a8021020e 0x29a0c5c0d902cb 0x4bc0b840a794ba))) (q (q (w 0x17f4459831c82e3 0x14a406e88de842f 0x9840a585490d26 0x2804256833304d2) (w 0x121c0ed82a704b2 0x4cc05e40dd8272 0x37403140bd890e 0xbac138810481bb)) (q (w 0x287446089230d26 0x104c2b58174820b 0x14a41d081a88273 0x414212826504e2) (w 0x4cc5348487017a 0x161405c8217142e 0x17444c387e30fa6 0x1f343e884bd142a))))))) (q (q (q (q (q (q (w 0x1f5c2ef87db0fca 0x4162ee85df0e26 0x1da20a5c5df11ad 0x2e406f86070326) (w 0x21ac42b8987105a 0x5d650a87231036 0x6ac3498053142d 0x1f6427389870fa6)) (q (w 0x177c3e887130fca 0x28540a5859902ea 0x41604b80a7020a 0x177c0bac5dd0fad) (w 0x29c2e280a7020a 0x83c06e871a820b 0x1c8c38c872d0e3e 0x177412287150e4a))) (q (q (w 0xf8c114893881bb 0x19f436f86710d42 0xbac2e8872b04d6 0x1c6427380f30e36) (w 0x91439687210e46 0x414053809701ba 0x29a06ec0a70b8a 0x4e405340f3823e)) (q (w 0x145c154834c820b 0x281c54385270a52 0x4cc05e84251132 0x2e406f8759090e) (w 0x3cc3ec81050fa6 0x16143e681f9012e 0x80c2ef87e50fb6 0x37419380a707f6)))) (q (q (q (w 0x91405385df02ea 0x1cb44638062812f 0x177c38984fb0e56 0x3ce2ee871e817b) (w 0x29c06e8097017a 0x46a04bc0a70b8a 0x15342c78883065a 0x7c2053c4891122)) (q (w 0x534168827b031a 0x1c14292829f0426 0x1bb455888c51106 0x2244340874d0d22) (w 0x1f8423f80cf0366 0x122c43c85850e52 0x208404b884310ce 0x173443d87e10176))) (q (q (w 0x53401640bd8fc2 0x63401081f4805b 0x21e423f815881bb 0x4f42e685d910f6) (w 0x210c39487e10e9a 0x37409a4105812e 0xad408280d5005a 0x1f8412a80f7101a)) (q (w 0x2f63f080bb017a 0x144c28b815710b9 0x11c1cc82710b3e 0x25fc2c280930a4a) (w 0x173443d810f118a 0x201c07b848b10f2 0x120439481330fc2 0x210c18880bd0eda))))) (q (q (q (q (w 0x224c34886ed012e 0x33c33d88910d02 0x2f43b6848110ce 0x37604b88211086) (w 0xa0a082c48b10f1 0x21ec116809304e2 0x5b418b88070b9a 0x21b4240855305ae)) (q (w 0xb5c05a80971086 0x13642c787f70aa6 0x22442a6869b111e 0x183430585fb0c6a) (w 0x1204394813310da 0x1f8442188670eda 0x217404b80bd020a 0x1ca40d9874c8237))) (q (q (w 0x414421876d0902 0x82a08fc097017a 0x1c140c3815503a6 0x3940268051020e) (w 0x226416b8017016a 0x1fdc1ff8549023e 0x4cc436888f0b1e 0x20343b684810e52)) (q (w 0x1f84421886701ee 0x217404b80bd020a 0x13606e800f0236 0x24c4b782710c49) (w 0xf64028c5850342 0x1a4437686f50aa6 0x19ec44886811126 0x201c007885d009a)))) (q (q (q (w 0x1db424087290266 0x4143f0884310ce 0x13604b80bd01ba 0x13441980b90035) (w 0x1db42408729020a 0x2ec04b8843017a 0x6e39482450fc2 0x2112026c22b0fad)) (q (w 0x36c09a40b58ba2 0x4d205ec0d50177 0xcba06ec0211146 0x177c3ea4105897e) (w 0xa8a08dc01b012e 0x244006411f8906 0x46a006c05d00da 0x52c00d406d848a))) (q (q (w 0x36c00681348123 0x1cdc06a86f90de6 0x3406480ba801b 0x2b0a006c73701aa) (w 0x1f6c188847f028a 0x1514138891c8177 0x53c04985250142 0x224c34886ed0342)) (q (w 0x224434083990742 0x4cc4c9897f0cf6 0x1be400680f50eb2 0x1f3450a83110176) (w 0x6cc00d87db0fba 0x1b43f2847f0b0a 0x2bbc3e8400d8fae 0x17142ef87d3001a)))))) (q (q (q (q (q (w 0x6c2ee80910036 0xa2c14e87d6801b 0x17142ee85df0fca 0x6c00680190172) (w 0xf32006c24500da 0x34391401988ee 0x1744006872a80db 0x177c38940918036)) (q (w 0x25fa050c00d0036 0xb3429280f51296 0x220c46285130de2 0x1a443768aaf010a) (w 0x19ec44886811126 0x11fc00d8a150806 0x161404b800d0e3a 0x3438e83110122))) (q (q (w 0x284396806d012e 0x1b600d85c5001a 0x21623b847d0f11 0x24638c800f0e41) (w 0x34050caef0e31 0x3438d806d0036 0x6c00680f28173 0x1b407940b98172)) (q (w 0x482036c01b001a 0x1b7c0ff867105ca 0x73433e830b0292 0x1c6438f84450312) (w 0x1b42ef871304d6 0x1c7405c80750036 0x1cb42ee8097001a 0x12aa006c01b001a)))) (q (q (q (w 0x32036c4ad047e 0x924006c01b0b8a 0x3204bc7230037 0x176c3ea40b9848e) (w 0x32612d88348177 0x211208dc18d0485 0x152c25f40bb8176 0x20e400888548243)) (q (w 0x29ac01b865a8273 0xde0a0844b140a 0x6c38985d90e55 0x1ec02380808283) (w 0x290c24382ab118a 0x1c2406f870b0126 0x1cb43928715120a 0x224c00d87130022))) (q (q (w 0x1a5c363854d0d92 0x25c274857d0da2 0x6c3898b07001a 0x91c00d871d0282) (w 0x12e4129407b801a 0x144c36581968103 0x574083802909aa 0x4d404087210b9e)) (q (w 0x161413880e101b2 0x13a438980f70282 0x1c74008872d012e 0x91c03d801b001a) (w 0x2b45834029801a 0x13a4014857d0d8e 0x6c389800d012e 0xa42e6872c8053))))) (q (q (q (q (w 0x34123801b0e26 0x1ee05d88388053 0x1ec05180af0191 0x63404640338066) (w 0xad406a802d01ba 0x1ee01c8836805b 0x1f52040c4490add 0x28c2049c8390bc6)) (q (w 0x12202ac0550a2a 0x25e00d800d0bc6 0x12e40338513074d 0x149439185a70a8a) (w 0xe642a686a1118a 0x5c409786d90dbe 0x1c9438a8905089a 0x2e438980f7101a))) (q (q (w 0x1c7c06f870b090e 0x34008872d012e 0xa438c800f0122 0x38400a40678036) (w 0x102c033870901e2 0x19e00d80290e32 0x1c2403b802b0de1 0xa4c4908989026e)) (q (w 0x37c385848700ce 0x1c6440680b90e26 0x1cb42c285990052 0x25c38f800d0022) (w 0x95400a402b8036 0xa438c840b01e2 0x1c2413587130e3a 0x44a033c01b04e6)))) (q (q (q (w 0x71400a40ad8036 0x2b408a82550b4e 0x1c4c07b80670e36 0x25c38f802b04d6) (w 0x1cb401487190e2a 0x6c006871d0022 0x1cac05c85088023 0xb42008c01b0022)) (q (w 0x1d4106402b80de 0x6c04b871e80cf 0x25e0e4800c80df 0x168439181b10db1) (w 0x1614094802b04be 0x1cb40e683c508fe 0x3c01c871b0526 0x1c640378599012e))) (q (q (w 0x19c00980f70052 0x3e006801b0022 0x10ec028802d0e15 0x24144c6828d0e12) (w 0x203438a847f0b0a 0x19c00980f70e32 0xa4001871b0122 0x1b1c2a686c91126)) (q (w 0x3c2be86d10d2e 0x1c8c008800d00de 0x2c400640138036 0x1afc1e581e08057) (w 0x4c146822504ca 0xac396847f0b0a 0x1a5c39184b902d6 0x223444986a70a9a)))))))) (q (q (q (q (q (q (q (w 0x1b2436386d10122 0x3c001857d0e36 0x19c39287150052 0x44006806f0036) (w 0x754288896e801b 0x11408c8430801f 0x3420481990fc6 0x13b406281348023)) (q (w 0x3410c80e1005e 0x11442c823a8027 0x6e006809b0432 0x1cec3d3804508d9) (w 0xf5c00880af0026 0x10c4044011801a 0x118c13f80c503d2 0x26c01785cf09da))) (q (q (w 0xa600680450432 0xbc11d807f0105 0x4fc02282190136 0xa443c402b801a) (w 0x174401580118022 0xe0c0b140118022 0x10ec0dd86c70a9a 0x1c2401180cb086e)) (q (w 0x17c0a781a1051a 0x1c942c2847f02a6 0x1b1c2a686c91126 0x8e00686d10d2e) (w 0x8c2014c21d00b5 0x34014402b801a 0xc0c03f801a8053 0xb6006802f0e32)))) (q (q (q (w 0x53c21d8abf0375 0x68414684ad0782 0x1534364889308fe 0x161436886970d8e) (w 0xe1c0f1859e8087 0xe8c4bc854b1206 0x1c5c188819d006a 0x1c8c319825f0606)) (q (w 0x2244353809b005e 0x4436486c71126 0x1c7401683270e2a 0x15f2008c00d0026) (w 0xb419380110c66 0x1fc02081788023 0x14606d8758805b 0x16e02080bf10c5))) (q (q (w 0x1fc04d8045000e 0x484061405f801a 0x1f34028812b033a 0x1cdc3ea87d10fb6) (w 0x1b4c36385fb00be 0x4d403f801b0afa 0x4c01784ed0196 0x114014824b0432)) (q (w 0x4600684090022 0x604009c02d0269 0x114014801109c6 0xb2008c00d0812) (w 0x11401488090b9e 0x4410c84ed0812 0xa40094011801a 0x8642768409008a))))) (q (q (q (q (w 0x46008813f001a 0x69c2268285036d 0x14f40834013801a 0x14603a80b48037) (w 0x8e202fc00d0469 0x340be406f801a 0x24600682368107 0x32a04bc00d0465)) (q (w 0x3406240ad801a 0x2e600680cc8163 0xfca05dc00d0499 0x341fe40bf801a) (w 0x31600684048187 0x86a065c00d0431 0x3413e40cd801a 0x7e006801e81ab))) (q (q (w 0x10c2078c00d083d 0x342194113801a 0x4860068438822b 0x110a097c00d0879) (w 0x341af4137801a 0x1e00680068283 0x118a0a4c00d08c1 0x34086414f801a)) (q (w 0x54e00681de821b 0x11b20aac00d08d5 0x340054157801a 0x566006847a8017) (w 0xdba092c00d0249 0x3424b415d801a 0x5ae00684a282c7 0x12ba0b6c00d08e5)))) (q (q (q (w 0x3425b4171801a 0x5e600684c682eb 0x6120bec00d0371 0x3420b4181801a) (w 0x61e006836a830b 0x13720c4c00d0669 0x341824193801a 0x5be006816e832f)) (q (w 0xc0a01dc00d0075 0x3427a4199801a 0x6860068446833b 0x12039c00d00e5) (w 0x3409d4005801a 0x6ae00683368277 0x2060c00d0181 0x341424001801a))) (q (q (w 0x31e00680c68363 0x182022c00d0089 0x3401f4061801a 0x9e0068026807f) (w 0x26a093c00d024d 0x34017409b801a 0x4c60068130805f 0x1aa0d9c00d0445)) (q (w 0x3408c406b801a 0x4660638134801b 0x24202ec05d02a1 0x10741ca41518362) (w 0xca443c41b78022 0xf1c075865c8373 0x3ae2c5848d0882 0x6ee09180510511)))))) (q (q (q (q (q (w 0x214203dc07b1065 0xe442341398272 0xe439641c59086 0x4438d41c98e52) (w 0x6342e7823a839b 0x32c39581d3829e 0x20d20eac09b008a 0x114065801103a6)) (q (w 0x74c43c41db8136 0x74e04d80450196 0x18453282a70ef9 0x4bc429874f01be) (w 0x17144b0818d029e 0x74c2ee813f0476 0x26c02280cb0496 0x6ea0e9c1db03aa))) (q (q (w 0x7540ed81d30496 0x12439441bb8022 0x18a0e9c2c70093 0x1714079872d04f2) (w 0x3840b8845303a6 0x18e0dd81cd005e 0x28c38f81910391 0xbc05580110af6)) (q (w 0x219439640f38e3a 0x4fc01681710b8a 0x1c741e280f30e52 0x2ac02281cd00c6) (w 0x18e0dd8027005e 0x20dc0d382790129 0x20cc2ee85c51052 0x4ec07c80110496)))) (q (q (q (w 0xbc02285cf005a 0x11fc2868aba81e7 0x17144148837034e 0x209c12588330bba) (w 0xb409d80f901e6 0xbc02280110b9e 0x3ce03181bb004e 0x1aa09fc24b00c5)) (q (w 0x34401880250036 0x8ec0c6812f01b2 0x11406580110b9e 0x1aa00dc02f0136) (w 0x2f42d280310a26 0x59c33a876d0dc2 0x21441e284450412 0x2ac04d825f1086))) (q (q (w 0x19416a4031805e 0xd9c33886691192 0xdfc23c83ed0dbe 0x2643f787410cfa) (w 0x64422289231242 0x2ac04d825f097a 0x3cc0318027005e 0x1960dd85850036)) (q (w 0x2ac03281951071 0x4bc0db8327005e 0x6c018823b031a 0x6ec03180f3027e) (w 0x26c2e780cb008a 0x16940e581c680cb 0x11f411786e106ce 0x67c1f686930cea))))) (q (q (q (q (w 0x1d440b082090032 0x203c42a884703fa 0x8ec0c6812f00ca 0x12f42e780310b8a) (w 0x97c02280cb0022 0x9c01780ab0136 0x3cc00d813f0376 0x30409a401980c6)) (q (w 0xc601780cb02c6 0xc417a88650221 0x210c1e285cf005a 0xbc05580450022) (w 0x4fc00d80190376 0x6600c85dd01e6 0x3dc003818d0349 0x443e985cf00c7))) (q (q (w 0x19600c809b008a 0x1ca40e4850b0009 0x1c74389871f0e46 0x6443f2406b8022) (w 0x1f84337803901a3 0xbc055801100d6 0x1f54016803100ca 0x173c03187d70036)) (q (w 0x1ae00c80450136 0x1c4c33785c501a1 0x18c3ea87d700d6 0x1142e7802d0062) (w 0x6401780ab0136 0x101a016c01b00ca 0x442e785dd00c6 0x6c00c809b008a)))) (q (q (q (w 0xa9c5014011805a 0x1c34432874c8033 0x6240ae81348037 0x2e409a402d818a) (w 0xfc037402f8162 0x11606280b90063 0x32c08488331352 0x19639d884280c7)) (q (w 0x11400a406380c6 0x1f54035c0cb01c2 0x1f52031c0630fa6 0x48409a406580ca) (w 0x7940cb409b82f2 0x29a449e842513fe 0xa3c3f18133090e 0x3e406f809b0eb2))) (q (q (w 0x2c607087d707ae 0xd44008850712e1 0x1c4c058866f0e6e 0x2c603181090fae) (w 0xa9c243844513fd 0x37c04d876d10f2 0x1df2068c0e1004e 0x3443a680190a5a)) (q (w 0x2c43f088510e52 0x25a00cc06500c6 0x19609a8063807e 0x2c6451818f02f5) (w 0x32c070800d0059 0x18a068c71b005b 0x62031c1350172 0x26c4cc40b9805a))))))) (q (q (q (q (q (q (w 0x32c070815502ba 0x2e441a801f803e 0x19205cc01902a6 0xfc00a40658312) (w 0x12088c0e101e7 0x4c01d812189d6 0x20ac24380e10222 0xb404a8011105e)) (q (w 0x4e00c80d10172 0xee06280ad02a1 0x20a2031c18900c5 0x4e00c8013005a) (w 0x225c34984c10bed 0x2743954095895a 0x37c088870b02ae 0x46204ec0110e2a))) (q (q (w 0x44404b80b98182 0x1dba060c1b101c2 0x346008876702da 0xaac17382750351) (w 0x28942c2859d0b42 0x22f4449877d1192 0xfa4349874510be 0x344099848700a6)) (q (w 0xf5c00280c10152 0x7a029c011013a 0x37c1eb80530186 0x12029c0190026) (w 0x214c05c8743033a 0x340888157012e 0x64029884901c2 0x12a009c0110026)))) (q (q (q (w 0x263437f87b504be 0x3dc275879f01ae 0x20fc41d85ad000a 0x12e008844d0e3a) (w 0x1d0402585d91089 0x5b4002404b8356 0x12c413883b0246 0x4400980191072)) (q (w 0x6fa009c0190bb2 0x19409380cd0162 0x2b401581b10076 0x145447688c88097) (w 0x219a029c44d05de 0x1a9c2a6826703c2 0x145c04a874d01d6 0x2e4349869114d2))) (q (q (w 0x29cc22284250156 0x3441980971132 0xb40888133090e 0x21b44038a0301c2) (w 0x21e442e85850e52 0x4c421801110a2 0x139c07e40658032 0x30c016801e812b)) (q (w 0x4c00c80651086 0x2e407981368027 0x7e009801981c2 0xb603e80711425) (w 0xe9431781c303f5 0x1bf404089b503d6 0x1d8c3da8921053e 0x47c0a1825f0486))))) (q (q (q (q (w 0xc8404881d9031a 0x16b4056804502b2 0x51c41f87ef017e 0x20f405a85850e3a) (w 0x2e404840658196 0x248414f825f024a 0x32c2c280bf0f4a 0x1f60a0814280e3)) (q (w 0x4bc0c682bf0485 0x111413c876300fa 0x32c0d08065104e 0x285400f87d5016a) (w 0x281404a401f8026 0x1a9c32b86a30d26 0x19b433988bd0742 0x19bc05988c9055a))) (q (q (w 0x208c40588690e9e 0x27bc0a5892510be 0x2ea032c0110e56 0xe7c0e78a6d0c6e) (w 0x26cc39087190e12 0x264209857b0e2a 0x1f600880270b0a 0x44054827906b9)) (q (w 0xbac27380008103 0x1cfc39e87470d26 0x90404ac1cf095a 0x5ba04ec4130b0a) (w 0x1b7c33886a1154e 0xd3c30c81f70cfa 0x2ae241847914da 0xb6439c826f0239)))) (q (q (q (w 0x2ac37482508163 0xbac25c84e70002 0x2ee49f867c8157 0x2c405589f90e8e) (w 0x121c04e826d073e 0x9c03e8081012a 0x161404c84130152 0x1b844a1811480fb)) (q (w 0x7bc077867502d2 0x1c4c1a487370166 0x1f43ec87db0fa6 0x2a420980650b0a) (w 0x285405f89870b02 0x196008801f0026 0x1f606580450285 0x3b404582a1059d))) (q (q (w 0x3fc33483c90c22 0x7bc54a834f07da 0x1f441380530166 0x60c5348a05021e) (w 0x153433886970bfa 0x1b7c37086430c26 0x113433e86e30db2 0x1d040d78585058a)) (q (w 0x20f441d883f0e3a 0x1943ea87ef016a 0x4400985ad003e 0x4c00c8838803f) (w 0x9bc22980ba80a7 0x104c40b80530e86 0x261c2c088290e3e 0x20e442480bf142a)))))) (q (q (q (q (q (w 0x1f5c19480110026 0x6ca00fc013003e 0x174400f40538826 0x4e00985df0026) (w 0x7e00980670e51 0x11c007864f00d9 0x1a9c34b828d0c52 0x149c449812d1122)) (q (w 0x1b1c36882a10a0a 0x15f44e588ab0d92 0x161423f84e50972 0x3e00887150e42) (w 0x2b5a023c01110ad 0x3c39140438086 0x4c00f87290e26 0xfec05780d2801f))) (q (q (w 0x23200fc0750ba6 0x18c2d588a30a7a 0x18a032c80d029e 0x19e0c6807f029e) (w 0x1960df859100c9 0xf4c0c2833907ed 0x23445180dd005e 0x196406806503d2)) (q (w 0x1884356803511a9 0x139c01b867f01c6 0x2084067800b0622 0x12b421b80650842) (w 0x12e41d782f10d22 0x2174436880708fe 0x11409887e1028e 0x19c0c0874d0196)))) (q (q (q (w 0x4400983fb0512 0x54c00f887910ce 0x3e009800f00ea 0x16b400785990bc9) (w 0x162c4888060801f 0x5641b182bf0796 0x23200fc0cb01f2 0x524017807f00b2)) (q (w 0x3d434884ad003e 0xa7c526839b037a 0x208c27386610ffa 0x51c0658aef0972) (w 0x217c438880b10d2 0x14405f847f0fc6 0x17440088a1507f6 0x7e0078a490026))) (q (q (w 0xfec00f85d10245 0x26ea00fc00f0026 0x32c0d086610442 0x11fc39087230142) (w 0xdc201bca150022 0x7ac0e881870a26 0x23414f82bf0082 0x16a40c681ed0486)) (q (w 0x56404881e904be 0x4423f80ad008a 0x51c50a80bf0196 0xc44466405995de) (w 0x4442b87451032 0xd435588d480c3 0x220c01786210dd6 0xee414f81490cb6))))) (q (q (q (q (w 0xc4433082a30972 0x1cf43a3874909ce 0x18444c81cf0e72 0x51c57780590196) (w 0x16142cc80bf08fe 0x22ec4414035806e 0x1f441888661053e 0x1f643ed80cb15de)) (q (w 0x44009847f006a 0x1c2201ac01f001e 0x16140e7802700e2 0x1c4c38d844508fe) (w 0x75c0f68946806f 0x97c06a812f03d6 0x57c1ba40598196 0x23418480f502b6))) (q (q (w 0x49403f80db0682 0x49c09d80dd0502 0x504089809102ea 0x1a5c258839900b2) (w 0x4c23f88830dda 0x1cfc0658a15017e 0x4bc04840598022 0x49412180b9031a)) (q (w 0x2fc39f8059053e 0x51c11e819b0196 0x161423f83fb039e 0xb202cc013006e) (w 0x1be407a83bd075a 0x1d64094866f028a 0x6840d1823d083a 0x285401b80590fa6)))) (q (q (q (w 0xd4008801307f6 0x1f8a007c00f003e 0x21e200fc7e1015e 0xfec2ec802d80e6) (w 0x171a01ac00f0026 0x2a3c0da824f04ea 0xc6c567889913fe 0x161423f813d089a)) (q (w 0x1662b18a60806f 0x142c275802315ad 0x1c543948721000a 0x8e00880c5058e) (w 0x18a030c3270009 0x95409e844d135a 0x8c02580610e9a 0xec01f80588097))) (q (q (w 0x44062802b015a 0x1d1439c80428057 0xe0c447403b8022 0x22442a68769071e) (w 0x1a440f2824f04ea 0x1c0c4ff85a9151e 0x161423f803b089a 0x3c00280130a16)) (q (w 0xec09986fa8077 0x32c022813501b6 0x217401b874c8077 0xac01d880710da) (w 0x8c02584210016 0xd4009800f07f6 0x48400140238022 0x4439487210e36))))))))) (q (q (q (q (q (q (q (w 0xde09e819e8057 0x142c023816d1059 0x1c3401b403b800a 0x3dc2f440378e9a) (w 0x1db401b81b1029a 0xac01d88330346 0x4c23f8023006a 0x3e00785df001e)) (q (w 0x132011c125005d 0x212a015c013001e 0x4d406d87651326 0x32c0078013008a) (w 0x1084363800b1122 0x2144002832715ae 0x3c424801307f6 0xac2ef80110056))) (q (q (w 0x440078013022e 0x21442ef802a8017 0x2172005c00f0016 0x44390400f8bba) (w 0x178c3ec40138496 0x3c008800b0026 0x2f2007c0110016 0x152009c0cb008a)) (q (w 0x268c052402b89ca 0x3840c540358b3a 0x57400a4037881e 0xee06180cb01c2) (w 0x75c01f80d5012d 0x36405c8165026a 0x1f4c0be87368087 0x12e03587d2808f)))) (q (q (q (w 0xdc2eb80f70fc5 0x103c0708042806f 0x178c00540438016 0x1562f18048809b) (w 0x6e402cc0e10135 0x1643f140618496 0x178c253805500c2 0xcbc47780b680b3)) (q (w 0x1b7c32986a90ce2 0xd42d086db0a2a 0xa4201ac4b905d6 0x1a9444686590fbe) (w 0x21cc1a7861902de 0x113c21f84b905d6 0x220c1c586ec80c3 0xe7403c8527061e))) (q (q (w 0x219c01a8061092a 0x25c382864904be 0xfc063805d1042 0xa9c4d48043002e) (w 0x201c3b68833011e 0x16140be810910da 0x2c2f1804900b2 0x5bc00b8014806b)) (q (w 0x12e447788730c32 0x1f6c07087cd0fba 0x5ac44686a70cb2 0x24cc36486c70da2) (w 0x11c021857d0fa2 0x178c02c80350fc2 0x56008800b01f2 0x1f6a01ac0550015))))) (q (q (q (q (w 0x24cc0f7845104ae 0x2c3f1803704ee 0x15f436488bd0f9a 0xde008800f0096) (w 0x289413a81e10fb5 0xdc229817f0c02 0x224c07586a70a9a 0x1f342be86c90d8e)) (q (w 0x3c3ac87370096 0x2c2f180990496 0x1bc0128862806f 0x7a40c689a9007e) (w 0x6e4078803b029e 0x103c0c540258196 0xb3c0f781f31042 0x1b8c36f86430ce2))) (q (q (w 0x20cc13784530b42 0x4ac3f0806b054e 0x942c280e10e9a 0x1db42f1800b094e) (w 0x5401a8037004b 0x5606f800b001e 0xd6421873b0125 0x177400584a7002a)) (q (w 0x442d340158016 0x92c02687da806f 0x5400784e5006e 0x10e02184c2806f) (w 0x1c3422982eb12d5 0x2a023c74d1066 0x1ca406f8043004a 0x177400a800f006e)))) (q (q (q (w 0x177401a40158016 0x5600584a7002a 0x324019802d003d 0x9605183fb094e) (w 0x9bc04880ad0e99 0xbc2016c0c504be 0x36c05c8097007e 0xbc44d080308067)) (q (w 0xcc05c812f031a 0xbc2018c0cb01b6 0xc601882bb0106 0xce065804505e1) (w 0x6140b280dd0421 0x27544fa843703e6 0x21e401680330eda 0x32c40684150bae))) (q (q (w 0x540e9824b004e 0x175c00540338016 0xc340748454806b 0x167c0ee84030a2a) (w 0x1b640e08615121e 0x3ec37786eb0796 0x27ac2f089d513ea 0x129c24982a713ee)) (q (w 0x3c2c280150016 0xd443c802d0b92 0x21b440380331042 0xf5c02281d30496) (w 0x1db2016c0270196 0xf1400d89eb0062 0x74c125883300ea 0x2c2ee8015005a)))))) (q (q (q (q (q (w 0x7c2ed81b88037 0x25ba00fc4a7004a 0x224c09680a70056 0x1b2436382a9111a) (w 0x13942be88ab1396 0x1f3400785850972 0x3e00a84930fba 0x1f6c00780130eb1)) (q (w 0x7c14c801b009a 0x3e00d800b002a 0xfec007804d080d 0x177400d800b002a) (w 0x34031400b8016 0x2c100871c801b 0x11f418b88cc801f 0x4d408689848027))) (q (q (w 0x1fc0ac8199002b 0x1dc3968243031a 0x2c0658045018a 0xe40f380028037) (w 0xb1c007801b00f6 0x3e00580110976 0x6e06582c10235 0x56062802f0029)) (q (w 0x44a007c24b001d 0x10415e8127035a 0x56400a807f0486 0x6c06580c5008a) (w 0x7e0a7803a802b 0x25a012c03f1351 0x712015c0b9025e 0x3c43d80151352)))) (q (q (q (w 0x4400582c70976 0x3940448a1c805b 0x5841f6860d0d26 0x87c38285cb0272) (w 0x1ec3868027101a 0xac3a6826f03a6 0x7c43c80e1004a 0xb1c25d8015038a)) (q (w 0xb4007887b0036 0x5ba017c0110016 0x184c35180ff09fa 0x11c33b8673009e) (w 0x208427382eb03de 0x114c0168017005e 0xac3a6870d04de 0x7c43c81d3004a))) (q (q (w 0x71406f80e10eda 0x6c25c8807004e 0x12ec43d801500f6 0x2c007885d058e) (w 0x172c428401f8022 0x74c05e876d0346 0x3c43d801500f6 0x2c00f82c70976)) (q (w 0x1a402b40258022 0x25d420082d70632 0x201c436817301ce 0x3fc3368891078a) (w 0x5dc33b86130202 0x1c3403a874d08a6 0x203429c8106805b 0x21ec2d0858312fa))))) (q (q (q (q (w 0x1db436684750016 0x9c1938021005a 0x114c137870d002e 0x5dc33a86e100ea) (w 0x2401f802b0e9a 0x5403d801b004a 0xb1c25d800f10f6 0x4400581d3003e)) (q (w 0xc441758104802f 0x195c00b882109ce 0x1d340bb866d0ce6 0x94004803f0056) (w 0x5403d801f03a6 0x217443d84b90036 0xb1c25d800f100e 0x4d2004c0110016))) (q (q (w 0x314014805f040e 0x3c43340178196 0x2bbc41240098012 0x17140058009106e) (w 0xfc09b400f8012 0x2406d82150172 0x2244ba401b8016 0x1a4c11783670cd2)) (q (w 0x4c21388bd07da 0x1d4445c817704de 0xf140d187710036 0x144423872d052e) (w 0x203c41280530ba2 0xf5c013887510d6 0x17140058009001e 0x5c011400f8012)))) (q (q (q (w 0x20dc01e8045026e 0x171400580090196 0x27c24c40138012 0x19d430986e1003a) (w 0x7bc077820507b6 0x1d4445c872d04de 0x12b404288470032 0xfd434986a9010e)) (q (w 0x21f414b839f0002 0x21d41eb80270ba2 0x4c19387ed101e 0x2184004886b09ce) (w 0x1714008800b001e 0x177400440018012 0x1714005800110aa 0x1fc02d40018012))) (q (q (w 0x44c0148135000e 0x1ec01e80c5008a 0x2c06580010fca 0x55c0b6887c800f) (w 0x13ac00181030222 0x1f94430887b000a 0x4400580070002 0x2c00087e5158e)) (q (w 0x540c9800c8007 0x44001807b0976 0xe408540058016 0x4001800507ae) (w 0x2c00082950007 0x42ef80028003 0x0 0x0))))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h44 h58 h59 h64 h75 h76 h81 h91 h115 h120 h123 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2721147 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4092,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u120 Z1217 120),(R (R (R Z2194 u11 11) u44 44) u59 59),Z3372⟩,⟨Z335,Z1536,Z2389,Z3722⟩,⟨Z697,Z1755,Z2693,Z3909⟩,⟨Z929,(R u37 Z1961 37),(R (R Z3102 u92 92) u123 123),Z3997⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4111,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u121 (R u91 Z1277 91) 121),(R Z2274 u76 76),Z3505⟩,⟨(R u65 Z437 65),Z1557,Z2424,Z3778⟩,⟨(R u75 Z761 75),Z1798,(R u120 Z2792 120),(R Z3932 u76 76)⟩,⟨Z1028,Z2022,(R (R Z3181 u58 58) u64 64),(R Z4025 u20 20)⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z4128,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,(R u91 (R u75 Z1384 75) 91),Z2336,Z3613⟩,⟨Z491,(R u91 Z1597 91),Z2553,Z3835⟩,⟨Z793,Z1867,(R u128 (R u120 Z2902 120) 128),Z3951⟩,⟨(R u21 Z1078 21),Z2059,(R u128 Z3293 128),(R Z4043 u115 115)⟩⟩,⟨⟨⟨Z183,Z4147,Z183,Z183⟩,Z1501,Z2366,Z3666⟩,⟨(R u91 (R u75 Z558 75) 91),(R u101 (R u65 Z1703 65) 101),(R Z2618 u59 59),Z3878⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1906 37),(R u121 Z2943 121),Z3970⟩,⟨(R u21 Z1140 21),(R Z2142 u58 58),(R u128 Z3309 128),Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4098,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u120 Z1223 120),Z2250,Z3415⟩,⟨Z366,Z1540,Z2394,Z3742⟩,⟨Z718,Z1763,(R u37 (R u21 Z2720 21) 37),(R Z3918 u76 76)⟩,⟨Z936,(R u37 Z1974 37),(R u57 Z3112 57),Z4005⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4115,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u28 Z1302 28),(R u37 Z2290 37),Z3524⟩,⟨(R u75 (R u65 Z447 65) 75),Z1569,Z2437,Z3786⟩,⟨Z777,Z1819,Z2824,(R Z3937 u76 76)⟩,⟨(R Z1039 u92 92),(R u120 Z2043 120),(R u128 Z3199 128),(R Z4029 u20 20)⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z4133,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,(R u28 Z1410 28),Z2343,Z3635⟩,⟨Z503,(R u28 Z1607 28),(R Z2567 u58 58),Z3859⟩,⟨Z797,(R u37 Z1873 37),(R u57 Z2924 57),Z3955⟩,⟨(R u21 Z1085 21),(R u57 Z2074 57),(R u128 Z3297 128),Z4048⟩⟩,⟨⟨⟨Z262,(R Z4152 u115 115),Z262,Z262⟩,Z1511,Z2373,Z3689⟩,⟨Z621,Z1724,Z2655,Z3882⟩,⟨Z883,(R u37 Z1910 37),(R u121 Z2974 121),(R Z3974 u115 115)⟩,⟨(R u85 Z1156 85),Z2154,Z3318,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4102,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u120 Z1227 120),Z2255,Z3449⟩,⟨Z401,Z1545,Z2400,Z3758⟩,⟨Z723,Z1773,(R u101 (R u85 Z2746 85) 101),(R Z3923 u76 76)⟩,⟨(R u91 Z970 91),(R u101 Z1995 101),(R u121 Z3138 121),Z4015⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4119,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1334,(R u101 Z2311 101),Z3559⟩,⟨Z470,Z1582,(R (R Z2460 u44 44) u64 64),Z3810⟩,⟨Z783,(R Z1843 u44 44),(R u120 Z2841 120),Z3941⟩,⟨(R u21 Z1052 21),(R u120 Z2047 120),(R (R Z3233 u59 59) u64 64),Z4035⟩⟩,⟨⟨⟨Z152,Z4138,Z152,Z152⟩,(R u21 Z1452 21),Z2347,Z3652⟩,⟨(R Z507 u76 76),(R Z1653 u92 92),Z2588,Z3863⟩,⟨Z811,(R u101 Z1889 101),(R u121 Z2931 121),Z3960⟩,⟨(R u85 Z1107 85),(R u121 Z2096 121),(R u128 (R u120 Z3301 120) 128),Z4067⟩⟩,⟨⟨⟨Z288,Z4158,Z288,Z288⟩,Z1518,Z2379,Z3710⟩,⟨Z647,Z1732,(R u120 Z2685 120),(R Z3895 u76 76)⟩,⟨Z920,(R u101 Z1932 101),(R u121 Z2978 121),Z3980⟩,⟨Z1180,Z2165,Z3325,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4106,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u121 (R u91 Z1265 91) 121),Z2263,Z3491⟩,⟨Z406,Z1550,Z2408,Z3763⟩,⟨(R Z747 u11 11),Z1785,(R Z2776 u56 56),(R Z3928 u76 76)⟩,⟨Z1018,Z2011,Z3158,(R Z4021 u20 20)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4124,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1338 u92 92),Z2330,Z3598⟩,⟨Z475,Z1587,(R u57 Z2490 57),Z3824⟩,⟨Z787,Z1859,(R u128 (R u120 Z2894 120) 128),Z3947⟩,⟨(R u85 Z1062 85),(R u120 Z2053 120),(R u128 Z3246 128),Z4039⟩⟩,⟨⟨⟨Z173,Z4142,Z173,Z173⟩,(R u85 Z1487 85),Z2354,Z3658⟩,⟨(R u91 (R u75 Z554 75) 91),(R u37 (R u1 Z1677 1) 37),Z2593,Z3873⟩,⟨Z819,(R u101 Z1895 101),(R u121 Z2939 121),Z3966⟩,⟨Z1129,Z2135,(R u128 (R u120 Z3305 120) 128),Z4071⟩⟩,⟨⟨⟨Z309,Z4165,Z309,Z309⟩,Z1527,Z2385,Z3716⟩,⟨Z671,Z1750,Z2689,Z3903⟩,⟨Z924,(R u101 Z1938 101),(R u121 Z2982 121),Z3989⟩,⟨(R (R Z1204 u20 20) u56 56),Z2169,Z3333,Z4088⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4093,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u120 Z1218 120),(R (R (R Z2195 u11 11) u44 44) u59 59),Z3388⟩,⟨(R Z352 u69 69),Z1537,Z2390,Z3724⟩,⟨Z701,Z1756,(R u37 (R u21 Z2710 21) 37),Z3913⟩,⟨(R Z930 u81 81),(R u37 Z1969 37),Z3105,Z3999⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4112,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1288,Z2276,Z3506⟩,⟨(R u65 Z440 65),Z1561,Z2426,Z3780⟩,⟨(R u75 Z762 75),Z1800,Z2797,(R (R Z3933 u76 76) u115 115)⟩,⟨(R Z1036 u92 92),Z2026,(R Z3183 u58 58),(R Z4026 u20 20)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4130,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),Z2340,Z3619⟩,⟨Z492,(R u91 Z1598 91),(R Z2562 u58 58),Z3840⟩,⟨Z794,Z1868,(R u128 (R u120 Z2905 120) 128),Z3952⟩,⟨(R u21 Z1080 21),Z2064,(R u128 Z3294 128),Z4044⟩⟩,⟨⟨⟨Z186,(R Z4148 u115 115),Z186,Z186⟩,Z1504,Z2367,Z3668⟩,⟨(R (R u75 Z560 75) u76 76),(R u101 (R u65 Z1704 65) 101),Z2647,Z3879⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1907 37),(R u121 Z2944 121),Z3971⟩,⟨(R u21 Z1142 21),(R (R Z2143 u44 44) u58 58),(R u128 (R u120 Z3310 120) 128),Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4099,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u120 Z1224 120),Z2251,Z3432⟩,⟨Z369,Z1542,Z2395,Z3746⟩,⟨Z719,Z1765,(R u101 (R u85 Z2736 85) 101),(R Z3919 u76 76)⟩,⟨(R (R Z957 u20 20) u27 27),Z1983,(R u57 Z3117 57),Z4006⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4116,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1305,Z2299,Z3525⟩,⟨Z459,Z1573,(R (R Z2456 u44 44) u64 64),Z3787⟩,⟨Z778,Z1831,(R Z2829 u56 56),(R Z3938 u76 76)⟩,⟨(R Z1040 u92 92),Z2044,Z3209,(R Z4031 u20 20)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4134 u115 115),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u28 Z1413 28),Z2344,Z3641⟩,⟨Z504,Z1609,Z2574,Z3860⟩,⟨Z805,(R u37 Z1879 37),(R u57 Z2926 57),Z3956⟩,⟨(R u21 Z1086 21),(R u57 Z2076 57),(R u128 (R u120 Z3298 120) 128),Z4049⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4153 u115 115),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1513,Z2374,Z3694⟩,⟨Z622,Z1726,Z2661,Z3883⟩,⟨Z901,(R u37 Z1911 37),(R u121 Z2975 121),Z3975⟩,⟨(R u85 Z1157 85),Z2156,Z3321,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4103,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u120 Z1228 120),Z2257,Z3458⟩,⟨Z403,Z1546,Z2401,Z3759⟩,⟨Z724,Z1774,Z2753,(R Z3925 u76 76)⟩,⟨(R u91 Z979 91),(R u101 Z1996 101),(R u121 Z3143 121),(R Z4017 u20 20)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4121,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1335 u92 92),(R u101 Z2313 101),Z3560⟩,⟨Z472,(R u91 Z1584 91),(R (R Z2461 u44 44) u64 64),Z3816⟩,⟨Z784,(R Z1844 u44 44),(R u120 Z2842 120),(R Z3943 u20 20)⟩,⟨(R u21 Z1057 21),(R u120 Z2049 120),(R (R Z3234 u59 59) u64 64),Z4036⟩⟩,⟨⟨⟨Z156,Z4139,Z156,Z156⟩,(R u85 Z1475 85),Z2348,Z3653⟩,⟨(R Z509 u76 76),Z1659,Z2589,Z3864⟩,⟨Z813,(R u101 Z1890 101),(R u121 Z2932 121),Z3961⟩,⟨(R u85 Z1108 85),(R u121 Z2100 121),(R u128 Z3302 128),Z4068⟩⟩,⟨⟨⟨Z290,Z4159,Z290,Z290⟩,Z1519,Z2381,Z3712⟩,⟨Z648,Z1734,(R u120 Z2686 120),Z3896⟩,⟨Z921,(R u101 Z1933 101),(R u121 Z2979 121),(R Z3981 u20 20)⟩,⟨Z1182,Z2166,Z3327,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4107 u115 115),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u121 Z1268 121),Z2266,Z3495⟩,⟨(R u1 Z411 1),Z1551,Z2409,Z3764⟩,⟨(R Z749 u11 11),Z1787,(R Z2777 u56 56),(R Z3929 u76 76)⟩,⟨Z1019,Z2016,Z3166,(R Z4022 u20 20)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4125,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1340 u92 92),Z2332,Z3603⟩,⟨Z477,(R u91 Z1591 91),(R (R Z2537 u81 81) u115 115),Z3825⟩,⟨Z789,Z1862,(R u128 (R u120 Z2899 120) 128),Z3948⟩,⟨(R u85 Z1068 85),(R u120 Z2054 120),(R Z3263 u123 123),Z4040⟩⟩,⟨⟨⟨Z177,Z4143,Z177,Z177⟩,(R u85 Z1488 85),Z2356,Z3661⟩,⟨(R u91 (R u75 Z555 75) 91),(R u37 (R u1 Z1678 1) 37),Z2600,Z3874⟩,⟨Z823,(R u101 Z1898 101),(R u121 Z2940 121),Z3967⟩,⟨(R u21 Z1130 21),(R (R Z2138 u44 44) u58 58),(R u128 Z3306 128),(R Z4072 u115 115)⟩⟩,⟨⟨⟨(R Z323 u5 5),Z4166,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1529,Z2386,Z3718⟩,⟨Z674,Z1752,(R u120 Z2690 120),Z3904⟩,⟨Z925,Z1958,Z3052,Z3990⟩,⟨(R (R Z1205 u20 20) u56 56),Z2170,Z3339,(R Z4089 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4094,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1219,(R u75 Z2200 75),Z3390⟩,⟨Z353,Z1538,Z2391,Z3735⟩,⟨Z713,Z1758,(R u37 (R u21 Z2716 21) 37),Z3915⟩,⟨(R Z932 u81 81),(R u37 Z1970 37),(R u57 Z3106 57),Z4001⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4113,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u28 Z1289 28),(R u37 Z2278 37),Z3517⟩,⟨(R u65 Z441 65),Z1562,Z2432,Z3782⟩,⟨(R u75 Z763 75),(R Z1817 u115 115),Z2806,(R Z3934 u76 76)⟩,⟨(R Z1037 u92 92),Z2029,(R (R Z3184 u58 58) u64 64),(R (R Z4027 u20 20) u115 115)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4131,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u28 Z1406 28),Z2341,Z3620⟩,⟨Z495,Z1603,(R Z2563 u58 58),Z3854⟩,⟨Z795,Z1869,(R u120 Z2908 120),Z3953⟩,⟨(R u21 Z1081 21),(R u57 Z2067 57),(R u128 (R u120 Z3295 120) 128),Z4045⟩⟩,⟨⟨⟨Z258,(R Z4149 u115 115),Z258,Z258⟩,Z1507,Z2368,Z3670⟩,⟨(R (R Z587 u11 11) u44 44),Z1712,Z2649,Z3880⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1908 37),(R (R u121 Z2945 121) u123 123),Z3972⟩,⟨(R u21 Z1144 21),Z2144,(R u128 Z3313 128),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4100,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1225,Z2252,Z3433⟩,⟨Z377,Z1543,Z2398,Z3752⟩,⟨Z720,Z1770,(R u101 (R u85 Z2742 85) 101),(R Z3920 u76 76)⟩,⟨(R u91 Z967 91),(R u101 Z1985 101),(R u57 Z3118 57),Z4011⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4117 u115 115),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1313 u58 58),(R u101 Z2304 101),Z3546⟩,⟨Z463,(R Z1574 u27 27),(R (R Z2458 u44 44) u64 64),Z3789⟩,⟨Z779,(R Z1839 u44 44),(R Z2830 u56 56),(R Z3939 u76 76)⟩,⟨(R Z1041 u92 92),(R u120 Z2045 120),Z3211,(R Z4032 u20 20)⟩⟩,⟨⟨⟨Z141,Z4135,Z141,Z141⟩,(R u28 (R (R Z1418 u20 20) u27 27) 28),Z2345,Z3642⟩,⟨Z505,(R u28 Z1612 28),Z2583,Z3861⟩,⟨Z806,(R u37 Z1882 37),(R u57 Z2928 57),Z3958⟩,⟨(R u85 Z1103 85),(R u57 Z2080 57),(R u128 (R u120 Z3299 120) 128),Z4065⟩⟩,⟨⟨⟨Z284,Z4156,Z284,Z284⟩,Z1515,Z2376,Z3707⟩,⟨(R Z644 u5 5),Z1728,(R (R Z2673 u20 20) u56 56),Z3885⟩,⟨Z903,(R u37 Z1913 37),(R u121 Z2976 121),Z3978⟩,⟨(R u85 Z1168 85),Z2158,Z3322,Z4082⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4104,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u57 Z1254 57),Z2260,Z3467⟩,⟨Z404,Z1548,Z2402,Z3760⟩,⟨Z727,Z1775,Z2770,(R Z3926 u76 76)⟩,⟨(R (R Z985 u81 81) u115 115),(R u101 Z1997 101),(R u121 Z3144 121),(R Z4019 u20 20)⟩⟩,⟨⟨⟨Z88,Z4122,Z88,Z88⟩,(R Z1336 u92 92),Z2325,Z3564⟩,⟨Z473,(R u91 Z1585 91),(R u128 Z2475 128),Z3820⟩,⟨Z785,Z1851,(R Z2858 u115 115),Z3944⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u120 Z2051 120),(R (R Z3236 u59 59) u64 64),Z4037⟩⟩,⟨⟨⟨Z159,Z4140,Z159,Z159⟩,(R u85 Z1478 85),Z2351,Z3654⟩,⟨(R u91 (R u75 Z550 75) 91),(R u37 (R u1 Z1666 1) 37),Z2590,Z3866⟩,⟨Z817,(R u101 Z1891 101),(R u121 Z2933 121),(R Z3963 u20 20)⟩,⟨(R u85 Z1109 85),Z2112,(R u128 Z3303 128),Z4069⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4160,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1520,Z2382,Z3713⟩,⟨Z650,Z1735,Z2687,(R Z3900 u20 20)⟩,⟨Z922,(R u101 Z1936 101),(R u121 Z2980 121),Z3983⟩,⟨Z1190,Z2167,Z3328,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4108,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u121 Z1271 121),(R Z2271 u76 76),Z3496⟩,⟨(R u1 Z414 1),Z1552,Z2413,Z3775⟩,⟨(R u75 Z756 75),Z1791,(R u120 Z2790 120),(R Z3930 u76 76)⟩,⟨Z1022,Z2018,(R (R Z3179 u58 58) u64 64),(R Z4023 u20 20)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4126 u115 115),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u91 (R u75 Z1379 75) 91),Z2333,Z3608⟩,⟨Z478,(R u91 Z1592 91),Z2541,Z3830⟩,⟨Z790,Z1865,(R u128 (R u120 Z2900 120) 128),Z3949⟩,⟨(R u85 Z1073 85),(R u120 Z2056 120),(R u128 Z3291 128),Z4041⟩⟩,⟨⟨⟨Z179,Z4145,Z179,Z179⟩,Z1496,Z2361,Z3663⟩,⟨(R u75 Z556 75),(R u101 (R u65 Z1692 65) 101),(R Z2615 u59 59),Z3875⟩,⟨(R Z825 u76 76),(R u101 Z1901 101),(R u121 Z2941 121),Z3968⟩,⟨(R u21 Z1131 21),(R (R Z2140 u44 44) u58 58),(R u128 (R u120 Z3307 120) 128),Z4073⟩⟩,⟨⟨⟨Z331,Z4167,Z331,Z331⟩,Z1532,Z2387,Z3719⟩,⟨Z693,Z1753,(R u120 Z2691 120),Z3905⟩,⟨Z926,(R u37 Z1959 37),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z3993⟩,⟨Z1213,(R (R Z2191 u44 44) u59 59),Z3341,(R Z4090 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4097,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u120 Z1221 120),(R Z2217 u123 123),Z3399⟩,⟨Z360,Z1539,Z2392,Z3737⟩,⟨Z717,Z1761,(R u37 (R u21 Z2719 21) 37),Z3916⟩,⟨(R Z934 u81 81),(R u37 Z1972 37),(R u57 Z3111 57),(R Z4003 u115 115)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4114,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u28 Z1300 28),(R u37 Z2285 37),Z3519⟩,⟨(R u75 (R u65 Z443 65) 75),Z1563,Z2435,Z3784⟩,⟨Z774,Z1818,Z2823,(R Z3935 u76 76)⟩,⟨Z1038,(R Z2034 u56 56),(R u128 Z3188 128),(R Z4028 u20 20)⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z4132,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,(R u28 Z1407 28),Z2342,Z3632⟩,⟨Z502,Z1606,(R Z2565 u58 58),Z3858⟩,⟨Z796,Z1870,(R u57 Z2923 57),(R Z3954 u115 115)⟩,⟨(R u21 Z1083 21),(R u57 Z2070 57),(R u128 Z3296 128),Z4047⟩⟩,⟨⟨⟨Z261,(R Z4151 u115 115),Z261,Z261⟩,Z1510,Z2372,Z3686⟩,⟨Z619,Z1723,Z2650,Z3881⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1909 37),(R u121 Z2973 121),Z3973⟩,⟨(R u21 Z1145 21),Z2147,Z3317,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4101,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u120 Z1226 120),Z2254,Z3439⟩,⟨Z400,Z1544,Z2399,Z3756⟩,⟨Z721,Z1771,(R u101 (R u85 Z2745 85) 101),(R (R Z3922 u20 20) u76 76)⟩,⟨Z968,(R u101 Z1986 101),(R u121 Z3132 121),Z4013⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4118,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1331,(R u101 Z2310 101),Z3551⟩,⟨Z466,(R u91 Z1580 91),(R Z2459 u64 64),Z3800⟩,⟨Z781,(R Z1842 u44 44),(R u120 Z2840 120),Z3940⟩,⟨(R u21 Z1050 21),Z2046,(R (R Z3232 u59 59) u64 64),(R Z4033 u20 20)⟩⟩,⟨⟨⟨Z150,Z4136,Z150,Z150⟩,(R u21 Z1449 21),Z2346,Z3645⟩,⟨(R Z506 u76 76),(R Z1630 u64 64),Z2586,Z3862⟩,⟨Z807,(R u37 (R Z1888 u5 5) 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3959⟩,⟨(R u85 Z1104 85),(R u121 Z2093 121),(R u128 Z3300 128),Z4066⟩⟩,⟨⟨⟨Z287,Z4157,Z287,Z287⟩,Z1516,Z2378,Z3708⟩,⟨Z645,Z1729,(R u120 Z2684 120),Z3886⟩,⟨(R Z904 u20 20),(R u37 Z1915 37),(R u121 Z2977 121),Z3979⟩,⟨(R u85 Z1170 85),Z2164,Z3323,Z4083⟩⟩⟩,⟨⟨⟨⟨Z35,Z4105,Z35,Z35⟩,(R Z1256 u27 27),Z2261,Z3488⟩,⟨Z405,Z1549,Z2406,Z3762⟩,⟨Z738,Z1782,Z2771,(R Z3927 u76 76)⟩,⟨Z1016,(R u101 Z2000 101),Z3155,(R Z4020 u20 20)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4123,(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1337 u92 92),Z2329,Z3583⟩,⟨Z474,(R u91 Z1586 91),Z2483,Z3823⟩,⟨Z786,Z1858,(R u128 (R u120 Z2890 120) 128),Z3946⟩,⟨(R u85 Z1060 85),Z2052,(R u128 Z3241 128),Z4038⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4141 u115 115),(R Z164 u20 20),(R Z164 u20 20)⟩,(R u85 Z1482 85),Z2353,Z3656⟩,⟨(R u75 Z551 75),(R u37 (R u1 Z1672 1) 37),Z2591,Z3868⟩,⟨Z818,(R u101 Z1894 101),(R u121 Z2934 121),Z3964⟩,⟨Z1128,Z2117,(R u128 (R u120 Z3304 120) 128),Z4070⟩⟩,⟨⟨⟨Z308,Z4161,Z308,Z308⟩,Z1521,Z2383,Z3715⟩,⟨Z660,Z1749,Z2688,Z3901⟩,⟨Z923,(R u101 Z1937 101),(R u121 Z2981 121),Z3987⟩,⟨Z1196,Z2168,Z3331,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4109,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u121 (R u91 Z1274 91) 121),(R Z2272 u76 76),Z3503⟩,⟨(R u75 (R u65 Z434 65) 75),Z1553,Z2421,Z3776⟩,⟨(R u75 Z757 75),Z1796,(R u120 Z2791 120),(R Z3931 u76 76)⟩,⟨Z1027,Z2020,(R (R Z3180 u58 58) u64 64),(R Z4024 u20 20)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4127,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u91 (R u75 Z1381 75) 91),Z2335,Z3611⟩,⟨Z484,(R u91 Z1596 91),Z2547,Z3833⟩,⟨Z792,Z1866,(R u120 Z2901 120),Z3950⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u120 Z2057 120),(R u128 (R u120 Z3292 120) 128),Z4042⟩⟩,⟨⟨⟨Z180,Z4146,Z180,Z180⟩,Z1500,Z2362,Z3665⟩,⟨(R u91 (R u75 Z557 75) 91),(R u101 (R u65 Z1698 65) 101),(R Z2616 u59 59),Z3876⟩,⟨(R Z828 u76 76),(R u101 (R Z1904 u69 69) 101),(R u121 Z2942 121),Z3969⟩,⟨(R u21 Z1132 21),(R (R Z2141 u44 44) u58 58),(R u128 (R u120 Z3308 120) 128),Z4074⟩⟩,⟨⟨Z334,Z1533,Z2388,Z3721⟩,⟨Z694,Z1754,(R u120 Z2692 120),Z3908⟩,⟨Z927,(R u37 Z1960 37),(R u128 Z3095 128),Z3995⟩,⟨(R u120 Z1215 120),(R (R (R Z2193 u11 11) u44 44) u59 59),Z3351,Z4091⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
