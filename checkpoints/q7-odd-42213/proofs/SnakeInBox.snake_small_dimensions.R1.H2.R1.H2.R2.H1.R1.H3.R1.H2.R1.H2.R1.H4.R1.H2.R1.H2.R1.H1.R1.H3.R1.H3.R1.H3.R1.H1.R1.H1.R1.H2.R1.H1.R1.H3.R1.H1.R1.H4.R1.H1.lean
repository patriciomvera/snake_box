import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s2540097 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 10469859356) (lf 155655) (lf 155655)) (lf 128104984289445) (lf 1925325) (lf 141303419347153)) (node (node (lf 7379382255801213173892) (lf 12885450816) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 106114751766697) (lf 132506252353737) (lf 141304224751857)) (node (node (lf 47830433718279) (lf 16644923512) (lf 47830433718279) (lf 47830433718279)) (lf 11658900734477227884572) (lf 140202699579599) (lf 3473719)) (node (lf 855771900466610318) (lf 1597507) (lf 16712016041) (lf 3424633))) (node (node (node (lf 10000343173) (lf 876579) (lf 10000343173) (lf 10000343173)) (lf 4094042157) (lf 13758931085) (lf 1024121)) (node (node (lf 11745239183) (lf 15033172035) (lf 11745239183) (lf 11745239183)) (lf 12550856883) (lf 1605780) (lf 3187075)) (node (lf 118209782145171) (lf 139100905906333) (lf 1153045214564843680) (lf 3342663)) (node (lf 53330676293649) (lf 1613957) (lf 13429734148749316948012) (lf 3539327))) (node (node (node (lf 10134560903) (lf 1925288) (lf 10134560903) (lf 10134560903)) (lf 7449485359) (lf 14966972615) (lf 8389369917)) (node (node (lf 10403094675) (lf 123158724870216) (lf 10403094675) (lf 10403094675)) (lf 34638307581975) (lf 14967070875) (lf 3178765)) (node (lf 10330428900450345582600) (lf 140200686117047) (lf 61029808136231) (lf 3473751)) (node (lf 123708011454609) (lf 127007083520135) (lf 69826572574767) (lf 131951059927056))) (node (node (node (lf 84122371432583) (lf 16644472952) (lf 84122371432583) (lf 84122371432583)) (lf 8781505959783715618958) (lf 62127843385361) (lf 140204578824383)) (node (node (lf 12147925139) (lf 126458870415456) (lf 12147925139) (lf 12147925139)) (lf 4228341787) (lf 69825498701903) (lf 3211559)) (node (lf 51131384569877) (lf 11806208975238779502624) (lf 62129454243913) (lf 3457383)) (node (lf 10847144907794593103878) (lf 12101424440460528091144) (lf 9372026984762366017710) (lf 15771828248)))) (node (node (node (node (lf 1597573) (lf 138548935098396) (lf 1597573) (lf 1597573)) (lf 8560081976655523119240) (lf 1053962173398220994) (lf 9445818464107210014896)) (node (node (lf 1155085) (lf 123158187999296) (lf 1155085) (lf 1155085)) (lf 132504104607917) (lf 8855446076609906966728) (lf 141304224686273)) (node (node (lf 10256777044238822162438) (lf 17047576702) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 103916399665309) (lf 9371954918371161194702) (lf 3350935)) (node (lf 999903581619536014) (lf 1630403) (lf 132506789159081) (lf 3539321))) (node (node (node (lf 11074183301) (lf 16912449571) (lf 11074183301) (lf 11074183301)) (lf 11879686309) (lf 5436465223) (lf 17181909224)) (node (node (lf 113811198697607) (lf 1925187) (lf 113811198697607) (lf 113811198697607)) (lf 103915996995749) (lf 188022797295638) (lf 3260675)) (node (lf 118209782145159) (lf 35738356244535) (lf 15906660549) (lf 3490121)) (node (lf 15100813469) (lf 56630687899719) (lf 16175177901) (lf 11275468816))) (node (node (node (lf 11208417415) (lf 17047027838) (lf 11208417415) (lf 11208417415)) (lf 4228243471) (lf 16040714383) (lf 140754468946156)) (node (node (lf 12013756563) (lf 131954818023496) (lf 12013756563) (lf 12013756563)) (lf 11437260579666835849238) (lf 68725987057755) (lf 3277077)) (node (lf 84122707067016) (lf 12819325111) (lf 1612345848116068390) (lf 3277149)) (node (lf 99517413531813) (lf 127008023044231) (lf 110621361574202983892762670) (lf 10200834072))) (node (node (node (lf 110511187370119) (lf 12214362166) (lf 110511187370119) (lf 110511187370119)) (lf 35737416605713) (lf 123709085573321) (lf 1153061708313116862)) (node (node (lf 99516071190661) (lf 136354475212896) (lf 99516071190661) (lf 99516071190661)) (lf 12819325083) (lf 123710025195735) (lf 3162411)) (node (lf 103914386186389) (lf 106115691421857) (lf 16712016103) (lf 3342701)) (node (lf 100616656707719) (lf 1044949476249747652) (lf 1974385) (lf 139648178307096)))) (node (node (node (node (lf 106662426886276) (lf 12214255651) (lf 106662426886276) (lf 106662426886276)) (lf 10994736881380318609442) (lf 7315529805) (lf 9445818463007429755056)) (node (node (lf 95118293082253) (lf 131954281152576) (lf 95118293082253) (lf 95118293082253)) (lf 132503030800529) (lf 1728659) (lf 141303956119745)) (node (node (lf 10268893319) (lf 138555109113976) (lf 10268893319) (lf 10268893319)) (lf 106115557138589) (lf 1585320401457348688) (lf 3506497)) (node (lf 35736342732825) (lf 1459208065340948484) (lf 909419) (lf 3391869))) (node (node (node (lf 1105927) (lf 12886278208) (lf 1105927) (lf 1105927)) (lf 12684992677) (lf 7449731143) (lf 17114833147)) (node (node (lf 6493974569610265067656) (lf 16107724912) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 103366241173652) (lf 122060220809414) (lf 3449251)) (node (lf 31337759301653) (lf 69823350956079) (lf 129757943185572) (lf 3244363)) (node (lf 12953329809) (lf 56630687883271) (lf 16980484269) (lf 9664225296))) (node (node (node (lf 1122313) (lf 1597620) (lf 1122313) (lf 1122313)) (lf 12819243183) (lf 62127843434569) (lf 140754468831420)) (node (node (lf 15944596496403) (lf 123159664394326) (lf 15944596496403) (lf 15944596496403)) (lf 100617260679318) (lf 68725987057693) (lf 3424537)) (node (lf 1270064576834265106) (lf 140200551833775) (lf 131407143297191) (lf 3408225)) (node (lf 11342749829) (lf 8486466157489704943750) (lf 140203907735759) (lf 105563317338136))) (node (node (node (lf 110510650499205) (lf 123157516910646) (lf 110510650499205) (lf 110510650499205)) (lf 11215908654132681342992) (lf 123709085573265) (lf 141304359002337)) (node (node (lf 10537312389) (lf 15772467302) (lf 10537312389) (lf 10537312389)) (lf 9224227824150620029082) (lf 140202833862871) (lf 3326251)) (node (lf 846764701413228692) (lf 141300197728433) (lf 132506789404873) (lf 3309935)) (node (lf 127005875364007) (lf 1044949476249747592) (lf 62129454063665) (lf 100066027552796)))) (node (node (node (node (lf 4630585349) (lf 13422362659) (lf 4630585349) (lf 4630585349)) (lf 1532079) (lf 14027432133) (lf 1859795)) (node (node (lf 918828892453707908) (lf 13422362691) (lf 918828892453707908) (lf 918828892453707908)) (lf 8855301943827497320592) (lf 1720516) (lf 9482770506747171569856)) (node (lf 118207768879239) (lf 139101174472861) (lf 141302345490641) (lf 3227973)) (node (lf 53330676293661) (lf 13490495621) (lf 2056427) (lf 3383707))) (node (node (node (lf 2617434119) (lf 14362673238) (lf 2617434119) (lf 2617434119)) (lf 15906218125) (lf 14027448519) (lf 17114816699)) (node (node (lf 7674638256168252833928) (lf 16913031292) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1499191) (lf 999917328870719638) (lf 3178761)) (node (lf 10330320810210796666888) (lf 12953575611) (lf 1892455) (lf 3359055)) (node (lf 123705863938201) (lf 127007486189767) (lf 69826572574823) (lf 123154966773776))) (node (node (node (lf 40133852209157) (lf 15436513382) (lf 40133852209157) (lf 40133852209157)) (lf 16040452263) (lf 62128917192781) (lf 210015244632126)) (node (node (lf 99516071190675) (lf 131955757547606) (lf 99516071190675) (lf 99516071190675)) (lf 66524816023607) (lf 53332690034775) (lf 3326235)) (node (lf 12550627475) (lf 1581121) (lf 1071984270166769830) (lf 3514795)) (node (lf 1368103) (lf 57729259986953) (lf 140203773452463) (lf 117657945423896))) (node (node (node (lf 92919001391241) (lf 131953610063926) (lf 92919001391241) (lf 92919001391241)) (lf 132503030849705) (lf 114912724066449) (lf 141304358969537)) (node (node (lf 1237015) (lf 139653412798566) (lf 1237015) (lf 1237015)) (lf 35738221912093) (lf 17114603743) (lf 3178801)) (node (lf 14966595735) (lf 1153027620231151776) (lf 16712081641) (lf 3457393)) (node (lf 1035927981531652230) (lf 12175328519692063703106) (lf 13577312605488242360368) (lf 109961632350236))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15771861020) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128104984289417) (lf 1695939) (lf 141303419314385)) (node (node (lf 7379454317793297612932) (lf 13087801408) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 97318390276241) (lf 123709085524113) (lf 141304224751841)) (node (node (lf 47832447000599) (lf 16912449643) (lf 47832447000599) (lf 47832447000599)) (lf 106115557187765) (lf 14967038159) (lf 3506487)) (node (lf 999887088542466190) (lf 565315) (lf 15638012073) (lf 3449251))) (node (node (node (lf 11074084997) (lf 1925155) (lf 11074084997) (lf 11074084997)) (lf 3288702989) (lf 15906480269) (lf 2039929)) (node (node (lf 13892722831) (lf 15033983072) (lf 13892722831) (lf 13892722831)) (lf 12282388627) (lf 1761367) (lf 3195139)) (node (lf 12282159239) (lf 7084401006900703232156) (lf 1153045214564843680) (lf 3375433)) (node (lf 10805813401) (lf 1630279) (lf 13429788191944845393964) (lf 83572547584016))) (node (node (node (lf 11208302727) (lf 16107503728) (lf 11208302727) (lf 11208302727)) (lf 4228243495) (lf 16040714439) (lf 1711436585126035516)) (node (node (lf 12013707411) (lf 126457259802696) (lf 12013707411) (lf 12013707411)) (lf 1396149973103861798) (lf 14698569883) (lf 3211535)) (node (lf 720660063086346376) (lf 12953575599) (lf 1612349146718330950) (lf 3490135)) (node (lf 303139) (lf 127008023109831) (lf 69826438291535) (lf 136349106503696))) (node (node (node (lf 92918464454791) (lf 16912908412) (lf 92918464454791) (lf 92918464454791)) (lf 1450033) (lf 62128917192721) (lf 1153061709118554334)) (node (node (lf 86321931657349) (lf 15033262176) (lf 86321931657349) (lf 86321931657349)) (lf 12819341499) (lf 69825364451415) (lf 3227943)) (node (lf 85835946946058649289785356) (lf 11806208975238511067168) (lf 66527500755017) (lf 3506535)) (node (lf 100617059377319) (lf 12101532526851584983048) (lf 8855513644349823500462) (lf 131951596797976)))) (node (node (node (node (lf 1204359) (lf 139648446742556) (lf 1204359) (lf 1204359)) (lf 1044928033423917192) (lf 1679437) (lf 8892402629997261095088)) (node (node (lf 9887797121270329483268) (lf 126456722931776) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 132503030833297) (lf 8855378520966094717072) (lf 141304224555201)) (node (node (lf 10268893331) (lf 136355548954736) (lf 10268893331) (lf 10268893331)) (lf 139100906021045) (lf 1843297) (lf 3375425)) (node (lf 999903581216882830) (lf 1728707) (lf 136904835670185) (lf 3187075))) (node (node (node (lf 13221666949) (lf 17046683683) (lf 13221666949) (lf 13221666949)) (lf 12685025453) (lf 6376005711) (lf 2097401)) (node (node (lf 1187857) (lf 1597547) (lf 1187857) (lf 1187857)) (lf 99517816152213) (lf 188022327394326) (lf 3293443)) (node (lf 7896026202252887867526) (lf 69823350956091) (lf 15637979301) (lf 3539273)) (node (lf 10805780625) (lf 47833655336967) (lf 139104396091597) (lf 12080775184))) (node (node (node (lf 13355901063) (lf 12215287862) (lf 13355901063) (lf 13355901063)) (lf 7449600047) (lf 8781650092566125265038) (lf 1153060609606910140)) (node (node (lf 14161240211) (lf 136352864600136) (lf 14161240211) (lf 14161240211)) (lf 105015642742935) (lf 53332555816989) (lf 3277079)) (node (lf 87971199107208) (lf 140200551866551) (lf 13208364209916567142438) (lf 3211615)) (node (lf 11611218085) (lf 8486466157489772093634) (lf 140203907735783) (lf 11275534360))) (node (node (node (lf 110512261111943) (lf 13087719478) (lf 110512261111943) (lf 110512261111943)) (lf 62126769446957) (lf 132505178595529) (lf 1148555359906676926)) (node (node (lf 10268876933) (lf 138553498501216) (lf 10268876933) (lf 10268876933)) (lf 16845889723) (lf 140202833862875) (lf 3195179)) (node (lf 103914386186381) (lf 141300197744829) (lf 15638257865) (lf 3211631)) (node (lf 127005875314855) (lf 936859236700815496) (lf 62129856946257) (lf 10469269532)))) (node (node (node (node (lf 1089541) (lf 12885426211) (lf 1089541) (lf 1089541)) (lf 1433773) (lf 5436448781) (lf 2056419)) (node (node (lf 112710479126669) (lf 136352327729216) (lf 112710479126669) (lf 112710479126669)) (lf 132504104607889) (lf 14698602707) (lf 141303419248833)) (node (node (lf 12282175639) (lf 139654620758136) (lf 12282175639) (lf 12282175639)) (lf 139101174472885) (lf 1585320401457348640) (lf 3522881)) (node (lf 53328528777241) (lf 13758963909) (lf 1941739) (lf 3416479))) (node (node (node (lf 1543577607) (lf 1376323) (lf 1543577607) (lf 1543577607)) (lf 15906218149) (lf 5302181903) (lf 16980599003)) (node (node (lf 7674566190327676371080) (lf 16643981379) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 99517749035156) (lf 122060220809366) (lf 3514795)) (node (lf 18143619768329) (lf 69823216705591) (lf 127558517031076) (lf 3260747)) (node (lf 15100813457) (lf 98531217785703672605851654) (lf 15906480301) (lf 13087408144))) (node (node (node (lf 13745036271623) (lf 13423247432) (lf 13745036271623) (lf 13745036271623)) (lf 16040468655) (lf 62128917192783) (lf 2089087)) (node (node (lf 15944596496389) (lf 126458199326806) (lf 15944596496389) (lf 15944596496389)) (lf 104465886920854) (lf 12839366271999406604316) (lf 3473689)) (node (lf 10537361555) (lf 17114325175) (lf 1071984270166999238) (lf 3440993)) (node (lf 12148121765) (lf 1646665) (lf 140203907735727) (lf 10201096216))) (node (node (node (lf 92919001325701) (lf 126456051843126) (lf 92919001325701) (lf 92919001325701)) (lf 11216124826914795126800) (lf 132505178595473) (lf 141304359002305)) (node (node (lf 12147990677) (lf 131956831289446) (lf 12147990677) (lf 12147990677)) (lf 1548349) (lf 15101321431) (lf 3391789)) (node (lf 846764701413228684) (lf 141300197728417) (lf 132506789404841) (lf 3342703)) (node (lf 127005338427527) (lf 1044949476249731208) (lf 13577312605488510992464) (lf 105563585773596)))) (node (node (node (node (lf 1409392645) (lf 14362001443) (lf 1409392645) (lf 1409392645)) (lf 1925295) (lf 15906513101) (lf 1859763)) (node (node (lf 1216014781417381894) (lf 13423370312) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 12282405043) (lf 1720468) (lf 9482770504547611443392)) (node (lf 118209782161559) (lf 103915996946589) (lf 140752589668560) (lf 3293509)) (node (lf 35736342700049) (lf 13490495621) (lf 1941613) (lf 3441023))) (node (node (node (lf 4764917767) (lf 15033761888) (lf 4764917767) (lf 4764917767)) (lf 1433647) (lf 14966989007) (lf 16846119099)) (node (node (lf 1204243) (lf 17046683715) (lf 1204243) (lf 1204243)) (lf 34638441930791) (lf 1794139) (lf 3211529)) (node (lf 10330428900450345598996) (lf 140200686117051) (lf 61029942616135) (lf 3178833)) (node (lf 106113677893777) (lf 113812943986823) (lf 62129856897103) (lf 126453501706256))) (node (node (node (lf 40133852274697) (lf 1474667) (lf 40133852274697) (lf 40133852274697)) (lf 12819226767) (lf 53331750395921) (lf 210015244501054)) (node (node (lf 10268876947) (lf 136353804124246) (lf 10268876947) (lf 10268876947)) (lf 66524279136281) (lf 69825498701915) (lf 3391773)) (node (lf 981886983818403986) (lf 35738356228145) (lf 1071983720075411622) (lf 3539297)) (node (lf 56628540203047) (lf 44535120437257) (lf 131407143362735) (lf 123155503644696))) (node (node (node (lf 110511187435657) (lf 136351656640566) (lf 110511187435657) (lf 110511187435657)) (lf 106114751783057) (lf 132506252353741) (lf 141304358904033)) (node (node (lf 30238247673875) (lf 16107044971) (lf 30238247673875) (lf 30238247673875)) (lf 68723839311917) (lf 140202699612375) (lf 3211569)) (node (lf 14966841505) (lf 9445602264933595480224) (lf 16175145161) (lf 3482023)) (node (lf 97318121824421) (lf 1695949) (lf 13577312604388730732592) (lf 117658213859356))))) (node (node (node (node (node (lf 1106053) (lf 131951865233436) (lf 1106053) (lf 1106053)) (lf 792726454291169416) (lf 1794255) (lf 141303419314353)) (node (node (lf 7379454317793767399558) (lf 109964048269376) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 132503030833321) (lf 132505178546321) (lf 141304224751809)) (node (node (lf 47832446984211) (lf 16913358972) (lf 47832446984211) (lf 47832446984211)) (lf 106115557187741) (lf 17114587351) (lf 3522871)) (node (lf 999903581619568790) (lf 581699) (lf 136905372803273) (lf 3473785))) (node (node (node (lf 13221568645) (lf 16107044899) (lf 13221568645) (lf 13221568645)) (lf 7315267629) (lf 1062963875027648652) (lf 206716307046456)) (node (node (lf 11745222791) (lf 15435874371) (lf 11745222791) (lf 11745222791)) (lf 12550824083) (lf 52232641372183) (lf 3227907)) (node (lf 14429642887) (lf 9298023808194401632412) (lf 140752589553824) (lf 3424585)) (node (lf 10805813393) (lf 47834058006599) (lf 16980517101) (lf 85771570872336))) (node (node (node (lf 13355786375) (lf 16644374648) (lf 13355786375) (lf 13355786375)) (lf 3154436111) (lf 13893165199) (lf 139105067180221)) (node (node (lf 14161191059) (lf 13422649416) (lf 14161191059) (lf 14161191059)) (lf 1396149973103861782) (lf 16846119067) (lf 3522833)) (node (lf 720660063086346376) (lf 140200686117039) (lf 1612349146718330918) (lf 3539287)) (node (lf 319523) (lf 118211393151111) (lf 69826438291503) (lf 139647641436176))) (node (node (node (lf 110510650499207) (lf 17047126142) (lf 110510650499207) (lf 110510650499207)) (lf 35737416622097) (lf 101553310987325458780586000) (lf 1153061709118554302)) (node (node (lf 99516339658901) (lf 15772418144) (lf 99516339658901) (lf 99516339658901)) (lf 12685107355) (lf 69825364418639) (lf 3309863)) (node (lf 85837127663781805736280076) (lf 11806208974138999439392) (lf 66528037642313) (lf 3178861)) (node (lf 96218610196615) (lf 12101532530700077023240) (lf 9372026984762365821102) (lf 136349643374616)))) (node (node (node (node (lf 1597575) (lf 1376291) (lf 1597575) (lf 1597575)) (lf 1044931881915957384) (lf 5436448837) (lf 9445818464107209818288)) (node (node (lf 86321394720901) (lf 12885778496) (lf 86321394720901) (lf 86321394720901)) (lf 106114751733905) (lf 1761491) (lf 141303956250849)) (node (node (lf 100615582834835) (lf 138554572243056) (lf 100615582834835) (lf 100615582834835)) (lf 139100906021021) (lf 53332690051153) (lf 3408193)) (node (lf 1318945) (lf 1859779) (lf 1925227) (lf 3219847))) (node (node (node (lf 13221798021) (lf 1474728) (lf 13221798021) (lf 13221798021)) (lf 11879686285) (lf 7449747535) (lf 2040040)) (node (node (lf 44533509398537) (lf 1925315) (lf 44533509398537) (lf 44533509398537)) (lf 103915996881045) (lf 1540282755446259734) (lf 3326211)) (node (lf 1253401) (lf 35738356211759) (lf 15906414757) (lf 3162443)) (node (lf 12953329817) (lf 56629748359175) (lf 139104396091565) (lf 100065222246416))) (node (node (node (lf 13356032135) (lf 12886376512) (lf 13356032135) (lf 13356032135)) (lf 91277957943850287122137102) (lf 1712209) (lf 140754468946108)) (node (node (lf 7748434236364146507923) (lf 138551887888456) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 104465887019174) (lf 68725987057741) (lf 3375385)) (node (lf 87971199090824) (lf 17114325179) (lf 1612349146650951718) (lf 3318163)) (node (lf 99517145063557) (lf 7896134315035445444742) (lf 132507192058063) (lf 12080840728))) (node (node (node (lf 84122371432581) (lf 109963377180726) (lf 84122371432581) (lf 84122371432581)) (lf 62125695672337) (lf 114912858284177) (lf 141304359002361)) (node (node (lf 12147957909) (lf 139653010145376) (lf 12147957909) (lf 12147957909)) (lf 12550824091) (lf 15101321435) (lf 3260715)) (node (lf 6936696433977169445004) (lf 141300197744801) (lf 15638257833) (lf 3244399)) (node (lf 127004935774343) (lf 8560226109437932765320) (lf 62129856913489) (lf 11275567132)))) (node (node (node (node (lf 872488965) (lf 548899) (lf 872488965) (lf 872488965)) (lf 1532077) (lf 6241755205) (lf 2056403)) (node (node (lf 95118293049477) (lf 138551351017536) (lf 95118293049477) (lf 95118293049477)) (lf 8855301943827497320616) (lf 14430134419) (lf 9482770506747171700960)) (node (node (lf 14429659287) (lf 139654889193596) (lf 14429659287) (lf 14429659287)) (lf 106115557073053) (lf 1585320401457250336) (lf 3547567)) (node (lf 35736342732817) (lf 13758963909) (lf 1958123) (lf 3539325))) (node (node (node (lf 2617319431) (lf 1597608) (lf 2617319431) (lf 2617319431)) (lf 12684992653) (lf 7449862223) (lf 16980598971)) (node (node (lf 7674638256168252850316) (lf 16644595832) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 846776247694688404) (lf 118211594469526) (lf 3547567)) (node (lf 31337759285257) (lf 69823216672815) (lf 129757540286628) (lf 3293515)) (node (lf 15101075617) (lf 98531217821735768159698950) (lf 9298240007368015970476) (lf 109960827043856))) (node (node (node (lf 40133852209159) (lf 14362771542) (lf 40133852209159) (lf 40133852209159)) (lf 12819226791) (lf 53331750395977) (lf 69826438225983)) (node (node (lf 1243008891726479364) (lf 14362173526) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 855784546461073558) (lf 12839492372788972978204) (lf 3490073)) (node (lf 12550643867) (lf 17114325167) (lf 1071984270166999206) (lf 3473761)) (node (lf 12148056197) (lf 57729796874311) (lf 132507191861423) (lf 13087473688))) (node (node (node (lf 110511187370117) (lf 12214689846) (lf 110511187370117) (lf 110511187370117)) (lf 106114751783081) (lf 123709085556937) (lf 141304358969585)) (node (node (lf 12147925125) (lf 136354877866086) (lf 12147925125) (lf 12147925125)) (lf 35738222026781) (lf 140202833862863) (lf 3457327)) (node (lf 846764701413179532) (lf 869299194305052832) (lf 136904835915945) (lf 3375473)) (node (lf 127005875298439) (lf 647245) (lf 13577312605488510992432) (lf 10469531676)))) (node (node (node (node (lf 4630683653) (lf 15033172003) (lf 4630683653) (lf 4630683653)) (lf 128655344124076) (lf 14027432077) (lf 1728691)) (node (node (lf 1216014783430647814) (lf 14362001475) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 12550840499) (lf 14094467220) (lf 9482761497348356702400)) (node (lf 12282159251) (lf 139100905971885) (lf 123709957996704) (lf 3227975)) (node (lf 53328528744465) (lf 1679557) (lf 68727060930637) (lf 3473791))) (node (node (node (lf 4765048839) (lf 15436415078) (lf 4765048839) (lf 4765048839)) (lf 3288719399) (lf 16040730831) (lf 2072701)) (node (node (lf 1543675923) (lf 17047249022) (lf 1543675923) (lf 1543675923)) (lf 34638441930775) (lf 6376104027) (lf 3227913)) (node (lf 10330428896601853558792) (lf 106115691372719) (lf 61029942616103) (lf 3359063)) (node (lf 123705863938193) (lf 127008023060679) (lf 62129856897071) (lf 9664552976))) (node (node (node (lf 9739988966106397196292) (lf 1925300) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 16040583343) (lf 62128917192777) (lf 1720444884026638398)) (node (node (lf 99516339626131) (lf 138552827412566) (lf 99516339626131) (lf 99516339626131)) (lf 66524816023577) (lf 53332690001999) (lf 3522845)) (node (lf 1286173) (lf 11806208975238779568176) (lf 1908841) (lf 3359079)) (node (lf 56628540137479) (lf 57729796874249) (lf 140203773255855) (lf 126454038577176))) (node (node (node (lf 110512261177481) (lf 138550679928886) (lf 110512261177481) (lf 110512261177481)) (lf 132504104607919) (lf 123709085556881) (lf 141304358904001)) (node (node (lf 47830433718291) (lf 16108052592) (lf 47830433718291) (lf 47830433718291)) (lf 68723839311901) (lf 14967070935) (lf 3359031)) (node (lf 10403111055) (lf 1153027620231053472) (lf 16175145129) (lf 3252619)) (node (lf 97318121824393) (lf 1679555) (lf 141303419363565) (lf 123155772080156))))) (node (node (node (node (node (lf 1204357) (lf 136349911810076) (lf 1204357) (lf 1204357)) (lf 1044931881915957412) (lf 1794243) (lf 9445818464107210014928)) (node (node (lf 7379454317793767399556) (lf 117660629778496) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 106114751766673) (lf 132506252353681) (lf 141304224686305)) (node (node (lf 47832446984199) (lf 17046683755) (lf 47832446984199) (lf 47832446984199)) (lf 139101174472891) (lf 17114587343) (lf 3277117)) (node (lf 999903581619568782) (lf 1614019) (lf 136905372803241) (lf 3506553))) (node (node (node (lf 13221601413) (lf 16643981347) (lf 13221601413) (lf 13221601413)) (lf 90673421238059478307602444) (lf 1695823) (lf 17181909224)) (node (node (lf 13892706439) (lf 15436636262) (lf 13892706439) (lf 13892706439)) (lf 837769598330101906) (lf 188022797295686) (lf 3252619)) (node (lf 14429905047) (lf 1564735) (lf 1892579) (lf 3457353)) (node (lf 12953329821) (lf 56630151028807) (lf 16175177933) (lf 9663963152))) (node (node (node (lf 13355835527) (lf 16912810108) (lf 13355835527) (lf 13355835527)) (lf 7449468967) (lf 16040845519) (lf 141304224653501)) (node (node (lf 14161207443) (lf 15772221512) (lf 14161207443) (lf 14161207443)) (lf 1396146674501730326) (lf 1126021967331868826) (lf 3227925)) (node (lf 87971199107220) (lf 17114341567) (lf 13208364209916567142438) (lf 3178845)) (node (lf 160531180961796) (lf 127007486173319) (lf 110620845065368920025317422) (lf 85772107743256))) (node (node (node (lf 92919001325703) (lf 105565330604086) (lf 92919001325703) (lf 92919001325703)) (lf 62126769446959) (lf 101553901283135817486237712) (lf 1153061709118423230)) (node (node (lf 10537345173) (lf 131956428636256) (lf 10537345173) (lf 10537345173)) (lf 16845873339) (lf 12913288357382577635406) (lf 3326247)) (node (lf 85837127663781805736230924) (lf 106115691421873) (lf 16175145191) (lf 3309933)) (node (lf 127005338443943) (lf 12101532530700077006856) (lf 9372022478413690945710) (lf 138548666662936)))) (node (node (node (node (lf 1597587) (lf 1474595) (lf 1597587) (lf 1597587)) (lf 1044931881915941000) (lf 6241787981) (lf 9445818464106941382832)) (node (node (lf 112709673787525) (lf 15772155968) (lf 112709673787525) (lf 112709673787525)) (lf 132504104607913) (lf 1794259) (lf 141303956250817)) (node (node (lf 118207768879251) (lf 139654083887216) (lf 118207768879251) (lf 118207768879251)) (lf 106115557138605) (lf 53332689952801) (lf 3440961)) (node (lf 18143888220177) (lf 1613893) (lf 893035) (lf 3375485))) (node (node (node (lf 7231862348606289805445) (lf 12215189558) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15906250925) (lf 6375989319) (lf 17181909224)) (node (node (lf 82209907356971112272592904) (lf 16107044931) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 103366241173668) (lf 1540282755446259734) (lf 3350935)) (node (lf 13745439023113) (lf 69823350956087) (lf 129757943185604) (lf 3195211)) (node (lf 15100813465) (lf 56630687948871) (lf 16980484301) (lf 105562780467216))) (node (node (node (lf 7305658333200028598407) (lf 1474627) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879702695) (lf 53331750412361) (lf 139105000063164)) (node (node (lf 1220629) (lf 139651399532616) (lf 1220629) (lf 1220629)) (lf 104465887019158) (lf 53332555702301) (lf 3408153)) (node (lf 1269787) (lf 12819292335) (lf 128108608413863) (lf 3375457)) (node (lf 12148088997) (lf 8486430125394151096454) (lf 132507192058031) (lf 100065759117336))) (node (node (node (lf 92918464454789) (lf 117659958689846) (lf 92918464454789) (lf 92918464454789)) (lf 62126769446929) (lf 132506252353743) (lf 141304359002353)) (node (node (lf 99516339626117) (lf 15435915366) (lf 99516339626117) (lf 99516339626117)) (lf 16845856923) (lf 123710025162959) (lf 3309867)) (node (lf 720662262378037388) (lf 106115557105825) (lf 136905372803303) (lf 3285391)) (node (lf 100617059360903) (lf 1044945627757707400) (lf 62129856716849) (lf 12080873500)))) (node (node (node (node (lf 1409359877) (lf 1597475) (lf 1409359877) (lf 1409359877)) (lf 1925293) (lf 7315628109) (lf 2056371)) (node (node (lf 918828891648401540) (lf 139650862661696) (lf 918828891648401540) (lf 918828891648401540)) (lf 8855234388183685070992) (lf 14161584277) (lf 9482770506747171700928)) (node (lf 100615582834823) (lf 139101174472877) (lf 1585320401323032608) (lf 3178821)) (node (lf 53328528777233) (lf 1646789) (lf 1925347) (lf 3359103))) (node (node (node (lf 4764803079) (lf 13423149128) (lf 4764803079) (lf 4764803079)) (lf 15906349229) (lf 100949364644900102929432590) (lf 17114816731)) (node (node (lf 7674638256168252850312) (lf 16912449603) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 103366241058964) (lf 122060220711062) (lf 3383707)) (node (lf 31338296188937) (lf 106115691405495) (lf 129757942939812) (lf 3342667)) (node (lf 88521223381137) (lf 118211393167559) (lf 1957999) (lf 117657408552976))) (node (node (node (lf 13745036271621) (lf 15033860192) (lf 13745036271621) (lf 13745036271621)) (lf 11745419407) (lf 62127843418185) (lf 210015244632158)) (node (node (lf 86321931657363) (lf 15772336214) (lf 86321931657363) (lf 86321931657363)) (lf 35737953558553) (lf 1826911) (lf 3522841)) (node (lf 14698127515) (lf 9371810785588751548590) (lf 1044962122311188646) (lf 3490145)) (node (lf 810742502202318980) (lf 44535120453641) (lf 140203773452495) (lf 109961363914776))) (node (node (node (lf 110512261111941) (lf 15772074038) (lf 110512261111941) (lf 110512261111941)) (lf 97318524493969) (lf 132505178579145) (lf 141304358969569)) (node (node (lf 6641530511650192507012) (lf 138553901154406) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 68723839311931) (lf 15101321423) (lf 3522863)) (node (lf 10805797015) (lf 1153027620231151792) (lf 128108608430249) (lf 3441009)) (node (lf 1035923583082487942) (lf 745549) (lf 13577312605488510795824) (lf 13087506460)))) (node (node (node (node (lf 9463472261) (lf 15435874339) (lf 9463472261) (lf 9463472261)) (lf 1417261) (lf 15906480325) (lf 137454121795762)) (node (node (lf 9731956871) (lf 14362894422) (lf 9731956871) (lf 9731956871)) (lf 12148170899) (lf 14094467220) (lf 3162371)) (node (lf 14429642899) (lf 139100905971869) (lf 140752589668512) (lf 3293511)) (node (lf 53330676293657) (lf 13758931077) (lf 68727060930605) (lf 3506559))) (node (node (node (lf 9597689991) (lf 1376363) (lf 9597689991) (lf 9597689991)) (lf 4228259887) (lf 14027448463) (lf 8389500989)) (node (node (lf 10134659219) (lf 117661166649416) (lf 10134659219) (lf 10134659219)) (lf 31339772698647) (lf 16846151899) (lf 3326217)) (node (lf 10330428900450345598984) (lf 12953575607) (lf 57731273252903) (lf 3424599)) (node (lf 123708011454617) (lf 118210990497927) (lf 69826572574799) (lf 15771762704))) (node (node (node (lf 9740205138888510980100) (lf 16107602032) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 16040452239) (lf 53331750363153) (lf 140204578824415)) (node (node (lf 10537312403) (lf 139652339056726) (lf 10537312403) (lf 10537312403)) (lf 4228358203) (lf 69825498701911) (lf 3309861)) (node (lf 51129237020685) (lf 11806208975238779568160) (lf 66528037642343) (lf 3424615)) (node (lf 10846928735012479320070) (lf 12101532530700077023300) (lf 9372026984762366017742) (lf 10201423896))) (node (node (node (lf 110512261243017) (lf 139650191573046) (lf 110512261243017) (lf 110512261243017)) (lf 132503030849681) (lf 132505178579089) (lf 141304358772929)) (node (node (lf 30238247673863) (lf 16643981419) (lf 30238247673863) (lf 30238247673863)) (lf 68723570745373) (lf 17114587355) (lf 3424567)) (node (lf 12819062935) (lf 1153027620096835744) (lf 16712016073) (lf 3375481)) (node (lf 128104984289447) (lf 1794253) (lf 132507192107217) (lf 126454307012636))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x129a48bc2d9105d 0x157c43c49198752 0xbcc327491b90e6 0x1b443c18752923b) (w 0x248614d82ce923f 0x248e07781cd056d 0xcee19d83450439 0x1b3435b873d0959)) (q (w 0x14042584925827e 0x24a63cc873c924f 0x1e6437e492b8e46 0x1e463c98790925b) (w 0x4ea497c61b0aa9 0x16e432c49318206 0x125c0e782b49267 0x185433149358c3a))) (q (q (w 0x24e62d28648926f 0x24a4366493b8c66 0x24fe09f84a9127b 0x1cfc358879b0cb5) (w 0x13dc27684088d63 0x192430a849a9283 0x251631886489287 0x12da4a3c7990f2d)) (q (w 0x12724a4c4ef076e 0x218a4a5c0f50732 0x22524a6c85f0b4a 0x8724a7c8eb036a) (w 0x52a4a8c3390686 0x73c1054953835a 0xe5c0e7853692ab 0x1b6e3c986da92af)))) (q (q (q (w 0x256631886730c99 0x224a4adc0ed0935 0x22524aec8e9036a 0x225a4afc6790cda) (w 0x257e4af89150d0a 0x22444b0c5a51289 0x21244b0884692c7 0x1e3439749619086)) (q (w 0x259e318864c92cb 0x1fa44b4c31312b1 0x1e643a7496b8fce 0x14544b7c79712db) (w 0x18c418e864c92e3 0x19b431349738ce2 0x196429e86248c4f 0x25de3a7851492eb))) (q (q (w 0x25e635987570a29 0x244448986731125 0x1dec3a0495f92be 0xd4c169497b8ec2) (w 0x25fe1a982ce92fb 0x14ba4c0c39707dd 0x14ba4c1c3970b4a 0x25b439e49858b06)) (q (w 0x261e39e84a692db 0x25b425349898d6e 0x26360f585569317 0x1c443abc7590ead) (w 0x2646359879e931f 0x192a4c9c3930931 0xa6c4bf49958c62 0x26661df84b6932f))))) (q (q (q (q (w 0xb0a4cdc32f0cb5 0x1e64385499d85b2 0x26863388966933f 0x18ba4d1c92d0e15) (w 0x3b43f745858b0a 0x269e140821c934b 0x91612482450585 0x60a124c3930941)) (q (w 0x120429249a98346 0x26b62cd864e9357 0x214a4d7c0ed1059 0x1e643ba49b181da) (w 0x26d6076884a9367 0x19424dbc58b0c59 0x262c28a49b98b4a 0x26ee07688649317))) (q (q (w 0x1cd24dec0ed10bd 0x8441fc86ef0e9a 0x27060f482d0937f 0x270e070829f0561) (w 0xdda219c433094d 0x72415b49c5851e 0x2726189864c938f 0xdf24e5c1ad0311)) (q (w 0x1bc24e6c1ad068e 0x126a378c2110d5e 0x7a416949cf891a 0xdda4e9c33f13a3) (w 0x275618981c90676 0x8724ebc31f0c99 0x39c4d249d98c6a 0x276e14d82b0934b)))) (q (q (q (w 0x424eec2290439 0x16ac32848b5916a 0x27861df84b493bf 0x275a4f1c0df0941) (w 0xa8c00849e58c62 0x27a618f82b093cf 0x78c16949eb81e6 0xd2e1a5821c93db)) (q (w 0x127a4cfc99f0f2d 0xe5c15a89ef8c3a 0xa3c10749f1839e 0x1e0c3c049f3839e) (w 0xdfa4fac70f0f03 0x1d724fbc28f0d12 0x1874168475d8f32 0x1bbe377821093f3))) (q (q (w 0xb423cbc9b30f2d 0x26ce0f583c113ce 0x18424f3c1cf0411 0x24ca4fdc5ad050a) (w 0x1cf425449fd933e 0x27fe3a7873d8d6e 0xa6c4f44a018a2a 0x45c086801093d3)) (q (w 0x280626f8a009407 0x28162c4828f0419 0x280e45e8a0310fd 0x281e1e183b9117d) (w 0xb0a504c9a306bd 0x28241614a0b865e 0x38c0a64a09865e 0x14262608508941b)))))) (q (q (q (q (q (w 0x187a507c3970a65 0x153c316463b8c76 0xfe44b2876a9423 0xf7a50ac5c71427) (w 0x1e0c39f4a17871e 0x129c50cc79b0e7f 0x28763c187249437 0x28861f28a1f8ea6)) (q (w 0x1bfa511c6310cc5 0xb0c37fc79b0f06 0x137c4c34a258cb6 0x14cc11985b4930f) (w 0x8cc1074a278a5e 0x872514c5b5045e 0x27bc1594a2b863a 0x28ae1858a2a93df))) (q (q (w 0x129a516c29b0565 0x55c2634a2f89be 0x28ce2d7852e9463 0xc3618683210439) (w 0xd5a51ac96f0cb5 0xd5e0c4818305d2 0x332356c6af0d59 0x8c410e46af853e)) (q (w 0x248415982b10692 0xa8430f4a378536 0x28ee3ac87429473 0xc9c32d4a3d8e06) (w 0x2906150821c947f 0x144c521c98f06bd 0x291e0cf8512948b 0x181a524c45d0a2d)))) (q (q (q (w 0x144a525c60f045e 0x1c0c1634a4d92da 0x872359c7430d66 0x1d643944a4f8c72) (w 0x1b5e35a86d68e53 0xdfc1be831512a1 0x118c28a4a51834e 0x1a9c352800294a7)) (q (w 0x95412783768d4b 0x29560aa81848d4f 0x4ea31dc4930c75 0x29041674a5781f2) (w 0xa6c1574a5983e2 0x1ad635a870494b7 0x282a382c1e70439 0x5540b94a5d85ae))) (q (q (w 0x297e146837482e7 0x145a530c1d314b5 0x11744214a63943e 0x299e22e83de94cb) (w 0x872398c73107f1 0xc2410e4a698606 0x1dec3bc4a6b8636 0x28c2536c7550ef3)) (q (w 0x872537c63709fe 0xa41584a718506 0x29d611882b094e7 0x29de42682d71095) (w 0x1b4c393c77b0e4d 0x32606482a694f3 0xd8a53dc08d02e9 0x16c3d44a7d8e1e))))) (q (q (q (q (w 0x2a062d8853094ff 0x2a0e0cf81930fe5 0x1a7e350869f0005 0x12aa350c33f06e9) (w 0x24f42554a858d66 0x40c544c931150f 0x1d0c4c886569517 0x26460c985128e87)) (q (w 0x20c2527c599149d 0x20c2546c82f05ae 0x55c2044a8f83d6 0x1b463c186d09523) (w 0xd8c549c13b0e1e 0x137c5268a2e952b 0x2a5e3188664949b 0xd9254cc0590281))) (q (q (w 0x33c24d4a9b8e16 0x2a7e0158498953b 0x14543a786b7130d 0x2a861d08532930f) (w 0xb1a551c3530cd5 0x12ca35bc6b70dfa 0x54c0b846fd89ae 0x2a9e04880b4954b)) (q (w 0x2aa6256896d0a29 0x62253cca79027d 0xe842504aab867e 0x20e426f8848955b) (w 0x1244151861e955f 0x37c0a980cc9563 0x2ad624882a31567 0x1222547ca8f10cd)))) (q (q (q (w 0x6dc05880b70126 0x2ae622e8aa8956f 0x2dc058841d0911 0x2aee03c80b6883b) (w 0x60a55ec15702e1 0x12342594abf8182 0xfe44b2874a9583 0x3e425544e789ce)) (q (w 0xd8613783608e97 0xc924b2c30f14d1 0xa4455d4a698462 0x6142228a909577) (w 0x25061c489410312 0x17d2548c4390a39 0x2a4c1b24ac38b36 0x2b16246849c9527))) (q (q (w 0x2b1e17e819106c9 0xdf41bc827b12c9 0xdfc143833a9593 0x11841f24acb86f2) (w 0x2b3e05080b6959b 0x1e6a568c5b90cad 0x149c2ab4ad38f06 0x2440ba4ad58ad2)) (q (w 0x2b662ec821c95af 0x12c256dc6910c55 0x29cc52d4add89de 0x125425a4a738536) (w 0x24144b24adf8242 0xc5410e4ae18626 0x13e43334315860a 0x2b962bf862c95c7))))))) (q (q (q (q (q (q (w 0x2b9e2a5897b0955 0x2ba6025804d05a1 0xf8a575c4430bc9 0x149c2aa492b9256) (w 0x1dde3c1877695db 0x3a40a680230565 0x2bbe2db854a8047 0x1d7a578c4750a49)) (q (w 0xab429a4ad395a6 0x1d863bd876095e7 0x148e23784ef0a45 0x29a257ac5690c59) (w 0x29a615982b105c6 0x1c9257bc0e5056d 0x93c1be47258eee 0x1dde187896512a2))) (q (q (w 0xde41bf828712a1 0x9ec050826095f3 0xc3c4b2877712a2 0x185c158477795f2) (w 0xcf4144821c95f7 0x2bf61bc837f066e 0x2bfe0ec83a30aad 0x1dfa580c1f10599)) (q (w 0x2c162548b039252 0x872583c68b0c99 0x5541784b09866e 0x2c360aa81709617) (w 0x2772587c5a50c95 0x1142ab49dd84a2 0xadc14e89dc9623 0x1272589c37f0562)))) (q (q (q (w 0x186c1574b1581da 0xf9a58cc531162f 0x186c1594b1b88c2 0x2c7e20d8524963b) (w 0x155a356c6ad0005 0x152a590c5270ace 0x2840c44b238752 0x2c9e04f80b6964b)) (q (w 0xc921a5c3510695 0x7541594b298432 0x2cb612c82cc9657 0xd4631883510cca) (w 0xa6c490825505a1 0x17e439283e4965f 0xfc2392c4610b72 0x29d41594b318782))) (q (q (w 0x2cce2dc85f494eb 0x1c4a59ac5b70cd5 0x95c0c447138e2a 0xb4a59bc34f05a6) (w 0xd2c4904b39849e 0x2cf61d485489677 0x112a51bcb2f146d 0xea4573444b8146)) (q (w 0xd445154ae78b72 0x25441be43518536 0x1241664b3f836a 0x1d7e3c1875e9683) (w 0x8723c1c4610f45 0x2a5a5a1c317060e 0x154a5a2cb4304a6 0x2ce41be4b478a4e))))) (q (q (q (q (w 0xcfc1694b39867a 0x2d2e4fa83629693 0x19a433385d3149d 0xa6c089897e969b) (w 0x19243098534969f 0x8741a6866696a3 0x164c3254b53949e 0xde41588b130c2e)) (q (w 0x16542f34b138626 0x177e2ca85de8bcf 0x178a1e8c38907a1 0x16542f045e38b2a) (w 0xf2e1c483ca8bc3 0xf321e7c389079d 0x16542f243cd8712 0x16d62c985b48bcb))) (q (q (w 0x2baa064c2ed0191 0x163c2d14aeb8b2a 0x16862c785a08b47 0x7820efc1c503bd) (w 0xe0c1c841e1838a 0xed61c283b48723 0x17221d9c3850765 0x16442e345c98b22)) (q (w 0x70e0e181c68b8f 0x28a20e3c12313a5 0x6a44a049d38b26 0x28a60d88af89283) (w 0x10ca4d9c3891365 0xdc45a2443389ca 0x2b9e2b08ae695f3 0x1c923bbc1b10eed)))) (q (q (q (w 0x1aac00147258ac2 0x1a8e35180028d57 0x842001c6a90005 0x1bac10846a98dd2) (w 0x84637682108dd3 0x932113c6f3044d 0x1bdc12646eb8dea 0x1bb639683f8849b)) (q (w 0xfe2379c72f07f1 0x1cd41fc46f58e66 0xfe639b83f88def 0x10de3cc8739086d) (w 0x1baa113c793044d 0x1d6436a46eb8ef6 0x1b7638a86dc8dab 0x932362c7150d89))) (q (q (w 0x1e2c354424d8e2a 0x1bb63c586ec8d53 0x1ba2351c78d0d45 0x1e3437946e98f1a) (w 0x1af63be86bc8de7 0x1b8a363c77d0d8d 0x1df438c46e38efa 0x1c663be871c8e2b)) (q (w 0x842001c76f0005 0x1dbc37a42118ede 0x1c6e3a6871a8deb 0x1aaa38ec74d0e3d) (w 0x1d3437b46ab8e9a 0x1b6638486d88def 0x1afa373c7090dcd 0x22b400846bf8e12)))))) (q (q (q (q (q (w 0x100e20180108e13 0x421c5c38b0021 0x205c0084387870e 0x1cb645580108e3f) (w 0x421c0c3810021 0xe3400843898712 0xff61fe8010871b 0x42203c4070021)) (q (w 0x226c008472f906a 0x1cd644180108e67 0x4239bc8b90021 0x22c40084739917a) (w 0x1d6644f80108e9b 0x423b7c86b0021 0x1f54008477b914e 0x1e2e45180108efb))) (q (q (w 0x423c6c8510021 0x1fdc00847938f66 0x3e00784088023 0x1022004c0090811) (w 0x2964169400d801a 0xd9e1b38af88813 0x128424883990715 0x3c45a47998936)) (q (w 0x1ece4808009001a 0x1f5608b810d070d 0x1e843fbc6b50589 0x18d41428322902f) (w 0x169432886490c22 0x11ec30348358afa 0x13d400648518b4e 0x8dc326486b89d6)))) (q (q (q (w 0x226e14f82b29107 0xd2c167489f839e 0x229e4fa835e9147 0x22ae06d80eb0e5d) (w 0x2162456c2d91095 0x1822458c8530752 0x216245cc5730b96 0xaca45ec85f0b72)) (q (w 0x2be614d8a59839a 0x2d164fc81e90715 0xe1a5aac46f0a35 0x2d5e250895b0922) (w 0x2d6608b810d0e5d 0xdf25adc1eb0aa9 0xd9e5a18367068a 0x2c225aec59b1239))) (q (q (w 0xdfc1bc827b050e 0x2d8619e837c96bf 0x2d7e5af8b4304f6 0xde25b1c38f093d) (w 0x16dc32c436786ce 0x29225b2c6130ab6 0xa41574b67833e 0x2dae22e83e696d3)) (q (w 0x2762531ca6307cd 0x2766328864d045e 0x8725b6c6310ccd 0x1a925b7c28704f6) (w 0x136c32d4b7181f6 0x114c22c83f896e7 0x2dde30b864e96eb 0x17ea5bcc0d30281))))) (q (q (q (q (w 0xa7458549ad935a 0x163c2c885f496f7 0x13f42498a3096fb 0x47c0664b7f8c66) (w 0x54c14f8495019b 0xc3654b8181ba 0x1d9c2d141098212 0x25bc28946cb8dee)) (q (w 0x2e1607d82c49707 0xa6c093833f059d 0x2e2626d8512970f 0x21fa5c5c50516d9) (w 0x1eca5c6c33f068e 0x18d43264b8f89f6 0xc0410887069723 0xe00186c88423))) (q (q (w 0x262180c4cb1711 0x6943f944218842 0x16e42a246c98f5e 0x2e26079849a8e0f) (w 0x3d41c04b93891a 0xedc4934b9581c2 0x249e07a849a876f 0x2e5e28184fd0f65)) (q (w 0x150a5ccc0d10d55 0x3c39a4b9b8b72 0x1ce25cec009001a 0x2e7e4848009001a) (w 0x2e8604680710171 0x2c9a5d1c67316d9 0x2440584b2780ca 0x16442f94ba5813e)))) (q (q (q (w 0x3fc5b84ba78b1e 0x2ea6067849e96e3 0x196a4ccc1251331 0x4944f04bab928e) (w 0x2e8459388b493c3 0x47c09288b4975b 0x8fc1208658975f 0x8fc120865c9763)) (q (w 0x2ed606781409767 0x119c39dc6ed0e75 0x2ede3378a2288cf 0x1cda5dcc35316d9) (w 0x3525ddc1290242 0xec2a440038006 0x10bc21a8542977b 0x2f0618989da977f))) (q (q (w 0x1e225dec0391779 0x172c3074bc38dae 0x2f1e2278730978b 0xdda5e4c31314b5) (w 0x1a2443c4bcb8682 0x13525e6c87d10ce 0x1bd4352874901a2 0x1a244404bcf8e62)) (q (w 0x25425e8c8b7115e 0x185c3264bd38b5a 0x195a5ebc2b517ab 0xcac32d4bd98b22) (w 0x19bc339889097b7 0x225c344890e97bb 0x19f448a4bdf97ba 0x2f7e5ef890d112a)))))))) (q (q (q (q (q (q (q (w 0x154a5f0cbc30c49 0x10b432b4be3877a 0xd7a5f2c4e10a2a 0x2f40014be78656) (w 0x2fa60168386817b 0x1cda5f5c45f07cd 0x1ca43c34bed81ea 0x2fc60fa82d497df)) (q (w 0x2fce24680f3093d 0x27d61b289f50c49 0x2e725fac04d0971 0x138432d4b9d911e) (w 0xc742d6899497ef 0x28c23980b497f3 0x2ff6337896697f7 0x2ffe37b87670b41))) (q (q (w 0x2f4e1bd8bd30c21 0x15525f3c2f717cd 0x1d62600c5cf03e2 0x235c0078009001a) (w 0x300e19e83768eb3 0x201a5d6c1a51759 0x4a425a4c0585fa 0x1c4c1af4c07877e)) (q (w 0x302e24684b89813 0x2b12510ca210a2d 0x1c3c1af4bb5976a 0x18d43274c0d8da2) (w 0x304649682c4981f 0x304e33e833b1699 0x3056369872707cd 0x305e18880f313b5)))) (q (q (q (w 0x2f4a60cc6330c99 0x1a2414984850362 0x306e2db865697a7 0x192a60ec0e10935) (w 0x2e0c32d4c1f8c6a 0x288c12e8b529707 0x192a610cbf916da 0x308e10e8a2b0b5a)) (q (w 0x18aa612c38f07c5 0xc7c4014c278cea 0x30ae0068be89853 0x1bda5a6c3551699) (w 0x1cc2616c4e109b6 0x2e7a617c4e109b6 0x22ea5cfc909001e 0x49c4bf4c318a0a))) (q (q (w 0x30d621c84889867 0x1ddc564825d12c9 0x8723bbc1b11452 0xcea144c28904fa) (w 0x185c1594bf997f2 0x3e41d184b8986f 0x3cc07a80109873 0x30f618882b69877)) (q (w 0x23f4007800d0e99 0x3106608870a987f 0x252a621c0e10711 0x38461d4c45891a) (w 0x311e1978c109877 0xfa253ec6d114f9 0x1272624c3f1004a 0x2da41584c4b81c2))))) (q (q (q (q (w 0x313612e85e296d3 0xe2a4fec9fd06c5 0x25bc32b4c4f892a 0xa6c619496f8a26) (w 0x31462d589449867 0x314e2e983550cc9 0xac2580c34f1601 0x2faa62ac0f314d6)) (q (w 0x15409f4beb80b6 0x316637181e098af 0x8225dfcbbf0a29 0x10a42a14c5b80a2) (w 0x2efe5df8c5d885a 0x2e404f808d0e69 0x1bc39a4c5f816e 0x7c05a4c6180c6))) (q (q (w 0x9a41b24c63816e 0x31960f182cc84d3 0x1552633c4fb0961 0x1e1a508c5531422) (w 0x117c28a4c698eae 0x41c0f04c6b833a 0x2dc00f809898db 0x306c305401f816a)) (q (w 0x31be07c82d29837 0x18aa638c6830c55 0x120c2924c738cee 0x31de310884698eb) (w 0x146a63cc6211089 0x1a1c3244c7b8d0e 0xd9e1a0836698fb 0xc1c5a1828916c1)))) (q (q (q (w 0x18ac4224afd95fa 0x104085872e98ff 0x2c5630e8b149903 0x26bc0a68023004a) (w 0x51c0a68c81105a 0x320e0d789af1903 0x2c42392c3a90e49 0x19e43154b118086)) (q (w 0x2e6e5cd88428cf3 0x321642386850c55 0x18b2643c62d1089 0x10c0a44c898aba) (w 0x20c2645cb5905a2 0x27fc2894c8d8cf2 0x323e57a883c93ff 0x1512648c9191079))) (q (q (w 0x1974649c79b0ebe 0x325e6348514992b 0x2a5a1b3c67306cd 0x1a2457e4c998ce6) (w 0x326e050818095fb 0x196a64ec9291231 0x24a44a384a9057a 0x3286034838a993f)) (q (w 0x1840d581110295 0x17e453685169947 0x329e57484b6994b 0x32a641b85631079) (w 0x2d665ac802d0941 0xac4655c61d12b5 0x321a656c82d01da 0x2fa4645852b122e)))))) (q (q (q (q (q (w 0x187424882b3005a 0xc4c418895b0942 0x322e41680ed195a 0xacc295c52b0941) (w 0x32b641680ed0c3a 0x32b4657c95b1059 0x20c448b88450c5a 0xacc295862c922f)) (q (w 0x32b6076829b0a57 0x32b434c8b591675 0x245c14d82b314ea 0x20b40768c831082) (w 0x10439749179916 0xdcc0a38023029a 0x3b430e84910562 0xdce6458c768047))) (q (q (w 0x20b448b8023195d 0x18ac1b988448047 0x2c7429940238046 0x245e2af884286e7) (w 0x21225acc5b10c9d 0x135c3334c838ce6 0x32b61898c769917 0x32c62d481d30a61)) (q (w 0x210a659cc9f0e9d 0x15bc3144cb58aca 0x32ce65985148adf 0x14c265bc3a3145d) (w 0x15e43144cb98a4e 0x32ee07c84a88af3 0x1cba596c25d1659 0x75465ec11d0246)))) (q (q (q (w 0x210462a8b2f145a 0x3cc1ac8a8d0536 0x1f2c41684d10fda 0x27fc41c4cbf8046) (w 0x2caa660c0f90242 0x331614d8cc381ea 0x33140cf8cc10e5d 0xd64546882d197e)) (q (w 0x2a3409180230f96 0x330601187cb06b2 0x251c32d897f1091 0x248419385130e9e) (w 0x2a3414d819f1982 0x8c3e5882d06b2 0x123425a4cbf997e 0x331616e8c7e9983))) (q (q (w 0x1282663c0230f96 0x2c0441e4cc9872e 0x20dc22e8aa90752 0x331c34088431992) (w 0x2cbc07c89cf1072 0x67c42082b11456 0x20b41ac8a8d0536 0x8c3e582dd108a)) (q (w 0x1cba663ccbf108e 0x331c665c0f501c2 0x7d456a4cc7905a 0xa6c5a0892095ab) (w 0x2cbc1a4821c9683 0x331a666c84103a6 0x1f2c1ac8a8d0246 0x333452d4ccf8046))))) (q (q (q (q (w 0x21046678b2f1456 0x331c5a08cbf108e 0x1f2c1ac8a8d105a 0x2dbc5284cbf8046) (w 0x32fc6464305860a 0xc644ac4c8d98f2 0x33364b4882c998f 0x32fc4188c8d108e)) (q (w 0x2fc024872e991b 0xa6c667c2cf059a 0xcdc0e9821c99a3 0x2f245b48cd1067a) (w 0x32fc41888411782 0x20b416d882f0536 0x211463b80230f96 0x20c4422882d195a))) (q (q (w 0x149c5084cd1997e 0x28462dc883d0ad2 0x12a2669c68f0c55 0x1ab266ac82f0206) (w 0xfe425480fd0202 0xe94219843699af 0x20f2219c9290b7e 0x284221bc94715a2)) (q (w 0x1d3c4a386570b6e 0x1a3c421845d0a2a 0x16e42b4883c9423 0x1d3c4a386570c52) (w 0x3344508845d0a2a 0x32fc4188c8d1092 0x33642bc884299b3 0x32344248cd11422)))) (q (q (q (w 0x20da2bcccbf1062 0x33442bc8a1195ca 0x33664bd85488af3 0x12623cbc7970be5) (w 0xe3c41c8cdb891a 0x20dc1f283e70752 0x2874644862d0afe 0x4dc6478ad10f36)) (q (w 0x210c01187cb0af2 0x334465f88310d1e 0x284209bcc8d1092 0x1a3c421813708ba) (w 0x4de65f883119a2 0x4dc182c3051451 0x6743d481930fda 0x210401187cb0af2))) (q (q (w 0x20c209bccbf1062 0x332c5954579998a 0xa6c4bf811d0e5e 0x20b454683531682) (w 0x329a347c0230f96 0x49c51b8ccb0536 0x2a34416868f155e 0x135c01187cb1082)) (q (w 0x2dbc1ba468f826e 0x273c5574c8d8362 0x1962647c1371996 0x19e43474ca78666) (w 0x2b02647cc8f197f 0x32fc5578cc5824a 0x20b409b84d7191e 0x20b4656868e991f))))))) (q (q (q (q (q (q (w 0x276a65fcc8f108a 0x334614d8b69199e 0x20b4417833f197e 0x1a3c647884505b6) (w 0x1262347c0230f96 0x16c3924c8f872e 0x2c6e02d8b1a8e4b 0x12aa65fc9290955)) (q (w 0x2b6c4224cdd8752 0x32b6347883b195a 0x337e28e844d0bf1 0x1f2c41782db18fd) (w 0x194463b4ce18046 0x8741198adb108a 0x338452d833d066e 0x1a3c41d8cad1082))) (q (q (w 0xb6c668882e99c3 0x1f2c670862b108a 0x31da656ccad0046 0x32b434888450d16) (w 0x1962656c68f1076 0x7045af4ce195a6 0x32b6656882c96bf 0x15e601187cb0af2)) (q (w 0x32b45468cd11059 0x7da668c0230f96 0xa6c1668b4115ea 0x20c416e8845105a) (w 0x8c3e58cad151a 0x3be0778b2a99c7 0xc94077811d0e5d 0x334467182130432)))) (q (q (q (w 0x20b414d89211682 0x21142bc8683151a 0x1f2c656883105ba 0x3346347883b0046) (w 0x1cbc06e811d146d 0x2a3414d884101de 0x8c3e58cad105a 0x3bc6658a6881df)) (q (w 0x1a0c4168a8d0536 0x20c416e88450af2 0x20ec01187cb195a 0x3302077ccd10d1e) (w 0x48c1684cc18252 0x16e41d4854b03b2 0x1d7c57288370ac2 0x2b5441e89330f36))) (q (q (w 0x3bc416829b15d2 0xc9c3468843151a 0x15e433b884919a2 0x32b441882dd108a) (w 0x1a3c41d80230f96 0x15e466088388af3 0x20b414d80ef15d2 0x8c3e58cad151a)) (q (w 0x132426c89fe8047 0x15e60e282c281df 0x2c22347c1030955 0x1dfa546c3771806) (w 0x149c30f4ad5925a 0x2c2619788ba95d3 0x300e24c802b0935 0x145a506c0731419))))) (q (q (q (q (w 0xa343d84cad8326 0x3346028805b041a 0x162e2c58575079d 0xadc158829f17d1) (w 0xb5c0cf813a99c7 0x339e584888099cb 0xe02674c2d706c5 0x300c24d8ceb8182)) (q (w 0xcbc3584ced8986 0x161c4194cef89be 0xf7c22e88af19e3 0x1c9c1c183850aba) (w 0x33d61c2868e99e7 0x19a23fbc7f70e89 0x97c0c44cf78ba6 0x33ae0758cea99f3))) (q (q (w 0x14441989f3115d 0xf7c1f0855d0aca 0x22da4f9c383070a 0xe642504cfb8c42) (w 0x15945334cfd81e2 0x213a533c383070a 0x2c241af4cff972a 0x193c32482f30cde)) (q (w 0x22942e78aec9613 0x15740ec89751456 0xcbc312899d109e 0x22ec49689470f02) (w 0x2c24337870b0e1e 0xb64454864f0c92 0x3406343893892eb 0x2c0c3124d03898a)))) (q (q (q (w 0x323c44c4b038d1e 0x341e31285651a0b 0x342642781d50569 0xee62eb83b90aa5) (w 0x56a2ebc0cb0935 0xada685c29d053e 0x172c3314d0d839e 0xb9418f815a9a1f)) (q (w 0x28bc26f86b09a23 0x13bc5484d13870a 0x34561c284aa9523 0x174468bc4f50cd1) (w 0x346e0e688329a33 0x3476172831102b5 0x194268fc23303ad 0x1fc0a44d218632))) (q (q (w 0x349618c864c9a47 0xadc14f81cd0701 0x2fbc3124d278562 0x34ae296849e9a53) (w 0x20ca696c3970939 0x141c3344d2f839e 0x24a43474d318ba2 0x34d644e8d338efe)) (q (w 0x16c431883170c95 0x34e6172864c9a6f 0x34ee06080f10701 0x1a3c494877f1a0d) (w 0x150a683c2db070a 0x12ca69ec5b919c2 0x34fe683889d09e6 0x283a6a0c2e50561)))))) (q (q (q (q (q (w 0x175a6a1c1cf0a4e 0xe5c29b4d458182 0xe8424f4d479132 0x34444274d4999fe) (w 0x352430e8cff1a12 0x351467d8ced0702 0x34265ca82b099ff 0x229428a85f10a85)) (q (w 0x16dc2ec84d706ca 0x1c4c3b0874f115e 0x24a46298a970cce 0x1a3c1aa87450e82) (w 0x193444e82f3061a 0x22a41c28d3b139e 0x67c318866d05ae 0x34e669c815a9a23))) (q (q (w 0x22826a4c6310cda 0xc341aa8ae31a22 0x19b43188d490c9a 0x12346014d119152) (w 0xe04689889d1a93 0x344668888bb065e 0x56c6a5cd3b1559 0x300c30a864d05ca)) (q (w 0x5326a6c3810d06 0x3ac25080250346 0x2fa415a884e804b 0xb94250838101d6) (w 0x1f4c075802502b6 0xe046a688a11a22 0x34463188c52804b 0x33fc45980251101)))) (q (q (q (w 0x33d2012c86919da 0x20ca6a6c1030fee 0xbb40ad831f1246 0xe0467680250192) (w 0xde412889d8804b 0x1a1445481a714a2 0x33fc45980250632 0x248e342864c8193)) (q (w 0x248a49ec93d0275 0x3240ad82e505de 0x33fc4598ced004a 0x12cc22084b4804b) (w 0x12be49e84ae8193 0x248e0d580790285 0x40c1c281931511 0x966a28024927b))) (q (q (w 0x334413183651101 0x1446798833041a 0x346c0174a51827e 0x126c065838b0732) (w 0x1d040ec8a511132 0x1b5c09f80510e26 0x1b740b280890206 0x22741c2868f0e8a)) (q (w 0x53c4278b95139e 0x22840c988b709a2 0xe140818a850fea 0x213c5ca89cf113a) (w 0xbcc68582b08113 0x2264278b950112 0x3472528c5cf0c15 0x213c5ca8d27113e))))) (q (q (q (q (w 0x22416b88811066 0x5240bb814c8113 0x32c1c5883300e6 0x2243e98ceb0936) (w 0x2246a583808113 0x33b467f88b3004a 0x22469d85d710d2 0x33fc4598ced10d2)) (q (w 0x31041af4025804a 0xbbc17486668113 0xbbe1c28d3c8197 0xbbc2ebcaf51149) (w 0x1a34678862e9513 0x22041978a889883 0x3104457862b0d22 0x21a467f88b3004a))) (q (q (w 0x310619789329513 0x33fc4598c891511 0x33462c088329513 0x22ec66886770c51) (w 0x33fc45980251512 0x12c402584b2804b 0x3346668862c9513 0x14c2675c1250971)) (q (w 0x12425a4ced8b4a 0x33ce2c0862899e3 0x199a67fc05b027d 0xbba626c663189a) (w 0xe5c29742ef9912 0x346e1978d129a17 0x18b268ec4df1335 0x19cc45b4d278b02)))) (q (q (q (w 0x189416c86211102 0x299c2b287290f0e 0x22bc3378cfa9a77 0x34f644c8d3b9a76) (w 0x299c68d862117a1 0x22ec51787410e4e 0x1c9e1c288991a7a 0x1f4c035811112a5)) (q (w 0x137c44082db026e 0x7b40358954826f 0x213c2dc88a51066 0x18842ae865717a2) (w 0x1dfc3cf81370c4a 0x137c51789291476 0x19cc67d4137870a 0x1c9c44081371176))) (q (q (w 0x1d0607684a0826f 0x33940678d2f13dd 0x40c34787450dae 0x213c1cb87410fa6) (w 0x943938137070a 0x4de4348cd11166 0x2274393c3971589 0x1b5c67280cf026e)) (q (w 0x22ea3a0c8690fa6 0x2264162832f1a76 0x21a416d86b50e82 0x1d063e98cd11166) (w 0x158c10481ed1149 0x1c9c4198899039e 0xd8c02880cf04c6 0x1b54385813f19ca))))))))) (q (q (q (q (q (q (q (q (w 0xb6c1628703125a 0x33124aac55d033e 0x213c4aa832f1862 0x943a087890c4a) (w 0x21a416d8137113a 0x1d0666888b30fa6 0x255653385651a51 0x3412533c5030019)) (q (w 0x18845e8848d12aa 0x12344c94c3185b6 0x1d0461888b29a0b 0x1f4c4348137113a) (w 0xf1425c474199a2 0x18d4262815a9a53 0x34ee2d289749a5f 0x1d0469ec0f91581))) (q (q (w 0x2fca3a0c137113a 0x25d4697884f073a 0x1a6434d85ab0016 0x13042818505001a) (w 0x30c41ac819f0e82 0x22cc01288a90fa6 0x2274285886919a2 0x39c24d4741826e)) (q (w 0x12344ad884e92eb 0x25d26a2c89d1863 0x13045334d4b891a 0x299e1df8d05096e) (w 0xdd26a7c48d12b5 0x35143a04d5192a2 0x18543264137826e 0x351603388328e83)))) (q (q (q (w 0x18c400584c11a71 0x34e6261849a8983 0x2c0ad82ed1a81 0xbb642780ed1a72) (w 0xbb44ba861513ad 0x9431088b7109e 0xbb609b8cd11166 0x343269cc77f0c49)) (q (w 0x350631088b70626 0x117c6358a1f13e5 0x27cc3bb87b093e7 0x22a43bb49f39152) (w 0x15741df8980943f 0x1e0467a8625113a 0xb6c3a787531252 0x281402683f09303))) (q (q (w 0x113423188af0b12 0x1ec40ce89810a2a 0x27cc44c806b143e 0x27ce66d889c9303) (w 0x1f4c42789811065 0x2c69789c89303 0x287e4278cfb1726 0x24f441980cf1a81)) (q (w 0x22dc4278cc70fea 0x227426f86211176 0x1f4c4c082db143e 0x287e67d88b29303) (w 0xc7c4274d5399a2 0x344aa88af13be 0x12e41df83c51132 0x18543e982db1152))))) (q (q (q (q (w 0x131400581251a5e 0x277c4574d559166 0x189428a82f30be2 0x1e043ab835f06c6) (w 0x1e843cd879f0e26 0x135c281899b001a 0x131445d832f1aaa 0x67c16d88a90c62)) (q (w 0x1f4c45989811102 0x2554533889893bf 0x49432485a5115e 0x354c4ef82db1152) (w 0x21a409b82ed0fa6 0x277e0128cd11166 0x279419384c116d9 0x22ec35a884f058a))) (q (q (w 0x40c67a8d1b0e8a 0x22046a989df113a 0xbb43e982db1302 0x33444598025026e) (w 0x341c457413790d2 0x130c4ad87d31a06 0xb9411b815b0646 0xd64697864d0c92)) (q (w 0x3427b835685db 0x56c1ce803f0432 0x3b426184a1028a 0x2c454884f12b6) (w 0x44409b88a1035e 0xcbc6a687d3004a 0xb6417686711176 0x22cc012800b06b2)))) (q (q (q (w 0x4dc450886919a2 0x1a2c4e4884e807f 0x4dc450803f1102 0xfe012800b1a5e) (w 0x39c0888d450289 0x228401f80250372 0x339c6a642ed826e 0x130616d868b0ce2)) (q (w 0xcbc42789e51175 0x260626082db1a9a 0x341a4efc3191371 0xc644ef88af0e82) (w 0x1f4c26089811102 0x3344459803f05da 0xfe09b88a110d2 0x193c1e285af0019))) (q (q (w 0x56c09282e5096e 0x22a400584f31a5e 0xbb62798a888017 0x213a005c00b0986) (w 0x130e44e848d1712 0x2a4c0c6151511 0x228401f889d0986 0x1942005c025026e)) (q (w 0x6fc28f4025963e 0x6441af403f8d16 0x130e2798998826f 0x22941e481ed1641) (w 0x26662b28563115e 0x2e668800b143d 0x33ea50fc28f0c21 0x20cc0e785310b4a)))))) (q (q (q (q (q (w 0x2c7e0768cc894cf 0x12642948c7d19f5 0x14a653386130c32 0x14a4533c57d1065) (w 0x2c86248838a8a53 0xe1434781af0fa5 0x340e248849a99cf 0x307a683c6350511)) (q (w 0x8e42da4c1f8b4a 0x35162488d2c9a5f 0x27226a6c5270a65 0x126444084c10c2a) (w 0x4ec3108191116e 0x40c34787450dae 0x3cc3fa8cdb113a 0x128416d8385019e))) (q (q (w 0x21a458f87d3072e 0x355627b851c8983 0x126c2468d350c49 0x14a44578565070a) (w 0x130444c886905b6 0x355e34589c89a6b 0xf8c07c80510289 0x24a43948ce71a2a)) (q (w 0xb64312877f0f0e 0x123444e8d571102 0xe0c1c2849b0c2a 0x34d43e98cfb0aca) (w 0x22bc260889910d2 0x3e469f4ce78a52 0x345616d81910276 0x1a2c0e0828d06fd)))) (q (q (q (w 0x1ec468a88810626 0xf8c44e805b091a 0x1b5c49487290d1e 0x20cc3c4877f0f0e) (w 0xb6c31088b70c4a 0x3b407987d30fea 0x33c2b28383070a 0x22bc2608ce71132)) (q (w 0xd721c1c8690a52 0x18dc26344c1865e 0x10f433444c789d6 0xe0c42745298876) (w 0x1ec654483888707 0x339e24c86150c91 0x282268ac4190836 0x22ca504c55503b2))) (q (q (w 0x16d269ac3830c56 0xbbc4574d3f846e 0x22ec440832f0bae 0x34d433b868d0d22) (w 0xbbe1c188b310d2 0x1c3a1c1c5750c59 0x1de42fb45d7943a 0x1a4619786588bef)) (q (w 0x2e269ac9710cb9 0x18b26acc47f0126 0xc4c4274d5b8b0e 0x17a445b8bd11372) (w 0x334445986211102 0x357e1d085369abb 0x358666886211165 0x357a688c66f1a21))))) (q (q (q (q (w 0x1e042d286250aba 0x22ec197835f0e1e 0x358445b8a2b1a22 0x67c4548d0905e6) (w 0xb6c6ae8833039a 0x22cc17788a110d2 0x15743124d0999a2 0x18942ae8aa09abf)) (q (w 0x3344459886905b6 0x30863378c209ac3 0x35740cf85a51611 0x21a416d82ef1142) (w 0x33ec30b8cd11166 0x186c6b087890e26 0x22cc41981cd1a12 0xa7c0664cfb99a2))) (q (q (w 0x2c5ca8cfb0702 0x184c58440cd891a 0x299c41981cf0a62 0x1c4c31088b70b4a) (w 0x22cc43482db0f12 0x22846ae819f19a2 0x26646a3438185de 0x1694419855d039e)) (q (w 0xe043128621116e 0x3344459886905b6 0x9e44f340cd819a 0x2c3c0288a2b1066) (w 0x18c40ec8a67027e 0x2a1445b86d70cde 0x33bc31087451176 0x33444e8cf50206)))) (q (q (q (w 0x21a416d88a9070a 0x35740cf8cd11166 0x33642782ef1142 0x22bc4aa8cc91131) (w 0x228443482db019a 0xe0666888b305de 0x3cc3fa893d13e5 0x213c1cb8381019e)) (q (w 0x33445789551132 0xbbc450886905b6 0x1822066ccd11166 0x6641af43818baa) (w 0x24f61e784b08e8b 0x22644aa8d3b115d 0x1f4c4348199163e 0x22cc17788a1019a))) (q (q (w 0x25a4440863119a2 0x5c2457c84f1aa6 0x2c18f80e50346 0x213c6a980cd0fa6) (w 0x2c45787f48017 0x2c7c4aa88988017 0xc4c0d6837917a2 0x346c6898881064e)) (q (w 0x21a4427800b1176 0x354c31e80cd0fa6 0x334445982ef1142 0x33407687d28017) (w 0x22044278d41109e 0x21a400582d91066 0x336a005ccd11166 0x30c43e942ef872e))))))) (q (q (q (q (q (q (w 0x2e005889d019a 0x14ba066c4930965 0x36444f47f58c32 0x14cc68f852e90d3) (w 0x7ac10548998c32 0x255606d8d44915f 0x266608b80690295 0x279e26b844d0a41)) (q (w 0x19224f9c6871371 0x299e31885a50cde 0x2512584c07f07e5 0x7ac1684b958ce2) (w 0x30c607682b297a3 0x20cc668c29b039e 0x1d2a67ac00b109e 0x1fc0a5474b9252))) (q (q (w 0x3426278866299f7 0xbc2689c35305a9 0x73c5164d1b82b2 0x1c603883ea9a3f) (w 0x313a5bdc34d16f5 0x313e25b84b30792 0x34ee0e7829d055d 0xfe24d3c275134d)) (q (w 0x26fa6a0c417097a 0x75a6a2c333066a 0x14bc1188d47805a 0x357618f87f29aa7) (w 0xab4107824f0415 0x91c0ef4d619456 0x26326b1c5430a92 0x11b42254d658a4e)))) (q (q (q (w 0xf9409985148897 0x8741868c0e8267 0x34007877c981f 0x1aba6b3c7e10012) (w 0x2afa357c49101c2 0xba40ad4abf817e 0x18543388ae285d3 0x11a423a800c95c7)) (q (w 0x1854579864e9ad3 0x15944794af38c32 0xd2c54b4d6b8ac6 0x24b408182c49adb) (w 0x35c6171821c9adf 0x35ce3268649046e 0x30fe47e8009187d 0x60a633c49318cd))) (q (q (w 0x1fc0a642e985d2 0x16ce2d985349aeb 0x178a6b2c56d1ac9 0xeca224c25f0892) (w 0x137c2544d778852 0x35ee51d868e9af3 0x9bc3d380791019 0x35fe2c0880c9afb)) (q (w 0x1c7a6c0cd1f1019 0x28ac53982b1017e 0x24845a082cd03c6 0x1c7a539c29b1046) (w 0x73c4064d838246 0xd3c5158d85855e 0x20326c3c29b1046 0x4ea539cd8714e6))))) (q (q (q (q (w 0x3d438f4c0d981a 0x361e6c080bf0246 0x29a26c4c33d18c9 0x25944908a6b01c2) (w 0x361c5398b2f1046 0x16041074d8b8536 0x7a46c5871f0042 0xa6c5358a6905a2)) (q (w 0x8c41158a7312ca 0x2cbc49082e3043a 0x361440688231b0e 0x71459e4a738536) (w 0x2094383881e967b 0x714406856d0afa 0x1c1e3bf875d0aba 0x270252cc0f514b1))) (q (q (w 0x188441349c18252 0x2f226c5ca731b0f 0x362c4148d8d839e 0x81403187a69b1f) (w 0x27d40f2826304de 0xbcc515871f05ba 0x30c415780e10f92 0x1fac0cc81cf1a3e)) (q (w 0xa6c41189eb14b2 0x20a42ae8a73104e 0x20946c788131b16 0x2a324f5c80d0afa) (w 0xc4c41181c90402 0x2f244f5881d0d16 0x2a364068d8b1052 0x15745398625104d)))) (q (q (q (w 0x20ac33883509b1f 0x208c0e78707055e 0x20746c588290536 0x1c1e4068d8f13d6) (w 0x36024f5c0e915f1 0x1c1c16e87c901da 0x29cc4138a8d1026 0x364074871e8e0f)) (q (w 0x2a3652c871e94e7 0xa6c16881e901c2 0x734010820a9b03 0x2fc38382cb1b06) (w 0xb340248a8c8597 0xa6c6c080bf0596 0x1c1e12882068597 0x12a2165c2cb1a3d))) (q (q (w 0x7c45764a8d89ae 0x1c6638c876c95db 0x20a2165c2cb1019 0x20a23b6c6211306) (w 0x32e24c1c6210b4a 0x158c40f81cf0b4a 0x13c45b64d818aba 0x282c2bc882b064e)) (q (w 0x207a6c1c2d9038a 0x1d842a24d8b8a8a 0x18741594d8f8e02 0x364e0e7849b1b23) (w 0x365e4068d9581da 0x338e5158a7319c5 0x2c7458b807f1ac1 0x16946c085311032)))))) (q (q (q (q (q (w 0x338a6b0c1cf1046 0x82c29981e703da 0x15b45074ce38a4e 0x20926ccc819039e) (w 0x34e26c0c5651b02 0x36765058d9b925a 0x207a6cfc1c505b6 0x157c40c8d439a86)) (q (w 0x367c2ae85651b43 0x2094409882b101a 0x1a1c3458671104e 0x1f2416588110d06) (w 0x40c40d4d9f9b2e 0xb6c0e28d83058e 0x2a36546851a9b07 0x157c6a1cd431019))) (q (q (w 0x40c5468481104a 0x1c0c51d82ef1036 0x365c3e48d9f1b06 0x2a362ae82cb1022) (w 0x20646c0cd811019 0x24b43bf8625151a 0x1f2416d8d9f1b06 0x2a3616588111b2e)) (q (w 0x367c4e486171b09 0x2a3654688130626 0x8744d381e7040d 0x203440f81cf1a76) (w 0x16942d888250abe 0x360e2ae83131046 0x209a3b1cd7b0ec5 0x2a366cf8a8d0c56)))) (q (q (q (w 0xde26bdc1d31501 0xc9c5c54d85835a 0x149c3b64d978af2 0x367e2e58a968edb) (w 0x121428a81a10f4d 0x260c3034da3889a 0x129440c85891b46 0x15142a48b3d0b6e)) (q (w 0x1d5c3bf875d038a 0x15746b046078f0e 0x40c3e4880d0c0e 0x2a3440e8b8b1036) (w 0x1ad416383271056 0x204431588270f12 0x2c3a303c1c50596 0x255c40c4b3d8626))) (q (q (w 0x15746c08983101a 0xb6430389578c4a 0xb2c4088b3d1026 0x20ac318862b104e) (w 0x260e3188b3c8c0f 0x2b564ab8ad50af1 0x260c40982d90c0e 0x204431588271056)) (q (w 0x1db440c46078596 0x1dfc312855d1b02 0x367c1938579125a 0x204c16c8607103e) (w 0x18ac413882b1306 0x282a303c2cb1022 0xdda3b6c1c505b2 0xc4c4118b3d1a0e))))) (q (q (q (q (w 0x2cf60768d0c9307 0x204440682db0f92 0x18ac4138b8b8596 0x1dfc4ab4d078626) (w 0x341c56a4d61925a 0xb2c4088983064e 0x1db24c1c62b104e 0x260c40982d91ac2)) (q (w 0x209c16588110c0e 0x350c40c46078c56 0x15746c0876d8abe 0x209c30388250c4a) (w 0x73c67149838c56 0x2064406881f00fe 0x208c2ae8d810abe 0x181c412862b104e))) (q (q (w 0x794539892295ab 0x35f413782050f4e 0x1fac0cc89f504c6 0x208c1798a2b063e) (w 0x181c4128a8d103a 0x2b540e282c701f2 0x1e2435a880d039e 0x204431588271306)) (q (w 0x29ce4068b3d0596 0xc4c1bb8d3b134d 0xc9c4068a731026 0x260c3c486b50af2) (w 0x260e16588111046 0xc9c6c18d9b0af1 0x269c30b83770c96 0x208c0e78d3b055e)))) (q (q (q (w 0x18ac41382cb1022 0x206a539c80d0626 0xb1c41581031b2e 0x368256ac1c514ba) (w 0x1dfc312855d1b02 0x204c4068ad5125a 0x20444c187c914e6 0x209c30388250596)) (q (w 0xc4c5c546078c56 0x209c30382d91026 0x181e16588110c56 0x6842fd8b5d13e9) (w 0x2c624c1c26f08c6 0x2f8a539c1cf0b06 0x1a044124ad58a4e 0x151431285b9104e))) (q (q (w 0x1c0449687610efe 0x1e9a380c1c51416 0x2c660c681b114a6 0x40c58c86fd1035) (w 0x269c30e87c906ea 0x343469d82af01da 0xc9c07c880d039e 0x1ad43ab8579058e)) (q (w 0x2e2c31287890f0e 0x7141898685104e 0x207416588111046 0x81237ec607151a) (w 0x14428284b9009a 0x40c0a0871f1036 0x33c07a80e10c3a 0x6ac15b82af0f92)))))))) (q (q (q (q (q (q (q (w 0x1e9c07c880d039e 0x1b5c3bc8983058e 0x1e243c286310d6a 0x71431186250d36) (w 0x2a3440e82cb1022 0x1bf440985e90c0e 0xe0c4064b19831a 0x20ac3808b3d903e)) (q (w 0x204458c88270cda 0x1bf440986070596 0x24cc2dc8c928e03 0xe0c40f4b19838a) (w 0x19b4415832f1632 0x1c0416c8827101a 0x204c30382cb1022 0x268c2bc47018dfa))) (q (q (w 0xe0c41349a386c6 0x204440689a305b2 0x268e131818d0596 0x26b4406845d1b31) (w 0x18943c285270ef2 0x18c4336882705b2 0x20444d1832f1056 0x181c546881d0596)) (q (w 0x1c0413186fd1026 0x34ec13b8a709347 0x1de44c1880d0f4e 0x209c16c86250f0a) (w 0x204441186310cda 0x181c546881d0596 0x20ac1978b1894e3 0x1c044d1881f14e2)))) (q (q (q (w 0x1bf440982cb1022 0xcbc58c8b3c8e03 0x20444d1c82b0d36 0x17a43038a8d0596) (w 0x14140c44a719026 0x1c7c081809f1036 0x3b407a80e10f92 0x20343d381cf056e)) (q (w 0xb1c4c1832701f2 0x1e1435a87790af2 0x209c16c86250f12 0x1c0453886310cda) (w 0x20741658811038a 0x1bf44098607151a 0x16dc2ec8d8a8af3 0x133c2734701838a))) (q (q (w 0x145428b84a5097a 0x15142a48bbf0bde 0x1c0413081e7103e 0xd7c16383270142) (w 0x1d743ab880d0f4e 0x98c13787130d6a 0x27d43c4877f0f0e 0x19b441382d90c4a)) (q (w 0x208440a81c50ca6 0xc7c3f589a30332 0x204c2bc82f31456 0xb2c40888230dfa) (w 0x17a43038a8d103a 0x20ac16c8d9c8af3 0x1a2433788271026 0x7142bc88250d02))))) (q (q (q (q (w 0x15e630382cb1022 0x2a3441389570d35 0x32242bc46fd8c0e 0x282c496877f0dfa) (w 0xb2c4088359038a 0x322441341c59056 0xb2c40881c505b2 0x360c53941c58af2)) (q (w 0x209c2b2880d1032 0xc4c3448685104a 0x15943b642cb8c0e 0x19bc3368825104e) (w 0x15741658813038a 0x19620e2c6070af2 0x15e619782cb8dfe 0x195a303cd7f0c59))) (q (q (w 0x134428b46fd89be 0x1c060d68d508dff 0x361a38fc3031a75 0x7160e288290c0e) (w 0x26342aa84430799 0x1db61e085568c0f 0x1afe02f86bf16e9 0x35e2317c6830c5d)) (q (w 0x1f2608187a799de 0x2b3a2e9c5d31685 0x203603c87eb84ee 0x14923a0c7410935) (w 0x103c26a48118876 0x205626f8a469027 0x145240cc2a11615 0x32ec169481b889a)))) (q (q (q (w 0x714407481d89be 0x203e2318978838b 0x207e2d5847b0c21 0x34ba3e9ccf50fa5) (w 0x19cc69b48218846 0x20963378d9e9047 0x2752413c58f1a81 0x3b45ab48298ce6)) (q (w 0x1b2e2c786ca9057 0x2d7a33ec67d17f1 0x69462f49578d16 0x10ce272843292f3) (w 0x2160428005010d 0x10ca043c4911839 0x1ac45a443388a2 0x2d1425a4451908a))) (q (q (w 0x7245e449a395be 0x7140698b9893ab 0x2f5c30a8d2a948f 0x30aa538c64d0ca2) (w 0x2bec4eb4a73801e 0x288a546c0f3063e 0x11341f24afb8ce2 0x2c6607e84aa9617)) (q (w 0xb7c1614b3d8752 0x2d5e1208544968b 0x1dfa5aec3a90a85 0x40c09e4b5f9312) (w 0xc743284b8b85b6 0x120428d4b998b5a 0x19c0f4820a97af 0x2fe607a8c4297c7)))))) (q (q (q (q (q (w 0x6240c581a302b5 0x30ae08282c6983b 0x2414621c6211201 0x32262ec866a98bf) (w 0x2b62649c61d0935 0x232256cc55b0b2a 0x147a671c46308be 0x11ec29048119022)) (q (w 0x17e411286ca99eb 0x25c45684d078be6 0x9a60cd826892e3 0x5c412d82351ae1) (w 0x96e0c289a902de 0x1c279811f189d 0x1c61cc80709353 0x60a627c4e30cad))) (q (q (w 0x11c400441838366 0x19c45dc4d2f88fa 0x35062b286249a6f 0x144a6a1c619093d) (w 0x1a7a6a8c515081e 0x714351469f838a 0x1ab60e286ac8d47 0x1aaa352c1c50d49)) (q (w 0x71437746ab838a 0x1bc60e286f08ddf 0x1ba2354c1c50d51 0x71408446e9838a) (w 0x26fe0e289be8213 0x2f3a108c1c50421 0x7140014bcf838a 0x2f60e280bc8007)))) (q (q (q (w 0x335a5b8c1c516e1 0x7146a24cd7838a 0x19c0f4820c838b 0x1aac37281e09a8b) (w 0x1bd637a87489ac3 0x15ac56a47499026 0x7ac2b685549027 0x78c10e4ad58a4e)) (q (w 0x35c630b863505a2 0x35f611982290c15 0x1a7e02f869f0d71 0x3c004800d0f15) (w 0x48425946b991ca 0x174c64c4495892a 0x35fe30b86488ba7 0x1e0e3f187830fad))) (q (q (w 0x2b026c0c7050ab1 0x1d1c2694d838236 0x86419144d38dda 0xf242ab47478426) (w 0x13643984d8783da 0x9042e34d8b89ba 0x29060f18a409b2f 0x228a6ccc2d3059e)) (q (w 0x1282520c2d31482 0xfaa6cdc39901d6 0xe661cc84a10042 0x156a6cec0f5093d) (w 0x18844824d9f83d6 0x164c2cc864a9b43 0x369602283cc9b47 0x154a6d3c5670aa9))))) (q (q (q (q (w 0x1f826d4c555009a 0x3143844dab8296 0x16645b482b10c3e 0xf246754dad8b2e) (w 0x52c05f814c99d7 0x43408b8708829b 0x165c2c98d0a821b 0x2174189864a9a17)) (q (w 0x164c2cc8621120a 0x104439d84649b5f 0x17e462784df09ca 0x16342dc8b330952) (w 0x123449e44119152 0x2b846d14465998a 0x368a39dc21b120a 0x86c4828ae10ce6))) (q (q (w 0x16641b8864e9b63 0xdc64828daf0b26 0x36ce2cc85930c91 0x24141b889010d0a) (w 0x1664246861e86e3 0x310a6dac29b0b2e 0xdc642083711a4e 0x2102621c3a30aa5)) (q (w 0x351c2974db79b2a 0x38c0a14d478a62 0x36ee08284a89b73 0x2a8a6dec3a3094d) (w 0x36fe2ca859909ae 0x33be26f8cef0959 0x37061b18bab0e15 0x19925a5cb4b0c49)))) (q (q (q (w 0x15b44204dc3864e 0x164c0e785309b8b 0x16545ad4dc78b2e 0x1ad41614b5b8b2e) (w 0x371c42e4dc98f12 0x37146e5c8411b8f 0x37364fc84b29b8b 0x367e2cb85951b3d)) (q (w 0x373e47e82910f7d 0x1efc148893311f9 0x371449988f09ba3 0xdc4447832f128e) (w 0x37146e888f09ba7 0x44c1694dd1928e 0x32fc1d484109bab 0x157c4a3892904c6))) (q (q (w 0x19aa208cdc511e2 0x13026e2c9090a0a 0x48c38444c185b2 0xc9c1978dc49baf) (w 0x34226e2c5950b32 0xb42684c5950b32 0x1f8414d89eb021a 0xb6416e887710ba)) (q (w 0xbdc17d89be821b 0xc9c07c82d49bb3 0xec408384aa9bb7 0x377e0cf83629bbb) (w 0x1f8414d811305a1 0xb6416e887710ba 0x372c2c188409bc3 0x16542cc86649bc7))))))) (q (q (q (q (q (q (w 0x17ec31f89049bcb 0xa4447e845d1b46 0xd8c17981a10f7e 0x1de46f2832706ba) (w 0x18943c487850e26 0x98c6f08de3118e 0x21042ae8371111e 0x1604480463f9b96)) (q (w 0x372c420863f1b47 0x24040868b4a8c7f 0xa542ae888f04c6 0x85c6e5863f0c0a) (w 0xa542c0821b06e2 0x85c6e5863f0c0a 0x1c225a5c21b06e2 0x200c0a68ca3141a))) (q (q (w 0x6340cf81990fc2 0x18946d14709911e 0x117428a87530f02 0xa6c42e4a0d8aba) (w 0x1c245a58327059a 0x86c14c82950406 0x372c31f8605042e 0x135c3354da386e2)) (q (w 0x368c43b82d7141a 0x223c2ca85990fc2 0x80c3848b4b064e 0x85c10d8299052a) (w 0x181447e88c706e2 0xada506cdcb0c7e 0x27d442e82f301da 0x223c1318901021a)))) (q (q (q (w 0x80c38482010aba 0x85c10d8299052a 0xdc46e5863f0c0a 0x86c14a8581141a) (w 0x372c31f8605042e 0x181414a858306e2 0xdc410d82170c7e 0x13e4335410d9b96)) (q (w 0x19dc3388c5e8c0b 0x3682086c10d11ca 0x370a31fc10d1b66 0x30c2384c5950b32) (w 0x21dc42e87e10536 0x8c16c82dd0402 0x18fc31589008403 0x1604420410d821a))) (q (q (w 0x67c6d5463f9b96 0x98c6e04a0d831a 0xb640868909065e 0xdc4447863f1202) (w 0x135c27988e5141a 0x372c1018371111e 0x373a506c8411582 0x1c4c1b18dd30336)) (q (w 0x210431287890efe 0x98c50681150fc2 0x24241978dcb0aba 0x18fc48082d9021a) (w 0x2172506c371111e 0x30c643b8b4b9b6a 0x8046e54a0d941a 0xdc4447863f1202))))) (q (q (q (q (w 0x317e1938c6e8403 0xa543128dd10efd 0x85c10d82990156 0xdc41008dcb0aba) (w 0x434484863f1202 0x372c2be88409b43 0x104463788769b47 0x36840558327065e)) (q (w 0x1de46d188fd0532 0x85c312877f0f0a 0x18fc480855d0436 0x4344848371111e) (w 0x372c1008a0d11ae 0x10c0fe81f68157 0x7f60268cf0821b 0x2ac42081ff1b8d))) (q (q (w 0x7fe02683ce8157 0x235a100c5bd137d 0x4cc256429989be 0xdc622e83a90ac2) (w 0x25c2208c0ed0561 0x31be26f8a0d88ba 0x40c19788170cb9 0x24a466e4cf189be)) (q (w 0x368e3ae8b5c9b43 0x137c67785411449 0x40c19782d719e2 0x33be22e8976944b) (w 0x1bf43cd873f1231 0x137c2884cf189be 0x286c5684dab88ba 0xf3a6e0c3a91437)))) (q (q (q (w 0x1645b84dc3808e 0x13842e186569b97 0x373e279851c8b87 0x2aca6e8c6a90ec9) (w 0x2ace24882a3023a 0x11541f384150a2d 0x37862be8dc69ba7 0x16402a86a30df5)) (q (w 0x378447e4de584e6 0xcac32c48fd9082 0x166418f864e9bc3 0x1bc45ba4de78b26) (w 0x200c18c864e9bd3 0x16640cf8193111e 0xd4c3024deb8b26 0x1664254810310ee))) (q (q (w 0x40435646058b2a 0xe8c6cf4ded81fa 0x23f456884a711e2 0x251c49488411bdf) (w 0x1f8416e86250efe 0xcbc43b863f1202 0x157c5ad88f09be3 0x21dc6f88b5b8aba)) (q (w 0x23f431f8901065e 0x19c43844df19082 0x2172384cdf11212 0x200e0c888031bce) (w 0x36be447868b1b5d 0x2402618cdc51861 0x210447e863f16b6 0x357e6af8dc696b7)))))) (q (q (q (q (q (w 0x16645588dd71241 0x24a46f745978b2e 0x1dfc6b78877128e 0x1f8416e88411abe) (w 0x24226ebc63f1202 0x24a43848dd70c0a 0x210416e8d5f0efe 0x36bc31f89010fc2)) (q (w 0x1816482863f1202 0x1dfa384c6711a11 0x21046af8d099756 0x18fc48087e105ba) (w 0x36bc38489091862 0x18fc480860511ae 0xf32302c90511ca 0x188430247098096))) (q (q (w 0x36b2302c63f1202 0x342a618c29b1382 0x11740994d0b8aee 0x342c1d188c7095a) (w 0x1dfc49488411b3e 0x18943c387570e52 0x240430287e116b6 0x23c2685c8fd0c7e)) (q (w 0x1dfc4a38d0b15a2 0x240447e8b5b0c4a 0x8942f948f18c7e 0x2d2c46b4d0b8bf2) (w 0x378c46348f191e2 0x1d5c0cf851508ba 0x23f43f086250f0e 0x223c31f89010c0a)))) (q (q (q (w 0x165447889091932 0x2172478cb5b064e 0xb744478b4b9b1a 0x18fc480884111e2) (w 0x1892478c9050fc2 0x240416d8b05960a 0x2d6e3f081030c7e 0x357e420855d1b8d)) (q (w 0x1dfc6cfc94715a1 0x19926d7c6251b5b 0x16562ca85990ce6 0xc6405c8c030131) (w 0x193c463807d0362 0x294c226845d0f7e 0x223c6f5848d0a2a 0x1e1c46b87571b8a))) (q (q (w 0xb6c6af862516b6 0x166410b88f110ee 0x210405585930802 0x18fc480860511fa) (w 0xd7a055c9050fc2 0x16640cf8217923a 0x24143f086050b26 0x10063c487130156)) (q (w 0x2404302cd090c49 0xd1c2ca47bf8c7e 0x100444787bf1212 0x241431f89010c4a) (w 0x2d2c43b40ab8156 0x2ac16e82db111e 0x240442089051abe 0x240431087e10c7e))))) (q (q (q (q (w 0x13444c840ab8c7e 0x1656401835e8803 0x217414d8a590b2d 0x223c2ca8841064e) (w 0x36cc327868b05e6 0x239448285930b32 0x1f8431287890e26 0x16522cbc63f1202)) (q (w 0xbcc484888f065e 0x36cc32786710d16 0x1e24389859710ee 0x24042c985990c4a) (w 0x239448287e10c7e 0x165e13386ee8b2b 0x1efe26f8dbf1211 0xd60818035058d))) (q (q (w 0x1af45e78b6700bd 0x1f84454858d1b16 0x2ac26c84dd11fa 0x30a4327458d802e) (w 0x166422c8517099e 0xd42c646bd8b26 0x223c09d813f1306 0x242443b8db10206)) (q (w 0x2ac2cc84df0f7e 0x1de43c486d70d6a 0x1d5c6f586bd0f0a 0x18fc48086250f0e) (w 0x23f448285950fc2 0x16646e282168b1b 0x85e3f08deb0b26 0x85c4478ae10c9d)))) (q (q (q (w 0x163446b8db510ee 0x1c4c2c9821b0b32 0x18fc48086250f12 0x85e42e8595120a) (w 0x2424618829911c9 0x1cec6d88ae10d16 0xb6c447887710ba 0x18fc480821b05ba)) (q (w 0x241405588410fc2 0x2ac6af82168157 0x2ae31f89010c42 0xe3c215842f07bd) (w 0xcc419586ee842f 0xa662dc8b5c8437 0x2aa2c6c0f11559 0x832055c85d1b6e))) (q (q (w 0x1cc6dc45938aee 0x90c12585448b2b 0x18fe45386248b33 0x17e235ec0450971) (w 0x86a21ac4350856 0x13e469b473b85f2 0x23dc4f288f88f7f 0x10c432b47e18ffe)) (q (w 0x27c1e84803894e 0x21061f680b7088a 0x209242ecd77094d 0xc4c6ae487786a6) (w 0x229e1a38ba2911f 0x225a454c5f311f5 0x2682463c8671772 0x5540c048d7863e)))))))))) (q (q (q (q (w 0x23c62a082c891cb 0x219247ec1d50e5d 0x212c43188570f7e 0x21b43df88ce9203) (w 0x242607289e8920b 0x155a48ec96b0f99 0x28fc167496b83ea 0x279604f804e9323)) (q (w 0x27a62b385cb168d 0x28fe3f8831910cd 0xd2a5a5c0ab1ad9 0x15ec29b4b5b8156) (w 0x299c42f4c298b4a 0x342643288631863 0x21e42d8834b16d9 0x2ac31889390c92))) (q (q (w 0x1a1c34488888697 0x2e8e1a08ba29a6f 0x22226aec68b11d9 0x225a6afc6730ce2) (w 0x12aa6aecd5f1aba 0x172c6d34d5f820a 0xd043334d6d8a4e 0x22245e488569aef)) (q (w 0x217a6d3c8eb10e2 0x35da6d8c8570d0e 0x2194425884d0c62 0x36ce309852e9aef) (w 0x2d3e3e88b4f112d 0x219442686731aed 0x2bee2ec8afa9aef 0xb126dac5670a5d)))) (q (q (q (w 0x6fc5894105820a 0x35743f488ed112e 0x36e62d881d69b6f 0x36d26dbcdb710c9) (w 0x253442f8db58a4e 0x2ac19d4dbf90b2 0x876055821c8677 0x20a24a8c0ab12a1)) (q (w 0x2ac20448298156 0xc36055830c8813 0x289a535c0ab14d5 0x2ac4b24a278156) (w 0xc56055831492cb 0x27724a0c0ab1281 0x2ac51449dd8156 0x2cfe0558b3e9453))) (q (w 0x28aa5a1c0ab1685 0x2ac5a94a2b8156 0x28de0558a3696a7 0x2cea1a8c0ab06a1) (w 0x2ac5644b3b8156 0x228e05588a29593 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2435096330065307287556),(4,1053962173398220933),(5,1491011),(6,1053962173398220935),(7,1053962173398220947),(8,702641815212294172),(15,515044718053547161499015979150),(17,1376313),(18,9445872500153832145056),(26,93694961005834403882016775),(31,1139534415682609305),(56,936859236700397701),(66,900812294652559497),(67,1482899),(68,19647332235249631732432918),(85,235),(94,2435096331165020241924),(100,118211594543254),(101,1153061707239088283),(102,122060489285782),(119,4612122917624860639254),(130,11437373172956122243091),(132,25994340335139282386731012),(134,1035925232752582793),(153,58492684702407144246499531251719020567),(155,96716463925156082222342169),(166,87971199082632),(185,846779545021554828),(193,8302034716959037333646),(225,19596091396),(226,2576128490155799620174094440783916),(227,106115154387079),(239,1324087980348203014),(240,1324114368627269638),(254,118211594215559),(255,1035941177416278183),(256,18777597050402363529304283675741339692),(264,37480611392548597035008028),(267,12101951378661038481481),(269,14905541226988472623148),(270,12483674284),(275,126034501461787381667758092),(290,1396146674501804047),(292,13758963860),(294,130870278536229392593764366),(301,579423039672211833973204238484),(308,96716463916146683206115345),(324,1085496166010273969),(332,108203546837467972772749385),(357,170982581846078),(372,549711270947254737214635131022),(374,123709488251015),(375,1761481),(384,12987079838376621506589),(386,1153050160420593809),(390,139100905914525),(394,106115557081245),(413,140200686117036),(421,9445881522747389902902),(424,9445881522745175892149),(427,628940642424331266672850813070),(432,96718234826099057001496593),(435,9408979016953410019488),(440,58492969210743569005132254251194064921),(441,1044942877837525140),(448,77380144848956864486310063),(449,16711999657),(451,108311694327940),(452,109411205955716),(453,116008275722372),(454,124804368744580),(456,178125984538628),(460,114362699792517),(473,12027736546106405347334),(474,12027736550504854511622),(475,1148536116574019785),(476,9408884439714182586569),(485,1035945575865450695),(486,963883583378350214),(487,1035941177416278150),(488,1035945575865442438),(508,15053020595190753755202),(510,112709740839044),(512,12987070831177568067609),(513,113809252466820),(515,120406322233476),(516,1040435979809554582),(520,103366241173657),(526,4868332964281059952614886513688712),(528,887303695062114436),(537,15237582624165011775561),(538,13577312602189103489072),(539,15238046525165885333598),(548,131957436235919),(549,8781650092015966797969),(552,9150490364358582894712),(562,1035949974515990728),(563,2271892346101135253292025345753104),(586,122060220588179),(599,232759024105024499357919133716),(608,96718751587136349269319728),(609,123709488177287),(611,1148541614736162970),(617,262472305979671133941301526556),(627,311992929939422362203222278210),(644,9371954918370892693659),(657,9445818456958974943392),(660,1153061706366836926),(661,136901345820820),(695,140754200436967),(700,1400689310483095607),(706,140754200436937),(709,9187528000683587739782),(710,1286277),(713,8523301082347280318600),(714,6235720159176139391109),(715,122105677222655503525879852),(716,1612345848116011055),(720,1639371844329504812),(721,1639378441399271468),(729,1017926228882333860),(730,1135039063399170220),(737,1720444883556900943),(739,13503521126143398363182),(740,13503584176538181550126),(745,77078356138430072930943165),(747,2695489),(751,1144046262788341966),(752,1144046262788341934),(753,1080995317645164718),(754,1144046262788145326),(755,1144045712428351662),(763,15680241429891399680048),(770,4686017987458051326008),(771,4706091024657542299553403883536518),(787,140204713124072),(791,139104932921569),(797,1017933926738911410),(799,36573843258877928788131872),(828,17114800321),(830,77078356138430072930951349),(839,1540278906014588953),(840,1720444884026400823),(847,21763099804354644795244548),(848,869298094457880736),(849,1769950938648330244),(850,1787965337157812228),(851,1153027620096827559),(852,1751958533056086060),(853,1823994134176776196),(854,1842008532686258180),(855,99516138307731),(856,188574767759422),(857,1544765462204956694),(858,3547447),(859,1860017436120891414),(860,1008926177124515936),(862,8191322758105713942663),(863,153825244086824920865449173164300229984260),(866,3547409),(867,3252501),(868,864779643436367888),(869,37480722203628425615786028),(872,3449113),(874,3514649),(875,3547417),(876,3350811),(877,3416349),(878,3547421),(881,3252519),(883,3350823),(884,1769972931565568044),(885,128452426897000134244352014),(886,14352044320389790793794),(887,1819512527466643500),(888,1842030525603495980),(889,14499618272979467206722),(890,12876304794493026664514),(891,14942340130748496445506),(894,1720444884026662999),(895,12987070831176628568093),(896,8633945524590058242201),(898,8634116660276118233255),(899,8560149533948669903012),(900,963883583378350231),(905,3547457),(906,3252549),(908,3006791),(909,3318085),(910,3318087),(911,106115422920873),(914,314470925933311835585707712529),(915,14430052500),(916,3514697),(918,80273342496875),(919,92368775725188),(920,14610298737421724516418),(921,900800198816596040),(922,864771401797632064),(923,1134987379439861884),(924,1143994578694602878),(925,122106193731489567728967709),(926,227055460081686),(927,3449175),(928,140754468438164),(929,188574767890526),(930,96717644530288698296041501),(931,864795044384989340),(932,2515281262251981717995589676318748),(933,227059285286982),(934,1080944183911415920),(939,3514721),(940,981902380337037398),(942,3383655),(943,3449191),(944,3481959),(945,1616840099679887385),(950,8560329705973458714759),(951,819735405523927094),(955,1153050160420790417),(956,3481969),(957,1035908187637710950),(958,684627416702812184),(960,3449209),(961,8855337958878606925848),(965,1008886589873487968),(966,98965845491844),(968,3416445),(969,657604719426961424),(971,14130714927699797540944),(972,13490094214),(979,4685909891719199383574),(984,8191322758109002350724),(985,1117012568181407864),(991,140204712927415),(996,4685909891719199383577),(1001,548888),(1002,887309742174822532),(1008,77379738772830983683883036),(1013,7674633757517434462344),(1018,129757943062724),(1019,1544768760807088150),(1025,14094852773211955454031),(1030,7674633757517434527889),(1031,15827815375333310595089),(1032,140752589545632),(1033,130857387614409),(1034,106390158035981836829073433),(1035,1724912745901907990),(1036,9224227824150620070045),(1037,1585381974309847072),(1038,103370168164048803864518743),(1039,77380587593332632860598448),(1040,138554573168781),(1041,140204712665261),(1042,1148557009375518910),(1043,15053034108739421585474),(1044,77078355922228152618000549),(1045,99516071067780),(1050,633901773564472823859345957020),(1056,38552277361872608571644550915801882760),(1064,9445818464106941522125),(1070,846849518089057877544653094918),(1076,99517144965267),(1077,9408893443614701092999),(1083,1148557009375518903),(1089,1153060609606918317),(1095,1139514621720789020),(1100,8560239617486827618436),(1101,99516809379987),(1103,99517144924307),(1105,1148518522240204950),(1107,140204712902849),(1108,111230030337156604477898832),(1109,92369245610118),(1110,819754096348635193),(1111,8560329682331811217544),(1112,1035937877538299975),(1114,1116972980930379896),(1116,77380661380311127124476073),(1118,1080990366486749295),(1123,77380587507742243063070774),(1131,1148557008301367453),(1138,7010605009111415439502),(1144,767556375848779145243385061398),(1150,815243902604951686),(1152,810717210481524790),(1154,9335065921172810563638),(1156,1139511323186667673),(1163,1080956277666685031),(1164,1540287703718486089),(1165,8855473083358559150134),(1166,869278299422949400),(1167,2892057),(1168,104465887043734),(1169,761192459732680849),(1170,232759024105024499357919133704),(1171,14094344325),(1172,3383639),(1173,12654934849062871531528),(1174,3383607),(1175,1071984270166614182),(1176,84628017358724685541613588),(1177,1720444884228038718),(1178,950367835888459945),(1179,1153061708313116883),(1180,140754468946161),(1181,140754468872411),(1182,69521425950599287018160262),(1183,28412966746631784064270344),(1184,8301953676907440742550),(1185,140754468831380),(1186,140754603188460),(1187,3383679),(1188,1013428127551529110),(1189,115462211281029),(1190,130304208502896),(1191,1134995625105686592),(1192,12953575596),(1193,106113140965512),(1194,13490135187),(1195,9335106467317849448593),(1196,140204712665276),(1197,14094344345),(1198,1116981226327769152),(1199,1157494381789249600),(1200,1153013872040312944),(1201,9445881522745376636992),(1202,106115557138606),(1203,140754603188412),(1204,140204712665269),(1205,8560329705973257527431),(1206,2892119),(1207,4685968444013859799072),(1208,38387564200849228897583136),(1209,1148557008301367469),(1210,14094147737),(1211,1855536379099480096),(1212,515041091276020755919761637440),(1213,2941271),(1214,140200014823574),(1215,140200014921878),(1216,138003609215111),(1217,61149619874742447844358451759849865233),(1218,1062973770363863209),(1219,38386973864500975047852064),(1220,227055460081734),(1221,3579091736498750930976),(1222,8560329705973257527465),(1223,2892097),(1224,14094136728912508477534),(1225,14094541001),(1226,1153061709319864508),(1227,140200014946454),(1228,905324141154082951),(1229,1720444882952658999),(1230,11437526296993122934822),(1231,3137857),(1232,140204712927420),(1233,7932991765037983121540),(1234,10268876828),(1235,1053948428160475305),(1236,127008694263955),(1237,1153054010859135136),(1238,911200342696349283335164002352),(1239,11275542677),(1240,109961431654472),(1241,69822882570179408582328452),(1242,100065827004470),(1243,16711753897),(1244,140754468872380),(1245,139648245604478),(1246,131951664210032),(1247,262470492037476332793191841836),(1248,968374537145360519),(1249,12617949331),(1250,9445818439365111021737),(1251,846776247359185044),(1252,1153060609606557877),(1253,8191223667918996947086),(1254,1153061705292841113),(1255,1761428),(1256,855784545856962695),(1257,76171182140357687318487176),(1258,9334921796642577686697),(1259,1153060609606459549),(1260,9445872505100493529262),(1261,103366375415956),(1262,105015844151461),(1263,1153060609002578077),(1264,118211594494087),(1265,13154623635),(1266,7305658333200229924999),(1267,1153045210403168337),(1268,140203907670214),(1269,824258248953766021),(1270,855784546259771542),(1271,107764287570068),(1272,905326891342569620),(1273,139104395993276),(1274,36573843258876829008003104),(1275,9335137974922719338656),(1276,116010759012502),(1277,77380587593332631719485609),(1278,314470925933212750347128668192),(1279,3579091739247999451158),(1280,4685909891720205828118),(1281,9371635123209427206198),(1282,8892235973167320187016),(1283,1040445326731427912),(1284,39549238965625901550846291044517470240),(1285,11437553318590484504614),(1286,38387564200849228897525792),(1287,127558517072036),(1288,16711483464),(1289,13540387581146570522690),(1290,2271904730338006202848682145497134),(1291,12101951378660031799366),(1292,3137879),(1293,4685981958111276752966),(1294,3449161),(1295,77380144848956864553558185),(1296,257520848017045989606123896840),(1297,1153061709319880926),(1298,38387195238940657437827097),(1299,9298240004618700030148),(1300,140750441906321),(1301,139100905971886),(1302,100617461989524),(1303,1540300898059345990),(1304,1126021967331868829),(1305,1139538264241840324),(1306,194072325898302),(1307,100617461874836),(1308,1126024165750956215),(1309,3514711),(1310,2810167),(1311,9334903781686459678748),(1312,77077654932443652016119958),(1313,13023694084103609974816),(1314,240188780772618394743259725856),(1315,14942159953224739758086),(1316,12987016787981905764384),(1317,9445818464106941382829),(1318,4685909894469454970912),(1319,140204578291884),(1320,72846488539946319787458735),(1321,12987016787982039646225),(1322,8191210155471317213334),(1323,10330856755609555116052),(1324,99517749076101),(1325,103366375415972),(1326,11437553318590417256473),(1327,7121298999746523037841),(1328,103366375415981),(1329,257520848017045989605989679112),(1330,1080956276055875657),(1331,17114833137),(1332,76169411045732989051043988),(1333,103915996954781),(1334,3023201),(1335,140202431103133),(1336,1153060605445709972),(1337,8634058124478226407589),(1338,99517749108884),(1339,864791196093325337),(1340,12138209819673881657352),(1341,6936696433976766767237),(1342,10367362937489166041120),(1343,756683907134595081),(1344,1139538264241578148),(1345,864776896871931929),(1346,3210048751589394792470),(1347,154487222747158),(1348,122060220809351),(1349,26296719373020321737285652),(1350,140754468380829),(1351,1040437078246555702),(1352,1013428127551512736),(1353,160950341060645181805954252820),(1354,160950945523554989120541605908),(1355,1153061709319880894),(1356,84627500849877976820645893),(1357,15200409883701556936736),(1358,1720341),(1359,14094082181),(1360,127558516768901),(1361,1148555359906676919),(1362,846764701413179539),(1363,62870636653085369849487502),(1364,29319919505397767626555414),(1365,8191223664071176011918),(1366,1212549),(1367,1144031964371361887),(1368,137454121574547),(1369,12282208403),(1370,100615851262099),(1371,39881383643390443131807643919503704200),(1372,279803768798001336046537932822),(1373,72845455238512379174199438),(1374,986391683225854100),(1375,999887088206897294),(1376,14899929238),(1377,13577871053491706593328),(1378,14430011540),(1379,96718677547953526690521113),(1380,9445602264933125587089),(1381,77380661348762287347073169),(1382,99136086640974748803276808),(1383,7674638264415596716168),(1384,1720444884228038750),(1385,3137895),(1386,130857387352233),(1387,6936754982421794029713),(1388,77077544414117043620905126),(1389,16711950529),(1390,1013428127752904902),(1391,118210789040275),(1392,869298644079460476),(1393,1148557008301613246),(1394,2040009),(1395,38387564200843729929814038),(1396,137454457340082),(1397,1144046262788087982),(1398,1071984270166646959),(1399,13208945174268497936422),(1400,1153045213423935648),(1401,9335115466820724105365),(1402,2040039),(1403,846776246755106969),(1404,824258248953725061),(1405,9408979015306290380975),(1406,9335137997463043367072),(1407,1044962122310148135),(1408,127005875388591),(1409,36573843357961518368350233),(1410,4464580491881843458070),(1411,1139548159779283132),(1412,8560226109437798326425),(1413,12102005421855090458632),(1414,846779545021554836),(1415,1153060609606951100),(1416,1044962122310688903),(1417,9445872482560035258516),(1418,107764287692953),(1419,124807187701924),(1420,1540278906014343187),(1421,99136086640974748669124625),(1422,124806717800596),(1423,13490364569),(1424,14161068164),(1425,108202919607636519171989542),(1426,8191210148874247389329),(1427,7674750854956036792455),(1428,9298023808193663434908),(1429,99517748904069),(1430,131403921899695),(1431,100617462079638),(1432,8560329696077853819015),(1433,111225861386506744800010288),(1434,1148555358832672879),(1435,999899734335553686),(1436,9445602261084432236694),(1437,1148518522441531542),(1438,12618036865012607426579),(1439,1153045212618424492),(1440,104465887043719),(1441,139101174472878),(1442,11437256077716543168550),(1443,130857454854342),(1444,106115154362518),(1445,9445881522748464226476),(1446,9445881516150320652460),(1447,7084373982550535176216),(1448,1153060608667058340),(1449,1153061707238981804),(1450,1153054010859307215),(1451,13208337187765423038502),(1452,139104999669933),(1453,140200551833772),(1454,13208364209916567281737),(1455,207264250781766),(1456,9445602261084499468448),(1457,14094073925),(1458,115461677079162465094197310),(1459,106389641527147772022104089),(1460,103366241173637),(1461,99136086640987943144554504),(1462,1153061709319749822),(1463,1053948428160475281),(1464,14647012062339038109700),(1465,1720444883154198590),(1466,123314603042287727034376258),(1467,139104060145843),(1468,84626873552491430371459077),(1469,9408965480865357799581),(1470,1657386792460812336),(1471,139102919516317),(1472,118209647976595),(1473,4685909895569302077472),(1474,11437260579666835742739),(1475,118210453495989),(1476,14094344349),(1477,84629271876933285769805832),(1478,106115690905654),(1479,77078171589914098054824056),(1480,140754468438203),(1481,14429888669),(1482,140204713017569),(1483,1117015317564457080),(1484,1153060609002479789),(1485,108207716049339255087751238),(1486,981897982156210240),(1487,1144034165945630846),(1488,62871559003799854209179781),(1489,1148557008100139191),(1490,53199119357155448965890183),(1491,1657386792460812368),(1492,14094467093),(1493,227057674731582),(1494,614081131044552414554169155704),(1495,1117010915222388856),(1496,210015244132399),(1497,1720444882952527919),(1498,84632740355712052774510600),(1499,1148557009375576286),(1500,1153061709319749815),(1501,9298127387684947132540),(1502,1612345848115683335),(1503,108211847831768195266109472),(1504,1139516820879220884),(1505,3088665),(1506,77380661380308928101482672),(1507,980480551227314684194674253890),(1508,1139516820879220900),(1509,9445881489759759950000),(1510,9482446177196128600118),(1511,168797668150216573936684183442075429158916),(1512,1040432131183288470),(1513,626470506293155372630225158289),(1514,140754468438195),(1515,1153054010859307209),(1516,210015244607582),(1517,1720444882952659003),(1518,1157565308946219072),(1519,1157494381789184064),(1520,154489504727096),(1521,8560113501852780404871),(1522,14094897809208430420000),(1523,96718751605150747711701024),(1524,108312969494662),(1525,99135754568056224505602065),(1526,9297974246605583335548),(1527,3088713),(1528,8523251546600273789063),(1529,118210654806173),(1530,8191322758106854899847),(1531,1720444883154100286),(1532,109413554888838),(1533,8892262985418631422092),(1534,140204713058492),(1535,277331515939624790701357154348),(1536,8892375605650314944687),(1537,1720453),(1538,9150287690829337731133),(1539,968389382095954055),(1540,15975173135897138233376),(1541,122060220711062),(1542,160950945671164970507236982804),(1543,9335115479463631356061),(1544,1860020734723022870),(1545,9408924973759827812524),(1546,10367538587771379154952),(1547,106115154485405),(1548,140754468692156),(1549,945859036502570463696186761310),(1550,549711270910478341008260219022),(1551,1153060609002537147),(1552,9408979020804452499637),(1553,633901773896662859063968047278),(1554,12101951378659562012680),(1555,17114800369),(1556,1139543210366369956),(1557,11437373169657520111635),(1558,122408425186410819356295234),(1559,119688342092277903713206338),(1560,140204712558704),(1561,140202162446517),(1562,8855446076609772716231),(1563,138000857333908),(1564,999917328869679127),(1565,99515802632220),(1566,869294244891959444),(1567,1080983771162443888),(1568,14093884491596093202487),(1569,1071984270166999111),(1570,118210990350469),(1571,15237582597774652137494),(1572,1044949476249747589),(1573,115461875736723),(1574,77380661420845722727334094),(1575,1720444884026613847),(1576,1153061709319905485),(1577,1153061709118578863),(1578,1053941830553813149),(1579,84627500849877976820662279),(1580,1787985130246430726),(1581,8560081976655523119113),(1582,1612345848116158543),(1583,100616454529047),(1584,7084310912915574169664),(1585,7674638256168252850309),(1586,855784546461147305),(1587,140202431144134),(1588,3088737),(1589,12986944728737324933137),(1590,88859811269309688327757847),(1591,38387564200849228427763744),(1592,16980582625),(1593,17114800353),(1594,1153045213155164305),(1595,16912810105),(1596,16644374653),(1597,1139543211977195728),(1598,1139548160853377249),(1599,17181245560),(1600,92369715404948),(1601,1157564205408518270),(1602,136902151045244),(1603,15570632824),(1604,9408965504507206680751),(1605,1153061709118160991),(1606,8633945525690375291025),(1607,1720521),(1608,12618608866696914198601),(1609,1466516),(1610,38387453524891684802379814),(1611,1697910392141512736),(1612,1148557009173881022),(1613,7010550965915685666961),(1614,1860043277261791305),(1615,15237582613719651131447),(1616,7785431306752970793092),(1617,10268844167),(1618,279807698175895011507852148768),(1619,1720444884026351671),(1620,1035937876733272169),(1621,12148170905),(1622,12986944727638283100185),(1623,14094237849),(1624,1085495068713197741),(1625,314466089897991987591131881504),(1626,1080956277666685001),(1627,1540340482491293783),(1628,129757943226532),(1629,188026622558295),(1630,100616589467780),(1631,227054990180374),(1632,118210789040263),(1633,12148162693),(1634,14899929223),(1635,140204712665245),(1636,1646740),(1637,99517077823622),(1638,140204712665256),(1639,7010587004609248796804),(1640,100617462030489),(1641,16712081601),(1642,12618392693914800414745),(1643,56826646987983072070380302455355416580),(1644,1544791853705510950),(1645,1761476),(1646,1540287703248609302),(1647,911191879182468212014042644528),(1648,197370860912702),(1649,1080973868241920017),(1650,84628386334138555909193748),(1651,140754468831428),(1652,96716463925153332906426393),(1653,1040453574143393927),(1654,1139543212446990500),(1655,15200626076827186176032),(1656,4685968447312595968073),(1657,17181909161),(1658,9445818456959444689056),(1659,9445881516150320775343),(1660,8818543570815791923350),(1661,905316444572688534),(1662,13490167941),(1663,84627500849877976820662289),(1664,139105000104161),(1665,1212563),(1666,14430085321),(1667,61147003104704681136571173945312116802),(1668,98964503232624),(1669,13577312605488242360365),(1670,103366241099924),(1671,9445881521099398504670),(1672,140204713058479),(1673,1148518522240155798),(1674,140754468610253),(1675,9445881514501254799550),(1676,9445881516150522241214),(1677,9224227824150620029075),(1678,14093884482798926438455),(1679,100617462030484),(1680,1153060608667033757),(1681,905316444102901908),(1682,1153060609606557853),(1683,2039977),(1684,8191322758109539254407),(1685,130306222104724),(1686,14094508180),(1687,8634089656273022886021),(1688,1153061708514320574),(1689,1697904892972556313),(1690,38387453493361538668937248),(1691,1157564208629153856),(1692,226507516346424),(1693,103366643851433),(1694,14899929111),(1695,1135039063399170237),(1696,1693419987928686648),(1697,15235317908),(1698,8560113505701406646407),(1699,8707908162161353261224),(1700,1761413),(1701,14429692057),(1702,127558852575396),(1703,14429888665),(1704,1585320401457225760),(1705,71335183664430754255143077),(1706,123709018464416),(1707,1139548159779283125),(1708,72845344589573134576918664),(1709,16712081577),(1710,1157564200911634496),(1711,1540278906014588947),(1712,30830043577577798159613956),(1713,108209708009455643145977862),(1714,127006882062505),(1715,981897982155882520),(1716,8634089656273023344775),(1717,1080990362527146057),(1718,140203907670182),(1719,15237402452140289875993),(1720,76473819410093227157823638),(1721,9445872513899673673902),(1722,905316444572688532),(1723,9335052399378812108854),(1724,1540300898059345942),(1725,1139538264241643693),(1726,8892402627796626940069),(1727,140754468831411),(1728,589330189420618157237992784041),(1729,122060220588185),(1730,1153027620231151769),(1731,8560329705974398263431),(1732,869295345343258793),(1733,119687567288493311217205314),(1734,1139516820879220905),(1735,1400679964231917606),(1736,116010624778388),(1737,12148088980),(1738,12148088985),(1739,13503521126143398363185),(1740,8633932011042128601238),(1741,13490135173),(1742,115461875736709),(1743,1860056472676524126),(1744,1860043276791914518),(1745,15237506058024617959497),(1746,963883583378350217),(1747,8264880003536931782710),(1748,1071984270166999175),(1749,106390158108042179981795401),(1750,1697926886091186270),(1751,38387859393794253418905656),(1752,1157564204535644256),(1753,138004548878532),(1754,132506990731460),(1755,76776124264632270153318424),(1756,9335119953376042066052),(1757,1540282755446136851),(1758,188029843783767),(1759,882804491333533798),(1760,4685981958111276752969),(1761,1035941177416278159),(1764,1697891148137685030),(1765,119988581118654520838250505),(1766,999917327058518166),(1767,123709488234656),(1768,1643872141999194156),(1769,871608923411475771952847912968),(1770,104465886920857),(1772,2535563670948496279326200072478766),(1773,824256599484260375),(1774,1540287703248461831),(1775,96717644530288698027540505),(1776,1720444884026400827),(1778,18610672720312785016853349397329739785),(1780,2292174757820739162940200808988716),(1782,15089828501747556081668)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2540097,get4 s2540097 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2540097 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b2a004c0ab0011 0x2ac4ec4acb8156 0x2dbe0558b6e93b3 0x3a006c0ab0019) (w 0x2ac435400f8156 0x2f4e0558bd290d7 0x308a610c0ab1841 0x2ac6094c238156)) (q (w 0x31560558c549827 0xa223bbc0ab0eed 0x2ac33e42898156 0x2bf60558afc8cfb) (w 0x32321b3c0ab06cd 0x2ac1824c8d8156 0x255e0558956860b 0x269a6b9c0ab1ae5))) (q (q (w 0x2ac6b449a78156 0x303e0558c0e9ad3 0x96a697c0ab1a5d 0x2ac380425b8156) (w 0x29ce0558a728e03 0x36026ccc0ab1b31 0x2ac3824d818156 0x174e05585d28e0b)) (q (w 0x35c2520c0ab1481 0x9042e440ab8156 0x21926b8c5f30bf6 0x1cda453c84d114e) (w 0x2d3c4334dc58216 0x371e004878c969f 0x1bba6ebc12305a5 0x11a45cf4de3865a)))) (q (q (q (w 0x343bd4de788ea 0x1e926f5c009001e 0x1b2636481b1034e 0x371a6f7c30f0675) (w 0xcea6e3c00f001a 0x37c61bc837f0502 0x14da6f9c57d040d 0x37d62be81cb0b52)) (q (w 0x37de4a889a706e9 0xac4414829d134d 0x269a414c313056e 0x6b44e68df1060e) (w 0x19f44e249cd8ce6 0x24007872e8cfb 0x37e64d3837c9be3 0x19f618986730cf9))) (q (q (w 0x1c0638081cb041d 0xdfc1bc8337134d 0x2d0c4d38b609bf7 0x33da5b0cdfb060e) (w 0xd5410e4cf786aa 0xba617481889bf7 0x874150817705e1 0x2ef46b141779482)) (q (w 0xbe046802e9483 0xdce0e7858306e5 0x1fb25dec56d1a99 0x169429b4d4d85fa) (w 0x11240c44d638afa 0x32261aa8c889bfb 0x54c10e80950edd 0x37fe0ba817102aa))))) (q (q (q (q (w 0x1e92700c66f1085 0x1fb2701c1a30356 0xb643e74e058346 0xbcc31f4e0785ba) (w 0x382e0e78bbc9c13 0x2c2632cb5b18c9 0x5d40be830d04ee 0x2c20b7c08d02de)) (q (w 0x7ac224417d8142 0x14e029813e9c1b 0x383e1d18d651161 0x87208bc11713a1) (w 0x37fa4e8c279050a 0x55410e4dff861a 0xc340ba81710122 0x624706866a9c23))) (q (q (w 0x68c1a9866f12fa 0x38363188bb90226 0x11242f184051839 0x384e6b2888a983b) (w 0x385642387bf105d 0x87270bc1cf14b5 0x23e270cc34f0692 0xd3c5154e1b9aca)) (q (w 0x387e18f8d0c9c3b 0x5da710c91d0fa1 0xd041bb82750502 0x1fb4484882c82ef) (w 0x72452d4341905e 0x794052804e9213 0x3c0068010814b 0x13fc2838e238012)))) (q (q (q (w 0x38963378c511842 0xc32713c1a114a5 0x24c05c817504ee 0x54c12d40b988f2) (w 0x38a622683e684b7 0x292715c2a30f19 0xa143044e2d80ce 0x37c2717c5730b96)) (q (w 0xcdc10e4df1801a 0x38c614d8bd0866f 0x2c361868b0d0439 0x38ce5e8861b1319) (w 0x90c0f04e358aee 0x37da71bcc2b020a 0x38e60b88df782aa 0x1cd271dc3750502))) (q (q (w 0xd3c1698123023a 0x2be44ed8a2b03c6 0x375e0f48dd69c7b 0x1cd405f80c10309) (w 0x2da40e48e191bae 0x8720c2c29b14b6 0x1cd40f180c105e2 0x38640558dd705a6)) (q (w 0xa6c52d8b690392 0x38644f640ab9c7a 0x2ae055831d1456 0x2d82060c0510409) (w 0x83a5b4c68b036a 0x73c38f8583134e 0x19c08881429c7f 0x96e085825a9c83)))))) (q (q (q (q (q (w 0x1cd40c28e1d022d 0x43206cc0d901d2 0xdd40a181e303d6 0x3a619f81131baa) (w 0xdfc0c2c28112a1 0x269c59f4d859b0a 0x387618b8307167f 0xcda721c68b1b0a)) (q (w 0x19c1024337867a 0x15f43044e4583ca 0x1e2a723c85f129a 0x1df2724c11d0246) (w 0x38646eb89ed023a 0x2be44ed8a751456 0x196257cc29b0fce 0xcc1f14e4b8b82))) (q (q (w 0x1dfc49483ab0956 0x3752019c7870e52 0x72470c4e4d9c32 0xd3c4f64e4f94b6) (w 0x393e5158e4e9ca3 0x2b52729c9ed1455 0x371a72acd6515d6 0x37fa72bc4ed09ee)) (q (w 0x219a6ffc1e703da 0x6bc7214e599c86 0x396e23785209c87 0x295410e4e5d8d0e) (w 0x6bc72c4a559c32 0x397e2e085f49cb3 0x1554575834f19f1 0x24ac2534cf9931a)))) (q (q (q (w 0x15cc719492b8752 0x15f42d28db29c67 0x1f9c3f18db39272 0x26ce4d98e349cc3) (w 0xf7a71ac0670e65 0x15144774e63881e 0x39962c881d903d6 0x6bc0a34e6785a2)) (q (w 0x22d2734c113028f 0x3372735c123023a 0x29b42fc497b92f6 0x12a419386b09cdb) (w 0x36266c489648d63 0x3622737c1c916b5 0x36941064d898536 0x18a62ba86289ce3))) (q (q (w 0x2a02739c5b91929 0x271c71c4e758396 0x173c2aa43118622 0x11c423e87b2938f) (w 0x8745278b7a9cef 0x162413c820e96f7 0x336666c868e9cf3 0x1eca73dc4f71cb9)) (q (w 0x10c45a4e7d89fe 0x2e960318ba49cff 0x2b9e0ec8ae711e9 0x3a062d2857d0a61) (w 0x87257bc31f15ed 0x2a0410e4e838b62 0x93c5158d3b162e 0x160c540c20b041e))))) (q (q (q (q (w 0x2a2a69dc1cf00fe 0x25b466e4e858752 0x3a1e085876e92db 0x3a2603980670e6d) (w 0x33c2540c1cf1501 0x17046b04cf18b72 0x872745c65900b2 0xac415b829d0392)) (q (w 0x2e961418ba49d1b 0x137422983af1551 0x16f40ed8544875f 0xdcc44f83869d1f) (w 0x1fbc18c884c86e7 0x9bc53e813e913f 0x99c1b14a7d80b6 0x3a4e2ee866a9d23))) (q (q (w 0x187453787b30a0e 0x305660a813e9d2b 0x2d4a53ec19b14f9 0x19c1c64b4d969a) (w 0x15f45408e8100e6 0x1eca74bc1cf10d2 0x3a0274cc4eb09ea 0x141c73e4e9b8a4e)) (q (w 0x1fde3fb8cdc9cfb 0x24bc22189d11ce1 0x7ac5e88e330542 0x39c6033874c9c67) (w 0x4f272fc2671cbd 0x4446e24e9d80aa 0x3a7e2db85589b8b 0x3a860c484490cd5)))) (q (q (q (w 0x160c0e8839b0a6d 0x366670c8d989d47 0xd92743c1111d0d 0xb1a4c7c517131e) (w 0x48c39b4ea583b2 0x5fc0b84ea7823a 0x20840ba417f9c76 0x37466e885a09c77)) (q (w 0x3954754c34f05a9 0x11ec2924eab83d6 0x29043718d8a9d5b 0x29061d18e9e8dc7) (w 0x39340e582830409 0xa3435041cb80f2 0x1a861e6855a8507 0x2a5a6f1c3291bc5))) (q (q (w 0x37e2726c5d906aa 0x361418b830712a2 0x184c7404d85835a 0x16c44ca4df99a02) (w 0xa844e3821c9d3f 0x3abe70c82d50c36 0x18cc237847b14e5 0x34046fc88351b66)) (q (w 0x2d8431881769bf3 0x3ac6088873882ef 0x5ba759c45f07c9 0x3ad603c8e8701c6) (w 0x118c1378e6d1c4d 0x42c08887349cdb 0x210603e88409d6f 0x145275cc30d0c99))))))) (q (q (q (q (q (q (w 0xde2536c5f314da 0x38740c2c37f030a 0x6d40c24e1d836a 0x1ace35984a8830b) (w 0x154c0ec83a31509 0x208c19d4ebb8aaa 0x19942238b6c9047 0x2fc1684ebd8c62)) (q (w 0x28ac74f8b529d7f 0x1faa5a9cb6d06aa 0x16b44a84e9f80fa 0x14ca325c64b06ee) (w 0x14ca6dcc52f1b72 0x195a760c39b03aa 0x11ac30845ed8bda 0x18cc144839514e6))) (q (q (w 0x307c30985310a5e 0x3262587c5a5161e 0x17642aa4c998bb2 0x3a6e0e78e9a9d87) (w 0x39d44d38705040d 0x3b16293871f039e 0x2d0c2e785a50c11 0x7445de4ec7851e)) (q (w 0x94c2f1439b8736 0x6b40898b389d93 0x275419b82cc9673 0x3262765c29b03d6) (w 0x32665a183170676 0xb1a587c57b161d 0x275419b4d8f9b1e 0x24006873293ab)))) (q (q (q (w 0xcdc6674ecd801e 0x2f0414d8ec11af6 0x20dc41e882f0a4e 0x3b3e421855f0aba) (w 0x38ba144cc1f0511 0x1c147614c1f8b5a 0xe545194e2f843a 0x1c142ed85549467)) (q (w 0x18cc31a8b9d043a 0x20c469d87d09d87 0x3b4e13c860a9da3 0x3b562e585cd173d) (w 0x19442d6c5ad0439 0x193430986351802 0x3abc09183cc9daf 0x6a40f88e7b0ab2))) (q (q (w 0x93c3044ed9861a 0x87276ec9c71db7 0x96476d48199032 0x3b7e0c887fc9db7) (w 0x8a66a382290a61 0x37ea770c1d91481 0x300410e4dfb869a 0x3b62771c6130c6a)) (q (w 0x3b6618683210b9e 0x2d2a65cc5671971 0x178c54b4b4b8bb2 0x11a427b851a8bc7) (w 0x102670c8408952f 0x2062741c6351d05 0x206632785b11c32 0x395a772c5af0c91))))) (q (q (q (q (w 0x37aa773c51f15e2 0x3a0c3284ee989fe 0x178a741c30d0c9a 0xb8c19145e39d7a) (w 0x3aa60f88ea89dd7 0x802776c6550bf1 0x37f455142018b76 0x10922ddc3530226)) (q (w 0x16bc1ca84790126 0x38e0718a7a872b 0x108253dc3c70aad 0x93c0864027804e) (w 0x108614d8a58821b 0x207a6fec1131d0d 0x1414610481f8d0e 0x2cce2af8b329d0f))) (q (q (w 0x2dea6dfc63d1b7d 0x39644174b7b94d6 0x38f65e08e3c9cb3 0x802762c56d1d89) (w 0x76c5ab42018b22 0x264630b899096af 0x38da6fbc1a71bed 0x1f405c40018002)) (q (w 0x5de33981768173 0x3b0a719c5731c65 0x7ac6ff4e378c26 0x38e60d38e389bff) (w 0x5fa74ac6171d29 0x69475a417f834e 0x36606c8e3c9d6b 0xc7c0798c930561)))) (q (q (q (w 0x2e960d28ba49c7b 0x96a074c1ad01d1 0x69c18840d781ae 0x96e3458e1c834f) (w 0x3ad2188c3551d29 0xc3440c4e1d8226 0x5be0d2816e9033 0x3a565b68afb1ae5)) (q (w 0x308a6b3c4ff1acd 0x18d42d64c23869a 0xc342d6c64d0ca2 0x18d473a821c9d6b) (w 0x28ba761c8190c26 0x3662777c79b0e7e 0x73c7404d998246 0x66c02d81409de3))) (q (q (w 0x33e60f58cf89de7 0x193a77ac61705a9 0x14fc2554ef78c26 0x10fc2f24ef9858e) (w 0x13c05283f10ab2 0x1c22052c3c103da 0x2b546b28e330886 0x38645928a54887f)) (q (w 0x1c6638c85c68e13 0x18c47268c231049 0x2d2c5154a558cde 0x4ea592c9a112e6) (w 0x28ac4844b4b8322 0x38ce35b86cc9213 0x3bee0cc819f0f8d 0x3a4e28383551d25)))))) (q (q (q (q (q (w 0x4fa77ec4710a41 0x121474f4eff806a 0x9ac13386f09d3f 0x3c0e5158e8c9e03) (w 0x197265accb5106d 0x137c5178dc91dc2 0x3b863bf89471252 0x3b826aac4691aa9)) (q (w 0x186c1674ee1865e 0x3c1e197882e9e0b 0x354e2938d531971 0x2d6a784c3c10711) (w 0x307e3378825183e 0x16dc16a83270cb9 0x3e42ab85590c36 0x251c51784a90746))) (q (q (w 0x1f32785c4df1252 0x7ec45c4f0d85ba 0x169465c866f1ada 0x1f544d9843e83f7) (w 0x22e60898f048fab 0x4ea4d9c1230e71 0x27ac5014f0f9786 0x2e4410e49eb8572)) (q (w 0x184c3264a039456 0x3c4612e8e549723 0x3c4e42f855f10b1 0xb3261fc4eb187d) (w 0x191c50181e30e0e 0xc7414d81cf0a6e 0x1fc46447079c2e 0x157c4614f158fc6)))) (q (q (q (w 0x1a044224f179192 0xf641ee89869e33 0xf5428a43d989be 0x1b5c494875b145e) (w 0x137c1ec81410d9a 0x217638e885c930f 0x217642e81010951 0x3c6e091811d0f19)) (q (w 0x149428f8d151cad 0xa42504d15831a 0x3c7e238851c9e3b 0x229a681c0df1a05) (w 0x4ea453c4d709be 0x32644ac491f923e 0x3c8e2e7860e9e43 0x3c961d08f1d1541))) (q (q (w 0x3b5c5a1836f1e45 0x1a2c24089ab0ae2 0xdec13d89d886df 0x264626f89908ae3) (w 0x25124eccbe10281 0x214a441c6311106 0x28ba5f0cdbf072e 0x17ac32b4f2787ae)) (q (w 0x23407881748bd7 0x149c2b58a0e9e53 0x62421d80b69e57 0xe7429a4f2d8146) (w 0x3dc24d4f2f8b5e 0x18cc2478ab11806 0x946128821c9e63 0x3cce416838310c1))))) (q (q (q (q (w 0x7ac757848113f5 0x26347548aea9e6b 0x19345c886170aaa 0x5e45eb4f3783d6) (w 0x7ac3034bd79356 0x26346018f088c0f 0x3ce630d861d0546 0x18a20b7c0f102dd)) (q (w 0x2cb45754f3b8d0a 0x2e4430b8555131a 0x1d3a79ec1eb0c9a 0x376c1af4f3f9e16) (w 0x316a6edc1911696 0x316e1b2814104c6 0x11344fd8ee31271 0x67c26f8f3f0a2a))) (q (q (w 0x307c0f5885710ca 0xe8c2574c1f909a 0x2e4479b898d01f2 0x259c0cf886509be) (w 0x17c47858a9a895f 0x3cfc26f85150c4a 0x2a6e135821a8be3 0x24a41b2835f10ba)) (q (w 0x17c43c4877f0e26 0x137c79f851508ba 0x25122f8c19f0a72 0x141c27f8dc70b5e) (w 0x17c45c8c8651772 0x215c42f84af05e6 0x307c0f58f0d10b6 0x261c5f044af909a)))) (q (q (q (w 0x3c2c3bf4c1f8c4a 0x215c432819f183e 0x7ac29c85e90cde 0x149c0e88aa0983f) (w 0x48c08e878d1dc7 0xa8473a8e2e9e83 0x1a6c7a08d130c36 0x7ac3118f0d183e)) (q (w 0x12be4168f33095e 0x47439a8c6102dd 0x12bc426416f8246 0xe341c4898c895f) (w 0x3c467888ad4983f 0x27ec77984870f55 0x7ac79a8eaf10a6 0x3b643f749fb8d0e))) (q (q (w 0x27ec07c8bd71696 0x127a4fdc6871dae 0x25040c0841f02d2 0x24bc6bf898d04be) (w 0x3864754861b0c3a 0x7ac0d48321061a 0xa84118821c82d3 0x1d1c0c88ddb18b6)) (q (w 0x3cdc17981690fde 0x33e20b4c7bf03d6 0x6cc3f581690a32 0x3bcc3c487ab0e26) (w 0x323c4298da51a82 0x217c72a8eab0c3a 0x149c3df89fb1e82 0x5a656a8d650886)))))))) (q (q (q (q (q (q (q (w 0x18746a08c8f10a5 0x3e47578eab10be 0x1b5449487870956 0x39d41d181690d9a) (w 0x128c3df85271aca 0x3c8a0b4cf0d03d6 0x1a1c75a8291090e 0x3ccc0b4884c8463)) (q (w 0xd8a0b4c4af105a 0xc9c17a82f90b2e 0x64438982d51bb6 0x97e36b8b4b01f2) (w 0x12be17a82f90ddd 0x14661af8a9b06c9 0x5a6416856d02d1 0x28ba2cbcc9902ed))) (q (q (w 0x2b541d185b70e86 0x215c45388651aca 0x38aa3a1c25b06b2 0xcdc16982cd0096) (w 0x149c6b28e751dc6 0x165c3a1474783d6 0x21fa0b4c82d02d2 0x13e474a45979e42)) (q (w 0x212a3a1c6310ce2 0x1ac052416982d2 0x2792052c5770246 0xda4166494180c6) (w 0xdbc79e8b611e72 0xda62bb81eb0d16 0x2e2a0b4c1690f99 0xeac16481051d16)))) (q (q (q (w 0x34cc35a86d7128e 0x2c6a087890efe 0xdbe16d81030572 0x1eaa4fdc2db1add) (w 0x2d2c77987ef0462 0x1b3467288570ae6 0xcbc1b7885f13f6 0xb6c0818539109a)) (q (w 0x33943a188568463 0x7ec42f4a9b8206 0x2a6c36a87871a82 0xb6c118884d10ca) (w 0xe5c24183f28463 0x1440cd88570f56 0x1b345c5813b19ca 0x214c197857713f6))) (q (q (w 0x2f5e16d8103109a 0xb1c255852715fd 0x15dc366892d1252 0x213443288531536) (w 0xb6c081823117ae 0x14095423182d2 0x395c04c8189000e 0x2843f580b108fa)) (q (w 0x15c418c83171686 0x12a2003c68b051a 0xc9c0038857114e 0x16c0c687ab13f6) (w 0x24a45c5813b00a2 0x128c3c4877f0dae 0xd6416d81030572 0x3062003c1690462))))) (q (q (q (q (w 0x17342e78a731686 0xe74344828f1c8e 0x36fc42f85271d02 0x4ae29c863d1a82) (w 0x4aa539cf2110c9 0x8c40b482db000e 0x2a6e3458ee6800f 0x18542488d2501ed)) (q (w 0xe5c3458c8f0942 0x2f5e06f878c95ff 0x1e7c32b85b71d75 0x215c45384a91476) (w 0x40c293839b15fe 0x15dc118835905b6 0x29cc003816910a6 0x2a92003c82d0462))) (q (q (w 0x40c39e423181be 0x2192552c4df14e7 0x33943668aa50c4e 0x3cec317884d10ae) (w 0x5a408188610aea 0x1fa2003c82d000e 0x15cc77041699a3a 0x1f322bac6530d36)) (q (w 0x341e64007800e 0x181c0258cf88c4f 0x18be2b685271aca 0x189a60cc5650be5) (w 0xe742ab85550886 0x18d4319849f0e0a 0x189e2b685270c2a 0x359264cc1a90c5d)))) (q (q (q (w 0x323c3134cf99b7a 0x3c1c34d1d8c2a 0x34961d0839d001a 0x1a826bfc1f11d69) (w 0x102473d861b0246 0x7c410981a91602 0x7ac78546a18b9e 0x38ae0cf863e9b4b)) (q (w 0x26326d2c5731b49 0xf941c783a31a86 0xe3c6a14e4787ce 0xc41d5860707c6) (w 0x391c22b83f90d5a 0x2943cc46078946 0x39561c284a6814b 0x126c1e086191319))) (q (q (w 0x12824c6c5770f32 0x3a062768e579a4a 0x3a2e02a83ab1249 0x29c0fa8123009d) (w 0x34941c38085078e 0x8c424f80950122 0x2c3430a863302ea 0xe1a027c819061a)) (q (w 0xa8c091849f0742 0x13c5808b370c3a 0x13dc740404f8352 0x17f4327404f809e) (w 0x18644e38555061a 0xc3624d80858c2a 0x2143d681a51bfd 0x15cc436849b18d6)))))) (q (q (q (q (q (w 0x2d260bf8b48810b 0x18ba740c7170721 0x194c02d87ab0366 0x15b4303462f90a6) (w 0x128c26b84e30c5e 0x344427885b019e 0x1ca4429885f01a6 0x1e1c494843319f2)) (q (w 0x214c6a085650efe 0x29632980cf014a 0x1c416885f0fde 0x21344308f0d1096) (w 0x181c6fc882c8c0f 0x18be26b8cf88c0f 0x35043bf89291932 0x194c251898d10a6))) (q (q (w 0x1c067882d10be 0x21844268f0d1096 0x26ac3504df98c0e 0x181c0d48df91d6a) (w 0x325a303c84b0946 0x2052350cd4108ba 0x15dc79f85f102c2 0x1a84429882d03d6)) (q (w 0x67c26f885b10be 0x145422688349357 0x67c26f8da50e9e 0x1c3f789ab105a) (w 0x215c4308f0d1096 0x34b24d5c84d0c0e 0x17c4179864d0c2a 0x1c06781eb0aee)))) (q (q (q (w 0x1a84429884b10b6 0x3c3426f819f10be 0x215c426882d10c2 0x324c16646078c0e) (w 0x181c75a8d7f069e 0x212c00380cf1356 0x20b4052885e8c0f 0x33c4c68c98814b)) (q (w 0x35043bf89290c5e 0x33c251898d10a6 0x2943f7885f0ca6 0x7d409189f88c5f) (w 0x18bc02787990936 0x33c34d80a50fde 0x3c344258653000e 0x13e3038861109a))) (q (q (w 0x113c5e781011d15 0x20546a8830117c2 0x137c31e874f0a2a 0x20b2052c0d3033e) (w 0x1c29c80a51b4a 0x3c34425884f10b6 0x13c2f48db110c2 0xc32052c84d0c0e)) (q (w 0x1c06781eb0ae6 0x13c05287ef105a 0x215a027c84b0c0e 0xd6445380a596d2) (w 0x214c2bb8746861b 0xc345b488570d42 0x11842b68e468c0f 0x255c42987ab0aca))))) (q (q (q (q (w 0x1f42c9436986d2 0x11743d58853051a 0xda442b851514a6 0x4d439e87230e9e) (w 0x194c06786070262 0x292098c30d03d6 0x1c41681310326 0x217c02788611096)) (q (w 0x33c0f58b48814b 0x2943f7882d0632 0x296027884b000e 0x1d1a098c74f1035) (w 0x13c052882d0ae6 0x123c518404f9096 0x40c6bc40a58c66 0x3504623877e826b))) (q (q (w 0x3324429430d8206 0x217c067830d06d3 0x215c68e8d00861b 0x39d43818a3b026a) (w 0x128c2b982c50a4e 0xc34416832f0206 0x33c53b8861109a 0xc3602782b9000e)) (q (w 0x1dfa2c9c68b0e81 0x35041b446079ade 0x181e16d860686d3 0x30642cd86270c91) (w 0x135c32a8521089a 0xc5c30388530946 0x29cc0da85931536 0xda43bf87850ef2)))) (q (q (q (w 0x217c16d80cf0d16 0x12443b6878c86d3 0x149c696839b03b2 0x1894429855d0d66) (w 0x2a943bf45939a82 0xda442b88a70b26 0xd6408180cf10be 0x18cc680436985b6)) (q (w 0x207c0da8e7b1b8e 0x2f822c9c573051e 0x215a095c5390256 0x4ac3bf8aa50b26) (w 0x20b416d83690bd2 0x1c027830d10c2 0x4ae1c28a2e809f 0x33fa186c4910711))) (q (q (w 0xe0c41643698336 0x15c61a185708b27 0x1ff2027c593009d 0x164e3f8880b0f7e) (w 0x2b0a303cb6307c5 0x3ce4689462f8496 0x35c2324c1eb0aee 0x1a8c356876b104e)) (q (w 0x1374250838f0066 0x159422e8b670d42 0x1e143bc87870eae 0x2841aa82608067) (w 0x38442ec81e704ee 0xd434f4261834a 0x2e42359c00b105e 0xcc6a0473d809e))))))) (q (q (q (q (q (q (w 0x48c1cd878c8067 0x214c4168649023a 0x213c06785390066 0x217c00380d301a2) (w 0x19cc4268f0d10ee 0x1d0c42b81930e7a 0xe6e430804f10ca 0x34b2324c5270771)) (q (w 0x15dc3248dc7091e 0x16bc6a1852e8c93 0x214c2bb86490726 0x21340198577905a) (w 0x213c06785391e42 0x64c00380d301a2 0x13c432874310ae 0x21841cd884b05b6))) (q (q (w 0x31a45b3403390be 0x314c6b9439b9a82 0x1926318866f104a 0x260c41682610f55) (w 0x15946a087850ef2 0x217c3a188570c62 0x331c4268f0d0c92 0xcc3f7857710c2)) (q (w 0x219400380cf0c92 0x18a44164007809e 0x1c02788650cda 0xce1728322800f) (w 0x2f1a027c1a51c21 0xc8e6a885150602 0x28ba2bbc0070f99 0x282c32e81d91482)))) (q (q (q (w 0x137c4968929128e 0x9bc3d44629865e 0x1cf634588308c93 0x2ca3a3c0eb1559) (w 0x19c416476d813e 0x36c075878d0296 0x51c2bb81af0aee 0x1d1c3c647998aee)) (q (w 0x15dc3cc810b0222 0xe1c24c474790ae 0x2400787998716 0x2d0a40ac00d0f7f) (w 0x207e1be837f04aa 0xe5c2bd87f51a59 0x123c24c47f58b4a 0x178c0bc89ec904b))) (q (q (w 0x5e61a38b611746 0x354a2f1c07f1409 0x622413c5a50ace 0x28479681810a12) (w 0x87427f8cf68a13 0xc4c18b83071b8e 0x31444ac83471a62 0x213c4b4885e909f)) (q (w 0x21de0e482ae909f 0x271432589510c2e 0x2124325c313051e 0x232a427c84f10ca) (w 0x174a4c6c7c300b6 0x127a18bc3170676 0x24006838b01ee 0x174e2d78d25001e))))) (q (q (q (q (w 0x26ae31883551ae5 0x3492502ca7907c9 0x290649c8db30c66 0x183253bc6150931) (w 0x29e62378e5d088e 0x212254dc4eb1a1d 0x141c67b4aad94ce 0x17a431e89609587)) (q (w 0x16b65a185ac92c3 0x39d44e883810439 0x15f42d286130c6a 0xa3c1c08b429693) (w 0x2d8e1a28d168703 0x1cd25c8c2dd1099 0x29025e3ce191bae 0xe2c24c4b499692))) (q (q (w 0x13ac43587be9833 0x21ae5ca85af007e 0x131c4ad89750065 0x2d8a019c9a1091e) (w 0x256c77544c78bba 0x6e421e8529126e 0x6e627a88110a36 0x176c0f983c70ab5)) (q (w 0x194c31e891c878f 0x16dc3b185428a53 0xcec42c88b10cd2 0x35dc4b488831e42) (w 0xcee4b4865306b2 0x3c842edcd6b1e2d 0x13ac64785290676 0x25a443585d3091e)))) (q (q (q (w 0xaba19dcb95198e 0xc4c4e481cf0c2e 0x26842638b4289d7 0x3de05f80f68a53) (w 0x339a3b1c56d1c5d 0xe2a2e9cd250ba6 0x1854772886b801a 0x174c24c8d030b1a)) (q (w 0x6fc57e45d39a4a 0xa3c18b8bca923b 0x24de5cc8a02862f 0x249649289e71409) (w 0x3ba213ec27d1685 0x314442c8c210a0e 0x213e2f4884e92eb 0x2726109827f003d))) (q (q (w 0x279e3ff81930fb9 0xc8c48c824718b1 0x664083865d1b92 0x2abc3f68c47065e) (w 0x24a4251883f1092 0x1e1c3ab877f128e 0x2d8e2678516940b 0x12446504bcb88aa)) (q (w 0x258a0a2c49b028a 0x5124b1c5e912d2 0x42c1c341459b36 0x366c0a284a10222) (w 0x308a0d1c1a3188f 0x2b0e3188d311586 0x91c21887190765 0x19741618a2f0a82)))))) (q (q (q (q (q (w 0x137c6bc832f020e 0x26fc17c8268820f 0x311a123cbe508ce 0x251c08342c381ce) (w 0x91a218c92d1252 0x1d5c28a8d510602 0x2f6c3c487870e26 0x20b2123c4df128e)) (q (w 0x20c44dc84678626 0x2d411a801e8e33 0x144c1938a34816b 0x2d44156849e846b) (w 0x1d5c40d860c855b 0x18944fa878704c6 0x157476e8ca89037 0x34940cc85d51036))) (q (q (w 0x24dc15687ed072e 0x8c2d2882d151a 0x24e431986150c26 0x258426f89b905e6) (w 0xe5c2a98ca89037 0x1574526852f0746 0x1d4c2db87810c4a 0x137c011851312de)) (q (w 0x206e40d87188f03 0x20ea51ac27f0439 0x64c498481b9036 0x1f8c52987a29263) (w 0x1f1c0cb87a2949b 0x1ec6de83ea96a3 0x314e1d48b5e9847 0x2ee44df8329105d)))) (q (q (q (w 0x210c424826b08b2 0x316611f8833107e 0x14642f78c4f0ded 0x2a344164c9786ca) (w 0x17d264cc1990fda 0x119c41845f58496 0x227e447889e88cf 0x212205ac4890169)) (q (w 0x1226233883112b2 0x308a40ec1f11039 0x2c542084959872e 0x294c00b86b2962b) (w 0x1d5c09f89311b76 0x1e1c35a86d71252 0xae426f87890efe 0x17b450046b38206))) (q (q (w 0x18942548a3b0f3e 0x210c35081030d66 0x203c3d445ed89be 0x3b3c3128a290f0e) (w 0x1fb458a87cb0bda 0x20dc1cb882d151a 0x206c26f88430d42 0x122601184670912)) (q (w 0x19322b8c5711d05 0x32dc1f546b394ee 0x20b44d78b128f3f 0x15c43d4480f831a) (w 0x1f2c0c9819d0fda 0xf1c0064571831a 0x119c40785709403 0x210a233c8310912))))) (q (q (q (q (w 0x11344ac44899036 0x15c63508515106e 0x8c3508b1f106d 0x6ac2d780b4901f) (w 0x27d43248945163e 0x245c22482530bba 0x39341aa883d0cd2 0x2a34515880f09ae)) (q (w 0x119c011881b105a 0x2d6424848905e6 0x24c4256803d148d 0x1dfc36b89290d6e) (w 0x18941358de30f12 0x112608189f50c7e 0x176433282550aa9 0x157448b883d0a4e))) (q (q (w 0x11241a8882e84ab 0x2a3451587ed04aa 0x20cc1798023105a 0x11263e58631107e) (w 0x1e1c4df875716c5 0x18941358c590652 0x8ec12a89f50c7e 0x20b45468a2b0fda)) (q (w 0x137426c8bb9105e 0x18c405a844909ae 0x206c419883f1092 0x122417984670046) (w 0x95658f882c816b 0x8c26f86a1106e 0xc041358de88893 0x1d5c1b28bdb0a2a)))) (q (q (q (w 0x1dfc3c38713128e 0x7c42f845dd8f12 0x18942ae8917107a 0x8ec2f6882f0bba) (w 0x20b45468a2b0fda 0x2d426f84490f96 0x8c40d8833107e 0x326424482f308ce)) (q (w 0x259c42440b588ce 0x21742574449816a 0x397c5468ad10fda 0x17ac41687cb192e) (w 0x354428a857108a6 0x1c4c41f88330d42 0x1dfc4a389290f12 0x389c3d487850ef2))) (q (q (w 0x8c31287870eae 0x37c22eecc9909be 0x280c3198ccb078e 0x17c6293864d14e2) (w 0x3cac1198a33105a 0x20f41cb85270a5e 0x17742ae8917196a 0x119c05a84890892)) (q (w 0x44c51b40b59036 0x2d441d423381da 0x2d0c494881c816b 0x9ac6f1436b86d6) (w 0x26b2224c36506be 0x112417984af04ce 0x137426c84678dee 0x20dc22e86a11796))))))))) (q (q (q (q (q (q (q (q (w 0x20fc41981ab188e 0x12264c187a90332 0x377a2eec6a1106d 0x1cee0cc89f50e76) (w 0x203e7938b7919ad 0x91c1988bb31bbd 0x354428a8be5101e 0x19bc4248aaf0602)) (q (w 0x20fc41984a30bd2 0x24a43c486d70e26 0x1e1c3ab877f128e 0x18bc327481b8332) (w 0x27d46ef82f3095e 0x540b1462f8332 0x1b7436b80d30282 0x1bdc22c89ac802b))) (q (q (w 0x6644fa862f05e6 0x59400a808a82c7 0x11645b1408b85c2 0x3423980b6903b) (w 0x55c397809300c2 0x5c407181750462 0x2c9c397406181ce 0x2792071c1a51742)) (q (w 0x1cbc14a806503de 0xbcc3278f29045e 0x2ad4071826313ea 0x3e408181a5105e) (w 0x113425384a90746 0x1fb43508515106e 0xd6434d86311086 0x67c28580b50c46)))) (q (q (q (w 0x135637a84d4852b 0x32320a2ccbb0289 0xcfc1b582cf0542 0x1eac42c884b06d7) (w 0x116426785108deb 0x1fbc0d188528a23 0x25665ec89068347 0x3bba4b3c27f14a1)) (q (w 0x137c28a8be50852 0x24a44a388029453 0x200e26f8a290e9e 0x1e2438984cb02c5) (w 0x58e31287850ef2 0x2f0414d81d5199d 0x367c41e85771e56 0x1f2c2f6882f067e))) (q (q (w 0x1d5c52987a90ae2 0x18943bf87871252 0x2abc35088371092 0x1a2442184a30ce6) (w 0x15c628580b51062 0xe5c58f8d9b1b71 0x15dc2f68ece9453 0x20f42938a290f96)) (q (w 0x21242b8855d122e 0x19cc55786a1106e 0x20c434488430946 0x20b22b8c50b016a) (w 0x15c42f6c7ed1c7a 0x149c1148c1a8ae3 0x171a114c5a50ace 0x112a528c6570496))))) (q (q (q (q (w 0xe8c02780b704a6 0x4fc25580cf00a2 0x24a43c486d70276 0x128253bc0a30efe) (w 0x11b453b4b1381ce 0x20f42938a2894ef 0x3232514c55d196a 0x20b41898411053a)) (q (w 0x20c43128dc9064e 0x10462b881970f52 0x784208836b105d 0x129c25483ab01f2) (w 0x1bdc3d485c10dca 0x144426581971a0e 0x1de449485710c7a 0x20fc09687d30f0a))) (q (q (w 0x36ac22e877f0866 0x20f431287870eae 0x1a2442188491b82 0x2d44188673155e) (w 0xdae2f684a30a16 0x2d4208c6891085 0x305c66a44338a16 0xdc43f6883d0aee)) (q (w 0x128c3e58aaf0326 0x1d5c394877f1252 0x2d433984330f0e 0x142c1b586250ae2) (w 0x1044418436b9062 0x516073814486e3 0x104628583710169 0x10ce23c846d1be1)))) (q (q (q (w 0x65c3d4807b0f3e 0x5143f64511872e 0x212455788250a22 0x20c441b8673072e) (w 0x63428580b50946 0x11e42368b9e828b 0x24a41b581448a23 0x5162b886250efe)) (q (w 0x202c2f6c3971625 0x64c3e5479f919e 0x3407c8f2c9627 0x123c1a1827b0952) (w 0x2d258ac49f009e 0x10da593c50b1906 0x19458a80f30aee 0x8c41ca8f290e5e))) (q (q (w 0x1fb40ce83190f52 0xe5c494818d0f96 0x2c4c41b8411164e 0x18943bf814506d6) (w 0x15ac2f044118ae2 0x2dc1f6844b04f6 0x1ce405180650776 0x14441ca8f29173e)) (q (w 0xc6405287c50462 0x137c3f4880b033a 0x20dc1cb841109ae 0x2d433986891626) (w 0xdac2b8818d0a16 0xe2a0a2c831028a 0x127c586848f1402 0x3b043f6823101e6)))))) (q (q (q (q (q (w 0x64c51983131af6 0xe5c3e585270aee 0x245c65a8a29107a 0x63428580b50d12) (w 0x15c40a288310aba 0x1a845338842828b 0x20f4119822886d7 0x2814424882f1232)) (q (w 0x1f4c3bf89471252 0x11341b5869b025a 0x142c05a86230a2a 0x1d5c0ae814506b2) (w 0x1222114c6250f0e 0x16dc551882f135e 0x18f4421845d1a0e 0x1d5c3c48713028a))) (q (q (w 0x18943c287790f0e 0x299c318812d0fa6 0x18943c387571796 0x8a426c84dd09ae) (w 0x8a62518229155e 0xdae26c84cb0a25 0x20da208c6cb0be9 0x118c3a642298452)) (q (w 0xfac03d80690f26 0x2264253857b0746 0x11346cd8c8f163e 0x1d5c3bf89290a2a) (w 0x1a64aa83970f0e 0x10de2858e010169 0xd6434d89bb0fe9 0x99c0ed824c8897)))) (q (q (q (w 0xbd42578de30402 0x3774224809b05f2 0x15ac2dd883d105e 0x6ac21986c307e6) (w 0x1ea437b86f300f6 0x4b43e98713107e 0xbe420884ae80f7 0x20744c1807a8137)) (q (w 0x112c318866f086e 0x1a426b84df09ba 0xdac1148397104a 0x51428580b50c46) (w 0x1d5c3bf89290f12 0x18943c287790f0e 0x21244cd834080f7 0x13c2b389668453))) (q (q (w 0x202c3e288f901ce 0x1ec114424d8b4a 0x18940a2877f128e 0x128c21b8aaf086e) (w 0x20f2208c5dd0683 0xea4073804f1912 0x10541ef87ed0f52 0x164468344338c62)) (q (w 0x117428b843309aa 0x20dc09687d30c7a 0x104426b84dd09b2 0x17a434d86311306) (w 0x142c05a86230682 0x1d5c394814506b2 0x18943c287790f0e 0x17b4402434180f6))))) (q (q (q (q (w 0x1e9465180108823 0xe5c6cd84a101ce 0x10444c1843392aa 0x137c3cf86310cde) (w 0x1ec1a083d300d2 0x1de40a2850b016a 0x1f2a034c6250f0a 0x2d431288431036)) (q (w 0x1ee0a280690a16 0x4fc2568037179d 0xb8400a8ded1696 0x9ac25789bf1c56) (w 0x2dd437b862f04ce 0x1c4c31e883f0f96 0x1e143bc87890dae 0x24a472a881d06d6))) (q (q (w 0x145422985130efe 0xb8631287870eae 0x2a8c2578449105d 0x341c0b185b704ce) (w 0x1e24389863d0a2e 0x1bdc31887850ef2 0x1d5c40e8833107e 0x38aa1a0c6250f0e)) (q (w 0x9ac25789bf0116 0x1bdc3c486dd04ce 0x1d5c40e86ed0d82 0x377a045c6250f0e) (w 0x143404589f50136 0x20fc3e586f70682 0x1e24389863d1066 0x1d5c3188983103a)))) (q (q (q (w 0x18943c287790f0e 0x18c417084dd09ae 0xdac03d85e90d36 0xd6428580b50c46) (w 0x18943c38757028a 0x7d42ac407b80d2 0x2464397883d0ace 0xb5204dc8370b1a)) (q (w 0xfb430d8527021a 0xe5c2bd852f0c16 0x3e41d18ab50136 0x12a425383270b6e) (w 0x1d244178b73189e 0x16944248803026a 0x1f2c42187ed0cde 0x142c05a863d107e))) (q (q (w 0x11344948e55128e 0x2e2430a864e8137 0x1a404d410d863e 0x144c3bf8d5100f6) (w 0x18943c387570a2a 0x1f2c14a87a88137 0x1a43bf8929028a 0x26c23185e900f6)) (q (w 0x18943c387570a2a 0x6241a9882e8137 0x28c53b80f90206 0x29431283951be2) (w 0x2c3214ac1a509ae 0x20f404880cf1912 0x12941d480b10276 0x1442fd83df04c6))))))) (q (q (q (q (q (q (w 0x27c6e98417082a 0xe6c22e872f09aa 0xa5441b8d030b1a 0x210c4c187a9034a) (w 0x2abc3f686310cde 0x18f4419883f0f96 0x51428580b50946 0x1d5c39487890dae)) (q (w 0x18943c287790f0e 0x137426b807b00d2 0x3242034c09b09b2 0x9fc030831f104e) (w 0x20dc312877f1252 0x13c050818d188e 0x1ea40cc87ed01ce 0x1ee0a280690342))) (q (q (w 0x2adc24f806d1641 0x13fc0f9824f1a4a 0x149c6448ad91d26 0x2d7c1d183a9107a) (w 0x28403d869b0c62 0x13c41b82130432 0x1fb43d480e7188e 0xd6428580b50c46)) (q (w 0x6840cc818d0c4a 0x2e7a036c14500d2 0x9343e2847f08e6 0x67c03687ca80f7) (w 0x14ba036c14500d2 0xe3c05b8d430c06 0x9fc1f283df00a2 0x1ec02783a90142)))) (q (q (q (w 0x202c3e280a501ce 0x135c33785a50f3e 0x3e466e409b89be 0xd546448189107a) (w 0x18c43d4804f0142 0x1dfc49487ed01ce 0x143c04d869b09ae 0x6340cc81a100da)) (q (w 0x18943c3872900d2 0x2d4311814506b2 0x10cc41b406d8a16 0x5140d0819900da) (w 0x1a40cf87cb00d2 0x28244174069828a 0xaa45158b010b9e 0x149c65c82f31aa6))) (q (q (w 0x35f410e406d8b4a 0x28c23985cd1392 0x193c31a86331a4a 0xe7465c81ab00da) (w 0x1b62d285270a5e 0x18a44178dfd0811 0x149c3a7882d1af6 0x117c03687a88137)) (q (w 0x14bc1d0809b0a2a 0x15741e98ca90a4e 0x19bc42485a500d2 0x1fb40cc850b016a) (w 0x26bc3fa406d828a 0x8a2036c06d106e 0x14541ea84a71432 0x351c18f806083e7))))) (q (q (q (q (w 0x13c10980a104fe 0x26c0f981a10f52 0x51442488371c0a 0x57428580b50cde) (w 0x32a4293852f0742 0x169403680e71992 0x28a2030c0690aba 0x1860348061122e)) (q (w 0x1e0426584cf179d 0x34c293893f0202 0xf4c4c383d91952 0x67c401883f1066) (w 0x32f470c8f0480db 0x149c41e8a25105e 0x30a429781d503a6 0x20b40368837072e))) (q (q (w 0x18f43e587ed1092 0x184034855d028a 0x169428580b50cde 0x32a4086857680db) (w 0x3cc19081d68137 0x184c6a1864f01e2 0x26c1cb8c290a5e 0x1a42ae85a500da)) (q (w 0xaac696406d80c2 0x123c435409b8c3e 0x3b0404d8491021b 0x3cac2bb8a330772) (w 0x1a6c41e86310a4e 0x1840368917196a 0xd6428580b50c46 0x186034855d028a)))) (q (q (q (w 0x432036c66f155d 0xd3414e82f102b2 0x7540e9821d0136 0x15dc5158a330772) (w 0x3cac3188c890a4e 0x32d434d8a29107a 0x18426b806d122e 0x5141ac80690aba)) (q (w 0x142c05a86230946 0x1a2442740618046 0x3654350885e80d3 0x132c5ba406d80c2) (w 0x3ac204dc5150a26 0x44400840b581d6 0x14245a18374821b 0xcfc0a2c28d00f2))) (q (q (w 0x2f340cb87c10226 0xd64285863d100a 0x3ac6fe4159831a 0x21b403f8d750296) (w 0x203470841d7831a 0x1fcc3d781f381ce 0x248a114ce031336 0x21343d78eb701da)) (q (w 0x26ec4f58922849b 0x9fe43f87c510ca 0x26640a680eb0e69 0x2214433807f1aea) (w 0x1fc4161886c852b 0x1fe407389228557 0xaac0898cfb0f6a 0x3c0a155c1990342)))))) (q (q (q (q (q (w 0x1fac170c85f137a 0xbc63e080790356 0xc863da81f30ff1 0x1124257832d1d21) (w 0x4440a443418dee 0x217c4de8d9b1056 0xd360968f151192 0x39c0db8cbb0285)) (q (w 0x32ec0a44143900a 0x44c49143b980fe 0xee443687b507b3 0x1fc41ec87a48773) (w 0x102670e892287b3 0xb0e44282c30fe5 0x2134208c689143d 0x11342be85a51d2e))) (q (q (w 0x1b43c387570a2a 0x179a036c62500c2 0x1e455d87eb0146 0x15d4219c60b0356) (w 0x20d43d588650522 0x15f42d28e9714ce 0x574312850b0c46 0x117c03682f106b2)) (q (w 0x18428a86a1089a 0x1b631287870eae 0x18421bc6891b09 0x18474b884d0897) (w 0x144603681990913 0x1c0410681e71685 0x370442c856d0ae3 0x2734146807910ca)))) (q (q (q (w 0x1846ca885f0f56 0x1446288806d032e 0xe8452c861d1b39 0x65c288884d049a) (w 0x1b6030806d0332 0x8a425d8c9d00f5 0x112c53389590e92 0x4b43e980610c7a)) (q (w 0x1dfc6a8806d128e 0x145422f844f089a 0x18943c387570a26 0x20140f987c080f7) (w 0x113422f8e0300f6 0x1d5c03085150d42 0x1ee03686250f0e 0x5fc11885950f19))) (q (q (w 0x343442687ef1c82 0x1ec0c689a5113e 0x23ca0bfc06100da 0x217a0f9cb5f0752) (w 0x2a02114c8051c3e 0x1fbc3ff80790ada 0x3b84432424d8f4a 0x1eac45882610ada)) (q (w 0x2d7c1d4824d1c3e 0x1ec0bf81a1134a 0xf4c312806100da 0x212c21f885880db) (w 0x24a4251891900f7 0x3a5c1e986250efe 0x23ca0bfc06d00c2 0x1a8443c891919f2))))) (q (q (q (q (w 0x1446312877f1252 0x22446c2836702b1 0x1bd20acc18d10f2 0x9fc6c281131b82) (w 0x1846ca89cd1096 0x219c668884c84ff 0x6640cb815904fe 0x128c0ae817f0a22)) (q (w 0x1b4312877f00c2 0x9fe20487ba82b3 0x117c3e080790285 0x7ca0a1c5150d42) (w 0x24a4030887919f2 0x5fc03686250efe 0x370467c87fe83e7 0x1fc43f983671016))) (q (q (w 0x15d670988668a23 0x1eb22c6ce1b10fd 0x37fc2ac45958812 0x16dc07488730ada) (w 0x331c18c858d0cae 0x2d7c1d183a90aea 0x251c0f9851101ce 0x5640bf8143031a)) (q (w 0x24a43c3875700da 0x3a603086250efe 0x3ac06d81e90021 0x1fc43d283d90396) (w 0x9dc12e85088397 0x1e40278e1d0ab2 0x1eb42b68dff04c2 0x9fa0f9c0e710e6)))) (q (q (q (w 0xe8c1d481f31aca 0x6840e580e716be 0x5fc0a1818d01d2 0x142c251806d02b2) (w 0x1d5c3bf892900c2 0x2c22036c6250f0e 0x16942088885072e 0x160c1f940e98afa)) (q (w 0x5666ca88528287 0x50a0bfc06100da 0x5fc0a1c39700fe 0x1e1c3ab8515089a) (w 0x233a0bfc0610c4a 0x7ce2f48a67020e 0x25546cd8ca30f19 0x2eaa13fc8530f56))) (q (q (w 0x9fa284c375064e 0x1840bf81971b2a 0x7cc074427f80da 0xc820f9c0610286) (w 0x7cc67187b5036e 0x145422681430ff2 0x299c3cf41b780c2 0x17a422582c3020e)) (q (w 0x1b413f81b7031a 0x24a44a387870eae 0x18943c486b50efe 0x366c0868952820f) (w 0x4363fc895500fe 0x8c46fb80950e65 0x3324720817502e2 0x25608680e70632)))))))) (q (q (q (q (q (q (w 0x11e4412846d1c45 0x1fe43d283970286 0x4440f28940821b 0x10e404680d70806) (w 0x9dc55b80b10876 0x1ed403c804f0142 0x4340738cc90642 0x41c04a82c30342)) (q (w 0x142c13f81b7031a 0x24a43c486b500c2 0x1e1c3ab877f128e 0x1e4a027c06d0c4a) (w 0x71c07580db028a 0x128c1dc833f0226 0x65c0eb829506ce 0xa5404a818d0a16))) (q (q (w 0x5fc0c682ab031a 0x1dfc494806d009e 0x217a027c0610c4a 0x1eaa036cd95086e) (w 0x213204ace3d0812 0x35e2f48e9700da 0x273422e8cb310c9 0x41e0308d9500da)) (q (w 0x327c4458763112d 0x86428a874f193a 0x3c0c22e8b1d0426 0x213444881cf01da) (w 0x18416c80d7020e 0x10f45204107809e 0x1a2414784110c12 0x5c62d2857d028b)))) (q (q (q (w 0x212c3a78e0f1311 0x365442f845d0a2a 0x122408383d300c2 0x217c4de8d1e82ff) (w 0x383c45641b790f2 0x1eac148843283af 0x1d3c28a844d08be 0x1ec21f8a67193a)) (q (w 0x15f42d28e97115a 0x155a03dc3d30946 0x2c74439856d03ce 0x73c0768f03145a) (w 0x246425383a303ae 0x117428a874f1252 0x41c0bf807b036e 0x1ee1e9804f00c2))) (q (q (w 0x15c2036c06d1121 0x41e2b68079051a 0x269444f8e390fdd 0x39d408387ab032e) (w 0x370442c85270ada 0x1b442689cd10ca 0xb64036cd9501ae 0x1b403040d780c2)) (q (w 0x2540e5406d80f6 0x1b40cc81a1134a 0x13c030807b01ae 0x11341d1898a809f) (w 0x1fc2c1814307de 0x13c0308159072e 0x1ee68f886c80db 0x3b407581110f19))))) (q (q (q (q (w 0x1fc6ba814b029a 0x13c036818d02b2 0x2734432404f80c2 0x1644454406d9b2a) (w 0x12bc22440958b1e 0x119a0bfc6f701af 0xe420e5c45d1796 0x75e1f283df0032)) (q (w 0x21920f9cc690c49 0x38b213fce9714ce 0xe841c383cb1d6e 0x3c0c4f78c891d26) (w 0x73c07688690c62 0x285a14ac84d112e 0x322447989ef0752 0x217c4de82e1039e))) (q (q (w 0x98445842ab8c62 0xea41268e1f0f56 0x269426a841507be 0x4b43e9863d0396) (w 0x2e9c28b863107a6 0x1de439482ab1306 0x9fc3c387570f0a 0xb6431287890e26)) (q (w 0x137c1e9806d052a 0x137426c84a309ae 0xaae3188061009e 0x113422e845f05e1) (w 0x202c30b81ca8587 0x243c0e78af70566 0xaac48388651376 0x1c4c3ab87790586)))) (q (q (q (w 0x18943c487870f0a 0x1b413f829505b2 0x4b43e980610946 0x136426e84df09ae) (w 0x362a0e5c3d3009e 0x105413fc1d70e2a 0x2d3c6bb42ab87be 0x94c722876e8587)) (q (w 0xd544f7866b0742 0x26d40e788691e06 0x3072170c6311096 0x27b40f58ab10542) (w 0x2a8c6ea88b9059e 0x299c17083530226 0x13c26b80610c62 0x347a178c1cb05c3))) (q (q (w 0xbc443f88651376 0x13c26f80610396 0x1aec6af86a28397 0xf7c1f2801900ba) (w 0x663e983a91bba 0x387c3d5826110b1 0x24a43948019049a 0x2694312877f0f0e)) (q (w 0xa540cc81a105b2 0x4b403084a300da 0x143c1e984df09ae 0x202a00cc04f0396) (w 0x219444b8e3d0332 0x137c030801900da 0x219200cc1cb009e 0xf6471e85951c1a)))))) (q (q (q (q (q (w 0xb0c0cc81a1134a 0x1840e5801900da 0x13c26f84d7025a 0x17630c8a328033) (w 0x5640368ed11099 0x13c26f812d00c2 0x3084429406d8032 0xfc41d185428397)) (q (w 0xc9c33485b70bfe 0x2ff44a282f306be 0x72c03f85890cde 0x18c43378d0f12ea) (w 0x8ec40e817e8397 0x26c471e8f030ff2 0x1f4c46288c910a6 0x6ac6ba417f825a))) (q (q (w 0x6ae42d87bd01da 0x35d2126c81d0681 0x6ac12689a51c06 0x72c0bf834d1306) (w 0x135c09687d300c2 0x6402784d909ba 0x1d743c487130c62 0x1de43c387570efe)) (q (w 0x1b416c86250f0a 0x214c71e87f882ff 0x6340cc89a51aea 0x64030806d02fe) (w 0x53405a8d7480db 0x2d603f81ad12a6 0x1ce448781cd1cf1 0x1d5c0858111049a)))) (q (q (q (w 0x1e1c78181490e26 0x21944dd86250f12 0x17b4405819905b2 0x233c03f80b5112e) (w 0x1f4c030806d120e 0x136426e84df025a 0xb84036c019009e 0x44c4dd8148816b)) (q (w 0x2d4467887f00fe 0x13c26f801900da 0xea4699401980c2 0x1b60818cdc809f) (w 0x2d62f9841709a9 0x42e28a83d70959 0x536446882910b5 0x5fe5e58d8b0215))) (q (q (w 0x12b421484cb179d 0x6ae28a85131aa2 0x6ac6c5845b16c5 0x1a8c35d817f00be) (w 0x17e00b80d10d4a 0x222c3f982610f5d 0x2cf402d88a71052 0x20a466387ee82ff)) (q (w 0x22144f8884c8357 0xc6dd817f0356 0xd40a6805f113e 0x4ec09f80cf002e) (w 0x40c15c800b0c7a 0xdec14687a4829b 0x5fe1a38673198e 0x3cc5c489350941))))) (q (q (q (q (w 0x5fc3f9884d0357 0x6340c9819d113e 0x1b5c4948757029a 0x1e243bf87870d6a) (w 0x18f471082db0c4a 0x536329801900c2 0x1f720bfcc530c49 0x1a840bf87e314aa)) (q (w 0x30845618d6682ff 0x9320d6c66f18a2 0x72e15c800b06d6 0x736079831f13e1) (w 0x1f8c22981cb0f8e 0x14540bf87d7035a 0x1d5c3c4871300c2 0x381c31287df0f0e))) (q (q (w 0x643e682b9029a 0x6b618f81aa82ff 0x1f8c0e582618f8e 0x5fc26b84dd1842) (w 0x1c4c03087df0f9a 0x18943c387570f12 0x6415c814d1c0e 0x58405689f482ff)) (q (w 0x144c08580030d3e 0xae40058dbb0a2a 0x1e1c3ab877f1252 0x23ea056c0170c4a) (w 0x24a431e805f14ce 0x4fc3c387570efe 0x42e31287890dae 0x38920b0ceb90fdd)))) (q (q (q (w 0x19bc67b8161151a 0x6b440241618c62 0x2c085816110be 0x1ad401a80ad09ae) (w 0x1e2436b8ce5027e 0x381c0bf81030c4a 0x1840a680190572 0x1a7c22e8ba68217)) (q (w 0x1dfc49480d100be 0x1e143bc87870eae 0x2e46e34161802e 0x1eac05281a514ee) (w 0x12ac2bb87ef1162 0x145a05cc77f1252 0x1de43c38757016a 0x117435f40b58f0a))) (q (q (w 0x6b44008b35016a 0xc5c283270172 0x1364085898302c2 0x5c05684d709ba) (w 0x339409f80cf006a 0x18431e817f0206 0x1b5c35a86310016 0x18943c287790f12)) (w 0x6415c814d1c0e 0x15b 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,93702598165064096762224659),(1,2435096330065307287556),(3,9335092931777203462169),(4,119860593524869),(5,1491011),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(10,1072074209974613004888471445509),(12,9334741618567454400599),(15,515044718053547161499015979150),(17,1376313),(18,9445872500153832145056),(19,108313439338637),(23,59243416400319521383055493),(25,77078356066364232488550553),(26,93694961005834403882016775),(31,1139534415682609305),(39,13909308950172276285465),(41,84626873552489231146950663),(46,1139538263235207369),(47,263428912066613093731344793683862021758181113994485766),(48,1139503072822435927),(52,139104395731070),(54,12618036865012607672345),(56,936859236700397701),(61,7379512873935039954998),(66,263421149277746613359815464933565323725637649141514265),(67,1482899),(68,19647332235249631732432918),(69,6076927247166896064733817175399271899286398657560926543355920),(74,1657456611449176144),(77,8276094662233603991441753449431069),(82,139103120875677),(85,76471642464607848721727552),(86,631425889058215059024964411424),(90,34438015129637617792208265999128396709762800287772),(94,2435096331165020241924),(96,792726454291169289),(100,118211594543254),(101,1153061707239088283),(102,122060489285782),(107,67132504438017907927222610865932206109),(108,5131999333136506991178339893583936),(113,62871559003804252255699089),(116,76473450358110464797900864),(119,4612122917624860639254),(123,6641530511650326749316),(130,11437373172956122243091),(131,9335092938925170434193),(132,25994340335139282386731012),(134,6235702142573169836048),(139,855784545856987271),(149,1540300898059345987),(152,1855597951952076832),(153,58492684702407144246499531251719020567),(154,12618144956902162227225),(155,96716463925156082222342169),(161,114362699554969),(162,9335137998565172322473),(163,123705327009940),(166,631425889058215059024964485175),(172,109962505429064),(177,1551072570619724148947853068304688286374415284220255772697),(180,945862962411823154380201713688),(183,626455695070013446935861665856),(184,139104395731113),(185,846779545021554828),(187,9408978994413086105769),(188,633902378470248625022631862441),(190,6494042131851214160008),(193,8302034716959037333646),(194,1153045212618522793),(209,810732055498915868),(211,869294245227503764),(213,103366241099933),(219,1080956829570039862),(220,633902377437082317216204292249),(225,19596091396),(226,2576128490155799620174094440783916),(227,106115154387079),(230,1139521218791415965),(235,99143871166977702927867974),(239,1324087980348203014),(240,1324114368627269638),(249,194071923327032),(253,1148557009375518889),(254,118211594215559),(255,1035941177416278183),(256,279808000370424893023302664236),(264,37480611392548597035008028),(267,12101951378661038481481),(269,14905541226988472623148),(270,12483674284),(275,126034501461787381667758092),(276,9335133458126267613212),(280,103364831715475),(281,12282405017),(282,7047228246642347704352),(290,1396146674501804047),(291,2531964750004410786553874493725854805517074325839414534169),(292,13758963860),(294,32156604294336873187008631993215293213108999553053),(296,105015844151468),(298,13490258073),(301,139103321989289),(303,4828661262196525230219089517556902049286922260),(304,9334867745748520501272),(308,96716463916146683206115345),(318,1139543209829441713),(319,446468079780826202061856857903898064109634),(321,7121289989798489227409),(324,9445872508949119860913),(332,108203546837467972772749385),(341,446468079780826202062078250360178993578050),(342,77380587570802538149552309),(357,170982581846078),(372,67103426489689768914469006),(374,123709488251015),(375,1761481),(384,12987079838376621506589),(386,140750441652369),(390,116011832492164),(392,77078171504325911844724856),(394,106115557081245),(395,77380661434357068881911977),(401,65803925514002631188525785215066701853),(411,106115691372716),(413,5192928284428276713674549576540247),(416,3568273057008844520987282489614879135558271005),(421,9445881522747389902902),(424,9445881522745175892149),(427,628940642424331266672850813070),(432,96718234826099057001496593),(435,1148557006153900192),(436,84627500890423567606530065),(437,12986944727088997072925),(439,21103948884452861031427615557324840980),(440,1157564203730337856),(441,7416406362082459566212),(448,5192923329041194570882719927476393),(449,16711999657),(451,108311694327940),(452,109411205955716),(453,116008275722372),(454,124804368744580),(456,178125984538628),(458,1139523419156750481),(460,114362699792517),(461,299615645240548861401681559577),(471,34155954870289456265691158),(473,12027736546106405347334),(474,12027736550504854511622),(475,1148536116574019785),(483,1040455772629491847),(486,963883583378350214),(487,1035941177416278150),(488,1035945575865442438),(508,15053020595190753755202),(510,112709740839044),(512,12987070831177568067609),(513,113809252466820),(515,120406322233476),(520,76473450484245892672528553),(526,4868332964281059952614886513688712),(528,100617462030469),(536,8376949636931620381092710065831991),(538,13577312602189103489072),(539,1139543209829277849),(549,76473450290547672147042391),(552,9150490364358582894712),(562,1035949974515990728),(586,122060220588179),(599,14905446628856040898589),(608,96718751587136349269319728),(609,123709488177287),(611,9445881507353221144751),(617,262472305979671133941301526556),(618,307041169708493860410606764060),(627,311992929939422362203222278210),(629,1153060605781254313),(644,124828712165196411882692702),(652,8194885799887981708993058270806048),(657,9445818456958974943392),(660,9445881522747592007873),(661,136901345820820),(695,140754200436967),(699,1139537711398584407),(700,1400689310483095607),(706,140754200436937),(709,9187528000683587739782),(713,9334755132114578358300),(715,9335092938926042628150),(716,1612345848116011055),(720,1639371844329504812),(721,1639378441399271468),(726,1153060609002578094),(729,1017926228882333860),(730,1135039063399170220),(737,1720444883556900943),(739,13503521126143398363182),(740,13503584176538181550126),(745,9445872496305608491160),(747,2695489),(749,1080990367828877417),(751,1144046262788341966),(753,8892235973167320187033),(754,1144046262788145326),(755,1144045712428351662),(757,14093884491596496093265),(758,13490167961),(760,633901773195519925787689320616),(763,15680241429891399680048),(770,4686017987458051326008),(771,99139665507500474692583432),(787,626473528496942879416446689428),(788,8377209640306520294174322013438007),(797,1017933926738911410),(799,36573843258877928788131872),(804,756683909819277361),(805,9445872508949119803561),(828,17114800321),(830,9408979020801700700329),(839,1540278906014588953),(840,1720444884026400823),(847,21763099804354644795244548),(848,36574175444404036694376480),(849,1769950938648330244),(850,1787965337157812228),(851,1153027620096827559),(852,1751958533056086060),(853,1823994134176776196),(854,1842008532686258180),(855,99516138307731),(856,860257354125074454),(857,140754468503740),(858,3547447),(859,1860017436120891414),(860,1008926177124515936),(862,8191322758105713942663),(866,3547409),(867,3252501),(868,88514981232656),(872,3449113),(874,3514649),(875,3547417),(876,3350811),(877,3416349),(878,3547421),(881,3991977687542609293825567331096167787627200535),(883,3350823),(884,1769972931565568044),(885,128452426897000134244352014),(886,14352044320389790793794),(887,1819512527466643500),(888,1842030525603495980),(889,14499618272979467206722),(891,14942340130748496445506),(894,1720444884026662999),(895,12987070831176628568093),(896,70124818827634442331431048),(898,1040433780048076967),(899,9335097444175004999849),(900,67102135271650004267352209),(905,3547457),(908,1153060609002373184),(909,3318085),(910,3318087),(911,106115422920873),(914,314470925933311835585707712529),(915,14430052500),(916,3514697),(918,80273342496875),(919,92368775725188),(920,14610298737421724516418),(921,900800198816596040),(922,864771401797632064),(923,1134987379439861884),(924,1143994578694602878),(925,4505186112636793542945753523813430089010618393),(926,1157564207556001856),(927,3449175),(928,140754468438164),(929,140204712976609),(930,96717644530288698296041501),(931,1139537711398125655),(932,2515281262251981717995589676318748),(933,227059285286982),(934,1080944183911415920),(939,3514721),(940,981902380337037398),(942,3383655),(943,3449191),(944,3481959),(950,7674566190327542120583),(951,819735405523927094),(955,140750441848977),(956,3481969),(957,1035908187637710950),(958,684627416702812184),(961,8855337958878606925848),(965,1008886589873487968),(966,98965845491844),(968,3416445),(971,14130714927699797540944),(972,9798992004),(979,4685909891719199383574),(984,8191322758109002350724),(985,1117012568181407864),(991,119860593524870),(996,4685909891719199383577),(1001,548888),(1002,596756922297729810627153830020),(1008,77379738772830983683883036),(1013,7674633757517434462344),(1018,139104395796628),(1019,31133049917342388127719446),(1025,572010484829118496),(1031,140704701137437445007295553945217463482213027410115019157245501465),(1032,140752589545632),(1033,130857387614409),(1034,14631420108),(1035,1724912745901907990),(1036,1139548156960555165),(1038,12987016787980898795549),(1039,9445872482559699771552),(1040,138554573168781),(1041,140204712665279),(1042,1794244),(1056,38552277361872608571644550916405985425),(1064,9445818464106941522125),(1070,1002834798742294250698641571865),(1076,99517144965267),(1077,8043730788922128744580),(1083,846776247694762153),(1089,140754603188397),(1095,1139514621720789020),(1101,99516809379987),(1103,139100905013276),(1105,1148518522240204950),(1109,92369245610118),(1110,819754096348635193),(1111,8560329682331811217544),(1114,1116972980930379896),(1118,1080990366486749295),(1123,77380587507742243063070774),(1131,1148557008301367453),(1138,7010605009111415439502),(1144,767556375848779145243385061398),(1150,815243902604951686),(1152,810717210481524790),(1154,9335065921172810563638),(1156,9334876759546322591913),(1163,1080956277666685031),(1164,1540287703718486089),(1165,8855473083358559150134),(1166,9335137992515241042073),(1167,13023653535211940134932),(1168,104465887043734),(1169,761192459732680849),(1170,2854801666128818108454418522506434891116363784),(1171,14094344325),(1172,3383639),(1173,31435871762645741338132488),(1174,3383607),(1175,1071984270166614182),(1176,693275741660924309344107044884),(1177,1720444884228038718),(1178,950367835888459945),(1179,1153060609002479790),(1180,140754468946161),(1181,140754468872411),(1182,69521425950599287018160262),(1184,7305671852795540676743),(1185,140754468831380),(1187,3383679),(1188,1013428127551529110),(1189,115462211281029),(1190,130304208502896),(1191,1134995625105686592),(1192,12953575596),(1193,106113140965512),(1194,13490135187),(1195,1139534413736370321),(1196,210023767433310),(1197,14094344345),(1198,1116981226327769152),(1199,1157494381789249600),(1200,1153060609002373246),(1201,9445881522748665536576),(1202,106115557138606),(1204,140204712665269),(1205,8560329705973257527431),(1206,1589827299149684758),(1207,4685968444013859799072),(1208,38387564200849228897583136),(1209,1148557008301367469),(1211,1855536379099480096),(1212,515041091276020755919761637440),(1213,1616848896913907734),(1214,140200014823574),(1215,140200014921878),(1216,138003609215111),(1217,61149619874742447844358451759849865233),(1218,1062973770363863209),(1222,9150485859658302169097),(1223,240188175866986728559863005216),(1224,115461676862963292083855447),(1225,14094541001),(1226,1153061709319864508),(1227,140200014946454),(1228,905324141154082951),(1229,1720444882952658999),(1230,11437526296993122934822),(1231,3137857),(1232,140204712927420),(1233,7932991765037983121540),(1234,10268876828),(1235,106115355779241),(1236,127008694263955),(1237,140754603188415),(1238,911200342696349283335164002352),(1239,11275542677),(1241,9371770231199187894398),(1243,16711753897),(1244,140754468872380),(1245,139648245604478),(1246,131951664210032),(1247,262470492037476332793191841836),(1248,968374537145360519),(1249,12617949331),(1250,9445818439365111021737),(1251,8892375605650314879142),(1253,8191223667918996947086),(1255,1761428),(1256,132503634845865),(1257,76171182140357687318487176),(1258,9334921801040758481065),(1259,1153060609606459549),(1260,36573843218329037118275592),(1261,103366375415956),(1262,105015844151461),(1263,1153060609002578077),(1264,118211594494087),(1265,13154623635),(1266,7305658333200229924999),(1267,8486204919017993150497),(1268,140203907670214),(1270,855784546259771542),(1272,905326891342569620),(1273,139104395993276),(1274,36573843258876829008003104),(1275,9335137974922719338656),(1276,116010759012502),(1277,15237555588271918473241),(1278,314470925933212750347128668192),(1279,3579091739247999451158),(1281,1153060604975890604),(1283,1040445326731427912),(1285,11437553318590484504614),(1286,38387564200849228897525792),(1287,127558517072036),(1288,16711483464),(1289,13540387581146570522690),(1290,2271904730338006202848682145497134),(1293,4685981958111276752966),(1294,3449161),(1296,257520848017045989606123896840),(1297,1153061709319880926),(1298,38387195238940657437827097),(1299,9298240004618700030148),(1301,139100905971886),(1302,100617461989524),(1303,1540300898059345990),(1304,1126021967331868829),(1306,1085469776657350801),(1307,100617461874836),(1308,1126024165750956215),(1309,3514711),(1310,2810167),(1311,9334903781686459678748),(1312,1153060609002684585),(1313,13023694084103609974816),(1314,240188780772618394743259725856),(1315,14942159953224739758086),(1316,12987016787981905764384),(1317,9445818464106941382829),(1318,871582328814543361366133309464),(1319,140204578291884),(1320,945896811412502722554310017087),(1321,12987016787982039646225),(1322,1148557009375518901),(1323,10330856755609555116052),(1324,99517749076101),(1325,103366375415972),(1326,11437553318590417256473),(1327,7121298999746523037841),(1328,103366375415981),(1329,257520848017045989605989679112),(1330,1080956276055875657),(1331,17114833137),(1332,76169411045732989051043988),(1333,103915996954781),(1334,279807698323500492044639010848),(1335,140202431103133),(1336,1153060605445709972),(1337,1860038328989442073),(1338,99517749108884),(1340,633901773564598942792666185888),(1341,8560329705973861367943),(1342,279796514173059892656782622737),(1343,756683907134595081),(1344,1139538261221646472),(1345,864776896871931929),(1346,3210048751589394792470),(1347,154487222747158),(1348,122060220809351),(1349,26296719373020321737285652),(1350,140754468380829),(1351,1040437078246555702),(1352,1013428127551512736),(1353,160950341060645181805954252820),(1354,160950945523554989120541605908),(1355,140752589545673),(1356,84627500849877976820645893),(1357,77380661420846272550281435),(1358,1720341),(1359,14094082181),(1360,127558516768901),(1362,15237582615368918556697),(1363,62870636653085369849487502),(1364,29319919505397767626555414),(1365,8191223664071176011918),(1366,139104395526270),(1367,1144031964371361887),(1368,137454121574547),(1369,12282208403),(1372,279803768798001336046537932822),(1374,986391683225854100),(1375,999887088206897294),(1376,14899929238),(1378,14430011540),(1379,96718677547953526690521113),(1380,9445602264933125587089),(1381,9445881489759759761553),(1382,99136086640974748803276808),(1383,7674638264415596716168),(1384,1720444884228038750),(1385,3137895),(1386,130857387352233),(1387,6936754982421794029713),(1389,16711950529),(1390,1013428127752904902),(1391,118210789040275),(1392,869298644079460476),(1393,1148557008301613246),(1394,2040009),(1395,5030607084601024522464945716666390),(1396,137454457340082),(1397,1144046262788087982),(1398,1071984270166646959),(1399,13208945174268497936422),(1400,1153045213423935648),(1401,9335115466820724105365),(1402,2040039),(1404,55315034729915877442945048),(1405,9408979015306290380975),(1406,1139543209829392544),(1407,76472860030788104652783748),(1409,36573843357961518368350233),(1410,4464580491881843458070),(1411,1139548159779283132),(1413,12102005421855090458632),(1415,9445872508949656772796),(1416,1044962122310688903),(1419,124807187701924),(1420,1540278906014343187),(1421,99136086640974748669124625),(1422,124806717800596),(1425,108202919607636519171989542),(1426,77380661434351573471256757),(1428,9298023808193663434908),(1429,99517748904069),(1430,131403921899695),(1431,100617462079638),(1432,8560329696077853819015),(1433,111225861422538290866479152),(1434,1148555358832672879),(1435,999899734335553686),(1436,1153027619761283225),(1437,1148518522441531542),(1438,12618036865012607426579),(1439,9445746381770804527273),(1440,104465887043719),(1441,139101174472878),(1442,11437256077716543168550),(1443,130857454854342),(1444,1153060609674059945),(1445,84627205701971148200394772),(1446,1153061708514443436),(1448,5756068777312087449624),(1449,1153061709319749813),(1450,1153054010859307215),(1451,13208337187765825708079),(1452,139104999669933),(1453,140200551833772),(1454,13208364209916567281737),(1456,9445872482560169549984),(1458,115461677079162465094197310),(1459,106389641527147772022104089),(1460,1139534413736370345),(1461,99136086640987943144554504),(1462,1153061709319749822),(1463,106115355779217),(1464,14647012062339038109700),(1465,1720444883154198590),(1466,123314603042287727034376258),(1467,139104060145843),(1469,1148517422460141725),(1470,1657386792460812336),(1471,139102919516317),(1472,118209647976595),(1473,4685909895569302077472),(1474,11437260579666835742739),(1475,118210453495989),(1476,14094344349),(1477,84629271876933285769805832),(1478,106115690905654),(1479,77078171589914098054824056),(1480,864790092622274585),(1481,14429888669),(1482,140204713017569),(1483,1117015317564457080),(1484,1153060609002479789),(1485,108207716049339255087751238),(1486,981897982156210240),(1489,1148557008100139191),(1490,779215654804922503),(1492,14094467093),(1494,614081131044552414554169155704),(1495,1117010915222388856),(1496,210015244132399),(1497,1720444882952527919),(1498,84632740355712052774510600),(1499,1148557009375576286),(1500,1153061709319749815),(1501,9298127387684947132540),(1502,127006747730084),(1503,108211847831768195266109472),(1505,3088665),(1506,77380661380308928101482672),(1507,58035191624545232521035840),(1508,1139516820879220900),(1509,12986944719391476154397),(1511,168797668150216573936684183442075429158916),(1512,1040432131183288470),(1513,76473450466214450726142097),(1514,140754468438195),(1515,810734254589788292),(1518,1157565308946219072),(1519,1157494381789184064),(1520,1139509669288263752),(1521,8560113501852780404871),(1523,96718751605150747711701024),(1524,108312969494662),(1525,99135754568056224505602065),(1526,9297974246605583335548),(1527,3088713),(1528,8523251546600273789063),(1529,118210654806173),(1530,8191322758106854899847),(1531,1720444883154100286),(1532,109413554888838),(1533,8892262985418631422092),(1534,140204713058492),(1535,277331515939624790701357154348),(1536,8892375605650314944687),(1537,1720453),(1538,9150287690829337731133),(1539,968389382095954055),(1540,15975173135897138233376),(1541,122060220711062),(1542,160950945671164970507236982804),(1543,1139540459775164573),(1544,1860020734723022870),(1545,1148550411030372524),(1546,2109568691251464602314677927723016),(1548,107761938514052),(1551,70126220757662196286144644),(1554,12101951378659562012680),(1555,17114800369),(1556,1139543210366369956),(1557,11437373169657520111635),(1558,122408425186410819356295234),(1559,119688342092277903713206338),(1560,140204712558704),(1561,140202162446517),(1562,8855446076609772716231),(1563,138000857333908),(1564,999917328869679127),(1565,99515802632220),(1566,869294244891959444),(1567,77077876451020516003250288),(1568,14093884491596093202487),(1569,1071984270166999111),(1570,118210990350469),(1572,1044949476249747589),(1573,115461875736723),(1574,77380661420845722727334094),(1575,1720444884026613847),(1576,1153061709319905485),(1578,99517749117085),(1579,84627500849877976820662279),(1581,3568500386566891169756032749393540665980428308),(1582,1612345848116158543),(1583,100616454529047),(1584,7084310912915574169664),(1585,7674638256168252850309),(1586,9408663734191960457385),(1587,140202431144134),(1589,12986944728737324933137),(1590,88859811269309688327757847),(1591,38387564200849228427763744),(1592,16980582625),(1593,17114800353),(1594,1153045213155164305),(1595,16912810105),(1596,16644374653),(1597,1139543211977195728),(1598,1139548160853377249),(1599,17181245560),(1600,92369715404948),(1602,136902151045244),(1603,15570632824),(1604,1148555359436914863),(1605,1153061709118160991),(1607,1720521),(1609,1466516),(1610,38387453524891684802379814),(1611,285875567684725079762892116047155612631298423552147488),(1613,7010550965915685666961),(1614,1860043277261791305),(1616,7785431306752970793092),(1617,10268844167),(1618,279807698175895011507852148768),(1619,1720444884026351671),(1620,1035937876733272169),(1621,12148170905),(1622,12986944727638283100185),(1623,14094237849),(1624,1085495068713197741),(1626,1080973873006977129),(1628,132506990731428),(1630,100616589467780),(1631,227054990180374),(1632,118210789040263),(1633,12148162693),(1634,14899929223),(1635,140204712665245),(1636,1646740),(1637,99517077823622),(1638,140204712665256),(1639,7010587004609248796804),(1640,100617462030489),(1641,16712081601),(1644,31435871731111196889497625),(1645,1761476),(1646,1540287703248609302),(1647,911191879182468212014042644528),(1648,197370860912702),(1650,84628386334138555909193748),(1652,96716463925153332906426393),(1653,1040453574143393927),(1654,1139543212446990500),(1655,15200626076827186176032),(1656,4685981958111478079561),(1657,17181909161),(1658,9445818456959444689056),(1661,905316444572688534),(1662,13490167941),(1664,139105000104161),(1665,1286291),(1666,14430085321),(1667,61147003104704681136571173945312116802),(1668,98964503232624),(1669,13577312605488242360365),(1670,103366241099924),(1671,9445881521099398504670),(1672,140204713058479),(1674,1153060607928729633),(1676,9445881516150522241214),(1677,9224227824150620029075),(1679,100617462030484),(1680,1153060608667033757),(1681,905316444102901908),(1682,14631420101),(1683,2039977),(1684,8191322758109539254407),(1685,130306222104724),(1686,14094508180),(1687,1013429776952729733),(1689,1697904892972556313),(1690,38387453493361538668937248),(1691,1157564208629153856),(1692,226507516346424),(1693,1139521218791415961),(1694,14899929111),(1695,1135039063399170237),(1696,1693419987928686648),(1697,15235317908),(1698,8560113505701406646407),(1700,1761413),(1701,14429692057),(1702,756690507694350397),(1703,14429888665),(1704,1585320401457225760),(1706,123708951306400),(1707,1139548159779283125),(1708,72845344589573134576918664),(1709,16712081577),(1710,1157564200911634496),(1712,30830043577577798159613956),(1713,1139543210030604452),(1714,127006882062505),(1716,1013429776953188487),(1717,1080990362527146057),(1718,140203907670182),(1721,1153060609606541486),(1723,9335052399378812108854),(1725,1139538264241643693),(1728,71939646596761015184359593),(1729,122060220588185),(1731,8560329705974398263431),(1732,869298644213735593),(1733,119687567288493311217205314),(1734,1139516820879220905),(1735,33249297426071185527193622),(1736,116010624778388),(1737,12148088980),(1738,12148088985),(1739,13503521126143398363185),(1740,100616858050695),(1743,1860056472676524126),(1744,1860043276791914518),(1745,15237506058024617959497),(1747,8264880003536931782710),(1748,1071984270166999175),(1750,1697926886091186270),(1751,38387859393794253418905656),(1754,132506990731460),(1755,76776124264632270153318424),(1758,188029843783767),(1759,1139518469944770662),(1760,4685981958111276752969),(1761,1035941177416278159),(1762,1134991228871409788),(1763,119860593524916),(1765,119988581118654520838250505),(1766,999917327058518166),(1767,123709488234656),(1768,33853944816841031409844268),(1771,104465886945415),(1772,2535563670948496279326200072478766),(1773,435607956350775419583732274703443102474260),(1774,1540287703248461831),(1775,96717644530288698027540505),(1776,1720444884026400827),(1777,14905446628856175190060),(1778,18610672720312785016853349397329739785),(1779,9371959419221405409406),(1781,1035947774888738918),(1783,1148524020670898357),(1784,119860593524904),(1785,1085464278562291876),(1786,132504305901737),(1789,17114325164),(1795,819738703185846329),(1796,57126209557267165752000544),(1797,127006747828393),(1800,9334836215603663110289),(1802,1148541611312906294),(1803,103366375415977),(1804,12819292332),(1812,12102005421855090442248),(1813,299612925157333125248449970201),(1815,77077581330138582339649705),(1816,1040432131384615062),(1817,1265542285307985942),(1818,60452526669359389095264328),(1819,5132071145749814730407088525484096),(1821,76171182140333495109787796),(1822,16980025501),(1823,905329640121639048),(1825,1139534413736255641),(1828,1008906931979452512),(1829,1720444884227702831),(1831,9334912789443322953897),(1832,100617059377302),(1833,76471568704654251964833942),(1834,188022797295683),(1835,14631420052),(1836,9335065911279017787446),(1837,9445818456959444705440),(1839,111225861386506744799698991),(1840,77378484340205069557170200),(1841,99135754550044025355288644),(1842,13208693008427788361832),(1843,108205613165573941303795816),(1844,123707340300436),(1845,1116993323036344440),(1846,34156213156237184156049425),(1847,9408699765738161119397),(1848,72541784865505680842326128),(1849,38387564205356127059689510),(1850,1139538264241578153),(1851,9150598490336890331256),(1854,1148554259388268664),(1855,9150337241971252297848),(1856,213310356627460),(1858,255041944922841821393214185492),(1859,1148557009375387829),(1860,9297920205609078169724),(1862,846776247426293908),(1863,13208377720715449131055),(1865,140204511453359),(1867,1139543209023971481),(1868,9408956494009484279928),(1869,1139543212379513001),(1870,84627500849874128328622087),(1871,8892235963271715487889),(1872,631424986754742959875395158166),(1873,129755862343813),(1874,1396207697464320022),(1875,1135007721545826428),(1876,1040432131183337622),(1878,1153054010859167904),(1881,99135754568056224639754248),(1882,1153060609002422429),(1886,1153061709319626942),(1887,824256599484965011),(1888,1044959371854258309),(1889,9335097437027575341213),(1890,1139537712271237289),(1891,633901773564580931691752169641),(1892,1080995317645164721),(1893,9335092938926110187689),(1894,981897982156275784),(1897,72846562344937562890952873),(1898,8892407130847169839230),(1901,9445818463007429484711),(1903,8264843959344669401113),(1905,127558852354181),(1910,911162256478245234053829091376),(1911,1724948482781536326),(1912,1139543212043968681),(1913,84627500890423567606513681),(1914,1130507972356915350),(1915,139104060465340),(1916,846844682496500415865180053526),(1917,702645111263600673),(1918,9445746397715132317841),(1919,6288240249850220504047604797194247),(1920,15089945617330784911409),(1921,1139510223205376148),(1922,124807321936022),(1923,819747499681521727),(1924,1040442028197036164),(1927,13909097250749998612500),(1928,9372026980361433440425),(1929,1080990366486700137),(1932,1157564208629743736),(1933,100617394774148),(1934,13154689157),(1935,1013431975841890449),(1938,15571107973),(1940,846764701413154949),(1941,15503794340),(1942,62568921720526574835605640),(1943,139103389196452),(1944,76472897005335547806449816)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2540097 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x67c0cc82610f99 0x64030814d015a 0x2e6344864a815b 0x29340d8828d0a11) (w 0x1d5c3e683130172 0x184312877f0f0e 0x2b43f484df0fa2 0x39cc3ee410b8032)) (q (w 0x12a415e82bf1d8a 0x5363f187cd09be 0x1f5c0b0c07d1c7d 0x1d3c28a8a4d08ba) (w 0x2e43f1814d1252 0x1fa426f810b0f9a 0x2b400c80610fa2 0x202c0d388648217))) (q (q (w 0x137c483889700be 0x4fc06780350952 0x1b5c49487570276 0x1e243bf87870d6a) (w 0x42c16d81030c4a 0xae400580610c7a 0x2d0c5e9410b815a 0x16244ef8b511d3e)) (q (w 0x193a0a6c18d0d12 0x18c04f80b10472 0x3d407086170efa 0xd0c4a88f0310ee) (w 0x38f45a8828d06ea 0x1843e887cd0626 0x5fe085818d0032 0x202c43280f3034d)))) (q (q (q (w 0x1c7437241a7912e 0x1dfa0d6c1e10766 0x5fc16d862514e6 0x72c26f81a68397) (w 0x184085817f0326 0x2b40b4410b815a 0x381c312877f128e 0x5a600c82b90216)) (q (w 0x24a459e89f1119d 0x1bcc2058ed482ff 0x42b986e10ab2 0x7641d1817f11f2) (w 0x2a34615869b0d1e 0x2944328003063e 0x202c26b84dd09b2 0xd400b805f0952))) (q (q (w 0x4d409f80cf120e 0x5a40cf810319ca 0x1ad436b89290eae 0x18943c4877f0f0e) (w 0x2b408583591c0e 0x188c31e82b90016 0x600c80610a16 0x1843e88d8d0f99)) (q (w 0xd600c80010f9e 0x17e2c1839707d9 0x28aa052c5831501 0x2b614d831d18ca) (w 0x1f3c030810b9c2e 0x1df20b4c0010032 0x24ac3eb417f81c2 0x2a041c7839700a2))))) (q (q (q (q (w 0x1f340e7857d1ac6 0x69e00c87e300c2 0x7ac16680f90d61 0x1840d387dd1c62) (w 0x1fa400087cf0536 0x69e00c87cd02d2 0x1e8c0e5c07d0149 0x37042dc87d71cda)) (q (w 0x7ac78882cc8473 0x17a411c87dd04c3 0xa6c0b487e9034e 0x643e780610f9a) (w 0x1f3201ac0350002 0x375c0bf41698032 0xd4c0b4842115f2 0x18f401a84df0fd2))) (q (q (w 0x400c87cf00c2 0x5a61b387f2806b 0x2134339831702f1 0x15dc00080611096) (w 0x5c403041798032 0x286c1d1805e82e3 0x294c22687ab00fa 0x214c6cf874f0a2a)) (q (w 0x21340b8885f18de 0x2164030817910ca 0x21aa0b8c0190aee 0x1dc3a641798012) (w 0x36f402f417f80d6 0x1a843d5885300fa 0x18c4533885f1306 0x24a43c2877900c2)))) (q (q (q (w 0x1d5c28a844d0efe 0x5c416e86250f0e 0x2ecc39d41a7806a 0x1c4c1b582470dee) (w 0x24a472a89470f12 0x1e1c3ab8d510efe 0x8e616e88030c4a 0x18f44a68ed31d85)) (q (w 0x1d2462785b710be 0x217c2c482390fde 0x212c2898515089a 0x214c31e89471006) (w 0x1e1c3ab8d51193a 0x18943bf89291caa 0x25644328dad05ba 0x251c0008061034e))) (q (q (w 0x5c416e86250efe 0x642bb8859006a 0x135c0008d7682e3 0x2cd20d3c17109be) (w 0x22ec1a985430c62 0x341a123c3850016 0x136426e80b5103a 0x1e143bc87870eae)) (q (w 0x12ba05ac2dd0c4a 0x22c6ef89f50b32 0x1dfc3ae87890e26 0xa5637b82dd0c4a) (w 0x1fbc0d287eb1031 0x1174429807d052a 0x2d4226850d08b2 0x16dc42f89830f56)))))) (q (q (q (q (q (w 0x2ee4318866b0cde 0x212c432885b06a6 0x1e143ae8779048e 0x69c16e86250efe) (w 0xd400080610c7a 0x136426e84df09ae 0x642bb885902e2 0x219c33e887882e3)) (q (w 0x69c056864c834f 0x21e20d3c63117ba 0x12a407c8a67132e 0xb74312877f1252) (w 0x1840008171034e 0x42c4334295806a 0xb0e4b48170857f 0x17c0ef83a30a95))) (q (q (w 0x58c37385ef04ce 0x144c3bf875d0136 0x1f428a8453089a 0x1e143bc89830f5a) (w 0x21b431287870eae 0x1fc203ec2dd0d42 0x21b403e809b839a 0x40414a86310d42)) (q (w 0x18943bf89290952 0x416182bf05ba 0x1f601a806102e2 0x1f459789091675) (w 0x1dfc49484a901f2 0xb0c15f82dd0c4a 0xd4030800102e2 0xb347378a5a80fb)))) (q (q (q (w 0x21d473280ad0536 0x18943bf875d00fa 0x18416182bf05ba 0x1f60b880350002) (w 0x18443380b910f1 0x27120b1c1710002 0x73618989d50d12 0x37ca055c0f90155)) (q (w 0x28ac4e881e3039e 0x1840b88e170616 0xa546c68890852b 0x58e0b8816300c2) (w 0x219c52981610f59 0x1d3a0b0cc6f10da 0x18443f81611b3e 0x1f40b181710002))) (q (q (w 0x1846c6817082c3 0x22140e587ae852b 0x145422e8463052a 0x5c40b0806102c6) (w 0xa566c688968397 0x5840e5874f1b3e 0x1f40b8806102c6 0x8e404d886c82c3)) (q (w 0x2564000887f193a 0xb74312877f128e 0x1840b8807d02c2 0xc9c729409b806a) (w 0xb741798e2b02c7 0x26a161ce170397 0x3e4161887f15a2 0x18943bf8947160a))))) (q (q (q (q (w 0x18403e816105ba 0x1f60b880350002 0xafc3398b8d16d9 0x26c14a887e8137) (w 0x2cd405a409b89ae 0x1fc41aa808b0a1a 0xbcc18f8a2b13ea 0x136426e84d70c7a)) (q (w 0x1e143bc898310ea 0x137c04d82dd0c4a 0x1f45338879006a 0x1840b880010c62) (w 0x2d62c18a0e8117 0x11741d482ab0735 0xb7431287870e52 0x129440e86e282c3))) (q (q (w 0x33c079813b0fe2 0x21b405a861b056a 0x21e40e7808b02c2 0x1e2436b887514ce) (w 0x1e1c3ab877f0eba 0x137c04d82dd0c4a 0x184000817100fa 0x295c451408b806a)) (q (w 0x276c52d80cf0392 0x22c0b0c29b015a 0xb7431287890dae 0x5c403e84df0136) (w 0x22e01a80610002 0xb0c14ac11d1365 0x26c045887f0842 0x4030807d09be)))) (q (q (q (w 0x220203ec171006a 0x2c31282dd1b1a 0x4ac26b82468117 0x1dfc494875d1caa) (w 0xd4030807d0116 0x165c439407d82e2 0x4ae329807d0002 0x91e43681cf1e55)) (q (w 0xb7452a88790d42 0xd4030812b10ce 0x1f4000887302e2 0x5c476280608257) (w 0xaae03e800110e6 0x200c1b5880f0471 0x1dfc49487890dae 0x1e1c3ab8d510a2a))) (q (q (w 0x1dc211cc2dd0c4a 0x92c2e383d310ba 0x3cc5b98c4f010a 0x8e43f88749151a) (w 0x5c4030863d10f2 0x200c03e887310ea 0x14543bf89471252 0x1e1c3ab8d510a26)) (q (w 0xaac43382dd0c4a 0xd4000812b10fe 0x1fc472f84ae810b 0x1a6c42e8a8d0bd6) (w 0x2142f4845d192e 0x1d5c3bc85151aa2 0x1e143898929128e 0x18943c4877f0f0e))))))) (q (q (q (q (q (q (w 0xaac43382dd1006 0x142c311812b10fe 0x21d403e8171006a 0x207450940858002) (w 0x6ac2f987f10b92 0x26b4133864f0b36 0x137443a806108ba 0x28ac52a887909b2)) (q (w 0x21fc31884d71912 0x1de43c3875702e2 0x219c16e86250f0a 0x137c03e88730b2e) (w 0x91c01a8001010a 0x5c4000806110e6 0x734479408580fa 0x3e40558e310257))) (q (q (w 0x4ae095888a8157 0x3b2c16686b1112d 0x69c055812b03d6 0xa6c030807d0002) (w 0x2d6c16640ab82e2 0x296c4458a8f0392 0x4ae14d80ad02ee 0x5c403e8d8d1115)) (q (w 0x17a4095826100c2 0x18403e80010156 0x2c12055c1710536 0x4ae4798e3101f2) (w 0x23e2056c0ad17f9 0x3e471887ff0472 0x4ac0568959160a 0xb74312877f128e)))) (q (q (q (w 0x1e2436b8160815b 0x1932095c2dd0c4a 0x38c40e588f91322 0x4ac34d8b0501f2) (w 0x1dfc4a380ad0bd2 0x2ac1ac82dd0c4a 0x1f401a850b0c46 0x1840b880851c7a)) (q (w 0x23e414a8e308157 0x2ac26f809b0256 0x403080850842 0x21603e8171006a) (w 0x22c718874b0efd 0x2141c2800b114a 0xd4030817100fa 0x2e944a8837480fb))) (q (q (w 0x3ca4118828d0ede 0x219c3f88a3f0f5a 0x67c0c6800100c2 0xd403e819d0326) (w 0x5a4663884c810b 0x1f40c9819f031a 0x2012045c085006a 0x1f0204dc18d15fa)) (q (w 0x26c18c89f70506 0x2464442409b831a 0x303a055c18d1d3e 0x31844bc8ba50c02) (w 0x3ad407880df0e6a 0x1dfc49480ab1c22 0x1ebc44886250522 0x18404d8b910fe6))))) (q (q (q (q (w 0x6740c9819f031a 0x2ae042803500fa 0x2b63e28b8d14bd 0x37e44f82830f55) (w 0x37c5c88daf112d 0x634030808b0156 0x1f40ce8193033e 0x231a045c085006a)) (q (w 0x26e31e809b17be 0xd4c3d7816f1d41 0x63431881691746 0x225c18c80ac8157) (w 0x26c2f480ab1016 0x26e0c684d709be 0x222c3dd83190505 0x15dc04d808b13ce))) (q (q (w 0x634000801900c2 0x1f40ce8193033e 0x30ea000c085006a 0x38f44ed8a83038e) (w 0x64c0428001111e 0x18401a807d033e 0x1f5c1cb8e608003 0x157c31e86890896)) (q (w 0x6603080010ac6 0x3201ac55f10bd 0x11ac23b8735104a 0x3a44aa839701d6) (w 0x643e888850fea 0x42b18061006a 0xd62bb87dc8033 0x217c03ec061086e)))) (q (q (q (w 0x4441e840858032 0x50c1f789530872 0x128c2ed839700fe 0x3c241f7408b8aba) (w 0x3b8c03f8955072e 0x1842ae81590137 0x21404580010aca 0x1f401a800100c2)) (q (w 0x26c44240198032 0x213203ec55d0aca 0xe0452040198032 0x18f44a68853161e) (w 0x1a242b1855f0aba 0x4789800100c2 0x216400c812d000e 0x213400c812d000e))) (q (q (w 0x42af8c308033 0x1840fd8858810b 0x21e42b2886c8117 0x106c20c852e8157) (w 0x26c2b28852815b 0x22c06fc85910be 0x15740308085006a 0x4c40a140858002)) (q (w 0x219442984df0862 0x6445680611096 0x1f3400085630abe 0xf54517408b810a) (w 0x1d3c3cd85150e7e 0x137c5f086291336 0x17a4425886510b2 0x6445680010aba)))))) (q (q (q (q (q (w 0xd406f808b010a 0x42ae80610116 0x2162f48c30806b 0x2144258a2510c9) (w 0x157c42f80350032 0xd4096800710b2 0x19bc4b140198002 0x1f441898b16806b)) (q (w 0x21674b81cf1de2 0x73c3eb83971851 0x42b180611d2e 0xe5c05c88848117) (w 0x37e03081cf1ac6 0x233a074c0010ac6 0x73c6b18397144a 0x3a4000856300c2))) (q (q (w 0x44600c8a670116 0x21b40e783971ac5 0x403085630222 0x21403041118032) (w 0x2e4445412b8032 0x14541ee80de8263 0x2a94366874f027e 0x40c16d800109be)) (q (w 0x37c034889681bf 0x1a405c886680d3 0x6403080350256 0x1a674b87dc806b) (w 0x44400c80611d36 0x299c3d388f88173 0x37e0308e9b0206 0x2e406f8e9b10e5)))) (q (q (q (w 0x640308111006a 0xc4c58b80b4806b 0x176c44880b9839e 0x224206fc5390abe) (w 0x2e42ed407d80fa 0x224205cc0df1116 0x3b1444240df9d8a 0x73c79580df0aca)) (q (w 0x403080df8172 0x6b2088c0350032 0xb1c255832d007a 0xf6494892d058a) (w 0x4ae3ee855f0fc5 0x24a435b853f0959 0x1b345d48ce482c3 0x40c16c816102d3))) (q (q (w 0x24b44948ef882c3 0xad20b7c2d90d9a 0x5c60678b530c8e 0x5bc26f8ce5121e) (w 0x14dc2af816109ae 0x186430d855d072e 0x2d469d812b0206 0x403085db039e)) (q (w 0x40c539816882c3 0xb6401e86cc82d3 0x33940b888f8807b 0x135c26e803d09be) (w 0x4ac081816102d2 0x14dc30d86191a76 0x176c6b58397016a 0x1840e780010aba))))) (q (q (q (q (w 0x21a47388a80807b 0x38d454041618fc6 0x5842b287d710d2 0x24d430f41698aba) (w 0x18c4717830b053a 0x233a0b8c90f02df 0x1f240b8856502de 0x3b8c7958d7b02d2)) (q (w 0x73c01e8e0b0a4e 0xf6000855d00c2 0x382c2b2839710d9 0x44401e891b10f2) (w 0x40308019006a 0x1a2440f85e28033 0x158c4294035851e 0x2e72088c001007b))) (q (q (w 0xd44c9882508d6 0x1f4201ac3970286 0x14bc30c8035029a 0x157442c8111072e) (w 0x1840c685a50002 0x4463448d20806b 0x279a0a6c8850ff2 0x1e92088c88b0222)) (q (w 0x1a242088d21090a 0xa44242884082e3 0x5341cb81710f5e 0x64c0ce81110ac6) (w 0x128c2d28035025a 0x634000855d00c2 0xd40748130806b 0xdfa01ac01900c2)))) (q (q (q (w 0x213414786891d8e 0x64042818d0aba 0x21601a80610002 0x2140968e9b000d) (w 0x214a003c061006a 0x1f34030810d0bda 0x6840cc88590ac6 0x1c0008019033e)) (q (w 0xd40458068806b 0x64003819f00c2 0xe8c777899a806b 0x303c10c85cf1b02) (w 0x39d443287ef09be 0x1840fd85a50a4e 0x212c0cc80010aba 0x3a6c01a8019000e))) (q (q (w 0x264a003c061006a 0x10e41e8800d00ba 0x1fc0a1882507de 0x2e47894035872e) (w 0x176003800100c2 0x1ed2034c1070f81 0x65c0348565020e 0x1fe42b2880480d3)) (q (w 0x1e41468700810b 0x5d432785af012e 0x21407383190c4e 0x39d404d807d00d2) (w 0x37c2938ee30aee 0x157403084a300ba 0x1c00c818d0002 0x176c01a812a80bb)))))))) (q (q (q (q (q (q (q (w 0x15940d140698aba 0x5a404280e70452 0x6642ae8ee30136 0x6402e819f00d2) (w 0x128c0308001000e 0x3b8c795816880f3 0x1a403c8577039e 0x64003805d033e)) (q (w 0x42ae80610946 0x222c2b18884800f 0x1762d281448033 0x3a6c29787d50aed) (w 0x1e62d285271dc6 0x1f647c8563119d 0x1f5a01ec03d10b1 0x2045c7dd0ac6))) (q (q (w 0x3c6c7824097807a 0x3a8c6fa852f1c32 0x42ae8097072e 0x25e03085a5000e) (w 0x28ac4e881e3040d 0x25c0e78e170616 0x1c000855d00c2 0x157403084a300f2)) (q (w 0x222a03cc0070002 0x3c4a04bc8910abe 0x1842ed83970e0e 0x1e400380010aba) (w 0x3a65ad8f1081bf 0x3cac04d81cf0aed 0x15dc07481168137 0x26c1e6804b1c62)))) (q (q (q (w 0x359429384431cea 0x1c03c80df15aa 0x128c03080010aba 0x18fa003c83b0003) (w 0x1a1c38c4061865e 0x11ec6e34079800e 0x98c26b8a790a42 0x1c4c4a384c11336)) (q (w 0x18fc3c4877f031a 0x1944179832f0c4a 0x169463e86330d0e 0x32a40118aad105e) (w 0x169463e8615191e 0x29e206fc079000e 0x130431f8263031a 0x1e243898687065e))) (q (q (w 0xab4692882f0c4a 0x32a403c80df12c2 0xbcc30a8633191e 0x8c343865118fa) (w 0x183203cc5a5000e 0x386477a85d5049e 0x11bc5cc8cbd126e 0x18cc15683a11a4a)) (q (w 0x16944f98d010c2a 0x1c3438079105a 0x37e0da883080f3 0x2e72074c2991091) (w 0x220c2d781b90066 0x61a083cb951342 0x196426b80df064e 0x280c2dc8dc10152))))) (q (q (q (q (w 0x20dc4248df11996 0x16c442180e102b6 0x25a45468a710b5e 0xc4c32886330c6a) (w 0x355c312877f128e 0x32d40038023105a 0x148206fc83d00f2 0x37c418410d8366)) (q (w 0x37c206fc0070e7a 0x220c2d781b90066 0x3852088cb951342 0x210c074863d1a66) (w 0x45e1d4877f0eba 0x135c07c81830c91 0x56c6928b330152 0xe841c3891919ba))) (q (q (w 0x21241858a2b0b36 0x250c2508491091e 0x3b44ad81110e82 0x2a341ac88430f96) (w 0x1e143bc877f1252 0x189408b80230c4a 0x32d441688370046 0x2a606f800700f2)) (q (w 0x1dfc3ae80e91085 0x19c40118cb50c4a 0x1c03c80a9106e 0x37e12a80a9907a) (w 0x1acc1898a970ba5 0x20c43458397104a 0x2b8a074c0011076 0x20b2088c6711356)))) (q (q (q (w 0x6cc6aa411795e6 0x16bc5998df10c92 0x44442481170b36 0xe5c6478cc9104a) (w 0x18943c2877901d2 0x20ec011884301be 0x1e448b80a90002 0x2a62478a6e80f3)) (q (w 0x37e1f9804507d1 0x1fa2074c1070fa1 0x1e441e41079376 0xb6c65f8d3880f3) (w 0xb6c09d41178206 0x3d43be412b8206 0x34cc47886588263 0x1ad416e8103065e))) (q (q (w 0x5163bf89470f12 0x1e2c4f680e11e05 0x5362108dd71c92 0x5360a6834f1c9d) (w 0x375c4f6811d0e65 0x386443684211406 0x291c06b417190da 0x37740bbc1911696)) (q (w 0x36643a641838206 0x276c52d80e10392 0x20140c8863f05e6 0x21e442f84211c7a) (w 0x2d2468041a185ba 0x3a4294833a8347 0x69e2c1803481d3 0x19c40dc80331cad)))))) (q (q (q (q (q (w 0x6ae5ca85b11342 0x3ac0068d251831 0x6ac0dc803301b6 0x16c42d789a10ce2) (w 0xb042a54033972a 0x34dc0d141ab997e 0x6e67218890835b 0x22120d5c75d0355)) (q (w 0x16e40d541cb9c86 0x69c0e583a90372 0x403c81ad0946 0x68e34381a28357) (w 0x68c46080350fb5 0xd62ae80690ac6 0x1e43ed8d9510ad 0x41c6db40698002))) (q (q (w 0x68c0008d5d01d2 0xaf44bd854881d3 0x6ac3bf86250576 0x401a806901d2) (w 0x6ae1d480790946 0x19640d6cad316b9 0x68c0dc85b90356 0x401a806901d2)) (q (w 0x21320d5c0790946 0xfc0d78e5901b2 0x72c6e081ab09ae 0x1a40d180e90372) (w 0xfe2518079034e 0x3660838d9310c9 0x3e414c89bd028d 0x1dfc494875d19ba)))) (q (q (q (w 0x368a074c2d90c4a 0xd6c66f41478b72 0x1dd43bf8625035e 0x370426b85b9028e) (w 0x6ac0d689328357 0x56407481b70b72 0xfc1ac803301b2 0x128c0008035034e)) (q (w 0xce03c80690346 0x1e0a01fc68b09d5 0x16dc2f9844d021a 0x1de41aa84f90cd2) (w 0x1f8c1e98d410f0a 0x323c30c80b481b3 0x166c06c8a0281d3 0x1fa45ca867112e6))) (q (q (w 0x1dfc0a382d90f9a 0x3663f182d90c4a 0x38418e8d990ef9 0x1f3c68f84211c2e) (w 0x1f4407487d701b2 0xcc3e681cf007e 0x128c01a80690346 0x302019c0790002)) (q (w 0x1b5c66c8b8b03b2 0x189446087890752 0x2c5c16d80cf016a 0xc4c6d389a71a1a) (w 0x222442b81cf0e3e 0x2c0a01ac0010c7a 0x350a034c3a905ba 0x3a3c0bb87fd01e6))))) (q (q (q (q (w 0x1a44608397016a 0x42c43881031bba 0x238c4508a6711ce 0x24a43c486d70e26) (w 0xb74312877f0eba 0x442b81cf006a 0x2d60a6887080d3 0x215c03488ed028a)) (q (w 0x401a82dd0c4a 0x358c0e78856806b 0x158c47388c1072e 0xd600080350abe) (w 0x1a657f81d101d1 0x30601f8b691095 0x385c070831d178d 0x21344338d1f0842))) (q (q (w 0xd41d481170182 0x3660e780e88183 0x214a085c84d110a 0x304085803f00d2) (w 0x1e40198035025a 0x176c05c80688183 0x68c09680c1012e 0x1a603c8033006a)) (q (w 0xd2c2d784f5187d 0x25e4878b950ce2 0x2a62036c92900d9 0x1b8437286a3148e) (w 0x99c12183628173 0x1c4c0c880b903be 0x38f42c940b98dae 0xbcc0b1835e8183)))) (q (q (q (w 0x2bbc511414d9c2e 0x21fc05c867109f2 0x3040c8814d0016 0x24046d080f90202) (w 0xea459e806d012e 0xd40d180010c7a 0x1d7449487890e26 0x25e16e86250efe)) (q (w 0x2e646480d91a11 0x2df4068826f0d3d 0x60c5a580d3027e 0x2c6ee81030322) (w 0x235c3fc40c18572 0x379a0a6c853119e 0x323c41283e90222 0x3040a683970b06))) (q (q (w 0x32fc6c783a303b6 0x1dfc49486d70e26 0x68c05c87850ef2 0x1e2404b81030c7a) (w 0x30601a82dd0c4a 0x4ac43286711a29 0x332407480cf039e 0x16442de8183029a)) (q (w 0x1c4c15c800b0182 0x1dfc49487890dae 0x25c05c82dd0c4a 0x2e631e80350346) (w 0x1ee664807b10a5 0x2e448080d91209 0xd4000863d012e 0x3846eb874c812f))))))) (q (q (q (q (q (q (w 0x217c19384211a3e 0x17a05cc1a110f2 0x17e42987ab0906 0x73c07980e90ff1) (w 0xe8c028819b00be 0x32fc5a5813d0276 0x12946cf405f819e 0x51c03d805f0a86)) (q (w 0x25c0a280b90b72 0x1e243bf86d70eba 0x1e401a81a30c4a 0x17e019806905ba) (w 0x1d34034cd6907e5 0x209424881d102fe 0x176c1cb8c8f01d2 0x68c02f855d0abe))) (q (q (w 0xce03c8033006a 0x1e43ee8d9510b1 0x36643bd40358066 0x3c0c52d80e10392) (w 0x21cc2108e511456 0x216202fc0f90206 0x401988e1007e 0x3bfc0bb409780f2)) (q (w 0x21cc11d81030173 0x1f841a88a2b0322 0x23e433889a110b2 0x23cc47788a50c7a) (w 0x1e400088e10346 0x1e2436b86b50e26 0x25c44582dd0c4a 0x5da060c0350066)))) (q (q (q (w 0x347c439832f1c96 0x2d2c09f80cf00aa 0xb7447788a50322 0x36471e87fe81b3) (w 0x73c02f80e91186 0x1b5c4a380c110b2 0x18943c4877f0e26 0x23cc04b888b05ba)) (q (w 0x238403c80350346 0x1a201ac0010066 0x12440e8877b00d6 0xe5c64780e9104a) (w 0xd42ae81a30bb6 0x403c803311c2 0xcac17a863e8067 0x282c63682c4806b))) (q (q (w 0x1a619789fa80bf 0x212203cccbd1d51 0x19c459240978e86 0x1aaa060c82f1092) (w 0x97a06cca471532 0x20bc06c829b03ea 0x6445a5812b01fa 0x20dc42187ed0062)) (q (w 0x33c36b883f1996 0x4463e580e981e6 0x2e202fc32f00bd 0x40c483880b0322) (w 0x36205cc2b90016 0x4f65a584af01fa 0x21b443a80d90ddd 0xbe41338e310016))))) (q (q (q (q (w 0xd8c07c810101fa 0x6445a580350c7e 0x18943c486d70e26 0x34ac327403585ba) (w 0xad207ec6170c3a 0x51e32781458a5a 0xcc4448ec510ad 0x442b414d8002)) (q (w 0x2a04033878a82b3 0x1a405a406790d2 0x18943bf816f11da 0x159403387db05ba) (w 0x56474d8e0b11ce 0x15b47718e75029a 0x149c00088c1000e 0x43a340678066))) (q (q (w 0x3f415840018066 0x16c42f840b5856e 0x1a2c18986510b5e 0xcc03380011062) (w 0x5361d0853481fb 0x51c1c383c71455 0x124424783a11a4a 0x256c25086150c3a)) (q (w 0x25a0acc52701da 0x1860118cb500c2 0x159c2d28edb138d 0x64403041638a4e) (w 0x56471e87cb0fda 0x19c07e80010066 0x184343816280c3 0x401982f31456)))) (q (q (q (w 0x18600080b500ce 0x40402a83ab1249 0x376c3248a470366 0xa6c0f883650a32) (w 0x30441788430322 0x20fc41987cb0fda 0x18943c486d70e26 0x5640b18cb50046)) (q (w 0xc7c17980610066 0x19c07e80011456 0x3060ea814c816b 0x1e6417829b00f1) (w 0x28ac05a86470182 0x18401980010a4e 0x2ac45f8838a816b 0x18d41a48a39197a))) (q (q (w 0x20bc03c829b043a 0x75403cc0330a4e 0x18405a82b703a6 0xcbc04b40618002) (w 0x1fb40818191181a 0x56417980230f96 0x18407980cf0066 0x25e03380fd0002)) (q (w 0x32d431281110f11 0xae4005809713e6 0x18401981590046 0x25e03380fd0002) (w 0x407a831d00f1 0x40ac87ca80f3 0x20cc07440b58066 0x2d465a86250f12)))))) (q (q (q (q (q (w 0x18404b807913e6 0x19c07e80010046 0x29ea030c8370066 0x123c1c58d2503da) (w 0x149c24d84a10922 0x1e6076856d1dc6 0x82204bc0511c51 0x874588892f04a6)) (q (w 0xa7439a80b58e0a 0x73c15940c1853e 0x3a424b861e81d3 0x39d47718e370182) (w 0x73c797803f1c16 0x184000856d0a4e 0x7a060c03300ce 0x98c050820d012e))) (q (q (w 0x6340ca835d0f46 0x1e1c31f87130e52 0x1f1c312832f0f12 0xc7c17981690fd2) (w 0x1ad436b80b8803f 0x243c6a087890e26 0x18940c88084812f 0x1a4385877f06be)) (q (w 0xe3c00f8097065e 0x1c1418f82f31c16 0x149c2b68e750616 0x40462b401f8476) (w 0x1b5c62d8519148e 0x6446a087890e26 0x1fc443a887910fe 0x28ac382801f0f9e)))) (q (q (q (w 0x39d4179830b063e 0x2c0e785270ada 0x2d41c3401f9c0e 0x51a04bc29f053a) (w 0x128c68f8627003e 0x5bc06080791e5e 0x382c04b80670346 0x3b8c73a8001039e)) (q (w 0xcc29380610ada 0x14c4322861e803f 0x39d40e78e0b012e 0x82205ac5270ada) (w 0x65413187a300c6 0x1e24389863f06ba 0x1b8402f40b98c4a 0x2e417c82f50dd2))) (q (q (w 0x1e1435a87791cbe 0x1f1c312832f0f12 0x1f7c0b48161020e 0x2f0c5a5405f839e) (w 0x2e6487880b1a82 0xdbc3668b4b1009 0x40c05c832f00d2 0x33c2b6853900be)) (q (w 0x4f462d405f83da 0x1e2419887130dae 0x6442b28d41006a 0x1fc443a887910fe) (w 0x2c703805f0f9e 0xc40f680b51c2e 0x3840798497070e 0x68c0b7801f019e))))) (q (q (q (q (w 0x166c7058e751dc6 0x15b429381cf0a62 0x19c030800100f2 0x1fe200fc0c10066) (w 0xbcc18f870b026e 0x1ec0a3832f00d2 0x3b8c04b84a30c4e 0x42c03c87d705ba)) (q (w 0x73c0b788cf007e 0x382c2b68e7500ce 0xcc29380610002 0x98c5494031803e) (w 0x191c0b882070206 0x1fe40c880cf05e6 0x1b34095403581e6 0xd470b886d00d2))) (q (q (w 0x1ccc3fc81ed0322 0xc406780e101e6 0x42c0b782dd119e 0x14c403c801f0fae) (w 0x40e78e0b007e 0x1842b68ee31cea 0x7e019852700ce 0x7c2b5809b000d)) (q (w 0xf041f440078066 0x2094070838b1ad2 0x7540038cc9191e 0x3cac1cb856b0002) (w 0x224a000c033003e 0x2112003c6810d12 0x3704424401f8002 0x20ec41e8aaf1086)))) (q (q (q (w 0x31fa018c66d0946 0x478c80338002 0xd4018801e806b 0x1c441a040318066) (w 0xc601888368067 0x15bc0188c71003d 0xc67838848803f 0x25201ac3330cb5)) (q (w 0x20fa01fc8fb08ba 0x30cc46a405f936e 0x186483887510b6 0x20fa033c48d0961) (w 0x248442d407983d6 0xac1f7407b8236 0x2314691807f1346 0xe8c2ae8563107e))) (q (q (w 0x46c2c8854d0a8a 0xb4414d885a8057 0x46c01581d900ff 0x23bc03c807e8057) (w 0x19643cd875f0056 0x46c2c8807b064e 0x162c41f402b90ea 0x12cc25a81fd0882)) (q (w 0x46c167861d0c5a 0x325457a88ee80f3 0x76431685910aba 0x151a03dc079064e) (w 0x15742a788ef19c2 0x135c25b83a30c5a 0x76408d859100f6 0x46c03f8079064e))))))))) (q (q (q (q (q (q (q (q (w 0x1e401588fe80f3 0x17345a3402b90ea 0x2fe4595872c80f3 0x216c0338cc50536) (w 0x1ee43a88d5092a 0x1ea03fcd2519b5 0x385a03dc8d509e6 0xb7441f888d1b12)) (q (w 0xc9c09382ce812b 0x49c73340978cb2 0x158401f87750eba 0x23bc6ad809b91f6) (w 0x17c462883f0706 0xa6c46a809511fe 0x231404d88ee80bf 0xa6c4db83831ab6))) (q (q (w 0x25e2c88096812b 0x25646a8095107d 0x20fc4778e9b11f5 0x25a04dc5630aca) (w 0x26c312877f128e 0x188448182ef118a 0xa6c46a809511fe 0x216c3ef88e300be)) (q (w 0x2354030802b00f6 0x49c560402b90ea 0x18627b8f1e80bf 0xf3a03dcc9d12ed) (w 0x122a04ac4b50a06 0x323c1ff84051276 0x147c28d81b3091e 0x2d60008886812f)))) (q (q (q (w 0x1ca409f8c3907c9 0x2e63c487870dae 0x30616e82db10cd 0x1a2c074c4e9012d) (w 0x1a2c5b0883881fb 0x211207ec1b501fa 0x6d43458c7116c2 0x3f607e81078002)) (q (w 0xa2414b86a70599 0x1a2c0e9833706ee 0x255c5e4829b0626 0x19c24a87b08217) (w 0x12346a485d309de 0x1a2c07e88390223 0x2152085c1070216 0x1a2c6c681111b1a))) (q (q (w 0x41e085810701fa 0x266457888110f7d 0x41c0df80fd0d16 0x9459c8b4281fb) (w 0x1a2c40885250916 0x255c48e80fd037e 0x18642ad4025820e 0x10e400683ce81fb)) (q (w 0x42e1c38cda820f 0x11f4697800d001e 0x13842df865c8223 0x4a409083868257) (w 0x4fc00b813a826f 0x7741d88cd8827b 0x5361978088828f 0x33ec0acc17b1b99))))) (q (q (q (q (w 0x52a0b0c11b05a6 0x46c169820302b2 0xa844ee8be30297 0x56608d82d305a2) (w 0xe240a58073115d 0x27741518441079e 0x46c16882a105a6 0x346a039c15902c2)) (q (w 0x35b20a5c635060e 0x12620acc9e9009a 0x2c7455041619a4a 0xb94192416383aa) (w 0xc3c1818b3e82d3 0x26720b7c023030a 0x13b404b4171847a 0x1bc43b485a2812f))) (q (q (w 0x5fe1d48ab882f7 0x371a0c1c9651d19 0x21520c2c50109f6 0x169465c41a18002) (w 0x6ae20a8e62834f 0x123408d80951b05 0x31741d383de812b 0x7741d6854a8237)) (q (w 0x6be22e86fe835b 0x38aa0dbc439079d 0x18c433541b985ba 0x2a2a0dfc6690d3a) (w 0x1bec13841c985ae 0x3c3c31241cb8dd2 0x77e2788ac0839b 0xd920f5c4e90a3d)))) (q (q (q (w 0x1c220fdc26f0336 0x188439b4203824e 0x8a616e82c4841b 0x5b211cc9b71d99) (w 0x15fc513416d8122 0x100c20382388487 0x4106423987fa 0x1d6411c820d916a)) (q (w 0xff420184070216 0x160451342398e5e 0x94e1938c8a848f 0xe1c1fe863d048d) (w 0x33ca123c5e9071a 0x1ae467887390cda 0x1d641c1877b18e2 0x101c1fe84030216))) (q (q (w 0x1cbc12387370472 0xff40858759041a 0x3a106c4070806 0x149c1e1861f098a) (w 0x21bc66888548473 0x8c16e87d905b2 0x2c0828002848f 0x1943b640038572)) (q (w 0x3ec06c80d6820b 0x1154266851684ab 0x1e61e1807884bf 0x14ba016c02d1e39) (w 0x13f406642618b4e 0x13742278aa88507 0x774719813e8513 0x49439c429580aa)))))) (q (q (q (q (q (w 0x111c2584297823e 0x2ec35242a18aa6 0x4fa155c05500b2 0x2b7201cc0550072) (w 0x124462542ad8786 0xbfc2cf8642857b 0x4040298272857f 0x1bbc37486ab0df6)) (q (w 0x14e1b2835f047e 0x332080c40d0721 0x13f469240cd89d2 0xb0e1898d3e8583) (w 0xb1e6388d27108d 0x332167c67b1789 0x124c24d8c0301ee 0x9c211853685c3))) (q (q (w 0xe7425040278132 0x11f42388dc685cb 0x464087878c85e3 0x46612e821c821f) (w 0xe2217fc6810b09 0x2b04258811f1806 0x2fec2f343039512 0xc3e693882c860f)) (q (w 0x46218bc26f0e49 0xb8c308860f046e 0xc7618788608233 0xc863328ec906ed) (w 0x218a192c8170cb5 0xcee0d083338c42 0x30c25984bf0c3d 0x149c246849b017e)))) (q (q (q (w 0x34942d38db48187 0x30c03c8dc70693 0x217c6c38ee30f1a 0xf42b28527105a) (w 0xf6177855d10a6 0xa9a1a5cdbf0665 0x330430f85e50432 0xf2425f81850ab6)) (q (w 0xffc24681fd1512 0xa45de882c854f 0xa9c3c683a1093a 0xa6293848d0186) (w 0x582153c56d1059 0xa82014c48d0052 0x123401483c3054e 0x34941a540298a4e))) (q (q (w 0x1e42f485390186 0x159c6c38ee30f1a 0xa641685270052 0x2532061c1850965) (w 0x66470441858c42 0x18cc3f788570c9e 0xccc01e8d4b0346 0x1cc6a241a3865e)) (q (w 0x360c4d1809503fa 0x68c4324073891a 0x3494246839d0186 0x20b408780731096) (w 0x25601483a1072e 0x176426805d0665 0x17204ac82d012a 0xa40398095115a))))) (q (q (q (q (w 0xe84087882d072e 0x43c06485e9030a 0x12e202ec3a1091a 0x1543524073824e) (w 0x7cc28b409580b2 0x2bc00d81408187 0x1864121401b80ae 0x371a057cd2d072e)) (q (w 0x6820c2c4fd0a06 0x686187886105de 0x155a0d1c8231d79 0xef4293856b04b2) (w 0x32820f9c5df0bca 0x1a242d6407580ea 0x17442808bb683fb 0x1e62b380788487))) (q (q (w 0x7fa150ca510cb5 0xdc1da42a797a2 0x80a199c3df07ce 0xf2425a4203834a) (w 0xd361cb89e28697 0x3ac1a9c3a11589 0x13ec0b040eb821e 0x3ac24684b30192)) (q (w 0x12641ce8184821f 0x15f402e435b891a 0xf42a188bd105a 0x189202ec02910b2) (w 0x24e4344884d115a 0x272a1aec62110c6 0x310432c884d064e 0x1e741ae885f117a)))) (q (q (q (w 0x1743ae87610efe 0x12dc42583a3008e 0x1e34319835b1b06 0x126c24c80db1a4a) (w 0xf4075848d1806 0x1884431810f10ca 0x1234064802910b2 0x2f5a014c31d01d6)) (q (w 0x2fc1c4404781e2 0x1760338cc51582 0x36e246839d0931 0x273c2468a9f01ed) (w 0xb42075c02902ba 0x371c798861b054e 0x68407580c9096a 0x12340ae862110c6))) (q (q (w 0xb6c425802301b6 0xa43e6830f10c2 0x1fbc0e3804681d7 0x2e4416d884b01d6) (w 0xa43e689cf0046 0x371a075c30f10c2 0x12dc4c083c51462 0x12340238185024a)) (q (w 0x73207bc0db139e 0x1f343f781931a7a 0x218407580cf007a 0xa44e780f7061e) (w 0x371a075c0db030a 0x373a07bc4e909de 0x6340c787ab05e2 0x33c01487cd039a))))))) (q (q (q (q (q (q (w 0x6cc548410f807a 0xba20c2c05b0f56 0x6140a0818d157e 0x12dc4a4844510a6) (w 0x1e2436b810f01f2 0x17c42582db0c4a 0x218401e80290f9a 0xc3c6e3815d019e)) (q (w 0x3ac42b80f7139e 0xa40ae82e101b6 0x11a014c0eb10ae 0x3dc01487ef1512) (w 0x273c06d80eb10ae 0xcbc7154029891a 0x11e1108362807b 0x1e2435a832f0451))) (q (q (w 0x30bc19140db8c4a 0x2dbc18a817281d7 0x18dc62640f784f6 0x5ce3378c50821f) (w 0x199c6b9825d1445 0x123418141858c62 0x71e33781848343 0x33a213dc25d0bc9)) (q (w 0x267c1af42a7865e 0xb8c115825085c3 0x41623c81048457 0x6945b7833911c9) (w 0xe7c047842484a3 0x6f60de8c74811f 0xb52174c3c112d5 0x9760f88aed04ba)))) (q (q (q (w 0x2482171c2e313b5 0x31606282e3018e 0xbac4ed80bf1241 0x149c062861f05ce) (w 0x8dc52d40c58536 0x7c410e81d30a62 0x3afa063c0c50a4e 0xad20f8c0c70536)) (q (w 0x8de0e98531046e 0x7c411b8b2d0439 0x149c06280c70aaa 0x307c39740c58536) (w 0x3494130800c818f 0xb54175861f091e 0xa6c2a883cd0096 0x149c6008cb1043a))) (q (q (w 0x2a841c341f18b9a 0x359439742618a66 0x155c0fa826103aa 0x7c629380c503e2) (w 0x7d41c481d504c1 0x31429385550aa6 0xbae106874c85c7 0x14ca0eac26103aa)) (q (w 0x187c0e98237092e 0xb54575866116b6 0x7d42ab804b04ba 0x31414d852703aa) (w 0x3b04063423785c6 0xb8c11b81f105d2 0x23f2063c0c50a4e 0x149c0628261039e))))) (q (q (q (q (w 0x3141e4896a818b 0x31da062c527018e 0x15a442280c78002 0x15b441c80c50ada) (w 0xe7424f41f1818a 0x4843578239046f 0x12345fc83530712 0x48614d81f10792)) (q (w 0x2b7a0f8c48d046d 0x197c13d42378242 0x12e42ad82d5088e 0xd4a094c12903ea) (w 0x8dc085423981ea 0x123430f81290472 0x3142b3829b0a4e 0x31c41c410b8242))) (q (q (w 0x42c062856d0243 0x3142b68569108a 0x42e0e985b2818b 0x4a619b896514c1) (w 0x195a098c0e10261 0x61a11bc65b0496 0x19fc263415582aa 0x17e279805e8473)) (q (w 0x4c2125c33d13d9 0x3d40b1413181da 0x52e19c814a82c7 0x442094c33d0251) (w 0x163c0bd411188e2 0x9762b0829882f7 0x1c2208cc22b0231 0xe941444261834a)))) (q (q (q (w 0x3de0dd80f684f7 0xa520b8c33502e1 0x664126428981fe 0x5de16b8176849b) (w 0xa56466856311ed 0xa66436856310e5 0xb56486855f11ed 0x2a6a171c6210fcd)) (q (w 0x9a2174c67b0c6e 0x93c2aa426985f6 0x1ffa127c613149e 0x2432178c7f90ac6) (w 0xbaa181c8cd0aca 0x84c59440098012 0xb7e16f82c4863b 0x2a22082c0930209))) (q (q (w 0xb84348433789e2 0x17ca19cc191065e 0x10ac32b417b82f6 0x4423433d885a) (w 0xf9408083e286b7 0xcbc16b87f68203 0xd9e3d0869086bb 0x323a1b5c05f10f9)) (q (w 0x269c103436f891e 0x218a1bbc1cf0e3e 0x744107437b839e 0x18dc27f866683a3) (w 0x37146558a5886ff 0x211c0438e890292 0xe065708a5a8293 0x32720a4c0ed0291)))))) (q (q (q (q (q (w 0x3ec0e6438389be 0x4ac1264385948e 0x1be44ec805704e6 0x12bc35486ab148e) (w 0x1d5c1538b7302e2 0x3ec38986b5128e 0x1e1c17a82f901fe 0xf406d87890efe)) (q (w 0xcbc16e819f0c4a 0x9ce1bd8a0e80af 0x3fc15c800b1ac1 0xf2407e84b885eb) (w 0x16dc17a80130e6e 0xd46f081d909ae 0x20241088b81168a 0x240c110832f170a))) (q (q (w 0x15c43180f911ee 0x2c48188dd01b6 0x1ad40b8803d0572 0x67c3c48713054e) (w 0x1dfc4948947026a 0x15a01ac2dd0c4a 0xe2202bc2b90016 0x2d94503800f001a)) (q (w 0x30c0d5864d0c66 0x365c2f48b750d36 0x1c743b9840b076a 0x1b8437286e70de6) (w 0x7646b081e10026 0x8445a28de117ee 0xd64311850b006a 0x1e1c39482f30ca6)))) (q (q (q (w 0x251c5b98929026a 0x36c07f82210efe 0xa9c0b882b90016 0xcbc35a8b850e26) (w 0xb7401e86250f12 0x188429c8057033e 0xf144a087ba81fb 0x102c6cb8deb04de)) (q (w 0x1b9c3bd86f30ee6 0x35840f080130dc2 0x2d146f08bf703b2 0x188401a821116fe) (w 0x21643ff883d1702 0x2dcc494813511a6 0x3e4110877f128e 0xae400580db01fe))) (q (q (w 0x2e1438982a702e2 0x18943c4832f0d6a 0x15c0cf82dd007a 0x137c11b401381fa) (w 0xf617b8088806b 0x2f9a06dc28b1469 0x13444c740fd8e26 0x32b209ac19905fa)) (q (w 0x113c28a422189a2 0x2184014833a846f 0x14341ef4029861e 0x8f4120854a85eb) (w 0x1de03b81d0847b 0x3a720e8c04303f1 0x6a428e424181fe 0x101408742f789f2))))) (q (q (q (q (w 0x17e411281ca821f 0x11146e141cb8be6 0xc3e27a8e5a85f3 0xa219dc9650051) (w 0x108475343138626 0x21f4125c3810496 0xdec16e82db112a 0xe0631081490fce)) (q (w 0x25940c189c317d9 0xe1e2c183768307 0xe041258b0310f9 0xa540a487e706f6) (w 0x23dc1c388cd0752 0x15b41bb424b8002 0x79c0c143778496 0xea447b837b83da))) (q (q (w 0x40c1bb81d9150a 0x40a487e705b6 0x41bd83768703 0xdcc070838c86ef) (w 0x23342c1827300ee 0x413a81e50702 0x233203bc3770496 0x60c02183811c7e)) (q (w 0xddc125800100ee 0x78c0f4818280ef 0xddc125807710fa 0x3845f640778002) (w 0x149c2b38cb08307 0x68c41183208497 0x3dc0be41a38c62 0xb9c10e40f7862a)))) (q (q (q (w 0x5ac64d831482fb 0x290c5b3416b834a 0xc52139c2d7033e 0x25440aa42e78686) (w 0x3502143cb6f050e 0x14045c7431585ba 0x21c60187348643 0x43e27d810e810f)) (q (w 0x17140ed8b570dd5 0x1baa1b9c335048a 0x9142e281db1762 0xeec1f44245866a) (w 0x10c02082d286ef 0x211c03b802886f7 0xe065c3802880ef 0x13521c3c1490fcd))) (q (q (w 0x4469438b9aa2 0xe464a386fc871b 0xe7e79482310419 0x83667e8d030419) (w 0xad21a5c1250695 0x12a21d2c29f01c2 0x3cc61e43a789b2 0x8941b243ab8052)) (q (w 0x1b543c887110c86 0xf217dc2fb0d9e 0xbf4139403d8652 0x6c40c4427389a2) (w 0x2b2c6f78ac8875b 0xece247849a8763 0x2cc20b2c14f02c9 0xac401443b59622)))))))) (q (q (q (q (q (q (w 0x2ba4154864e8563 0x612154c633091e 0xd540c341858cda 0x29ac0b641878142) (w 0x3740a9818716f6 0x54e6a6884681bb 0x249c07a802d1b21 0x187424b814482db)) (q (w 0x61e0a98830828b 0x2dc059822d0131 0x3c00680088133 0x276361809c8013) (w 0x5da116c5bf1a69 0x2c38686cf18ae 0xee60c882d70572 0xa21ddce3d0051))) (q (q (w 0x93442143c181e6 0x20fc41882b90016 0x1b5c3ad86d50e22 0x136426589fe849b) (w 0x12bc07f80d8878f 0x70408885248797 0xf3623a80088223 0xce21eac6ed1d01)) (q (w 0x38444d433985ae 0x7162ce81c487b3 0xfa608f81250e69 0xb7c10881dd02ed) (w 0xd7c164826704d6 0x1c4c35a86d706c6 0x49c417803106ce 0x20fc0118833033e)))) (q (q (q (w 0x20ec342883101f2 0x1a0442185b90d06 0x19b44248af5107a 0x4543e541dd908e) (w 0x45631e862b03ba 0x3aca0eec0db18c5 0x37c2164c7a914fe 0xec401442df89f6)) (q (w 0xec66e0883686cf 0x33c441b8249015d 0x20f431e89cf1072 0xf04057c84315ea) (w 0x2b6c41d86791092 0x22ac640424999a6 0x65c3e587a91946 0x63412487ed0326))) (q (q (w 0x2aba124cadb1076 0x13444b784d70342 0x20f42dc883b0fda 0x1b321f8c84915ea) (w 0x49409d88390722 0x38a1c8c02301f2 0x118c3d4809f04a2 0x31bc4b88837089a)) (q (w 0x2bd441e8839155e 0x2b6c41d8cd31086 0x283441b40e39092 0x12340d089e109ae) (w 0x20f42dc839101c6 0x39c3e580cf15ea 0x212405780f10e5e 0x9241f88d031076))))) (q (q (q (q (w 0x334c4218adb0cf2 0x247c28b40af990a 0x39e678884881c7 0x1f2a078cccd18ed) (w 0x8c06789af1262 0x9460578c788493 0xa21c8c1211089 0x3c442243f192d2)) (q (w 0x1cba078c849015e 0xbbc09043fd823e 0x100e057884507ff 0x9f61be827d06f1) (w 0x315a1bccd4f0051 0xdf60698bcf16e2 0xdf44ec8dcb0399 0xdf41c0882e86fb))) (q (q (w 0x20740618c2f09a2 0x32d441f88330326 0x1e2436b845d0bd2 0x20dc6a087870eae) (w 0x8c05788450806 0x194c55784db09c2 0x1e465440c381e2 0x1cbc10a81dc86fb)) (q (w 0x77655981a50406 0x1d141b1823d095d 0x404155815a8407 0x7dc0a780150432) (w 0xcc4169818b095e 0x1cc438b8203064e 0x2f2c18086ed0dee 0x20fc4198831033e)))) (q (q (q (w 0x1e243898427080a 0x1d5c394877f0eba 0x20f401186250f0e 0x6c4555414f8fda) (w 0x111416481dd029e 0xe8c1e183c50872 0x1e1c394812700e6 0x123428180230c4a)) (q (w 0x2dc6318082829f 0xf1421c81b10107 0xa4c20182f9025a 0x13f423f810683bb) (w 0x12c0d88189016e 0xa4c0ee83cf008a 0x100c41b82f90592 0x18943c387290746))) (q (q (w 0x10041ad41f78046 0x1d5c3298839155e 0x85601186250f0e 0x2e1405b80951615) (w 0x30bc19f882f0362 0xc9c1e780450c0a 0x8545e581f703ba 0x20fc41987ed0326)) (q (w 0xbe43ab87890d6a 0x100c41b82c90526 0x3c431287870e52 0x2bc42283a30046) (w 0x2c402281b683bb 0x7de17c8091154e 0x20e17c81b70105 0x41c4a881570301)))))) (q (q (q (w 0x11402580b708fe 0x7740dd81f70106 0x20dc17c82c90526 0x1ca41d1812d0806) (w 0x2bc42286250f0e 0xe8c41e8b9b0046 0x3c4312877f0eba 0x20e01180af108a)) (q (w 0x41e3f68319073d 0x55e0d88a490326 0x7f40c0c34304f9 0xf240ab884306e2) (w 0x944423835b1072 0xb243ab83590362 0x1ca40418403106e 0xe8c01186250f0e))) (q (q (w 0x6020abc0af108a 0x210c1b881fd0362 0x1e1c39482c906b2 0x2bc42280230c4a) (w 0x30c28a4181908e 0x11740d881070326 0xd6c41c83c90302 0x20dc1648757108e)) (w 0x1e1c39480830806 0x21141d180230c4a 0x107815e 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979533911),(1,6287762397439269974667862101508100),(3,1157564208629350464),(4,131956026753228),(5,1491011),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(9,2576165633193640807843323886100505),(10,1072074209974613004888471445509),(12,8486403099393105141824),(13,5679748152584421537332547559735301),(15,77380587629366376003862615),(17,1376313),(18,139103321989303),(19,8560063959507563290756),(20,180),(21,7181353014),(22,1351813),(23,59243416400319521383055493),(24,1144014372185055295),(25,4772513297729498170630211276337890656881213469),(26,1720444883154165807),(28,84627500849881825581146119),(30,37781330205429911982964758),(31,13577884560991651110985),(35,96716463925156631978287136),(39,13909308950172276285465),(41,1961803823414759016182111563419314598217376360053566750724),(43,2576165633193640785307732891901977),(46,122060220309636),(47,15101255863),(48,123708950970513),(51,14899929286),(52,124826276893188572544688153),(54,15237474523479364001817),(56,936859236700397701),(57,999917328870719671),(58,950370032562618505),(59,1135013217291935831),(60,132506655056079),(61,31133418946813199999639584),(62,9371981927318366920809),(63,14631493838),(65,69520577301269607986503705),(66,8855337961076086874140),(67,945861487011872832),(68,19647332235249631732432918),(69,8486403077402872586264),(71,1062963875027230853),(74,14647043593583743614985),(75,140754468741339),(76,515044717463179285298995593348),(77,9334867719357222166601),(78,1765453937969848326),(82,1139521218791415944),(84,17114554525),(85,8855337975369738035254),(86,127558517137613),(87,16711688360),(90,1139528366354800704),(92,513182699754896265354874107342859243036680),(94,2435096331165020241924),(96,864791192133902361),(97,58336869411374714671308825),(98,15503646901),(99,11275280471),(100,118211594543254),(101,1153061707239088283),(102,123709756727446),(107,67132504438017907927222610865932206109),(108,67297846542059583611342566561849425926),(109,132503634845841),(110,77077212170040840950014097),(111,1044949476249731207),(113,240188175866946180767973294100),(115,76772988160501108255154249),(116,1153060607929049303),(117,65803925514002631188444720421774032925),(119,4612122917624860639254),(120,12953387134),(123,58337644386327981664075912),(126,130870906009264021897150496),(128,99143871166973854233985028),(130,7564070381717485133959),(131,60151180725713167427837977),(132,25994340335139282386731012),(133,1017926228882399405),(134,1153045214564843665),(135,9445881515601102069975),(136,9445746395516646203537),(138,1139547609352175767),(139,4464580488032411901977),(140,9445818460806795747517),(141,108210962388052655999623236),(144,14362673273),(148,106115691372725),(149,14093884491595690663998),(152,99515802632216),(153,58492684702407144246499531251719020567),(154,37782510891631169438613533),(155,968382234062151812),(158,10330428900450345598981),(161,114362699554969),(162,1067469123385524405),(163,3837386685925652897799),(164,138550613057660),(165,1139516821147631763),(166,38385793119740826197688342),(167,328067928913083323182622080118547276177433),(169,1134999475543613501),(170,8191210155471317213326),(171,60151180725702171841757209),(172,140203907670151),(176,14631452878),(177,15570739333),(178,85839452097665674579779596),(180,9298023808193461977243),(181,58337681410420518612508813),(182,1482885),(183,1153045212618465337),(184,93696437038099775996960815),(185,140204713058509),(187,3568500366793346693032449944603238202729480198),(188,981900731069595794),(189,61147003104704681136526135748672733228),(190,138001394286764),(191,279805582297442755326731616278),(193,1135006621899997308),(194,140204713124062),(195,1135012670489198653),(208,1818839),(209,77380661434356521609207996),(211,139104396042404),(213,12101532537847171063878),(214,108202919607636518232317959),(215,106390084321065883868069917),(219,1035942826683719814),(220,36573843402994766265679897),(222,1153045213155139729),(223,631424382291869182459486142654),(225,19596091396),(226,172884213875453066930966378404622432133164),(227,140204713058526),(228,26296719413552718383620116),(229,61146779990770191806619569453269368848),(230,36573843218329037118291988),(232,1035927981531652233),(234,8855482114751096569990),(235,99143871166977702927867974),(239,140202833797270),(240,1324114368627269638),(245,1153045214363574432),(248,14430085268),(249,9372026984761090752713),(253,96718234826097957221376017),(254,139104395731118),(255,1035941177416278183),(256,279808000370424893023302664236),(257,36906908611574879705556404034992898279518467522589),(262,110511455780977),(264,37480611392548597035008028),(267,12101951378661038481481),(269,14905541226988472623148),(270,12483674284),(272,12987070831176628543513),(275,126034501461787381667758092),(276,93696215424967663081955350),(277,12819341489),(278,314470925711982435748956061728),(280,103364831715475),(281,12282405017),(282,7047228246642347704352),(283,12986944728737727979552),(284,1148541613930717359),(288,84627500849890621204365319),(289,1148557009375387855),(290,1052364497245899770231645462575),(291,963836846482661433),(292,84631006150122485269848093),(293,132506654777517),(294,46694001605669799985731527470085496861),(295,77078282337941882249027756),(297,1153061709117382719),(298,1961803823506102849459480448224586518935529353112981790726),(301,139103321989289),(302,13208440776058034905161),(303,12987070831176427577376),(304,8191178622027387027601),(308,96718677547953526489161745),(313,2535581004224481941993117024755737),(317,3579060206902842753046),(319,446468079780826202061856857903898064109634),(321,14698602646),(323,67102504229049476595196046),(324,31132533331943280693420039),(330,9298194951023394496617),(331,1144032512986611838),(332,8486403093895547002934),(336,115465919361877773749305422),(339,96718751334929271772938265),(340,9335115477817383887013),(341,14647376863807211249673),(342,1040455223410835663),(344,12617924756),(350,13154820243),(351,14020088508101261893661),(352,122609976590533),(353,8855504620655411175605),(355,16711950460),(356,812139445968763995679974015001),(357,170982581846078),(359,77077913376038260135559344),(362,9298240003512342618217),(367,9408843898520101028008),(368,14130498728526183071776),(369,138548666638360),(370,1679508),(371,106115691421853),(372,1148550411634614491),(373,131951194325124),(374,123709488251015),(375,1761481),(376,8486403079601895841820),(378,812120101421615684088811274308),(379,140202833739933),(380,126457260597391),(381,84931650928313030515466272),(383,139104932995273),(384,12987079838376621506589),(385,9298239987019668201577),(386,140750441652369),(387,5152328798668263857952305454391436),(390,116011832492164),(391,9445881516150522241184),(392,77078171504325911844724856),(393,16980123837),(394,13872496541111801094169),(395,314470925933311835586848563217),(398,1135012671898640540),(400,9408956492909435781240),(401,65803925514002631188525785215066701853),(402,4685896367175817945110),(409,6653437518339196800118881595760708),(411,1148541614467727495),(412,38387453349227657217417241),(413,12953559214),(414,210015244394575),(416,3568273057008844520987282489614879135558271005),(420,1085494518420717773),(421,127008023134343),(422,13490167955),(424,9445881522745175892149),(425,14429618309),(427,628940642424331266672850813070),(429,92367299223639),(430,314467903028403933861705359382),(432,96718234826099057001496593),(435,1153061705292710033),(436,84627500890423567606530065),(437,1135030815584911414),(439,1794249),(440,1157564203730337856),(441,8620910540316525224013882689249327),(443,8560226112736668975239),(444,1761433),(445,104465886683271),(446,72845713664088188186992745),(447,140754602909886),(449,15237582618668124790857),(450,551277541094890581455194688992101229813766),(451,138550612819992),(452,109411205955716),(453,479138177808791629520348145693450481958940),(454,1139537163924217958),(456,16644751528),(458,1139523419156750481),(460,114362699792517),(461,299615645240548861401681559577),(466,103366241058963),(467,1540284404982276118),(469,12953354397),(470,8191223667918795579534),(471,34155954870289456265691158),(472,60452489658759507140657239),(473,1794196),(474,8560329705973928763527),(475,1148536116574019785),(476,69122147955566191652788911287486849046),(477,2072733),(480,1286293),(483,3579078225696647258134),(485,209530557990172604677963060854804173387077892601733138),(486,8855450585157538005193),(487,1035941177416278150),(488,1035945575865442438),(490,32039854985043497856811012),(492,12148048019),(500,968379483135443008),(504,17114833089),(508,15053020595190753755202),(510,968366288995926148),(511,13490258041),(512,12987070831177568067609),(513,13490462888),(526,4868332964281059952614886513688712),(528,100617462030469),(538,13577312602189103489072),(552,9150490364358582894712),(562,1035949974515990728),(599,14905446628856040898589),(609,123709488177287),(617,262472305979671133941301526556),(627,311992929939422362203222278210),(652,8194885799887981708993058270806048),(657,9445818456958974943392),(661,136901345820820),(700,1400689310483095607),(720,1639371844329504812),(721,1639378441399271468),(730,1135039063399170220),(737,1720444883556900943),(747,2695489),(749,1080990367828877417),(763,15680241429891399680048),(771,99139665507500474692583432),(797,1017933926738911410),(799,36573843258877928788131872),(839,1540278906014588953),(840,1720444884026400823),(848,36574175444404036694376480),(852,1751958533056086060),(854,1842008532686258180),(858,3547447),(860,1008926177124515936),(862,8191322758105713942663),(866,3547409),(867,3252501),(868,88514981232656),(872,3449113),(874,3514649),(875,3547417),(876,3350811),(877,3416349),(878,3547421),(884,1769972931565568044),(886,14352044320389790793794),(887,1819512527466643500),(889,14499618272979467206722),(891,14942340130748496445506),(894,1720444884026662999),(905,3547457),(909,3318085),(915,14430052500),(916,3514697),(919,92368775725188),(920,14610298737421724516418),(930,96717644530288698296041501),(939,3514721),(942,3383655),(943,3449191),(955,140750441848977),(956,3481969),(968,3416445),(971,14130714927699797540944),(972,9798992004),(985,1117012568181407864),(996,4685909891719199383577),(1001,548888),(1032,140752589545632),(1033,130857387614409),(1034,14631420108),(1038,12987016787980898795549),(1040,138554573168781),(1042,1794244),(1064,9445818464106941522125),(1103,139100905013276),(1114,1116972980930379896),(1164,1540287703718486089),(1168,104465887043734),(1169,761192459732680849),(1172,3383639),(1174,3383607),(1176,693275741660924309344107044884),(1177,1720444884228038718),(1180,140754468946161),(1182,69521425950599287018160262),(1187,3383679),(1188,1013428127551529110),(1189,115462211281029),(1191,1134995625105686592),(1192,12953575596),(1194,13490135187),(1198,1116981226327769152),(1199,1157494381789249600),(1206,1589827299149684758),(1208,38387564200849228897583136),(1214,140200014823574),(1215,140200014921878),(1218,1062973770363863209),(1222,9150485859658302169097),(1225,14094541001),(1226,1153061709319864508),(1227,140200014946454),(1230,11437526296993122934822),(1232,140204712927420),(1234,10268876828),(1236,127008694263955),(1239,11275542677),(1244,140754468872380),(1247,262470492037476332793191841836),(1248,968374537145360519),(1249,12617949331),(1251,8892375605650314879142),(1255,1761428),(1257,76171182140357687318487176),(1259,1153060609606459549),(1264,118211594494087),(1266,7305658333200229924999),(1268,140203907670214),(1276,116010759012502),(1278,314470925933212750347128668192),(1287,127558517072036),(1288,16711483464),(1290,2271904730338006202848682145497134),(1294,3449161),(1296,257520848017045989606123896840),(1298,38387195238940657437827097),(1301,139100905971886),(1302,100617461989524),(1307,100617461874836),(1309,3514711),(1310,2810167),(1314,240188780772618394743259725856),(1315,14942159953224739758086),(1316,12987016787981905764384),(1317,9445818464106941382829),(1326,11437553318590417256473),(1329,257520848017045989605989679112),(1330,1080956276055875657),(1331,17114833137),(1332,76169411045732989051043988),(1333,103915996954781),(1334,279807698323500492044639010848),(1338,99517749108884),(1342,279796514173059892656782622737),(1343,756683907134595081),(1345,864776896871931929),(1347,154487222747158),(1348,122060220809351),(1350,140754468380829),(1354,160950945523554989120541605908),(1358,1720341),(1362,15237582615368918556697),(1367,1144031964371361887),(1374,986391683225854100),(1376,14899929238),(1378,14430011540),(1379,96718677547953526690521113),(1382,99136086640974748803276808),(1383,7674638264415596716168),(1384,1720444884228038750),(1387,6936754982421794029713),(1394,2040009),(1395,5030607084601024522464945716666390),(1396,137454457340082),(1402,2040039),(1405,9408979015306290380975),(1411,1139548159779283132),(1416,1044962122310688903),(1419,124807187701924),(1420,1540278906014343187),(1421,99136086640974748669124625),(1422,124806717800596),(1425,108202919607636519171989542),(1431,100617462079638),(1433,111225861422538290866479152),(1435,999899734335553686),(1440,104465887043719),(1444,1153060609674059945),(1445,84627205701971148200394772),(1446,1153061708514443436),(1448,5756068777312087449624),(1450,1153054010859307215),(1451,13208337187765825708079),(1452,139104999669933),(1461,99136086640987943144554504),(1462,1153061709319749822),(1464,14647012062339038109700),(1465,1720444883154198590),(1467,139104060145843),(1469,1148517422460141725),(1471,139102919516317),(1472,118209647976595),(1473,4685909895569302077472),(1474,11437260579666835742739),(1476,14094344349),(1481,14429888669),(1482,140204713017569),(1483,1117015317564457080),(1494,614081131044552414554169155704),(1495,1117010915222388856),(1496,210015244132399),(1498,84632740355712052774510600),(1501,9298127387684947132540),(1503,108211847831768195266109472),(1508,1139516820879220900),(1509,12986944719391476154397),(1511,168797668150216573936684183442075429158916),(1514,140754468438195),(1523,96718751605150747711701024),(1524,108312969494662),(1525,99135754568056224505602065),(1527,3088713),(1529,118210654806173),(1530,8191322758106854899847),(1532,109413554888838),(1535,277331515939624790701357154348),(1537,1720453),(1538,9150287690829337731133),(1539,968389382095954055),(1540,15975173135897138233376),(1541,122060220711062),(1544,1860020734723022870),(1545,1148550411030372524),(1546,2109568691251464602314677927723016),(1548,107761938514052),(1554,12101951378659562012680),(1555,17114800369),(1558,122408425186410819356295234),(1559,119688342092277903713206338),(1562,8855446076609772716231),(1563,138000857333908),(1565,99515802632220),(1569,1071984270166999111),(1570,118210990350469),(1572,1044949476249747589),(1578,99517749117085),(1583,100616454529047),(1587,140202431144134),(1589,12986944728737324933137),(1592,16980582625),(1593,17114800353),(1597,1139543211977195728),(1599,17181245560),(1603,15570632824),(1607,1720521),(1609,1466516),(1618,279807698175895011507852148768),(1619,1720444884026351671),(1620,1035937876733272169),(1623,14094237849),(1626,1080973873006977129),(1628,132506990731428),(1631,227054990180374),(1633,12148162693),(1637,99517077823622),(1639,7010587004609248796804),(1644,31435871731111196889497625),(1645,1761476),(1646,1540287703248609302),(1650,84628386334138555909193748),(1653,1040453574143393927),(1654,1139543212446990500),(1655,15200626076827186176032),(1656,4685981958111478079561),(1658,9445818456959444689056),(1662,13490167941),(1665,1286291),(1666,14430085321),(1669,13577312605488242360365),(1671,9445881521099398504670),(1672,140204713058479),(1676,9445881516150522241214),(1679,100617462030484),(1682,14631420101),(1683,2039977),(1684,8191322758109539254407),(1689,1697904892972556313),(1694,14899929111),(1695,1135039063399170237),(1696,1693419987928686648),(1700,1761413),(1703,14429888665),(1704,1585320401457225760),(1708,72845344589573134576918664),(1717,1080990362527146057),(1718,140203907670182),(1725,1139538264241643693),(1731,8560329705974398263431),(1732,869298644213735593),(1733,119687567288493311217205314),(1738,12148088985),(1748,1071984270166999175),(1750,1697926886091186270),(1760,4685981958111276752969),(1767,123709488234656),(1768,33853944816841031409844268),(1772,2535563670948496279326200072478766),(1774,1540287703248461831),(1775,96717644530288698027540505),(1777,14905446628856175190060),(1778,18610672720312785016853349397329739785),(1784,119860593524904),(1789,17114325164),(1795,819738703185846329),(1803,103366375415977),(1813,299612925157333125248449970201),(1821,76171182140333495109787796),(1822,16980025501),(1823,905329640121639048),(1829,1720444884227702831),(1844,123707340300436),(1845,1116993323036344440),(1851,9150598490336890331256),(1854,1148554259388268664),(1855,9150337241971252297848),(1858,255041944922841821393214185492),(1859,1148557009375387829),(1865,140204511453359),(1868,9408956494009484279928),(1874,1396207697464320022),(1875,1135007721545826428),(1878,1153054010859167904),(1888,1044959371854258309),(1903,8264843959344669401113),(1910,911162256478245234053829091376),(1913,84627500890423567606513681),(1915,139104060465340),(1917,702645111263600673),(1918,9445746397715132317841),(1920,15089945617330784911409),(1938,15571107973),(1940,846764701413154949),(1941,15503794340),(1942,62568921720526574835605640),(1943,139103389196452)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2540097 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x142c2f486950609 0x1ca41d182c90ca6 0x8c07886250f0e 0x2bc4228403106e) (w 0x41c26887ed0c7a 0xcf4099418182ae 0x1bf401a84ad142a 0x20fc4198839155e)) (q (w 0x1dfc4a389290ca6 0x18943c387570e52 0x1dac15040358046 0x4ce227850d0de6) (w 0x77679482310e5d 0xb9c04683fd02d5 0x1440dd81dd01ee 0xd41e4813307ca))) (q (q (w 0x134426487ed0302 0xb240ab81ab020e 0x20c29c8403106e 0x1dfc3c389470e52) (w 0x2bc07888450c4a 0xe8c41f80231066 0x20e5fc8028806b 0x12341e4808d8936)) (q (w 0xe3c17a84a681e3 0x1fb401480f30942 0x3c441c835b09a2 0x1e1c394877f1252) (w 0x8c57a88450c4a 0x7406a40f18746 0x1b1c04a83e30282 0x1cba06acb191b16)))) (q (q (q (w 0x20e41e48b8106a6 0x20fc41980f301aa 0x1dfc49487890dae 0x3c428b84550a26) (w 0x1ca40ae8757033e 0xd441886250f0e 0xe8c0118af5108a 0xaac1f140d58052)) (q (w 0x2b14617838f17d2 0x54c15b8e871092 0xe8c41f883305e6 0xe6c42185130e52) (w 0x145c06a83c908aa 0x18943c3875701e2 0x67c57a88450046 0xc206ac0351062))) (q (q (w 0x18844238e87018a 0xa404180d51c56 0x3c41cd88430792 0x20c457a88450046) (w 0x2bd44228121006a 0x71c0b982de81ab 0x195410140f18486 0x3de5e586f709ce)) (q (w 0xd6c07b8e3d0fd9 0x20cc2a18bbf0052 0x1e2438983a3107e 0x1e1c3ab877f0eba) (w 0x211c01188310c4a 0x41e1dd884681ef 0xf6c28b84bd01ed 0x1e1c3ab80d5107a))))) (q (q (q (q (w 0x20c40cf80230c4a 0x33c5624133806a 0xe3c0998bb482a7 0x1e2436b835b1072) (w 0x20c40cf80230c4a 0x136c07b4133806a 0xf7c5328e871092 0x20f40cf80290266)) (q (w 0x18943c3872901aa 0xe8c01180351062 0x3de1ad8839108e 0x3e4169814f03fd) (w 0x73442483270062 0x1bdc5e780f10406 0xe8c41f88330996 0x1c4c06a883d07a6))) (q (q (w 0x211c3bf875d0f12 0x210c6a8835b1072 0x145422785130d42 0x1e1c3ab819f01ee) (w 0x8c01a88310c4a 0x552099c05500b2 0x377c6f883270882 0x2cc13180db0126)) (q (w 0x1fb40d28b7f016e 0x35417c80510266 0xb243c4871307a6 0x20e442383a30e52) (w 0x1134350884306b6 0x1d5c0cf80f70a2a 0xd441886250f0e 0xe3c0a940938046)))) (q (q (q (w 0x20e404983e30282 0x1b5c0cf83a306b6 0x18943c387290f12 0x188401180351062) (w 0xedc4c98df0806b 0x1a42049cc67091a 0xa2059c77f128e 0xf040c340d59726)) (q (w 0x11ec63d40db8c7a 0x4ce2828b4c81ef 0x2e0c19389210061 0x332c3f6812509a2) (w 0x119424d84d701e6 0x212457a83fb091a 0x353c3e5819f184e 0x53e05788310052))) (q (q (w 0x31144f082bd0e5d 0xa40a7848d0726 0x1234657414f908e 0x2d04282803082a7) (w 0x20c4011835f064e 0xefc0494031815e 0x2b445248849106e 0x1c2c38889470eae)) (q (w 0x1fb426b84d10062 0x3d40798ccb00ba 0x54c3e5819f0052 0x210c246849b01b6) (w 0x2bd441e8847029e 0x2aba018c0af1062 0x100441780f9132e 0x1b443ab89310276)))))) (q (q (q (q (q (w 0x20e4011870f0e22 0x1d6c26e840080bb 0xf1c36b82fb137e 0x20bc08183290492) (w 0xd94193823f1682 0x3bec268805d06be 0x3cc66587cb0fda 0x20cc06780db135e)) (q (w 0x2bc418883f0046 0x14aa049c0291072 0x24c0a7c0291926 0xc6423840b0062) (w 0x37c2072c0e50051 0x123456080c909fa 0x494665802882a7 0xa20a9c03102a6))) (q (q (w 0x93412441559242 0x24841bf882f0cea 0x1741fa835f064e 0x67c01180290126) (w 0x2bc06d88391062 0x33c05487ed0976 0x93433a80ca82af 0x62c417815b0492)) (q (w 0x1741af83271242 0x3841fb87ed014e 0xa404980f31996 0x55c6f884270a0e) (w 0x20e4418819f0046 0x17605780cf01b6 0x59c28b84130125 0x36c418819f09a2)))) (q (q (q (w 0x1b3c36d80af019e 0x3cc3f686d70eb6 0x133411a40a78052 0x2abc01480931242) (w 0x40c02e882f1092 0x20e4053813b01f2 0x20c40cf80cf0046 0x26bc3e58153015e)) (q (w 0x273c018c031108e 0x24e2818df080bb 0x53a053c29f0051 0x2ec42fc40318062) (w 0x3bb41b140cb8b82 0x1e143bc87890e26 0x54e000890281e7 0x45e1d48563022d))) (q (q (w 0x21120abca830399 0xc6c014415b8b06 0x5ae157802882cf 0xa20c0c2b30051) (w 0xad401440ed81da 0x6ae15b8028830f 0xa2070c0e10051 0xa6c01440f581ea)) (q (w 0x77614e80288377 0xa20fbc3090051 0x73c01442158616 0x74e0e98028839f) (w 0xa2118c31f0051 0x28b4014423594d6 0x8fe53a8028847b 0xa2121ca690051))))) (q (q (q (q (w 0xd4401442499456 0x9465978028849b 0xa213ecb170051 0x2e240144293963a) (w 0xa765c080288537 0xa214fcbc90051 0x252c01442a197e6 0xabe62a80288557)) (q (w 0xa2159cc3b0051 0x1ddc01442b593ae 0xb266228028856f 0xa2169cd1f0051) (w 0x2a3401442df9b2a 0xbd6210802885cf 0xa2182ca370051 0x38fc01443099b12))) (q (q (w 0xc665bd80288617 0xa218dce170051 0x3b04014431f9af6 0x2960528028867b) (w 0xa20b1c1630051 0x26c014416f82de 0xb0e16180288137 0xa215ec2bd0051)) (q (w 0x4a4014433f9386 0x8ce11980288253 0xa20eac1d50051 0x4c4014410b8216) (w 0xd4666180288263 0xa2062c0c50051 0x30dc01441498292 0xd961c3802886b7)))) (q (q (q (w 0xa2043c0870051 0x60c0144381874a 0x92e12580288307 0xa2154c2a90051) (w 0x51401440dd81ba 0x5b60b68028828b 0x22d2014c3d90051 0x187a032c06500e2)) (q (w 0xf32038c63903ba 0x2b5c18c438788d2 0x7dc0c34319846a 0x16e405941f783ba) (w 0x2524066800e8727 0xe22007cd05017e 0x13cc03384c30592 0x3e246849b001e))) (q (q (w 0x19aa05fc1a919e9 0x1892066c66306da 0xdac46e436d8ac6 0x17c05a436b91d6) (w 0x20446924389804a 0x336c0da868b01d2 0x6d61c4886f10ce 0x2344438812702a9)) (q (w 0x22520dac36b036a 0xcd40da800100ee 0x5820dac3270662 0xab624682ad09d2) (w 0x12341568a89010d 0xab616b814c810f 0xcd62c181cf0a6d 0xe5c1f9857f0721))))))) (q (q (q (q (q (q (w 0x12344aa80750286 0xdae57288448287 0xfbc20d843902f1 0x18641cb8583130a) (w 0x50c4aa8075091e 0x4310814880eb 0x1d457288451072 0xdda03acc8f091a)) (q (w 0x3062006c00d08d6 0x37a0a1c397057a 0xaaa006c00d08ee 0x50a0a4c33d0c32) (w 0x15ec0a48397001a 0x5e2006c397104a 0x14da0a1c491091e 0xc2a0a4c5a903a6))) (q (q (w 0x1a5a035c84500d6 0x18417b8009072a 0x1f0c1b78387037a 0x6440cd88e9100e) (w 0x1f940068893033e 0x37a004c18d00ea 0x33f468188b502b6 0x23a41b78387072e)) (q (w 0x1ac45a40df801a 0xe642b583d080d7 0x124403580051e4a 0xe5c24c80610c32) (w 0xdbc1c3800f031a 0x1f0c004800d11d2 0x1f9406f8807031e 0x1941f5400580ea)))) (q (q (q (w 0x28c5d682870882 0x4140a1406188da 0xd340308499041a 0x634006890b072e) (w 0x201c0ce87c30012 0x1d43f280050326 0x12840108450800b 0x261cb82bd072e)) (q (w 0x1c9c16480e105d5 0xc2c4224021801a 0x72443d40618012 0x128424c80cf13f2) (w 0x141cb804b009a 0xbbc46d80611126 0x161d180750fca 0xe5c00280830941))) (q (q (w 0x29420d89d2800b 0x21140068397066a 0x241cb815b07da 0x16c46fd4005800a) (w 0xdf41a48df08013 0x2a24041404b9952 0x126c279848d00ce 0x3462032c48d00c3)) (q (w 0x194090406b8cf6 0xde01b86ac80eb 0x24a025c04b1969 0x2fbc5f5409389fa) (w 0x12c41c40a58c4a 0x1884083404b818e 0x210c1b889b881bf 0x1884423831306b2))))) (q (q (q (q (w 0x8c06186a0820b 0x37c3f68193106e 0x30e08280751076 0x33c5e78217093d) (w 0x3e402c80551696 0x1b5c3948c0b0172 0x1e1c26784cb09ae 0xe6c35080350f12)) (q (w 0x210c65a845d062a 0x20cc011883f01e2 0x211c0638839091a 0x1fb40c988370c42) (w 0x20c403a883b01be 0x1cc41740f18186 0x1a8402b803509ae 0x64c011883f0aca))) (q (q (w 0x25426b8322820b 0x1b5c3ab813f00e6 0xd43c48787105e 0x8c41f862500ae) (w 0x69a083c1931066 0x32a402585a50552 0x4144218621108e 0x30c41880f11092)) (q (w 0x123441b80df0fda 0x1d441d80c71072 0x42401d86068097 0x34c0688107025e) (w 0x15c3c38729019e 0x20e424680df0fda 0x8c0258625018e 0x3c442480c31062)))) (q (q (q (w 0x1d441d8837107e 0x87c10e41079066 0x80c327821b0c6a 0x7d40f7883d0492) (w 0x23c37b872f13ca 0x16ac05d844f07ae 0x24c084851508fe 0x16453f805509ae)) (q (w 0x1cc093815700a2 0xc0408381411796 0x1c4c36b875d0eae 0x1e243bf8787105e) (w 0x12c3128057006a 0x3c442481051086 0x20fc0c980c31062 0x20e424688330046))) (q (q (w 0x20dc3108847018e 0x37c3f680751076 0xd41bc87ca806b 0xd61ff80c71072) (w 0x123427e850302c1 0x12c08a84b28097 0x12e01a8845091a 0x20ea02acc731091)) (q (w 0x2114025805d00ca 0xd4643404b806a 0x15fc12e883680bb 0x20bc348879b0ebe) (w 0x12c41c80af1062 0x211457a883d0b72 0xb844994073806a 0x333c3f683270322)))))) (q (q (q (q (q (w 0x8c0a7816d0782 0x2bc4188af5107a 0x1f2c0dd8035108a 0x17602e80730466) (w 0xd4422868d0c55 0x53a02ec05d1086 0x2114057805d01b6 0xd44228055006a)) (q (w 0x15601a8845058e 0x7e34082ff003d 0x210a02ec03518fd 0x33c4508401f803e) (w 0x212402e86811086 0x15441d8031030a 0xd44228af5107a 0xdaa02ac04b1072))) (q (q (w 0x19b40734073806a 0x20f4638862b1076 0x20e401a884515ea 0x7c03988370096) (w 0xd4422804b1072 0x210c03983b0803f 0x17433b868d1092 0x135c00f80311076)) (q (w 0x20f4025883900aa 0x7e01a884515ea 0x32a018c4870219 0x1e143bc877f128e) (w 0x11e023863e806b 0x7a025c32f0e89 0x13dc77e405584ea 0x1ce27487b280bb)))) (q (q (q (w 0xd5a03ac25b003d 0x40c1ae408f8476 0x2be491801e8127 0x22d2061cd87003d) (w 0x31e00f806f00c6 0xc6a058c2630162 0xb8a065c2510492 0x381a06dc7d90002)) (q (w 0x37e01187d105a6 0x37c09889c101b5 0x1f4470380230376 0x37e31087e48047) (w 0x7a073c57d003d 0x5c01b40f18636 0x42200bc3e707be 0x2dc407540378076))) (q (q (w 0x50409d8bcb00b2 0x24e201dc6d50eae 0x1e5c32c40599692 0x16e416582c481d7) (w 0x1a1c02c801e820b 0x41e2b9801e80b3 0x7a084c2df003d 0x7b400f410d841e)) (q (w 0x4860e7801e822b 0x7a097c0a70301 0x79c00f413b840a 0x53e30b82b08287) (w 0x23020abcd27003d 0xc2400f415b801a 0x5e6105801e82db 0x61628184fd0d71))))) (q (q (q (q (w 0x23d20dac1b51c95 0x8d20dec5610aca 0x7260dd82cd03c6 0x73e77d8edf0fb5) (w 0xc120f3c0ed1cd1 0x2bc3dc40e581ca 0x44c07287fd032a 0x270400f40af83ce)) (q (w 0x2be07680ae81cb 0x2bc18281991349 0x6ec07240af8226 0xd3c0e4801e81cb) (w 0x6ec1e082af0562 0x44e0f4801e81db 0x65640381910fc9 0x48c0dd811305a1))) (q (q (w 0x47417a80108393 0x6440e4801f02aa 0x43fd401181da 0x554159824282ab) (w 0x6ec0c8801100be 0x2bc07681cf06b2 0x32c3e540118392 0x36c093862106ca)) (q (w 0x652008c0af0022 0x2bc076801102ae 0x17e000886e8023 0x7a057c40f09a5) (w 0x161c00f40cb8412 0x3b6240838681b7 0x612093c2a50295 0x19ec187414b89e6)))) (q (q (q (w 0x1760d9805c830b 0x2ffa0e4c58f1ba1 0x3a408841e78b1e 0x6fe57a81be8223) (w 0x53a0f4c1a50631 0x53e30b823f02fa 0x7a0bec281003d 0xa3400f41ed850a)) (q (w 0x7d6147801e83df 0x7a101c56d003d 0xa4400f42058b06 0x82e13c801e8413) (w 0x7a106c277003d 0x18c00f406f80de 0x78e0f1801e80c7 0x7a0f2c1e5003d))) (q (q (w 0x1414605401f840e 0x83e0908532840f 0x83a10bc0e70a65 0x36c316421b81ce) (w 0x6fa06dc8b505d6 0x182a0dfc3550bb2 0x82c10e423381ce 0x13bc03941ed83da)) (q (w 0x169c1ce853680e7 0x1f0c4c68acc847f 0x175c0fd42439196 0x98212dc7c30486) (w 0x337443d84d701f2 0x9761d4868f1232 0x14c2130c1130599 0x222a131c5270406)))))))) (q (q (q (q (q (q (q (w 0x31243cc4087810e 0x149c0f9843d076a 0x7ce1de88130ad6 0x9d610185271e49) (w 0x62625b82f90311 0x25f4151811301b5 0x48411e40db92fe 0x9de0708798847b)) (q (w 0x9e6166822b003d 0xa0619885c50cb1 0x157c2b1815b11cd 0x74c086428591c2) (w 0x74e0f28043043a 0x5aa143c00d0529 0x271a146c31317aa 0x2d52083c1070286))) (q (q (w 0x48429b428f89de 0xcdc49e429181ce 0x159c42842a389e2 0xb3c525824e854b) (w 0x7041b3424f8b96 0x8e40a780cc8553 0xcdc22180830a3e 0x13c424680670546)) (q (w 0x3360f280808107 0x20520a7c1d3003d 0x7ae29181eb1d5a 0x8e608980630275) (w 0x193201fc03f1189 0x8a126c631049a 0x3c041fc42a385ba 0xabe090813a8557)))) (q (q (q (w 0xac60cf80110f9d 0x4cc6fd85fd0cd5 0x83c14881490c26 0x61a099c0e70a0a) (w 0xdfc40a41498c3a 0x205215ec67b00d6 0x167432140a38146 0x18c415a42c78e62)) (q (w 0xb2616c8340856b 0x37740bb832d0451 0x19cc0d142cb8206 0xb360c9881c8347) (w 0xb3e3f185650fad 0x5ea168c41f1a7d 0x16bc5ca417b8402 0xb4e038821c8403))) (q (q (w 0xad216cc1dd0c75 0x18dc40a42b58ce2 0x13c433d806b0cce 0xba4152881480d7) (w 0x34a2152c5cb0cf6 0x16c6f242dd824a 0x18c03782ea85bf 0xb8e5ab84ae85c3)) (q (w 0x12e2174c3a10265 0x39c06542eb8092 0x12402082f58242 0xaba024c3c50972) (w 0x7fe1e781ff008a 0x5da041c67f0105 0xe1406c425584aa 0x92c0a182d2855f))))) (q (q (q (q (w 0x2eea169cd6d0a4e 0x60c1828181005a 0x682016c0e50376 0x28c05b41818a0a) (w 0x2052051c1a51ab2 0x8246ac80a308e6 0x1644348802a8147 0x169477b8cec816f)) (q (w 0x8b20d0c55d052a 0x342c0bd422d89c2 0x28e0d280a282f7 0x184c2ea80ad1029) (w 0x170a056c6110c12 0x138428a874f128e 0xec38842ff889e 0x8ca182c1990096))) (q (q (w 0x32469242338b4a 0x300c24c8baf0506 0x140c1604309891a 0x19ec05f88148583) (w 0x205205fc1a9030a 0x1a1c07b80e9051e 0x24e42d280ac81d3 0x3ae2dc80ea815b)) (q (w 0x24e407386330159 0x1e00381fd03ea 0x123467582750f31 0x13a4277807e815b) (w 0x874050841c80ff 0x1e644a881271e5a 0x80c2938275063e 0xd6400340a183de)))) (q (q (q (w 0x1d5c22a8516800f 0x29145b88711185e 0xcbc0cf808906be 0x1fe03f80e881ef) (w 0x1234064828302c1 0x3a60f7813a8193 0xc22093cca70395 0x744086416182ae)) (q (w 0x63c09c4185803e 0xbda0e8c7c3131a 0x28c4c640ed81da 0x31c05141fd80a2) (w 0x2fe05480be8147 0x71a141c0071125 0x2b9a0b9c1731cfa 0x71e086813b0406))) (q (q (w 0x434298817d0b69 0x2c8c15d893282fb 0xa3e2dc875d128e 0x144a03dc45d00f5) (w 0x48c3cc42bb8716 0x115451042f781b6 0x4743cc4309899a 0x36e06d812301b6)) (q (w 0x182208ec2130309 0xa2c2d48091060e 0x47c05040918426 0x33ac36487a500a2) (w 0xb040528b6b015a 0x80c2938533071e 0x20143f987ff010a 0xea042c48d07a6)))))) (q (q (q (q (q (w 0xee15c800b0326 0x28663584d70171 0x5e19980170e41 0x2022052c38d11ed) (w 0x4443d640b982aa 0x2c6a012c68b004a 0x9666d8025071e 0x240c34880751119)) (q (w 0x4462c8802b120e 0x6d208fc075110d 0x2372091c77f128e 0x33ac3cc411f823e) (w 0x84e03a87e6836b 0x2860ce845f0141 0x50602d819d0281 0x676437818110fd))) (q (q (w 0xde09f803707c5 0xa2e27989a90159 0xc1e48a818111b9 0xc2e44b8181110d) (w 0x1e1c3ab805b0141 0x23540c0890680b7 0x17e02f887c8143 0xc0461682370ded)) (q (w 0x6660cc82379796 0x23b208fc11f11a1 0xc1c08f818100ea 0x23640c0890e861f) (w 0x3b605480ec862b 0x1e62015c1530055 0x34941a982c105ba 0x54c46a4319891a)))) (q (q (q (w 0x8361068ace82a7 0x47a088c11111c5 0xc3c185411f8002 0xc6e00088be861f) (w 0x233a143c28705a9 0x1fea191c8bf0302 0x2fa198c80b0302 0x93c68740bf89f2)) (q (w 0x19ec152846f09ea 0x65e0cb8236849f 0x23e2152c53d0d21 0x8c432743339972) (w 0x21f416a8056866b 0x384603880903e6 0x3439380210782 0xc1c48181090fce))) (q (q (w 0x8646e8181091a 0xb7c65385411849 0x2ec41088a5d0436 0xa9c0238b850c36) (w 0x1ad44a38729030e 0x1dfc3c382f30e26 0xdb402b863f0f12 0xa8c48188b70ac6)) (q (w 0x4243f3819f06b2 0xcbc2f48021119a 0x872023c121060e 0x41c10d8d2505b2) (w 0x1e6293824b00f2 0x15c02383c11011 0x1f9c03c829511ee 0xc1c46e89030212))))) (q (q (q (q (w 0xb443e40478042 0x11e46e8047005b 0xb419789330025 0x2434312877f128e) (w 0xc1c01080470606 0xd64151890311ba 0x1dfa009c1090fce 0x294466836d0706)) (q (w 0x36b448640218946 0x84143800d0c4a 0x1f2402f80c5014a 0x1f9c1ac82a309be) (w 0x8600984a30212 0x11e1d48d3306d9 0x27a413a830d05a5 0x11c052810782b2))) (q (q (w 0x4243f383590546 0x8448a80130946 0x3a9a0acc00d119a 0x17c0dd897f06a2) (w 0x4c251815903e7 0x94a0acc021122a 0x283c00182bb0c26 0x4f416583a7040a)) (q (w 0x1b5c4948757119a 0x1e1c02787130d6a 0x18940e687890efe 0x22dc2af8147075e) (w 0x24540cf82a31206 0x56434e890d0042 0x40c28583590c46 0x48408487e70026)))) (q (q (q (w 0x7340a28a9c8007 0x83c20f83031a7e 0x149c10182631e56 0xa8c0908003014a) (w 0x564251819f06b2 0x4243f380130206 0x128c010891503e6 0x2e141e540038026)) (q (w 0x1b5c15381710452 0x18fc3c487130d6a 0x4e19781910c4a 0x861818079050d) (w 0x233401080130059 0xc1c06a800f1012 0x240c45b87e711ba 0x23ac1ac81090546))) (q (q (w 0x310c347400f8006 0x1c0c2bc8a3b0b6e 0x45c0528527058a 0x128c00680e7119a) (w 0x40c1ac82a3065e 0xb608487e7001e 0x157c2dc80b30c49 0x23343bf8d40809f)) (q (w 0x13c0528f2b00d2 0xd64151802d121a 0x4243f3800f0946 0x11c052402d8242) (w 0x3407388cd049e 0xc47583590546 0x4243f3800f0946 0x2332006c02d122a))))))) (q (q (q (q (q (q (w 0xb2c03680b901da 0x1c4c35a86d71252 0x157c31287890efe 0x128c4758903116e) (w 0x2c440654047922a 0xe040ea804f822a 0x107c2da8d3f045e 0x149c1018263041e)) (q (w 0x344868047014a 0xa8c3f38121005a 0x128c00183590212 0x44c62f4003801e) (w 0x33c0c1835f039a 0x44078823d05e6 0xa1c31287890e26 0x128c001805f018a))) (q (q (w 0x1f9c00783590546 0x4bc3cc40038212 0x7c08680430306 0x48407381f502c6) (w 0xb3401a817a801b 0x1d5c0c9845d0602 0x16e43c287790f0e 0xb62268dce801f)) (q (w 0x115c2d140439a16 0x63c13881cb1666 0x1aa415786fb0eca 0x48c02186ef0dd2) (w 0x329c00788eb129e 0x22dc3f385b9035a 0x8440483071206 0x251c3ae87890dae)))) (q (q (q (w 0x35043c287790efe 0x4841d582ef119a 0x2254006890d11ba 0x1e62007c1090006) (w 0x34fc0be833f1622 0x98c13a820f083e 0x8609085270406 0x10e43e816d01e1)) (q (w 0x3401088f7001e 0x225403b8003112a 0xb6c021400d8006 0x1f9c0018895001a) (w 0xb8c1b140038212 0xcbc0e781990096 0x3e344828c801b 0x1d743ab800d0fa2))) (q (q (w 0x1dfc3c387c70e26 0x184c31283350f12 0x33b43ed808b0fba 0x1fc2d280e700f2) (w 0x1fa43ef87d30242 0x1f6417787d70302 0x2f2c16440438002 0x2dcc17387c7039e)) (q (w 0x188c3ed869b0256 0xcbc3f187df0fa6 0x1f640c087e90fa2 0xbb409840478002) (w 0x1f642468047139e 0x251c3c487130002 0x35043c387570efe 0x65c0e540478fc6))))) (q (q (q (q (w 0xd46538d0b0dde 0x1d5c3bf89470b72 0x11743c287790f0e 0x1a610180c2806b) (w 0x4c43e380350fba 0x1f6c0d583bb04fa 0x11c1ac82130626 0x10c3f182cf1a82)) (q (w 0x1fa43ef87d30242 0x1f6417787d70302 0x10e08480030002 0x1f3c07281310479) (w 0x408487d90086 0xa944ce40438006 0x12c385892d128e 0xcbc02b81a105e6))) (q (q (w 0x11c0078884808f 0x230c30983350ff2 0x39c03c8ced02b6 0x10c090807f0b4a) (w 0x231400180010646 0x1914574404785de 0x2b4025c0a70702 0x149c13185330582)) (q (w 0x1fe402b855d0bb6 0x188c460869b05ce 0xc8c0c0848d0242 0xd6417788c50002) (w 0x494064405780ca 0xe040d580f50f32 0x11c02b88850626 0xbbc02181210006)))) (q (q (q (w 0x1b9401c81e0808f 0x1b443ab8237133a 0xa142b1809b125a 0x1c2c387871105e2) (w 0xcbc0e7835f0c7e 0x40201cc2b90016 0x1cc41d18717012a 0x34c06884b90dda)) (q (w 0xfa408d83011796 0x1ca43ab803b0582 0x18943bf87870eba 0x6444588890326) (w 0x123401c889f111a 0x1fc15c800b05de 0xcd41d0838f00f2 0xc4c124823b05e6))) (q (q (w 0x39c67686130c9e 0x6609085a50522 0x150c22685b70465 0x1ca425c83a307be) (w 0x1e1c16082970eba 0xccc03e836d0efe 0x193c124820b0032 0xa44309838f0742)) (q (w 0x1694073807919da 0xbbc0c0848d0242 0xd2c1c987fe8033 0x273c06a82b3100a) (w 0x1dfc4a380b70026 0x2c24680010c4a 0x30c0ea40398572 0x35ac29382630096)))))) (q (q (q (q (q (w 0x12e24681210aba 0x99c0eb871b01ad 0x15e1648435085e 0x12f41738331059a) (w 0xe6c22e86a10d36 0x2c311850b033e 0x1ca43c487130572 0x1e143bc87870eae)) (q (w 0xc5405083590c4a 0x6cc04740658002 0xabc3e282f901ae 0x90477984b70322) (w 0x13cc06782970662 0x273c6a480d50516 0x28418a806511da 0x60400083590072))) (q (q (w 0x1c4c15c800b05de 0x12c31287890dae 0x11c00181090032 0xf5400b40398086) (w 0x1a8406980d109c2 0xb3401d80350602 0x117417387f31506 0x431188910d36)) (q (w 0x1d5c39482b90016 0x5e28586250f0e 0x16e4122845d024d 0x33c01d8085100a) (w 0xc4c1dd81ab00b6 0x484285803f002e 0x1ad41778181091a 0x1ca43bf89470f12)))) (q (q (q (w 0x18943c287790f0e 0x15410e40178096 0x12340a58a88806b 0x3d43cc827d1e5e) (w 0x48418983810356 0x4545888178807f 0xfe01f888880cb 0x48c0d9802d0395)) (q (w 0x16e458d8ca70f5e 0x336c0438891071e 0x5c088803f00ea 0x1dfc4a381810002) (w 0x1e143bc87870e52 0x42400c804b0c4a 0xe402180470006 0x3e45fa813a802f))) (q (q (w 0x7340f782e109ae 0x64c3e287990d42 0xcc402d80cf01ea 0xc4c1c083bb0356) (w 0x5c1858315061e 0x6402586250072 0xc0008109008e 0x60424680430242)) (q (w 0x6609b8250802f 0x82c0f2806305e9 0x54400a8036805b 0xfe439886d9012a) (w 0x6e41958bcb0602 0x1ca43c486d7039e 0x2ec43387870eae 0x1ca408d802d0f32))))) (q (q (q (q (w 0x1dfc3c387ad0eba 0x21c414c836d00b6 0x21b4439819d0fe2 0xc4c12480190016) (w 0xe8419a864f05e6 0x33b41488613071e 0x1fc2d280e700f2 0xbbc24681210002)) (q (w 0x8f41a88276802b 0x146200cc1bb01ca 0x1fc41338199095e 0x1a6c28a82e701e6) (w 0x2c285845d0562 0x1d5c3c4871310f2 0x21c201bc3590f0e 0x1234311803700c2))) (q (q (w 0x3504000819d0302 0x30d425c403790f2 0xb8407c809909ae 0x1e640d8809f0d42) (w 0x3d40c987ad039a 0x1fc4797805b019e 0xe041dd827d0356 0x219c012831310e2)) (q (w 0x35043c38729006e 0x6443688790156 0xbbc00b802b002a 0x4840018109091a) (w 0x186424c40158086 0xc6c1cb8205141e 0x5e00180150242 0x2d40068d1111bd)))) (q (q (q (w 0x924389875d0eae 0x1e243bf87870626 0x158c1b6864f0ff6 0x29430986190536) (w 0x39c0d38ced11a2 0x48408480590b4a 0x400a889d02a6 0xa6a006c0170006)) (q (w 0x961e082310292 0x943fd881d00ad 0xe6c0cf8515097a 0x1594000889d08ba) (w 0x1d5c39487890e26 0x35043c287790f0e 0x4c01281548057 0x446c8565113a))) (q (q (w 0x205402e87b68027 0x804179809703f6 0x4c46f89a10ce2 0x1c4c090802b11a2) (w 0x446c8d410f12 0xec1f888de8027 0xeec0d587fb019e 0x4c05a811f0626)) (q (w 0x3446c8d410f0e 0x4840018001002e 0x3600a81530086 0x6ec090820504f1) (w 0x317c0e6401381e2 0x4c18d85630c7e 0x924067801103c6 0x8f405280b505e6))))))))) (q (q (q (q (q (q (q (w 0x17c062829f01e2 0x4840218015001a 0xb040da400d8006 0x2a22009c48d0742) (w 0x3d43cc848d0582 0xd40ff401581c2 0x49425c82dd16b2 0x4c4246897109ae)) (q (w 0x5ac0ee86170356 0x3c3f1845d0626 0x1f7417787d70242 0xdd45ac8950802f) (w 0xeec0c68b5103de 0xc4c090816b0c2e 0x60400b87e88057 0x9f409880690056))) (q (q (w 0x1f6c18981210356 0xc08480230426 0x10435e4017801a 0x794536813b09ae) (w 0x2ddc10e859b00aa 0x5ac0ee861716b2 0x1234011c1210626 0x6ac07a87990096)) (q (w 0x21b422e8313067e 0x484007887905de 0x80c6d4402b8032 0xac2db85b910e6) (w 0x1e6458388710326 0x5ac43c80f50c2e 0x3c19f81ab04fa 0x67406087f10626)))) (q (q (q (w 0x5c16d81210032 0xc00683bb0002 0x48414f805e802f 0x1f6412382db016a) (w 0xc000800d002e 0x244ca40018212 0x40b0400396da 0x244c2dc80228013)) (q (w 0x123447a81bd0346 0x232c007890b08ba 0x6ac07a88b505de 0x484189838102ae) (w 0x82c0a788b4801b 0xd44124821501c2 0x6ec078823d01ce 0x2894678887b1216))) (q (q (w 0x3e09080051196 0x21ec4858aa519dd 0x3c47a80c5034e 0x1446584df033e) (w 0x39ac59b40178242 0x3c40d983510492 0x1f0c26b887b0376 0x23d418b8dc10126)) (q (w 0x16448580051196 0xae0a2849a8047 0x98c01582f30559 0x83c062887b0242) (w 0x2c2015c5270406 0x2a5401388b5013e 0xac06783c101c2 0x80c18f82750242))))) (q (q (q (q (w 0x29f43e181b30a4e 0x242c062887b065e 0x9e00288cb00b2 0x40c01380250329) (w 0x23a401180c510f6 0x236c08487e5002e 0x48400089110012 0x1ecc7498248802f)) (q (w 0x186424781871e5e 0x9e318849b0c3a 0x38c36a84cf0065 0xae0cf81031262) (w 0x3d401582f710f5 0x136401380cf01c2 0x22cc47f807b09ba 0x4840128807033e))) (q (q (w 0x232c0b9890b08ba 0x7740c34033800a 0x33c0df8249043a 0x9ec1e3802b1cfa) (w 0x3cbc43d831f0206 0x23d429380c50406 0x5cc485845d0066 0x142c0cf8025100e)) (q (w 0x1446588b311fe 0x2446d81090fca 0x5c48981211222 0x5da015c0011126) (w 0x51c65f870b0d9a 0x40c47a81bd0752 0x3a6411d887b15f6 0x92412688071216)))) (q (q (q (w 0x19c415a8a670402 0x244c01588e91342 0x232c45988ff002e 0x236c08487e5000a) (w 0x444989110012 0x145426f8912802f 0x24c436b875b07e2 0x201c067845d0326)) (q (w 0x940d5890b10f6 0x232c090800701e2 0x1d44748313000a 0x1f9448888db002e) (w 0x55c00480010212 0xb5c0068892800f 0x24441dd88070326 0x408487e5000e))) (q (q (w 0x224c03a88e88013 0x6443d82d70012 0x244408487e5000e 0xb5c14140098002) (w 0x244408487e5000e 0x3c141400d8002 0x144658cf11216 0x236c48881090fca)) (q (w 0x3e00085390012 0x23a403a80231125 0x14e400488db001e 0x448881090fca) (w 0xcfc03288b4801f 0x3479788930586 0x80c131827505ae 0x149c062887b0242)))))) (q (q (q (q (q (w 0x244408487e5000e 0xc4c001400d8002 0x244c488889312be 0x21ec07a80da8007) (w 0x135c00182d7004e 0x4840b9890b00f6 0x23d400789131196 0xeec403819311b6)) (q (w 0x243f280071222 0x40028109001a 0x93416b887a8007 0x23a403a86711126) (w 0x23d400789130006 0x4243f28911001a 0x60ab80070002 0x61408681c10199))) (q (q (w 0x1a4c0f58163003e 0x48403c80e703ea 0x37a001c37905de 0x14ca003c0010212) (w 0x18f4101826305a2 0x2004c1210002 0xb84106400d8c42 0x13e41e080dd03d2)) (q (w 0x1bc017400f8366 0x87401687990742 0xa740fb81a50122 0x5e07381210782) (w 0x149c13180091c75 0xf0409080010c7a 0x1cac3208c088047 0x2f400e8beb14c6)))) (q (q (q (w 0x1f0c4c6845f0282 0x194c15c800b002e 0xa24403832f0002 0x1e447a88cb033e) (w 0x96003800d000a 0x4fc013c0171319 0x194c03c8005004a 0x344038007033e)) (q (w 0xd7c12f8dd8804b 0x1d6c1b9802b96e6 0x24b43ae89470e22 0x1b3436986d50dae) (w 0x23fc15c800b004a 0x23d40cf82ff065e 0x1c00088cb00f2 0x272012c00d000a))) (q (q (w 0x9a400d82650dd2 0x1c4c36282a717ce 0xf8429d86908037 0x7400d872b0f42) (w 0x263422f8141017a 0x2c07f80170f86 0xbfc32988ff0572 0x232c03c88f5033e)) (q (w 0x201c00280070002 0x1a00bc025001a 0x1e40068005004e 0x5c09f401b8ca6) (w 0x201c00d8007033e 0xa040154017801a 0x1b5c4a387110eb6 0x6e17f86cd0daa))))) (q (q (q (q (w 0xbf418280d301ed 0x1a6400d801709a2 0x18f41ac819f065e 0x232c47f82b90016) (w 0x1e447a8005000e 0x3447480010ca6 0x2e5c1d68080802f 0xd0c0e98257175e)) (q (w 0x7c0b1810d0432 0x5c44981f5030a 0x14003812d0572 0x484073823f001a) (w 0x1243d9401780f2 0xa7417480a9116a 0x201c1e081f703da 0x39c11f8321091a))) (q (q (w 0x59200dc00d0242 0xc9c6f1818b0446 0x1c4c36e8745158e 0x7617e84d1033e) (w 0x37ec0c381690315 0x1684298821f0c36 0x1e5412f86430b36 0x1d9c00a801d0eb6)) (q (w 0x12e406c82f90266 0x18f407c80fb01fe 0x232c47f82b90016 0xc8403c8005091a) (w 0xd6409080e7047e 0x13440ae8007033e 0x34485801b05fa 0xc741c040158002)))) (q (q (q (w 0x12e402688b503f2 0xae431e82e9175e 0x8fc1908079091a 0xd64006812101ce) (w 0xbd200ec00102ba 0x96028898d0412 0x940cf8015027d 0x14485801b003a)) (q (w 0x72200ac007001a 0x1d1412f8329065a 0x1e44388875b0c86 0x1b3c36a86d705f6) (w 0x6c26882fd002a 0x1c4658001033e 0x56006890b000a 0x224c0fa811d1825))) (q (q (w 0x5c4898321002a 0x242c073823f00f2 0x3447481210572 0x1e8407e82aa802b) (w 0x25c4499859d09b6 0x6f447a80eb13fa 0x5e22e822d11fe 0x149c1018013041d)) (q (w 0x9cc403829d002e 0x415c800b065e 0x67c00288cb002a 0x5e003800d11d2) (w 0x43c150829d0631 0x431e83590d3a 0x5c48980150bd2 0x5e00688070782))))))) (q (q (q (q (q (q (w 0x2410783810025 0x4e09085270406 0x1c4c36b828904a9 0x9cc110832d0eb6) (w 0x67c00988f5002e 0x1c47f82b90016 0x5422e80010bd2 0x3447480051196)) (q (w 0x17cc26d81c48027 0x16e44b885c31266 0x90a00bc2b90016 0x81c1d182f9075a) (w 0x6f407c83470a0a 0x3a9409d401b9196 0x4fc028898d03de 0xafc00b89130036))) (q (q (w 0x1e444a38a1d0ef2 0x1d4c3aa86b50dae 0x8843ad87510e9e 0x6f447a819309a2) (w 0x224c1d58021100e 0x542f4845d0026 0x1c000863d11d2 0x1446588ff0242)) (q (w 0x34f40a64013801a 0x484073823f00e6 0xbf4003812d032a 0x415c80031126) (w 0x242c00980d5100e 0xe02001c00d11b6 0x19c45a81b70232 0x244c33d806b066e)))) (q (q (q (w 0x8fc03c80730006 0x14090890b01ce 0x236c0098d49091a 0x2342a94003801a) (w 0x23d429382031b52 0x1c19c85b70b72 0x201c00082fd091a 0x2ebc0ef401581aa)) (q (w 0x4c6a480151226 0x56001800d11b6 0x7607c84f31581 0x25742798baf0311) (w 0x74082850b064e 0x8447a80831226 0xc2f480151126 0x18f446d80131a92))) (q (q (w 0xe00680050002 0xecc0fe8a87027d 0x40c0cf88070782 0xbec4df401391d2) (w 0x76c012813f0612 0xae40058cd903b2 0x9ec077803d11fe 0x232c1d48103033e)) (q (w 0x14c1128642802b 0x1d6c3a887130f22 0xf740688221026a 0x2c09f813d19ca) (w 0x40c0cf803d0572 0x79a00ec2fd09a2 0x1e443ad864304be 0x7436786d705f6))))) (q (q (q (q (w 0x4c26882fd002a 0x242c08388f50752 0x244c47f82b90016 0x413d80ef0f92) (w 0x1c0018103033e 0x3447480051196 0x1d3c12f827e8027 0xea40bf8cbf0e46)) (q (w 0xae400581bd11ea 0x22d200ac45d11fe 0x16d41c0822f009e 0x9d4004820f083e) (w 0x54293820304c6 0x18f40cf80130bd2 0x40c46581210002 0x23a400380050006))) (q (q (w 0x39fc00f4013801a 0x39c0fa8163021a 0xb1a00ac1210052 0x6ac09f82f3012a) (w 0x33c06886d70f22 0x9ec071875b0ea2 0x242c22e8a4901de 0x201c0c984d1002a)) (q (w 0x23a400988930756 0x48415c800b0002 0xc08188cb11fe 0x4e003800d000a) (w 0x4fc1798abd03f9 0x6a438586cd06be 0xf04081832f1822 0x7405f8912803b)))) (q (q (q (w 0xcbc15e8912803b 0x30140444021864e 0x28a00ec103003a 0x9e1e08381157a) (w 0x59c1628a3d04b9 0x740c68195004e 0x1b341b487c3025a 0x408188cb1822)) (q (w 0x8400380050006 0x4c0738121047e 0x2bc1f0402b801a 0x30443c787230c86) (w 0x50c01285590746 0x9c2fe82f3046a 0x6540c887c30062 0x138c00e818d0336))) (q (q (w 0xe3c19284d709ca 0x93c10b859b1226 0xac47a852704c6 0x4073823f0042) (w 0x48409682b90016 0xc08188cb11fe 0x142c003800d000a 0x118460a401d8026)) (q (w 0x7a41c787c3131a 0x208430d83110a6a 0x431e8175030e 0xf0448580051196) (w 0x3e73b800e8043 0x6a401082f304b6 0x201c1e082e50152 0x244c00981030242)))))) (q (q (q (q (q (w 0xc00383a90126 0x232c00e890b037a 0x8600688f5000a 0xafc2cf815f044d) (w 0x1b7c37781c304d6 0x1e4474280d3148e 0x76c01082fd0772 0x23d40a383a919b2)) (q (w 0x23fc15c800b037a 0xf448580051196 0x40c000800d003a 0x17da005c0070006) (w 0x1b4c230826f0b6e 0x11409f87c30ab2 0x454065805105c2 0x16d41c0822f03aa))) (q (q (w 0x24107859b083e 0x2c293820304c6 0x232c09080010c7a 0xc00380050206) (w 0x26006801d1216 0x24c48980a9001d 0x6543e1802311ea 0x74004818d0336)) (q (w 0x1400188cb025a 0x260098007001a 0x4fc121805101d1 0x76465f86cd0e46) (w 0x6f447a83a919b2 0x5f2005c1031196 0x83c0ea841f1622 0x18f4293820304c6)))) (q (q (q (w 0x3e09080290002 0x7640f780c70275 0xea40c78cd90f86 0x3c0de88f50016) (w 0x5401488071216 0xc00488930756 0x48400680051196 0xbb445a4003800e)) (q (w 0x1de400b40099a92 0x1d543e1826d128e 0x6bc15b8ca50e9e 0x1a540c984d108ba) (w 0x201c47f863d11d2 0x2448585b90ca6 0xa41d58001091a 0x232c48581bd0242))) (q (q (w 0x5400788f5000a 0xc16d82d71126 0x31c0e34009800e 0xea4391824303de) (w 0x2446d8103051e 0x242c0de81210052 0x3c47a80051196 0xb6c16b8893002a)) (q (w 0x14d2004c0070006 0x33c0d582930586 0x2e5318139071e 0xcec1a282590cd5) (w 0xbaa009c1ab06b6 0x4c07a88b5009a 0x1444c681ef0276 0x6f401483210016))))) (q (q (q (q (w 0x1b5c22e84d1091a 0x1d4c50e801b0eb6 0x20c4748193035e 0x232c09083ab100e) (w 0x54485800f0002 0x2448982d71126 0x1c00182db000a 0x1c4085821c8017)) (q (w 0x4ec0f2833b04fa 0x74445a805103de 0x7c406780f50272 0x287400d800b073a) (w 0x6bc3ad87530dae 0x123404188e90326 0x3c00288cb0002 0x201c00a890b0052))) (q (q (w 0xb5c44981210756 0xc16d80091226 0x25b40d7400b800e 0x23a433f816e8027) (w 0xaa2009c8cb0026 0x64c3e188e90cfe 0x236c0818013031e 0x201c00489130016)) (q (w 0x3c1d5890b11ea 0x144498121002a 0x1c00182db05ae 0x8ac1bd40018002) (w 0xe089801f02f2 0xcec1bd80550275 0x44c07881210252 0x3400c887a8013)))) (q (q (w 0x175c1b0400b8002 0x8ac11c87c30486 0x39c4858261064e 0xbcc45a80030aba) (w 0x4409080f10052 0xea400381bb06a2 0x14465800b11b6 0x443d80c511ea)) (q (w 0xa445a4003801a 0x6ec1a881210012 0xc449800110f6 0x157001a) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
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
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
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
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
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
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h20 h26 h44 h58 h64 h79 h81 h92 h106 h108 h110 h114 h123
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2540097 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3955,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1028,(R u101 Z1892 101),Z2899⟩,⟨⟨Z189,Z4065,Z189,Z189⟩,Z1219,Z2054,Z3301⟩,⟨⟨Z521,Z4157,Z521,Z521⟩,(R Z1525 u26 26),Z2425,Z3577⟩,⟨(R u79 Z771 79),Z1659,(R u114 Z2688 114),Z3860⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4005,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1078 21),(R u101 Z1938 101),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨(R u79 Z334 79),Z4085,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u121 Z1274 121),(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),Z3318⟩,⟨Z554,Z1546,(R Z2485 u110 110),Z3651⟩,⟨Z797,(R u114 (R u106 Z1758 106) 114),(R Z2776 u50 50),Z3886⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4029 u20 20),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1133 21),(R u101 Z1995 101),(R u58 Z3177 58)⟩,⟨⟨(R u65 Z437 65),Z4105,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1358,(R u101 Z2317 101),Z3372⟩,⟨(R Z591 u44 44),Z1586,Z2613,Z3721⟩,⟨Z823,Z1801,Z2815,Z3914⟩⟩,⟨⟨⟨Z172,(R Z4047 u26 26),Z172,Z172⟩,Z1180,Z2030,Z3252⟩,⟨⟨(R u106 Z495 106),Z4134,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u21 Z1461 21),Z2390,Z3500⟩,⟨Z690,(R Z1630 u64 64),Z2653,Z3789⟩,⟨(R Z959 u20 20),(R Z1840 u44 44),Z2854,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3959,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1038,(R u101 (R Z1904 u69 69) 101),Z2907⟩,⟨⟨Z247,Z4070,Z247,Z247⟩,Z1223,Z2058,Z3305⟩,⟨⟨(R Z538 u15 15),Z4161,(R Z538 u15 15),(R Z538 u15 15)⟩,Z1532,Z2429,Z3613⟩,⟨(R u79 Z775 79),(R u101 (R u65 Z1698 65) 101),Z2692,Z3864⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4013,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1103 85),(R u37 Z1959 37),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z345,Z4092,Z345,Z345⟩,Z1319,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3323⟩,⟨Z558,Z1554,(R u114 Z2573 114),Z3658⟩,⟨(R u79 Z807 79),Z1773,(R u114 Z2792 114),(R Z3900 u20 20)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4033 u20 20),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1143 21),(R u101 Z2000 101),(R (R Z3205 u110 110) u122 122)⟩,⟨⟨(R u65 Z449 65),Z4110,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1366 u59 59),Z2332,Z3417⟩,⟨(R (R Z615 u92 92) u108 108),(R u79 Z1591 79),(R (R Z2618 u49 49) u59 59),Z3746⟩,⟨Z920,Z1811,Z2832,Z3920⟩⟩,⟨⟨⟨Z176,Z4051,Z176,Z176⟩,Z1196,Z2042,(R Z3262 u123 123)⟩,⟨⟨Z499,Z4138,Z499,Z499⟩,(R u85 Z1487 85),Z2409,Z3517⟩,⟨Z703,Z1635,(R u114 Z2675 114),Z3817⟩,⟨Z970,(R Z1865 u108 108),Z2859,Z3939⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3985,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1908 37),Z2911⟩,⟨⟨Z287,Z4075,Z287,Z287⟩,Z1227,(R u121 (R u106 Z2100 106) 121),Z3309⟩,⟨⟨(R u79 Z543 79),Z4165,(R u79 Z543 79),(R u79 Z543 79)⟩,Z1538,(R (R Z2456 u44 44) u64 64),Z3618⟩,⟨Z789,(R (R Z1737 u42 42) u50 50),(R u37 (R u21 Z2716 21) 37),Z3874⟩⟩,⟨⟨⟨Z88,(R Z4019 u20 20),Z88,Z88⟩,(R u85 Z1107 85),(R u37 Z1970 37),(R u121 Z3132 121)⟩,⟨⟨Z400,Z4096,Z400,Z400⟩,(R (R Z1337 u92 92) u122 122),(R (R Z2217 u108 108) u123 123),Z3333⟩,⟨Z568,Z1562,(R (R u114 Z2589 114) u122 122),Z3665⟩,⟨(R u79 Z811 79),Z1785,(R u114 Z2797 114),Z3904⟩⟩,⟨⟨⟨Z141,(R Z4037 u26 26),Z141,Z141⟩,(R u85 Z1157 85),Z2017,(R (R Z3210 u110 110) u122 122)⟩,⟨⟨Z460,Z4124,Z460,Z460⟩,(R (R Z1391 u92 92) u123 123),Z2345,Z3434⟩,⟨(R (R Z644 u5 5) u15 15),Z1597,Z2639,Z3759⟩,⟨(R u114 Z925 114),Z1817,Z2840,Z3925⟩⟩,⟨⟨⟨Z180,Z4056,Z180,Z180⟩,(R Z1203 u20 20),Z2046,Z3293⟩,⟨⟨(R u106 Z503 106),Z4149,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1496,Z2414,Z3525⟩,⟨(R Z720 u110 110),Z1647,Z2679,Z3824⟩,⟨Z980,(R Z1869 u108 108),Z2878,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3993,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1066 85),(R u101 Z1932 101),(R u121 Z2942 121)⟩,⟨⟨(R Z298 u69 69),Z4079,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1232,(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),Z3313⟩,⟨Z547,Z1542,Z2469,Z3635⟩,⟨Z793,(R u106 Z1753 106),(R u101 (R u85 Z2746 85) 101),Z3881⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4024 u20 20),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1112 85),(R u101 Z1985 101),(R u121 Z3144 121)⟩,⟨⟨Z405,Z4100,Z405,Z405⟩,Z1341,(R Z2222 u123 123),Z3351⟩,⟨(R Z587 u44 44),(R u79 Z1582 79),Z2594,Z3680⟩,⟨Z816,Z1797,Z2811,Z3909⟩⟩,⟨⟨⟨Z156,(R Z4043 u26 26),Z156,Z156⟩,(R u85 Z1168 85),Z2025,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z488,Z4129,Z488,Z488⟩,Z1401,Z2383,Z3449⟩,⟨(R u79 Z656 79),Z1606,(R Z2645 u123 123),Z3763⟩,⟨Z936,Z1828,Z2850,Z3930⟩⟩,⟨⟨⟨Z184,Z4061,Z184,Z184⟩,Z1215,Z2050,Z3297⟩,⟨⟨Z512,Z4153,Z512,Z512⟩,Z1514,(R u79 Z2418 79),Z3545⟩,⟨(R u79 Z757 79),(R Z1655 u92 92),(R u114 Z2684 114),Z3829⟩,⟨(R Z988 u81 81),(R u37 (R Z1888 u5 5) 37),(R Z2884 u64 64),Z3949⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3956,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1034,(R u101 Z1894 101),Z2902⟩,⟨⟨Z191,Z4066,Z191,Z191⟩,Z1220,Z2055,Z3302⟩,⟨⟨Z522,Z4158,Z522,Z522⟩,Z1527,(R u79 Z2426 79),Z3578⟩,⟨(R u79 Z772 79),(R u37 (R u1 Z1666 1) 37),(R u114 Z2689 114),Z3861⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4006,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1079 21),(R u101 Z1941 101),Z3052⟩,⟨⟨(R u79 Z335 79),Z4086,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u121 Z1277 121),Z2170,Z3319⟩,⟨(R u79 Z555 79),Z1547,(R Z2486 u108 108),Z3652⟩,⟨(R u79 Z804 79),Z1765,(R Z2778 u50 50),Z3895⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4030 u20 20),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1140 21),(R u101 Z1996 101),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u65 Z440 65),Z4107,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1363 u25 25) u59 59),(R u101 Z2320 101),Z3384⟩,⟨(R Z612 u92 92),(R u79 Z1587 79),(R (R Z2615 u49 49) u59 59),Z3722⟩,⟨(R u21 (R u1 Z836 1) 21),Z1808,Z2823,Z3915⟩⟩,⟨⟨⟨Z173,(R Z4048 u26 26),Z173,Z173⟩,Z1182,Z2031,(R Z3258 u123 123)⟩,⟨⟨Z496,Z4135,Z496,Z496⟩,(R u85 Z1475 85),Z2394,Z3501⟩,⟨Z692,(R Z1631 u64 64),Z2655,Z3791⟩,⟨Z967,(R Z1842 u44 44),Z2855,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3960,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1039 u92 92),Z1905,Z2908⟩,⟨⟨(R Z270 u5 5),Z4072,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1224,Z2060,Z3306⟩,⟨⟨(R u79 Z539 79),Z4162,(R u79 Z539 79),(R u79 Z539 79)⟩,Z1533,Z2435,Z3614⟩,⟨(R u79 Z776 79),(R u101 (R u65 Z1703 65) 101),Z2693,Z3866⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4015,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1104 85),(R u37 Z1960 37),(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨Z353,Z4093,Z353,Z353⟩,Z1322,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3325⟩,⟨Z562,Z1557,(R u114 Z2583 114),Z3660⟩,⟨(R u79 Z808 79),Z1774,Z2793,(R Z3901 u26 26)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4034 u26 26),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1144 21),Z2009,(R Z3206 u122 122)⟩,⟨⟨(R u65 Z450 65),Z4111,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1384,Z2333,Z3427⟩,⟨(R (R Z616 u92 92) u108 108),Z1592,(R Z2619 u59 59),Z3752⟩,⟨(R u114 Z922 114),Z1812,Z2837,(R Z3922 u20 20)⟩⟩,⟨⟨⟨Z177,Z4052,Z177,Z177⟩,Z1197,Z2043,(R Z3263 u123 123)⟩,⟨⟨(R u106 Z500 106),Z4139,(R u106 Z500 106),(R u106 Z500 106)⟩,(R u85 Z1488 85),Z2411,Z3519⟩,⟨Z705,Z1636,(R u114 Z2676 114),Z3820⟩,⟨Z971,(R Z1866 u108 108),Z2862,Z3941⟩⟩⟩,⟨⟨⟨⟨Z35,Z3987,Z35,Z35⟩,(R u85 Z1060 85),(R u37 Z1909 37),(R u121 Z2939 121)⟩,⟨⟨Z288,Z4076,Z288,Z288⟩,Z1228,(R u121 Z2102 121),Z3310⟩,⟨⟨(R u79 Z544 79),Z4166,(R u79 Z544 79),(R u79 Z544 79)⟩,Z1539,(R (R Z2458 u44 44) u64 64),Z3619⟩,⟨Z790,(R u106 Z1749 106),(R u101 (R u85 Z2736 85) 101),Z3875⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4020 u20 20),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1109 85),(R u37 Z1971 37),(R u121 Z3137 121)⟩,⟨⟨Z401,Z4097,Z401,Z401⟩,(R (R Z1338 u92 92) u122 122),(R (R Z2219 u108 108) u123 123),Z3337⟩,⟨Z570,Z1566,(R (R u114 Z2591 114) u122 122),Z3666⟩,⟨(R u79 Z812 79),Z1788,(R u114 Z2798 114),Z3905⟩⟩,⟨⟨⟨Z146,(R Z4038 u26 26),Z146,Z146⟩,(R u85 Z1159 85),Z2019,Z3211⟩,⟨⟨Z470,Z4126,Z470,Z470⟩,(R (R Z1392 u92 92) u123 123),(R Z2351 u42 42),Z3436⟩,⟨(R u79 Z645 79),(R u79 Z1598 79),(R Z2641 u123 123),Z3760⟩,⟨(R u114 Z927 114),Z1818,Z2841,Z3926⟩⟩,⟨⟨⟨Z181,Z4058,Z181,Z181⟩,(R Z1205 u20 20),Z2047,Z3294⟩,⟨⟨(R u106 Z504 106),Z4150,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1500,(R u79 Z2415 79),Z3528⟩,⟨(R Z721 u110 110),Z1648,Z2680,Z3825⟩,⟨Z981,(R Z1870 u108 108),(R Z2880 u64 64),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3997,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u85 Z1068 85),(R u101 Z1934 101),(R u121 Z2943 121)⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z4080,(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,(R u121 Z1265 121),(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),Z3315⟩,⟨Z548,Z1543,(R (R Z2482 u108 108) u110 110),Z3639⟩,⟨Z794,(R u114 Z1754 114),Z2753,Z3883⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4025 u20 20),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1129,(R u101 Z1986 101),(R u121 Z3150 121)⟩,⟨⟨Z406,Z4101,Z406,Z406⟩,Z1346,Z2276,Z3352⟩,⟨(R Z588 u44 44),Z1583,Z2600,Z3689⟩,⟨Z817,Z1798,Z2812,Z3911⟩⟩,⟨⟨⟨Z159,(R Z4044 u26 26),Z159,Z159⟩,(R u85 Z1169 85),Z2026,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u106 Z489 106),Z4130,(R u106 Z489 106),(R u106 Z489 106)⟩,Z1404,Z2385,Z3452⟩,⟨(R Z669 u69 69),Z1611,(R Z2646 u123 123),Z3764⟩,⟨Z954,Z1831,Z2851,Z3931⟩⟩,⟨⟨⟨Z185,Z4062,Z185,Z185⟩,Z1216,Z2051,Z3298⟩,⟨⟨Z515,Z4154,Z515,Z515⟩,Z1515,Z2420,Z3546⟩,⟨(R u79 Z760 79),Z1656,(R u114 Z2685 114),Z3830⟩,⟨Z1016,(R u101 Z1889 101),(R Z2885 u64 64),Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3957,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1036 u92 92),(R u101 Z1895 101),Z2903⟩,⟨⟨Z192,Z4067,Z192,Z192⟩,Z1221,Z2056,Z3303⟩,⟨⟨Z528,Z4159,Z528,Z528⟩,Z1529,(R u79 Z2427 79),Z3579⟩,⟨(R u79 Z773 79),(R u37 (R u1 Z1672 1) 37),Z2690,Z3862⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4009,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1080 21),(R Z1957 u110 110),(R (R (R Z3077 u44 44) u59 59) u64 64)⟩,⟨⟨(R u79 Z343 79),Z4089,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u121 Z1280 121),Z2188,Z3321⟩,⟨(R u79 Z556 79),Z1550,(R (R Z2487 u108 108) u110 110),Z3654⟩,⟨(R u79 Z805 79),Z1770,(R u114 Z2790 114),Z3896⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4031 u20 20),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1141 21),(R u101 Z1997 101),Z3193⟩,⟨⟨(R u65 Z441 65),Z4108,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1364 u25 25) u59 59),(R u101 Z2322 101),Z3399⟩,⟨(R Z613 u108 108),Z1588,(R (R Z2616 u49 49) u59 59),Z3724⟩,⟨(R u21 (R u1 Z842 1) 21),Z1809,Z2824,Z3917⟩⟩,⟨⟨⟨Z174,(R Z4049 u26 26),Z174,Z174⟩,Z1190,Z2033,(R Z3259 u123 123)⟩,⟨⟨Z497,Z4136,Z497,Z497⟩,(R u85 Z1481 85),Z2399,Z3505⟩,⟨Z695,(R Z1632 u64 64),Z2664,Z3810⟩,⟨Z968,(R Z1843 u44 44),Z2856,Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3981 u20 20),(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1040 u92 92),(R u37 Z1906 37),Z2909⟩,⟨⟨Z284,Z4073,Z284,Z284⟩,Z1225,(R u121 (R u106 Z2093 106) 121),Z3307⟩,⟨⟨Z541,Z4163,Z541,Z541⟩,Z1536,Z2437,Z3615⟩,⟨Z777,(R u101 (R u65 Z1704 65) 101),Z2700,Z3868⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4017 u20 20) u26 26),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1105 85),(R u37 Z1961 37),(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨Z372,Z4094,Z372,Z372⟩,Z1331,(R (R Z2195 u44 44) u59 59),Z3327⟩,⟨Z565,Z1558,(R u114 Z2586 114),Z3661⟩,⟨(R u79 Z809 79),Z1775,Z2794,Z3902⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4035 u26 26),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1154,Z2011,(R (R Z3207 u110 110) u122 122)⟩,⟨⟨Z455,Z4112,Z455,Z455⟩,(R (R Z1389 u92 92) u123 123),Z2343,Z3432⟩,⟨(R (R Z617 u92 92) u108 108),(R u79 Z1595 79),(R (R Z2620 u49 49) u59 59),Z3756⟩,⟨Z923,Z1813,Z2838,(R Z3923 u26 26)⟩⟩,⟨⟨⟨Z178,Z4053,Z178,Z178⟩,Z1198,Z2044,Z3291⟩,⟨⟨(R u106 Z501 106),Z4140,(R u106 Z501 106),(R u106 Z501 106)⟩,(R u85 Z1490 85),(R u79 Z2412 79),Z3522⟩,⟨Z718,Z1642,(R u114 Z2677 114),Z3821⟩,⟨Z972,Z1867,Z2865,(R Z3943 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3989,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1062 85),(R u37 Z1910 37),(R u121 Z2940 121)⟩,⟨⟨Z290,Z4077,Z290,Z290⟩,Z1230,(R u121 Z2106 121),Z3311⟩,⟨⟨(R u79 Z545 79),Z4167,(R u79 Z545 79),(R u79 Z545 79)⟩,Z1540,(R (R Z2460 u44 44) u64 64),Z3620⟩,⟨Z791,(R u114 Z1750 114),(R u101 (R u85 Z2742 85) 101),Z3879⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4021 u20 20),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1110 85),(R u37 Z1972 37),(R u121 Z3138 121)⟩,⟨⟨Z403,Z4098,Z403,Z403⟩,(R Z1339 u122 122),(R (R Z2220 u108 108) u123 123),Z3339⟩,⟨Z579,Z1571,(R (R u114 Z2592 114) u122 122),Z3668⟩,⟨(R u79 Z813 79),Z1791,Z2803,Z3906⟩⟩,⟨⟨⟨Z150,(R Z4040 u26 26),Z150,Z150⟩,(R u85 Z1166 85),Z2022,Z3231⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4127,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,(R Z1393 u123 123),(R Z2354 u42 42),Z3437⟩,⟨(R u79 Z647 79),(R u79 Z1599 79),(R Z2642 u123 123),Z3761⟩,⟨(R u114 Z929 114),Z1824,Z2842,Z3927⟩⟩,⟨⟨⟨Z182,Z4059,Z182,Z182⟩,Z1213,Z2048,Z3295⟩,⟨⟨(R u106 Z505 106),Z4151,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1503,Z2416,Z3540⟩,⟨(R Z723 u110 110),(R Z1653 u92 92),Z2682,Z3826⟩,⟨Z982,(R u37 Z1873 37),(R Z2881 u64 64),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3999,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1935 101),(R u121 Z2944 121)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4083,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u121 Z1268 121),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3316⟩,⟨(R u79 Z550 79),Z1544,(R (R Z2483 u108 108) u110 110),Z3645⟩,⟨Z795,(R u114 (R u106 Z1755 106) 114),Z2767,Z3884⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4027 u20 20),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1130 21),(R u101 Z1987 101),Z3158⟩,⟨⟨(R u1 Z408 1),Z4102,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1347,(R u37 Z2278 37),Z3353⟩,⟨(R Z589 u44 44),Z1584,Z2601,Z3716⟩,⟨Z818,Z1799,Z2813,Z3912⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4045 u26 26),(R Z162 u20 20),(R Z162 u20 20)⟩,(R u85 Z1170 85),Z2028,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z491,Z4131,Z491,Z491⟩,Z1413,Z2387,Z3458⟩,⟨Z671,(R Z1628 u64 64),Z2647,Z3784⟩,⟨Z956,Z1837,Z2852,Z3933⟩⟩,⟨⟨⟨Z186,Z4063,Z186,Z186⟩,Z1217,Z2052,Z3299⟩,⟨⟨Z516,Z4155,Z516,Z516⟩,Z1516,(R u79 Z2421 79),Z3572⟩,⟨(R u79 Z761 79),(R Z1657 u92 92),(R u114 Z2686 114),Z3854⟩,⟨Z1021,(R u101 Z1890 101),Z2887,Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3958,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1037 u92 92),(R u101 Z1898 101),Z2906⟩,⟨⟨Z193,Z4069,Z193,Z193⟩,Z1222,Z2057,Z3304⟩,⟨⟨Z532,Z4160,Z532,Z532⟩,Z1530,(R u79 Z2428 79),Z3602⟩,⟨(R u79 Z774 79),(R u101 (R u65 Z1692 65) 101),Z2691,Z3863⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4011,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1102,Z1958,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨(R u79 Z344 79),Z4090,(R u79 Z344 79),(R u79 Z344 79)⟩,(R Z1282 u81 81),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3322⟩,⟨(R u79 Z557 79),Z1553,(R u121 (R u114 Z2516 114) 121),Z3656⟩,⟨(R u79 Z806 79),Z1771,(R u114 Z2791 114),Z3898⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4032 u20 20),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1142 21),(R u101 Z1998 101),Z3199⟩,⟨⟨(R u65 Z447 65),Z4109,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1365 u25 25) u59 59),(R Z2325 u110 110),Z3415⟩,⟨(R (R Z614 u92 92) u108 108),(R u79 Z1589 79),(R Z2617 u49 49),Z3742⟩,⟨(R (R (R Z907 u20 20) u26 26) u50 50),Z1810,Z2829,Z3918⟩⟩,⟨⟨⟨Z175,Z4050,Z175,Z175⟩,Z1191,Z2034,(R Z3260 u123 123)⟩,⟨⟨(R u106 Z498 106),Z4137,(R u106 Z498 106),(R u106 Z498 106)⟩,(R u85 Z1482 85),(R Z2408 u15 15),Z3506⟩,⟨Z697,Z1634,(R u114 Z2674 114),Z3816⟩,⟨Z969,(R Z1844 u44 44),Z2858,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3983 u26 26),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1041 u92 92),(R u37 Z1907 37),Z2910⟩,⟨⟨Z286,Z4074,Z286,Z286⟩,Z1226,(R u121 (R u106 Z2096 106) 121),Z3308⟩,⟨⟨Z542,Z4164,Z542,Z542⟩,Z1537,Z2444,Z3616⟩,⟨Z788,Z1712,(R u37 (R u21 Z2710 21) 37),Z3873⟩⟩,⟨⟨⟨Z87,(R Z4018 u20 20),Z87,Z87⟩,(R u85 Z1106 85),(R u37 Z1969 37),(R (R (R Z3104 u92 92) u108 108) u122 122)⟩,⟨⟨Z375,Z4095,Z375,Z375⟩,(R (R Z1336 u92 92) u122 122),(R (R Z2196 u41 41) u59 59),Z3328⟩,⟨Z567,Z1560,(R (R u114 Z2588 114) u122 122),Z3663⟩,⟨(R u79 Z810 79),Z1782,(R u114 Z2796 114),Z3903⟩⟩,⟨⟨⟨Z139,(R Z4036 u26 26),Z139,Z139⟩,(R u85 Z1156 85),Z2016,(R (R Z3209 u110 110) u122 122)⟩,⟨⟨Z459,Z4113,Z459,Z459⟩,(R (R Z1390 u92 92) u123 123),Z2344,Z3433⟩,⟨Z618,(R u79 Z1596 79),Z2630,Z3758⟩,⟨(R u114 Z924 114),Z1814,Z2839,Z3924⟩⟩,⟨⟨⟨Z179,Z4055,Z179,Z179⟩,Z1202,Z2045,Z3292⟩,⟨⟨Z502,Z4148,Z502,Z502⟩,(R u85 Z1493 85),Z2413,Z3524⟩,⟨(R Z719 u110 110),Z1646,Z2678,Z3823⟩,⟨Z979,(R Z1868 u108 108),Z2869,(R Z3944 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3990,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1064 85),(R u37 Z1913 37),(R u121 Z2941 121)⟩,⟨⟨(R Z296 u69 69),Z4078,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1231,(R u106 Z2152 106),Z3312⟩,⟨Z546,Z1541,(R (R Z2461 u44 44) u64 64),Z3632⟩,⟨Z792,(R u114 (R u106 Z1752 106) 114),(R u101 (R u85 Z2745 85) 101),Z3880⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4022 u20 20),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1111 85),Z1983,(R u121 Z3143 121)⟩,⟨⟨Z404,Z4099,Z404,Z404⟩,(R (R Z1340 u92 92) u122 122),(R (R Z2221 u108 108) u123 123),Z3341⟩,⟨Z582,Z1580,(R (R u114 Z2593 114) u122 122),Z3670⟩,⟨Z814,Z1796,Z2806,Z3908⟩⟩,⟨⟨⟨Z152,(R Z4041 u26 26),Z152,Z152⟩,(R u85 Z1167 85),Z2023,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z486,Z4128,Z486,Z486⟩,Z1400,Z2382,Z3439⟩,⟨(R u79 Z648 79),Z1601,(R Z2644 u123 123),Z3762⟩,⟨(R Z930 u81 81),Z1825,Z2849,Z3928⟩⟩,⟨⟨⟨Z183,Z4060,Z183,Z183⟩,Z1214,Z2049,Z3296⟩,⟨⟨Z506,Z4152,Z506,Z506⟩,Z1504,(R u79 Z2417 79),Z3543⟩,⟨(R u79 Z751 79),(R Z1654 u92 92),Z2683,Z3828⟩,⟨(R Z985 u81 81),(R u37 Z1875 37),(R Z2883 u64 64),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4003,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1076,(R u101 Z1937 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u79 Z331 79),Z4084,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u121 Z1271 121),(R (R (R u106 Z2168 106) u110 110) u122 122),Z3317⟩,⟨(R u79 Z551 79),Z1545,(R (R Z2484 u108 108) u110 110),Z3649⟩,⟨Z796,(R u106 Z1756 106),Z2768,Z3885⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4028 u20 20),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1131 21),(R u101 Z1988 101),(R u58 Z3176 58)⟩,⟨⟨(R u65 Z434 65),Z4104,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1349,(R u101 Z2316 101),Z3359⟩,⟨(R Z590 u44 44),(R u79 Z1585 79),Z2604,Z3719⟩,⟨Z822,Z1800,Z2814,Z3913⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4046 u26 26),(R Z164 u20 20),(R Z164 u20 20)⟩,(R u85 Z1171 85),Z2029,Z3251⟩,⟨⟨(R u106 Z492 106),Z4132,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u21 Z1449 21),Z2388,Z3495⟩,⟨Z689,(R Z1629 u64 64),Z2652,Z3787⟩,⟨(R Z957 u20 20),(R Z1839 u44 44),Z2853,Z3934⟩⟩,⟨⟨⟨Z187,Z4064,Z187,Z187⟩,Z1218,Z2053,Z3300⟩,⟨⟨Z520,Z4156,Z520,Z520⟩,Z1520,(R u79 Z2424 79),Z3575⟩,⟨(R u79 Z762 79),(R Z1658 u92 92),(R u114 Z2687 114),Z3858⟩,⟨Z1022,(R u101 Z1891 101),Z2888,Z3954⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
