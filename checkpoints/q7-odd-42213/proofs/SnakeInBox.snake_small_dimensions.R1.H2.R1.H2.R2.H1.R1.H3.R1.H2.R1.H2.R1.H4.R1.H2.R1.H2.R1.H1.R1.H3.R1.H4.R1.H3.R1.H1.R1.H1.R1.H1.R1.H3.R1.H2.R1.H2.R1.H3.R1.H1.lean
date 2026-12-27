import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s2608639 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 98965710602256) (lf 155653) (lf 155653)) (lf 319523) (lf 56630687948871) (lf 57731273269289)) (node (node (lf 92919001325703) (lf 12080930868) (lf 92919001325703) (lf 92919001325703)) (lf 8560118009301034107016) (lf 8707854109071898083468) (lf 2056379)) (node (node (lf 29138736029715) (lf 14362001475) (lf 29138736029715) (lf 29138736029715)) (lf 97318323159184) (lf 1540282755446259734) (lf 3293467)) (node (lf 1269787) (lf 8389107741) (lf 123710025097375) (lf 3244363))) (node (node (node (lf 4630585349) (lf 98966247473176) (lf 4630585349) (lf 4630585349)) (lf 11342749829) (lf 8486430125394151096454) (lf 2056427)) (node (node (lf 9887797121270329483268) (lf 876579) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7315234853) (lf 16040714383) (lf 17249034431)) (node (node (lf 30238247673875) (lf 126457259802696) (lf 30238247673875) (lf 30238247673875)) (lf 103366241173668) (lf 16846119067) (lf 3457321)) (node (lf 33537050976269) (lf 4228341815) (lf 193520556802128) (lf 3277151))) (node (node (node (lf 4764803079) (lf 98966515908636) (lf 4764803079) (lf 4764803079)) (lf 88859811120685952352403462) (lf 1044949476249747652) (lf 131407143362735)) (node (node (lf 113809185431687) (lf 126455112319016) (lf 113809185431687) (lf 113809185431687)) (lf 4228259887) (lf 114912858284177) (lf 3227907)) (node (node (lf 87421443301511) (lf 14362280022) (lf 87421443301511) (lf 87421443301511)) (lf 828762948696850582) (lf 123709890977949) (lf 3473719)) (node (lf 990895282853224588) (lf 21475344444) (lf 15235326117) (lf 3309933))) (node (node (node (lf 22541666164743) (lf 98966650126366) (lf 22541666164743) (lf 22541666164743)) (lf 26940786663433) (lf 5436448837) (lf 2056371)) (node (node (lf 6493974569610265067656) (lf 138550545711156) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16040452239) (lf 14698569875) (lf 3326221)) (node (lf 7896026205551422750854) (lf 16845873339) (lf 1826911) (lf 3178821)) (node (lf 88521357631641) (lf 117111747322053) (lf 13208364209916567142438) (lf 3424633)))) (node (node (node (node (lf 1335429) (lf 109960827043856) (lf 1335429) (lf 1335429)) (lf 1859747) (lf 118211393167559) (lf 66527500509225)) (node (node (lf 92918464454789) (lf 1335363) (lf 92918464454789) (lf 92918464454789)) (lf 1532077) (lf 7449747535) (lf 141304224768221)) (node (node (lf 15944596496389) (lf 15435874371) (lf 15944596496389) (lf 15944596496389)) (lf 12550856883) (lf 122060220809366) (lf 3522845)) (node (lf 102815008792731) (lf 103916399665309) (lf 14967070879) (lf 3375445))) (node (node (node (lf 4630814725) (lf 116558433779736) (lf 4630814725) (lf 4630814725)) (lf 12148056197) (lf 44535120453701) (lf 13429788191944845393964)) (node (node (lf 95118293082253) (lf 983075) (lf 95118293082253) (lf 95118293082253)) (lf 11879686309) (lf 5436465225) (lf 16846151871)) (node (node (lf 47830836387863) (lf 138551887888456) (lf 47830836387863) (lf 47830836387863)) (lf 1396149973036613654) (lf 68725987057755) (lf 3195179)) (node (lf 10478020865789331144716) (lf 4228243487) (lf 123709890896033) (lf 3408225))) (node (node (node (lf 10134560903) (lf 109961632350236) (lf 10134560903) (lf 10134560903)) (lf 100616656707719) (lf 1044949476249747592) (lf 7449747505)) (node (node (lf 113810124955783) (lf 138549740404776) (lf 113810124955783) (lf 113810124955783)) (lf 7449600047) (lf 123709085556881) (lf 3326211)) (node (node (lf 118207768879239) (lf 15772418144) (lf 118207768879239) (lf 118207768879239)) (lf 101717107974297) (lf 123709890928845) (lf 3326269)) (node (lf 88521357615255) (lf 1597507) (lf 15906414757) (lf 3260783))) (node (node (node (lf 40133852209157) (lf 109961766567966) (lf 40133852209157) (lf 40133852209157)) (lf 10920940892388331929608) (lf 7315497029) (lf 137454121795762)) (node (node (lf 7674638256168252850312) (lf 116560447045686) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3288719401) (lf 5704818709) (lf 3457297)) (node (lf 1261021641035644936) (lf 16845856923) (lf 53332690001951) (lf 3342661)) (node (lf 123705863954585) (lf 13490495621) (lf 131407143297191) (lf 3539321)))) (node (node (node (node (lf 1597575) (lf 9664552976) (lf 1597575) (lf 1597575)) (lf 10773096719422698307588) (lf 118210990497927) (lf 15638012073)) (node (node (lf 110512261111941) (lf 14227767331) (lf 110512261111941) (lf 110512261111941)) (lf 1925295) (lf 14966989007) (lf 141304224653533)) (node (node (lf 46730922074117) (lf 1925315) (lf 46730922074117) (lf 46730922074117)) (lf 33538661720085) (lf 1794139) (lf 3309861)) (node (lf 120407194820755) (lf 139100905971885) (lf 14966972575) (lf 3424599))) (node (node (node (lf 13221568645) (lf 10201423896) (lf 13221568645) (lf 13221568645)) (lf 56628003282983) (lf 12101424440460528091144) (lf 139104127393965)) (node (node (lf 112711552835717) (lf 98967321215016) (lf 112711552835717) (lf 112711552835717)) (lf 11611185293) (lf 5436448841) (lf 140754267390142)) (node (node (lf 47830836371475) (lf 14227955796) (lf 47830836371475) (lf 47830836371475)) (lf 1396149973036613654) (lf 53332555767837) (lf 3326251)) (node (lf 10478164998020038557708) (lf 12819325087) (lf 1153045214564941984) (lf 3514795))) (node (node (node (lf 11208351879) (lf 126454307012636) (lf 11208351879) (lf 11208351879)) (lf 127005875364007) (lf 1695949) (lf 1657385143260479568)) (node (node (lf 44533509398537) (lf 109963242962996) (lf 44533509398537) (lf 44533509398537)) (lf 12819243183) (lf 1008921229322190992) (lf 3522821)) (node (node (lf 118209782145171) (lf 15772467302) (lf 118209782145171) (lf 118209782145171)) (lf 101717040857240) (lf 123709890863261) (lf 3350935)) (node (lf 105014032031895) (lf 1630403) (lf 129757540286628) (lf 3375473))) (node (node (node (lf 40134926016521) (lf 126454441230366) (lf 40134926016521) (lf 40134926016521)) (lf 128104984289445) (lf 15906513101) (lf 1024085)) (node (node (lf 1812127763) (lf 12214689846) (lf 1812127763) (lf 1812127763)) (lf 3288670225) (lf 14295908548) (lf 3277077)) (node (lf 101715094462601) (lf 4094124061) (lf 12913148743045081579550) (lf 3342663)) (node (lf 123705863938193) (lf 14295801989) (lf 1071984270166769830) (lf 3416479)))) (node (node (node (node (lf 1089541) (lf 85772107743256) (lf 1089541) (lf 1089541)) (lf 95119098552453) (lf 127007486173319) (lf 909419)) (node (node (lf 110512261243017) (lf 15033172003) (lf 110512261243017) (lf 110512261243017)) (lf 3288703013) (lf 16040714439) (lf 1153060609606910172)) (node (node (lf 83417800140907063963435012) (lf 16913031292) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 103916265447589) (lf 14967087323) (lf 3309863)) (node (lf 981886983818403986) (lf 1135011022429913244) (lf 1585320401457348688) (lf 3244381))) (node (node (node (lf 882795696314450053) (lf 86871887822876) (lf 882795696314450053) (lf 882795696314450053)) (lf 56628540203047) (lf 114912455614661) (lf 7449927727)) (node (node (lf 1171471) (lf 109962437656616) (lf 1171471) (lf 1171471)) (lf 15906218125) (lf 53331750363153) (lf 17249042656)) (node (node (lf 84023517546408279781031942) (lf 123159664394326) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 101717107859607) (lf 68725718556701) (lf 3506485)) (node (lf 846764701413228684) (lf 12819226783) (lf 1892579) (lf 3424615))) (node (node (node (lf 13356032135) (lf 138548935098396) (lf 13356032135) (lf 13356032135)) (lf 8486322024707362447522) (lf 1925327) (lf 1657385142991847472)) (node (node (lf 88520417992841) (lf 126455917625396) (lf 88520417992841) (lf 88520417992841)) (lf 11745419407) (lf 14698586323) (lf 3211529)) (node (node (lf 118209782145159) (lf 1925240) (lf 118209782145159) (lf 118209782145159)) (lf 4228341787) (lf 139103053717661) (lf 3473729)) (node (lf 8191210140627843104918) (lf 46734143692805) (lf 61029808136231) (lf 3506545))) (node (node (node (lf 79791760605864921497911300) (lf 138549069316126) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8560118009301034123428) (lf 13758931085) (lf 2072827)) (node (node (lf 14161207443) (lf 13422362691) (lf 14161207443) (lf 14161207443)) (lf 97318524493969) (lf 52232641372183) (lf 3424537)) (node (lf 101165808427158) (lf 4094074909) (lf 123710025162959) (lf 3490121)) (node (lf 1008894837821505680) (lf 56630151028807) (lf 7047274569) (lf 86871082516496))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 100065222246416) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1351843) (lf 56630687883271) (lf 8121032777)) (node (node (lf 110511187370119) (lf 12214255651) (lf 110511187370119) (lf 110511187370119)) (lf 385069) (lf 1695823) (lf 2072701)) (node (node (lf 46730922074131) (lf 14362894422) (lf 46730922074131) (lf 46730922074131)) (lf 12282405043) (lf 1540282755446259734) (lf 3326235)) (node (lf 10404369013426501156891) (lf 33538661785629) (lf 15101321375) (lf 3260747))) (node (node (node (lf 2483134469) (lf 100065759117336) (lf 2483134469) (lf 2483134469)) (lf 99517413499013) (lf 8486466154191170060422) (lf 1941613)) (node (node (lf 86321394720901) (lf 1925155) (lf 86321394720901) (lf 86321394720901)) (lf 4094009357) (lf 8781650092566125265038) (lf 17248936159)) (node (node (lf 47830433718291) (lf 13422649416) (lf 47830433718291) (lf 47830433718291)) (lf 103366442524836) (lf 9224371956933029675162) (lf 3506473)) (node (lf 51129237020685) (lf 4228341791) (lf 123710025212065) (lf 3293535))) (node (node (node (lf 2617434119) (lf 100066027552796) (lf 2617434119) (lf 2617434119)) (lf 100617059377319) (lf 936859236700815496) (lf 16040714415)) (node (node (lf 96217938927759) (lf 11275165736) (lf 96217938927759) (lf 96217938927759)) (lf 7449485359) (lf 123709085573265) (lf 3252619)) (node (node (lf 100615985504407) (lf 138552827412566) (lf 100615985504407) (lf 100615985504407)) (lf 855785096552431766) (lf 139103053766869) (lf 3506487)) (node (lf 1302559) (lf 175926021685296) (lf 15906709701) (lf 3342701))) (node (node (node (lf 40133852209159) (lf 100066161770526) (lf 40133852209159) (lf 40133852209159)) (lf 10920688686960707141640) (lf 6241787981) (lf 1859795)) (node (node (lf 7674566190327676371080) (lf 12214362166) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8781505959783715618958) (lf 8043744303020015894674) (lf 3211535)) (node (lf 1253401) (lf 12819325107) (lf 53332690034775) (lf 3195205)) (node (lf 88521357631633) (lf 13758963909) (lf 131407277777095) (lf 3449251)))) (node (node (node (node (lf 1597573) (lf 116557896908816) (lf 1597573) (lf 1597573)) (lf 1351717) (lf 127007486189767) (lf 15638257865)) (node (node (lf 110510650499205) (lf 1597603) (lf 110510650499205) (lf 110510650499205)) (lf 1925293) (lf 6375989319) (lf 141304224768189)) (node (node (lf 29139004497941) (lf 15436636262) (lf 29139004497941) (lf 29139004497941)) (lf 12282388627) (lf 118211594469526) (lf 3522847)) (node (lf 120407194837147) (lf 139100906021045) (lf 14967038159) (lf 3391829))) (node (node (node (lf 78582687194285503361908741) (lf 117657945423896) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 6641602578041397330052) (lf 40136939708425) (lf 16980484301)) (node (node (lf 112710479126669) (lf 1335416) (lf 112710479126669) (lf 112710479126669)) (lf 12685025453) (lf 6510223439) (lf 16040845503)) (node (node (lf 30238247673863) (lf 117661971955796) (lf 30238247673863) (lf 30238247673863)) (lf 170428463505446) (lf 53332555816989) (lf 3244331)) (node (lf 10478164980977407000588) (lf 11732412989545260630046) (lf 141302345474209) (lf 3440993))) (node (node (node (lf 11208302727) (lf 116558702215196) (lf 11208302727) (lf 11208302727)) (lf 127005875314855) (lf 1044949476249731208) (lf 7315726385)) (node (node (lf 113811198828687) (lf 100067638165556) (lf 113811198828687) (lf 113811198828687)) (lf 7449468943) (lf 123709085524113) (lf 3350935)) (node (node (lf 118209782161559) (lf 15033368672) (lf 118209782161559) (lf 118209782161559)) (lf 101717107875993) (lf 139103322218709) (lf 3211583)) (node (lf 105014166282391) (lf 565315) (lf 129757943185604) (lf 3285391))) (node (node (node (lf 40134925950981) (lf 116558836432926) (lf 40134925950981) (lf 40134925950981)) (lf 10920940892388331913224) (lf 7315628109) (lf 1024121)) (node (node (lf 7674638256168252833928) (lf 117659958689846) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 401455) (lf 1531274456545656852) (lf 3522833)) (node (lf 153933305790472) (lf 9224227824150620029082) (lf 53332689936415) (lf 3211591)) (node (lf 123705863954577) (lf 14295867589) (lf 1071984270166999238) (lf 3187075)))) (node (node (node (node (lf 1335443) (lf 15771762704) (lf 1335443) (lf 1335443)) (lf 10773132748219717271556) (lf 127007083520135) (lf 128108541313192)) (node (node (lf 92919001391241) (lf 14228414548) (lf 92919001391241) (lf 92919001391241)) (lf 1925307) (lf 16040730831) (lf 141304224653501)) (node (node (lf 46732801155093) (lf 983107) (lf 46732801155093) (lf 46732801155093)) (lf 1387141674136010772) (lf 6376104027) (lf 3326245)) (node (lf 120409073901723) (lf 139100905971869) (lf 8265145767599913156766) (lf 3473751))) (node (node (node (lf 11074117765) (lf 15771828248) (lf 11074117765) (lf 11074117765)) (lf 30239321546759) (lf 12101532526851584983048) (lf 1135037413930401964)) (node (node (lf 112711552966797) (lf 100066832859176) (lf 112711552966797) (lf 112711552966797)) (lf 15906218149) (lf 6510223437) (lf 140753462083774)) (node (node (lf 47832446984211) (lf 15772319828) (lf 47832446984211) (lf 47832446984211)) (lf 1396149973036613654) (lf 68725987057741) (lf 3391789)) (node (lf 103914654638235) (lf 105015642808479) (lf 9445746397716005126304) (lf 3539297))) (node (node (node (lf 13355835527) (lf 10469859356) (lf 13355835527) (lf 13355835527)) (lf 127005338427527) (lf 1794253) (lf 1657385143260479536)) (node (node (lf 10035389090457605750792) (lf 116560312827956) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 11879702671) (lf 1008921229322158224) (lf 3547567)) (node (node (lf 100615985488007) (lf 15436021862) (lf 100615985488007) (lf 100615985488007)) (lf 101717040758936) (lf 139103322218653) (lf 3375425)) (node (lf 122606218076311) (lf 1728707) (lf 129757942939812) (lf 3441009))) (node (node (node (lf 40134926082057) (lf 10604077086) (lf 40134926082057) (lf 40134926082057)) (lf 101716168319113) (lf 14027432077) (lf 1024053)) (node (node (lf 1234000593027235859) (lf 15772074038) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 401449) (lf 120960574963908) (lf 3277079)) (node (lf 101715631349897) (lf 8389107771) (lf 123710025195735) (lf 3375433)) (node (lf 123705863905425) (lf 7822338331541218279556) (lf 1071983720075411622) (lf 3383707)))) (node (node (node (node (lf 872488965) (lf 10200834072) (lf 872488965) (lf 872488965)) (lf 11611218085) (lf 127008023044231) (lf 1941739)) (node (node (lf 7379454317793297612932) (lf 15033720928) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 4094042157) (lf 13893165199) (lf 1153060609606910140)) (node (node (lf 83418980840616371454885892) (lf 116561655005256) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 846777897163571364) (lf 16846135515) (lf 3326247)) (node (lf 981886983952621714) (lf 1135011022429847708) (lf 193520556818524) (lf 3277149))) (node (node (node (lf 1105927) (lf 10469269532) (lf 1105927) (lf 1105927)) (lf 56628540137479) (lf 128107132035271) (lf 13503516619794991923246)) (node (node (lf 9961593097067841052678) (lf 116559507521576) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 8707709976289488437388) (lf 5436416017) (lf 3162371)) (node (node (lf 87421443301523) (lf 126458199326806) (lf 87421443301523) (lf 87421443301523)) (lf 105015642742935) (lf 105181121517887267174711324) (lf 3522869)) (node (lf 990879889489084556) (lf 860289795624386718) (lf 15638225061) (lf 3457383))) (node (node (node (lf 7305658333200028598407) (lf 10603487262) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8486285992611741450374) (lf 1925339) (lf 1657384043480219696)) (node (node (lf 97317584773263) (lf 12080472116) (lf 97317584773263) (lf 97317584773263)) (lf 16040452263) (lf 14295916691) (lf 3227913)) (node (node (lf 6715326495144419672198) (lf 16912449643) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12819341499) (lf 139103053652125) (lf 3506497)) (node (lf 8191210140627843104910) (lf 11953868503918762827842) (lf 1612349146718330950) (lf 3539313))) (node (node (node (lf 84122371432583) (lf 11274616867) (lf 84122371432583) (lf 84122371432583)) (lf 8560081976655523119240) (lf 15906611405) (lf 16980599003)) (node (node (lf 14161240211) (lf 13423370312) (lf 14161240211) (lf 14161240211)) (lf 97318390276241) (lf 188022797295686) (lf 3473689)) (node (lf 101165338640520) (lf 8389107765) (lf 15101321431) (lf 3539273)) (node (lf 1008894837687255184) (lf 56630687899719) (lf 7047274537) (lf 9663963152))))) (node (node (node (node (node (lf 1106053) (lf 9664225296) (lf 1106053) (lf 1106053)) (lf 1368227) (lf 98530627489893313900199942) (lf 8121032745)) (node (node (lf 110512261111943) (lf 12215148598) (lf 110512261111943) (lf 110512261111943)) (lf 10994736881380318609442) (lf 5436465223) (lf 68726792364093)) (node (node (lf 29139004465171) (lf 15033172035) (lf 29139004465171) (lf 29139004465171)) (lf 12550840499) (lf 122609976533143) (lf 3391773)) (node (lf 10404369013426501148690) (lf 68723570745373) (lf 14967070935) (lf 3293515))) (node (node (node (lf 2483200005) (lf 10201096216) (lf 2483200005) (lf 2483200005)) (lf 12148121765) (lf 8486466157489704943750) (lf 8389501005)) (node (node (lf 95117487743109) (lf 1335403) (lf 95117487743109) (lf 95117487743109)) (lf 7315365933) (lf 1712209) (lf 17248936127)) (node (node (lf 17044108140551) (lf 15772221512) (lf 17044108140551) (lf 17044108140551)) (lf 1499191) (lf 1810525) (lf 3522857)) (node (lf 51131384569877) (lf 4228309039) (lf 141302345490593) (lf 3318163))) (node (node (node (lf 4764917767) (lf 10469531676) (lf 4764917767) (lf 4764917767)) (lf 96218610196615) (lf 8560226109437932765320) (lf 1076488969238724782)) (node (node (lf 113810124972175) (lf 15771959336) (lf 113810124972175) (lf 113810124972175)) (lf 4228243495) (lf 123709085556937) (lf 3260675)) (node (node (lf 118208171548823) (lf 126458870415456) (lf 118208171548823) (lf 118208171548823)) (lf 855784546461073558) (lf 121510733455517) (lf 3522871)) (node (lf 52231030431767) (lf 21475344432) (lf 15906709669) (lf 3162479))) (node (node (node (lf 40134925950983) (lf 10603749406) (lf 40134925950983) (lf 40134925950983)) (lf 10920940892388331929636) (lf 7315529805) (lf 1859763)) (node (node (lf 7674638247921714299016) (lf 13087719478) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1450033) (lf 1744981) (lf 3293455)) (node (lf 13745439023113) (lf 12819325083) (lf 53332690034719) (lf 3227973)) (node (lf 123705863954589) (lf 14295834821) (lf 131407277777063) (lf 3473785)))) (node (node (node (node (lf 1204359) (lf 117657408552976) (lf 1204359) (lf 1204359)) (lf 29140078370853) (lf 113812943986823) (lf 15638257833)) (node (node (lf 92919001325701) (lf 13422362659) (lf 92919001325701) (lf 92919001325701)) (lf 1433763) (lf 7449862223) (lf 139105067180253)) (node (node (lf 46731190542357) (lf 1925187) (lf 46731190542357) (lf 46731190542357)) (lf 12550824083) (lf 122060220711062) (lf 3178789)) (node (lf 120409073885339) (lf 139100906021021) (lf 122609976598687) (lf 3539285))) (node (node (node (lf 9463472261) (lf 123155503644696) (lf 9463472261) (lf 9463472261)) (lf 1368103) (lf 44535120453641) (lf 16980484269)) (node (node (lf 95118293049477) (lf 16912449571) (lf 95118293049477) (lf 95118293049477)) (lf 15906250925) (lf 53331750412305) (lf 140754267521246)) (node (node (lf 47830433718279) (lf 123159530176596) (lf 47830433718279) (lf 47830433718279)) (lf 170428463505430) (lf 53332555767885) (lf 3260715)) (node (lf 10478164998020038606868) (lf 105015911309471) (lf 1153045214564942032) (lf 3473761))) (node (node (node (lf 13355786375) (lf 117658213859356) (lf 13355786375) (lf 13355786375)) (lf 127004935774343) (lf 647245) (lf 7315529777)) (node (node (lf 927837190414786694) (lf 12080144436) (lf 927837190414786694) (lf 927837190414786694)) (lf 91277957943850287122137102) (lf 1008921229322191048) (lf 3482023)) (node (node (lf 100615985488019) (lf 138553498501216) (lf 100615985488019) (lf 100615985488019)) (lf 101716973658265) (lf 123709890928797) (lf 3277119)) (node (lf 122606352326807) (lf 581699) (lf 129757943185572) (lf 3309935))) (node (node (node (lf 22541666230281) (lf 117658348077086) (lf 22541666230281) (lf 22541666230281)) (lf 97318121824421) (lf 14027432133) (lf 991317)) (node (node (lf 1204243) (lf 123157516910646) (lf 1204243) (lf 1204243)) (lf 3288703017) (lf 120960574963908) (lf 3391763)) (node (lf 153933305774088) (lf 1548349) (lf 52232909938719) (lf 3227975)) (node (lf 88521223381137) (lf 117111747289221) (lf 1071984270166999206) (lf 3219847)))) (node (node (node (node (lf 1597587) (lf 9664659472) (lf 1597587) (lf 1597587)) (lf 10773132750418740527108) (lf 127008023109831) (lf 1925227)) (node (node (lf 110511187435657) (lf 14362001443) (lf 110511187435657) (lf 110511187435657)) (lf 1053944579064430754) (lf 14027448463) (lf 141304224522429)) (node (node (lf 29139004465157) (lf 1597560) (lf 29139004465157) (lf 29139004465157)) (lf 101716973740197) (lf 6241869851) (lf 3211559)) (node (lf 837756402579759250) (lf 139100905906333) (lf 1843297) (lf 3490135))) (node (node (node (lf 13221601413) (lf 10201530392) (lf 13221601413) (lf 13221601413)) (lf 56628540153895) (lf 12101532530700077023240) (lf 1957999)) (node (node (lf 918828891648401540) (lf 11274838056) (lf 918828891648401540) (lf 918828891648401540)) (lf 12684992653) (lf 53331750395921) (lf 137454927200446)) (node (node (lf 47832447049751) (lf 14228062292) (lf 47832447049751) (lf 47832447049751)) (lf 105015777091751) (lf 53332555702301) (lf 3522863)) (node (lf 121506840682651) (lf 12819292335) (lf 1153045214564843680) (lf 3359079))) (node (node (node (lf 11208417415) (lf 15771861020) (lf 11208417415) (lf 11208417415)) (lf 127005875298439) (lf 1695939) (lf 13577299093589848621104)) (node (node (lf 10035389090457605734408) (lf 117659824472116) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 16040468655) (lf 1008921229187940496) (lf 3383707)) (node (node (lf 118208171532423) (lf 138553901154406) (lf 118208171532423) (lf 118208171532423)) (lf 101716906541208) (lf 139103053717709) (lf 3408193)) (node (lf 122606218043535) (lf 1613893) (lf 1892455) (lf 3457393))) (node (node (node (lf 79790579942186610048679940) (lf 15771877406) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 128104447385737) (lf 14832738501) (lf 696373)) (node (node (lf 10403111059) (lf 12214796342) (lf 10403111059) (lf 10403111059)) (lf 3288670225) (lf 14765695172) (lf 3375385)) (node (lf 828750302635278472) (lf 33539064504349) (lf 15101321435) (lf 3424585)) (node (lf 725166411895472272) (lf 1630279) (lf 1908841) (lf 83572547584016)))) (node (node (node (node (lf 1409359877) (lf 10939990040) (lf 1409359877) (lf 1409359877)) (lf 99517145063557) (lf 8486466157489772093634) (lf 1958123)) (node (node (lf 7379454317793767399558) (lf 15435874339) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 7315267629) (lf 16040845519) (lf 1153060609606779068)) (node (node (lf 1237015) (lf 117661166649416) (lf 1237015) (lf 1237015)) (lf 103366442524850) (lf 14832853147) (lf 3375401)) (node (lf 1286173) (lf 1135011022027194524) (lf 1585320401457348688) (lf 3211615))) (node (node (node (lf 1543577607) (lf 10940022812) (lf 1543577607) (lf 1543577607)) (lf 88858040197222780681601030) (lf 128106595147913) (lf 16040911055)) (node (node (lf 9961593105864873598982) (lf 117659019165736) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1433647) (lf 6510223377) (lf 3187075)) (node (node (lf 100615582834835) (lf 14362173526) (lf 100615582834835) (lf 100615582834835)) (lf 855785096552530086) (lf 123709890978005) (lf 3359031)) (node (lf 990895282853224602) (lf 175926021685296) (lf 15906660549) (lf 3539303))) (node (node (node (lf 1122313) (lf 10940039198) (lf 1122313) (lf 1122313)) (lf 8486322024707295297670) (lf 1053962173398220994) (lf 2056419)) (node (node (lf 97317584773257) (lf 15772057652) (lf 97317584773257) (lf 97317584773257)) (lf 12819226767) (lf 14698602707) (lf 3326217)) (node (node (lf 7895918115861830975622) (lf 16913358972) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12685107379) (lf 8265136760400524181660) (lf 3522881)) (node (lf 8191210140627843072142) (lf 11953832472922519257092) (lf 1612349146718330918) (lf 3252619))) (node (node (node (lf 92918464454791) (lf 11275624488) (lf 92918464454791) (lf 92918464454791)) (lf 8560118005452542083208) (lf 14832738445) (lf 16980598971)) (node (node (lf 945853788618670227) (lf 14227767363) (lf 945853788618670227) (lf 945853788618670227)) (lf 97318457409704) (lf 188022797295638) (lf 3490073)) (node (lf 828750302635278472) (lf 4094009373) (lf 123710025162911) (lf 3162443)) (node (lf 1335331) (lf 47833655336967) (lf 66527500755017) (lf 10939924496))))) (node (node (node (node (node (lf 1204357) (lf 13087408144) (lf 1204357) (lf 1204357)) (lf 1466531) (lf 98531217785703672605851654) (lf 7047028777)) (node (node (lf 84122371432581) (lf 548899) (lf 84122371432581) (lf 84122371432581)) (lf 1433773) (lf 6376005711) (lf 1711436585126035516)) (node (node (lf 46731190509587) (lf 15033983072) (lf 46731190509587) (lf 46731190509587)) (lf 12148170899) (lf 122060220809414) (lf 3490077)) (node (lf 87421711769747) (lf 95509714816837451367415836) (lf 122610245099679) (lf 3342667))) (node (node (node (lf 4630683653) (lf 109961363914776) (lf 4630683653) (lf 4630683653)) (lf 11611185285) (lf 1646665) (lf 8389500973)) (node (node (lf 112709673787525) (lf 1925283) (lf 112709673787525) (lf 112709673787525)) (lf 90673421238059478307602444) (lf 53331750412361) (lf 16846282975)) (node (node (lf 30238650343447) (lf 13422755912) (lf 30238650343447) (lf 30238650343447)) (lf 34638307581975) (lf 53332555817045) (lf 3162411)) (node (lf 51131384569869) (lf 4228309023) (lf 141302345474257) (lf 3375457))) (node (node (node (lf 4765048839) (lf 13087506460) (lf 4765048839) (lf 4765048839)) (lf 127005338443943) (lf 1044945627757707400) (lf 7449976881)) (node (node (lf 96217938911367) (lf 11275272232) (lf 96217938911367) (lf 96217938911367)) (lf 7449468967) (lf 114912724066449) (lf 3293443)) (node (node (lf 100615582834823) (lf 15033262176) (lf 100615582834823) (lf 100615582834823)) (lf 101717107974313) (lf 139103053766813) (lf 3277117)) (node (lf 10551960982613777399830) (lf 21475328048) (lf 15637979301) (lf 3211631))) (node (node (node (lf 22541666164741) (lf 13087522846) (lf 22541666164741) (lf 22541666164741)) (lf 10920940888539839889416) (lf 6241755205) (lf 1728691)) (node (node (lf 7674638256168252850316) (lf 109963377180726) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3288719401) (lf 6241820693) (lf 3440913)) (node (lf 153933305790484) (lf 12550824091) (lf 53332690001999) (lf 3293509)) (node (lf 88521357598865) (lf 117111478853765) (lf 128108608413863) (lf 3506553)))) (node (node (node (node (lf 1335431) (lf 123154966773776) (lf 1335431) (lf 1335431)) (lf 29139809902597) (lf 127008023060679) (lf 128108608430249)) (node (node (lf 110511187370117) (lf 13423108168) (lf 110511187370117) (lf 110511187370117)) (lf 1532079) (lf 14027448519) (lf 139105067180221)) (node (node (lf 29138736029701) (lf 1597547) (lf 29138736029701) (lf 29138736029701)) (lf 1482805) (lf 999917328870719638) (lf 3227941)) (node (lf 102815008776339) (lf 103915996946589) (lf 14967038111) (lf 3359063))) (node (node (node (lf 11074084997) (lf 126454038577176) (lf 11074084997) (lf 11074084997)) (lf 30239724216359) (lf 12101532530700077023300) (lf 15906480301)) (node (node (lf 112710479093893) (lf 16912769148) (lf 112710479093893) (lf 112710479093893)) (lf 12684992677) (lf 53331750395977) (lf 140754267521214)) (node (node (lf 47832447000599) (lf 126458065109076) (lf 47832447000599) (lf 47832447000599)) (lf 170427993604118) (lf 68725987057749) (lf 3309867)) (node (lf 10478164998020038606860) (lf 12819325111) (lf 1013431976714698912) (lf 3490145))) (node (node (node (lf 10134610055) (lf 123155772080156) (lf 10134610055) (lf 10134610055)) (lf 100617059360903) (lf 12175328519692063703106) (lf 7047094321)) (node (node (lf 927837191354310790) (lf 13087703092) (lf 927837191354310790) (lf 927837191354310790)) (lf 11879702695) (lf 941365585509941392) (lf 3514795)) (node (node (lf 118208171532435) (lf 15435915366) (lf 118208171532435) (lf 118208171532435)) (lf 101717040857256) (lf 139103322218701) (lf 3326271)) (node (lf 87421577519247) (lf 1614019) (lf 127558517031076) (lf 3342703))) (node (node (node (lf 40133852274697) (lf 123155906297886) (lf 40133852274697) (lf 40133852274697)) (lf 101716168335525) (lf 14832771277) (lf 991285)) (node (node (lf 1543675923) (lf 126456051843126) (lf 1543675923) (lf 1543675923)) (lf 401453) (lf 14765695186) (lf 3178773)) (node (lf 101715631349911) (lf 4094124085) (lf 52232641437727) (lf 3293511)) (node (lf 123705863938201) (lf 13758931077) (lf 1044962122311188646) (lf 3391869)))) (node (node (node (node (lf 873787397950718084) (lf 138548129792016) (lf 873787397950718084) (lf 873787397950718084)) (lf 99517413531813) (lf 118211393151111) (lf 893035)) (node (node (lf 110512261177481) (lf 14362632278) (lf 110512261177481) (lf 110512261177481)) (lf 1417261) (lf 14966972615) (lf 139104127525053)) (node (node (lf 46731190509573) (lf 16912449603) (lf 46731190509573) (lf 46731190509573)) (lf 103915996995749) (lf 6376087579) (lf 3227943)) (node (lf 981886983952629915) (lf 851282596235411612) (lf 53332690051153) (lf 3539287))) (node (node (node (lf 13221798021) (lf 138548666662936) (lf 13221798021) (lf 13221798021)) (lf 56627600613383) (lf 12101532530700077006856) (lf 7449927759)) (node (node (lf 918828892453707908) (lf 13087604776) (lf 918828892453707908) (lf 918828892453707908)) (lf 15906349229) (lf 6510223433) (lf 17249050849)) (node (node (lf 47832446984199) (lf 138552693194836) (lf 47832446984199) (lf 47832446984199)) (lf 105015777091735) (lf 68725987057693) (lf 3391797)) (node (lf 121508719730829) (lf 12819292319) (lf 1153045214430625952) (lf 3408231))) (node (node (node (lf 13355901063) (lf 10469965852) (lf 13355901063) (lf 13355901063)) (lf 6715398561535624495238) (lf 1794255) (lf 1657385143260282928)) (node (node (lf 88520417992845) (lf 123157382692916) (lf 88520417992845) (lf 88520417992845)) (lf 12819226791) (lf 14430150867) (lf 3178761)) (node (node (lf 118209782210711) (lf 983147) (lf 118209782210711) (lf 118209782210711)) (lf 4228358203) (lf 121510330736797) (lf 3440961)) (node (lf 8191075032088930599054) (lf 46734412161093) (lf 57731273252903) (lf 3482023))) (node (node (node (lf 79791760533807327459983364) (lf 10604183582) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 6789194545579406164104) (lf 15906480325) (lf 25233924200)) (node (node (lf 12013723795) (lf 138550679928886) (lf 12013723795) (lf 12013723795)) (lf 401425) (lf 1761367) (lf 3408153)) (node (lf 87971199107208) (lf 4094074925) (lf 123710025195679) (lf 3457353)) (node (lf 1008894837821505688) (lf 47834058006599) (lf 8121032807) (lf 85771570872336)))) (node (node (node (node (lf 2483101701) (lf 92369177608216) (lf 2483101701) (lf 2483101701)) (lf 12148088997) (lf 7896134315035445444742) (lf 1925347)) (node (node (lf 7379454317793767399556) (lf 15436374118) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 4094009381) (lf 14966972559) (lf 1139548160517701820)) (node (node (lf 17044108140563) (lf 123158724870216) (lf 17044108140563) (lf 17044108140563)) (lf 101167217918116) (lf 14698569883) (lf 3424553)) (node (lf 33537051025429) (lf 1564735) (lf 193520556818512) (lf 3244383))) (node (node (node (lf 2617319431) (lf 92369446043676) (lf 2617319431) (lf 2617319431)) (lf 88859811084653856798556166) (lf 128107132035209) (lf 16040911023)) (node (node (lf 87420906365063) (lf 123156577386536) (lf 87420906365063) (lf 87420906365063)) (lf 3288719399) (lf 123709085573321) (lf 3195139)) (node (node (lf 118207768879251) (lf 15772336214) (lf 118207768879251) (lf 118207768879251)) (lf 855785096552530070) (lf 139103322218715) (lf 3408183)) (node (lf 990895282651873420) (lf 175926021685296) (lf 15906660517) (lf 3178861))) (node (node (node (lf 40133315338247) (lf 92369580261406) (lf 40133315338247) (lf 40133315338247)) (lf 1384489) (lf 1679437) (lf 2056403)) (node (node (lf 114910844690577) (lf 12080578612) (lf 114910844690577) (lf 114910844690577)) (lf 16040583343) (lf 14430134419) (lf 3178765)) (node (node (lf 7896026202252887867526) (lf 16912449656) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12685107355) (lf 9298167940976811278492) (lf 3547567)) (node (lf 8191210140077751713934) (lf 11953868503918561476612) (lf 1612345848116068390) (lf 3375481))) (node (node (node (lf 110510650499207) (lf 12080021539) (lf 110510650499207) (lf 110510650499207)) (lf 8560118009301034123400) (lf 15906480269) (lf 2056411)) (node (node (lf 15944596496403) (lf 14228676692) (lf 15944596496403) (lf 15944596496403)) (lf 97318457376912) (lf 188022327394326) (lf 3522841)) (node (lf 101165808427144) (lf 8389107757) (lf 15101321423) (lf 3195211)) (node (lf 303139) (lf 56629748359175) (lf 66527500754985) (lf 92368640737296))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13ea4b0c3a70781 0x159c27d496387f6 0x17dc47749658802 0x1a7c2ac885692cf) (w 0x1eaa4b4c36d06f2 0x25b637c896b8fc6 0x88e111838f0645 0x14024b7c303067d)) (q (w 0x5ac37a86d50f1e 0x25ce2b4850092e3 0x1e3a4bac58b0a0d 0x1eec2ef49778fe6) (w 0x1cf2366c7930d9a 0x25ee37a89798fe6 0x25fe0b3897d865a 0x59a4c0c7f10fdd))) (q (q (w 0x87c1904983825e 0x30407249858cce 0x1ab2060c45d016e 0xd7c0cd49878cbe) (w 0x1bd24c4c1bb0382 0x263627e898b92ee 0x13ba4c7c06f02d6 0x264e34c89918cbe)) (q (w 0x1a624cac1350659 0x51428449978cf2 0xc84139831c9333 0x4ec0a0801684e7) (w 0x267609a84fe9337 0x267e2bc84090a19 0x6624d0c3e709e1 0x25ca4d1c30b0612)))) (q (q (q (w 0x1fc438249738252 0x26963f887548e0b 0x1a724d3c7ed0efd 0x1fcc3d349a98cf2) (w 0x26b61a688c69357 0x1e4a4d7c41100b5 0xd0a3c9c7bb0fae 0xedc19f49b1876e)) (q (w 0x1e2e3f8878a9367 0x1e3a4dac6110b95 0x26e627d89b79356 0x103c4ddc24b0bdd) (w 0x26fe20785ee937b 0x1d6c4e0c7b10f5d 0x142a4e2c59f1387 0xf8427649c7881e))) (q (q (w 0x272e4d688de9393 0x14324e6c6790d35 0x1adc4d449cf8822 0x274e4bc875293a3) (w 0xa524eac3c50656 0xf8427a49d7842e 0x276e0f081d693b3 0x277629286230d3d)) (q (w 0x277e3da87f30fa1 0x167a383c6cf0e0d 0x1e943c249e18f4e 0x278e142844f0e5e) (w 0x5a4f2c3070639 0x1b2c39849e78822 0x135c2774731850a 0x27ae124834293d3))))) (q (q (q (q (w 0xf124f6c3930d39 0x163c4cc49ef873e 0x27c60f081769333 0xf124f9c55909dd) (w 0xd2c46549f59386 0xd2445949f79162 0x11224fbc9f7069a 0xa524fcc44708da)) (q (w 0x1fc439b49fb8552 0x22ac48a801693fb 0x156433c89ec922b 0x28061c9831c93ff) (w 0xa52501c2430685 0x199c27943af875e 0x281610f83e50642 0x1a724f3c3d113cd))) (q (q (w 0x81413e45a58b4a 0x1f8c3f04a078406 0x16c2504c7570fc3 0x1ed2505c1e90a96) (w 0x199c1a04a0d8fe6 0x284633d8522941f 0xc4c39c87070351 0x1cbe39782849427)) (q (w 0x16d250ac54b13a1 0x27b250bc1e90b06 0x219c00b4a198aa6 0x52409f886790ba) (w 0x266c4364a1b828a 0x266e50d88971206 0x81410383411109 0x28061818a009437)))) (q (q (q (w 0x276250ec9d30781 0xf942784a1f8aae 0x288e04a81769443 0xca2512c2f3078d) (w 0x188c2e6432993a6 0x1fbe4d287ee944f 0x269638f87e30ead 0x28a6334868909dd)) (q (w 0x1d1428186d30f2d 0x28ae1f285ce8a07 0x28b622789a70f8d 0x1e42517c381078d) (w 0x1e3c27d47918fc6 0x1f8c3ba4a318daa 0x10d451ac7ab1467 0x1ab251cc59f146f))) (q (q (w 0x1c43fa4a3b8cf2 0x1cac3ee86c0947b 0xacc3194a3f8006 0xa02520c5cb0b9e) (w 0x290e31982ad0566 0x13ca522c3910529 0xc7c19186670d2a 0x29263f1871e948f)) (q (w 0x14942794a4b8fa6 0x29161c58a44949b 0x7740ef81e31345 0x26ac39e4a4f867e) (w 0x15a4199859f1357 0x275c18f4333874e 0x1b5439e832e93af 0x2946181831e8e7b)))))) (q (q (q (q (q (w 0x1b563c786d513c1 0x1e3e0c585470a45 0x1732529c62b0b95 0x19f43344a558c56) (w 0x11c42e54a57861a 0xe341ca829494b3 0xe5636586c8871b 0x19a2364c30701f9)) (q (w 0xc2433446cb8cfe 0x29763d8879494b7 0xc2414a4a5f8e86 0x298e33d866894c3) (w 0x166c532c9c30781 0x26e64dc859a94cf 0x166a534c4b70b41 0x1e5427f4a6b936e))) (q (q (w 0x29b619887430d9e 0x1e543678743065d 0x29be17983c48f2b 0x9a2538c6810529) (w 0x1de4367872305e6 0x1b3e30384b7086a 0x29ce40281e31089 0x1c8c3bcc7b10ef1)) (q (w 0x29de134843514eb 0x5b437fc6d30dfd 0x29ee08e816a94f3 0x168253ec4bd0b3d) (w 0x1b040014a7f894a 0x6240ec46c18d86 0x2a06036816a8d87 0x8141288a61067d)))) (q (q (q (w 0x2a0e181831a94c3 0x1c9238fc96b0e3d 0x1b4c3a247258da6 0x25ae12382948e8b) (w 0x2a1625b86070869 0x1b4c39d4a8780e6 0x28fe51f82848e77 0x1682544c2251505)) (q (w 0x12dc2174a8b946a 0x1cae3958284951b 0xcac547c39f0d69 0x2a4e03984329523) (w 0xa523c0c781089d 0x275a54ac38f0712 0x275e310866106c2 0x1eb43eac7d70fa9))) (q (q (w 0x2a662d0865b152f 0x162454dc18b0a45 0x1fc437b4a9d8cfe 0x1b4c3ed47378e6e) (w 0xc72369c75d0cb6 0x1f5c3bb4a9f855e 0x5b4550c6fb0eef 0x2a9605181c09547)) (q (w 0x1ffa553c7570789 0x2a12554c07300de 0x1682551c0731546 0x1732555c16d12da) (w 0x1e2c37b4aad8c5a 0x1af435d8002955f 0x1e563ca84fe8d77 0x1bec390c7d70e41))))) (q (q (q (q (w 0x260c4c584fe9563 0x14c42cd4ab3825e 0x29c63108a70956b 0x5aa55bc5890d69) (w 0x1f8c37c4ab98256 0x59c55dc7570df3 0xcc255fc3c5157b 0x1d841ee4ac1874e)) (q (w 0x1af6227877d0d7a 0x218a561c6790d5d 0x1a40b64ac58252 0x2b2629284ee958f) (w 0x112a565c4d70a11 0xfc42e74acd894a 0x2b4655d816a959f 0x2b560398ad3878e))) (q (q (w 0xe6a56bc11d09fd 0x1ad256cc2b706c2 0x61c0de4adb876e 0x2b7e2b0850895bb) (w 0x2b86284811d065d 0x5aa36ac6d50a01 0xfc427a4aa19542 0x136c185866895c7)) (q (w 0x2b9e0c380fc95cb 0x1ad2574c4db0616 0x29e43d94aeb8762 0x2bb64e185a094f3) (w 0x1b52199c1350665 0x21c0714aef896e 0x1fce3f9871c95e3 0x2752579c18b0379)))) (q (q (q (w 0x17421a49d5874e 0xda41b3866895eb 0x113c4d3879c86d3 0x1a04575479d8ae2) (w 0x33616c80cc934f 0xf0a16cc09902fd 0x1d6c1e34aeb85ee 0x1ebe2d087af0f62)) (q (w 0xe7257bc2f1078d 0xf121ccc3990512 0x11dc2e643298652 0xf5427a439d8b9e) (w 0x2bee311865295f3 0xf1a57ec10d1565 0x135c2784abd957a 0x9a4558816c95ff))) (q (q (w 0x9a2580c0730c0e 0x2c163038b0380e6 0x2c1e009800f02b9 0x1a6c33082a90635) (w 0x12ec21a4b09855a 0x2c3606180e89617 0x572587c5b90bdd 0x702588c007000a)) (q (w 0x18fc14a4b138152 0x2c5e2bc8506962b 0x2c660a884df0a15 0x2c6e039806d1011) (w 0x1d8a58ec5830d61 0x1641a047638fda 0x16e42f64b1f80ae 0x1f8e3f187d29643))))))) (q (q (q (q (q (q (w 0x1ee62ee87b90ca6 0x2c8e0bf802f063d 0x16da592c6350bc1 0x1eea593c54f098a) (w 0x1fcc3da47bb8fae 0x1fce1fa85f28f6b 0x196c3bac7e30ee9 0x1f8e03884bb086e)) (q (w 0x2ca611683f50bdd 0x1f7a595c2510679 0x2cbe27e8b2d92ee 0xc8a598c18906d5) (w 0x18d42f54b33805e 0x2cde0c481bc966b 0x19ac59cc66d126d 0xcec02a82569677))) (q (q (w 0xb444fd433b85ae 0x2cf602685ee93f7 0xc7a59fc6650635 0x11fc05b4b418cca) (w 0xe561ca80029687 0x17425a2c57b0a19 0x1c421b4b47855a 0x2d2e12a83409693)) (q (w 0x7725a6c3fb14d9 0x2fc0744b4f8186 0xebe1da83ae96a3 0xc7a5a9c28f0735) (w 0x18d43574b558452 0x2d6616d833c96af 0x2d6e33c83b50d5e 0xc0c4b782d70681)))) (q (q (q (w 0x2a7e54f831e96bb 0x5825afc57b0a11 0x1ad20b0c007000a 0x1d7c3ae4b618c6a) (w 0x2d8e1d7896e8ebb 0xbf25b2c0330381 0x3142514b678552 0xc0c5ad8a4496d3)) (q (w 0x2dae2a584ee96b7 0x13c25b6c5f312a5 0x1d7c3854b6f8062 0x2dc650483c48e17) (w 0x264c33385c9063d 0x264e2a584ef09ea 0x26ca5b9c75d0789 0x1ac25bac3030286))) (q (q (w 0x2dde53882950762 0xcea028c0510199 0x81412c40cd840a 0xcee1e8842484b3) (w 0x1072212c61d0c89 0xf44210441d87a2 0x107e1e8841e8843 0xfca271c3d309c5)) (q (w 0x81412b43f3879e 0x976102825c84af 0x108a12dc20504b5 0x186c319442387a2) (w 0x8ae101822a8c67 0x2dd2322c68f15b1 0x80c4fd4ad98692 0x18a630b862893f7))))) (q (q (q (q (w 0x90211ec2010479 0x80411f42418402 0xf6e1e583da847f 0xf721efc3cb07bd) (w 0xf3420243dd8796 0x101e1e68406880b 0x84231dc6190c75 0x7fc10a421183fe)) (q (w 0x84e0ff8212842b 0x2c22560c1351581 0x186c5214b098722 0x1f8e17a87e29487) (w 0xa060c0110181 0x1afc00146c78d8e 0xe36280028d7f 0x3ca015c6d10055))) (q (q (w 0x1c9c14240f38dda 0x1b4639482848d8b 0xa9a142c72d0509 0x1cd416642a78e66) (w 0x1bb63be844e859b 0x113a393c77f089d 0x1e1422747298f06 0x113e3c3844e8e5b)) (q (w 0xa9a079c7f101e5 0x1f5c37442a78fe2 0x1bf63d886fc8dd3 0x1baa384c75f0e11) (w 0x1d7c01546eb8ebe 0xb363af82cc8057 0x1b12399c7eb0f89 0x1fac37646c58fd6)))) (q (q (q (w 0x1afe3f686be8ddb 0x1c9a368c7ed0da1 0x1f7436d47278fda 0x1c3e3ee870e8db7) (w 0x1d9238bc7dd0e2d 0x1f743b647358fba 0x1d963e587c88ebf 0xa12001c7cb0005)) (q (w 0x1f2c39442858f96 0x1b963d286e48e53 0x1d9a380c7a50e01 0x1e943b747678f4a) (w 0x1dbe3d287a28edb 0x1cb2363c7a50d8d 0x1d443a7472d8f4a 0x1c4e3a887128e9f))) (q (q (w 0x1c6a381c7510e05 0x1d4436e471b8ea2 0x1d263a887488dbb 0x5a370c7510dc1) (w 0x115400b47519222 0xf4e1e9801688ab 0x5a1e7c3cf002d 0xf2400b477d921e)) (q (w 0xf461e880168793 0x5a3bfc8b7002d 0x23fc00b478391f6 0x1e1e48c80168f0b) (w 0x5a3d1c903002d 0x242c00b47a591ca 0x1f1648380168f63 0x5a3e4c8cf002d)))))) (q (q (q (q (q (w 0x211c00b47cb900e 0x5600a845c802f 0x11723ebc88b08b9 0x4422e400b8016) (w 0x117645387d68023 0x1df23a8c8a70ea1 0x22241e4477d914a 0x1dfe43e877e8793)) (q (w 0x1e123c1c88f0f05 0x22bc3c347859126 0x1e8e44b87a28f0f 0x1ec23d2c8850f49) (w 0x226c3e247b1913e 0x1f2644087c88f8b 0x5a3e5c7fd0f95 0x29841a14017907a))) (q (q (w 0x1f7630387e28faf 0x2452060c0050181 0x25640058011002a 0x51c09e83ce8fc7) (w 0x51c09e89148fd7 0x1fc61d389948fdb 0xc7a3fec7450659 0xcfa403c21f060e)) (q (w 0x28241e0483d875e 0x23441fd88d8908f 0x1ac416f83ba9117 0x1cb245bc6791476) (w 0xc7a467c56f0ada 0x23ee18188e5843a 0x23fe507824907a5 0x239a481c4db079d)))) (q (q (q (w 0x17b2483c869074e 0x292c32d490b8496 0x1b425e826b121f 0x49c43b491185ea) (w 0x283e2c788769233 0x10da525c36d078d 0x2abc2754a61896e 0x14c4086816d155f)) (q (w 0x2a2e545843696eb 0x28fa5bcc5610a1d 0x1ac251fc231046e 0x4843604b7b8cf2) (w 0x12ac259844e96fb 0x2e06084816c96ff 0x27762d089dd0cb5 0x2cc25c1c5650b35))) (q (q (w 0xc9c1344b85860a 0x18643294b8782d6 0x7fc1324b898c2e 0x13743c741ff8402) (w 0x3f23c7c67b0b0e 0xc1c5c5c4df029e 0x1bfc5c34b8d830e 0xc3794b878e4a)) (q (w 0x103c2f941398272 0x1cb43e086288de7 0x2e3e090832c8f83 0x2e0a5c8c7210fc9) (w 0x47c0b34b938a4e 0x16143f14b958206 0x2e661058320972f 0x1a725cdc05d04d5))))) (q (q (q (q (w 0xa143a34b9d8cfa 0x2fc0ee4747870e 0xe00186f0973f 0x177a378c479016d) (w 0x10342214ba1846a 0x2e9620489749747 0x1a7423d85430fc5 0x27225d3c679139a)) (q (w 0x3fc36349c98aaa 0x1fa43ae83c69753 0x8cc1974bab8cee 0x28c04580ea975b) (w 0x2d4603f8b50975f 0x16825d8c6230ca1 0x4940b54bb38966 0x18643284bb580c2))) (q (q (w 0x4ac5be4bb78c2e 0x2ee6039816a96fb 0x2b8626b820115c1 0x215a5ddc155139d) (w 0x55448a4bbd8702 0xc0c1a94bbf829e 0x141a5e0c3230642 0xedc5bd4bc3881e)) (q (w 0x187416d8a44978b 0xc08d4bc7840a 0x46e1058bc08007 0x17725e4c0450bbd) (w 0x5b25e5c2c3057e 0x176a5e6c0670222 0x2f225e7c48b091a 0x1bfc3f44bc98086)))) (q (q (q (w 0x40c07f853a97a3 0x1e0439486c10f36 0x2f465e8867697a7 0x13ca5eac40f0bd5) (w 0x1cc21a4bd789ae 0x2f6e077800297b3 0x5b25eec037079d 0xe8c1e04bdf80e6)) (q (w 0x18455c4be186e6 0x2f8e35c86b09573 0x19da5f2c3d517ad 0x9aa5f3c7210fca) (w 0x1f9a5f4c16d1562 0x80c5ee4beb8ef2 0x2826504867697bb 0xd125f6c36d1755))) (q (q (w 0x49c1974bef82ae 0x13c423a855e97e3 0x1fdc2ac881697e7 0x2fde00a83d097eb) (w 0x1cba5fcc96d02d5 0x2f025fdc2e705da 0x443d14bfd8726 0x2ffe49f80150016)) (q (w 0x9a23a6c74d0755 0x300e1e28c01934a 0x197435a4c05874a 0x302626b850e980f) (w 0xf0251bca370b41 0x5b2605c6f90eae 0x151c3f14c0d9576 0x1ddc21b4c0f8ab6)))))))) (q (q (q (q (q (q (q (w 0x1ed41334c118df6 0x30564bc832c9827 0x2f0a60bc72104d5 0x1bfc55c4bc389ae) (w 0x141c02b815a9833 0x2f343604c1b8a12 0x21525cacbb5172a 0x445ee4bb58726)) (q (w 0x307e32e85ec983b 0xcc2610c7450f79 0x144c2b8497b92f6 0x30964d283bc9847) (w 0x21a2613c58f10d5 0x270c2cd4c298b1e 0x2ac6558816a9387 0x2e1c1e24c2b84d2))) (q (q (w 0xbcc2cf87b30eba 0x30b624784cc970f 0xc6a617c5370b35 0xc7a618c2070406) (w 0xfd42874c338cc2 0x25b42cf4c35823a 0x10445fb4c3782da 0x30543a94bf78812)) (q (w 0x30ee26b89a09873 0x168261ec3050641 0x1be45534c3f8f66 0x310611a8328954f) (w 0x8d46014c43874e 0x311e16f8424988b 0xf4a624cb7b1476 0x2ac0e04c4b89be)))) (q (q (q (w 0x313e1dc86ae989b 0x2912595c3b31655 0x2fc0704c5196ba 0x10bc245859e98a7) (w 0x18c0b54c55894e 0x31661b6832098af 0x1ad25e5cbcb0789 0x283e1cf83a7141e)) (q (w 0x49c62dc3a70659 0x317e1fa850698bb 0x10125e7cbcf0b3d 0x8e41954405808e) (w 0x8ec1974c61874a 0x122424285da98c7 0xed419e4489979e 0x31962b5859e979f))) (q (q (w 0x1082633c5850a0d 0x107a634c5e30932 0x141602b84970a0a 0x1f9a635c0f909c5) (w 0x12e42cf4c6d9382 0x3a401680b698df 0x12fc2da402d81ce 0x33a639c58118e3)) (q (w 0x5fa027c49f009e 0x168c2d2449f811e 0x169615989cc8b47 0x13d263ac56109f5) (w 0x12c59e4c778a96 0xd04025817a967b 0x26de4db84fc98f3 0x31b42cf4c7b8b36))))) (q (q (q (q (w 0xb6c2f4825a98fb 0x21c0bf4c7f80b2 0x320e4bb89629903 0xf4a642c4bd0cb5) (w 0x125c2104c878106 0x79c0a0817c9913 0xfe42ed4c8b80f6 0x2a5c2d04c8d8c6e)) (q (w 0x13f2647c659152f 0x1240bf4c91826a 0x2d042e74c9382f2 0x325e2528444992b) (w 0xf7635d876107b9 0x178264cc62d0d3d 0x19bc45849df93be 0x32762b086b09937))) (q (q (w 0x13f264fc5690b3d 0x21c0ba4ca192ee 0x2d6616f8b589947 0x176a652c3e509e9) (w 0x1e023c9c5010f26 0x2d645384ca78e1e 0x32a61d786b30d62 0x13b2655c1810359)) (q (w 0x25dc27f4cad87ca 0x7340e981ba995f 0x14a42b18c7a83a7 0x32ce100832a9963) (w 0x19a265ac12f09fd 0x2abc0b34cb78b72 0x32e60868531155f 0xc8c18e830717b9)))) (q (q (q (w 0x32f608581669977 0x32d265fc3a70789 0x1ff43cb4cc1879a 0x1acc17081dc9987) (w 0x331e2b48c7a998b 0xf9c27a4cc9826a 0xf343018a8c9997 0x19b447e4a8d8796)) (q (w 0x32d45968676999b 0x333e1e6899c965b 0xc82668c6790d69 0x102c2f54cd38452) (w 0x335e2dc8cd58c7a 0xc8a66cc0cb03b9 0x33761a68cdb843e 0x19da66fc66b122d))) (q (q (w 0x135c4cc464f8c9e 0x338e043817699c3 0x10ca672c3cd09fd 0x2c1e44ce797d6) (w 0xfa42214ce9802a 0x245c2a588fc99d7 0x10ca676c66b0cda 0x33be1e583cd0c12)) (q (w 0x5ea678c2b30455 0x2fac33b4cf38132 0x1cc3048cef17d7 0x33d61f884f299df) (w 0x1aca66cc58119b1 0x156434f4cf78b06 0x1f7c4bb8cb499f3 0x84267ec90119f7)))))) (q (q (q (q (q (w 0x19e450c4cff8e1e 0x340e2dc8a2a9a03 0xf942e94d05843e 0x3426315869e9a0f) (w 0x142a4c5c98b02cd 0x13fa685c509092e 0x79c511498b9316 0x79c04981749447)) (q (w 0x13bc23a84f09a1b 0x2fce5f984ee9a1f 0xf02688c41512e9 0xbc41e24d139872) (w 0x345e3a989609a2b 0xe9c09a85031329 0x34662a484f48a07 0x142268dc54d13d1))) (q (q (w 0x143268ec50700ae 0xbcc65f4d1f882e 0x348e0aa850e9a43 0x16c2692c3f30b9d) (w 0x1bc0b54d2783ca 0x1ab462386b09a53 0x34ae1f285ca988f 0x34b63cb87450fe1)) (q (w 0x5aa697c2350f29 0x180c5f54d31825e 0xf9457f4a8d951a 0x34d633688fd1a67) (w 0x143a69bc4d71391 0x135c4f94417882e 0x34ee3118cf89a73 0x347269ec74518b9)))) (q (q (q (w 0x15f45dd4d3f8cbe 0x2eee26285ae8afb 0x21926a0c3e30885 0x32d4667882503d2) (w 0x136c2774d43879a 0x24340088ce89a8b 0x347e0a48d1e99d3 0x28826a3c2b90c65)) (q (w 0x16e42e74d4989b6 0xf9467684f49a97 0x2842676c66d11fa 0x33f433b4d4d8ae6) (w 0x19b447e8b6b09ae 0x23e44718603079a 0x5da67eccdf19da 0x3394219811d00ba))) (q (q (w 0x1f9c4bb87791a86 0x135c48086770fbe 0x180c1e583cd16d6 0x33f44128ccd19be) (w 0x33b64718ced11f2 0x33f62ba867f0a45 0x11c4276865f0d31 0x12ec32c4d4388da)) (q (w 0xadc3194d4f85ee 0x354e26c84ee9aa3 0x354a6aac4dd1a39 0x28cc3ab4d578a7a) (w 0x33b667689129ab3 0x195a6adc2f30cb1 0x11ec27a4d5d8faa 0x358629289e89abf))))) (q (q (q (q (w 0x271a6b1ca0d0bbd 0x47419649c789be 0x359e33589129acb 0x24226b4c5f50ced) (w 0x17d42fb84450816 0x168433b805d094a 0x1bfc3d387df02d6 0x3304097879712ee)) (q (w 0x15546748d351202 0x359c48b85250a86 0x23e433688fd07ca 0x33b448288e3151a) (w 0x329447e4cc19226 0x241454688f90cda 0x330469ac91319da 0x2a3469988f89983))) (q (q (w 0x359e4898ced120a 0x172c6b5c6631441 0x261c5104d6d87ca 0xf9422084910926) (w 0x35c624c86ac9adf 0x19e46b78d73892e 0x2a3447c8d6d0d22 0x24142aa854319d2)) (q (w 0x2012674c91319da 0x4742d084bd1446 0x27046678ce510ca 0x19dc3ef87e712ee) (w 0x2a3447c8ce90bea 0x33b44828d671202 0x330441288e31226 0x238e4898cdf0a4a)))) (q (q (q (w 0x141a511c5690b35 0x238c6664a8d8842 0x19bc48948e39226 0x238e4718d349983) (w 0x1422666c3e517ad 0x33c42e54ccf89ba 0x233266fc6630b9e 0x5f2660c3491982)) (q (w 0x51c63c417d8106 0x339617983c298f3 0x23341818c510639 0x2224335866f122e) (w 0x314648988e3121a 0x2334674c30316a9 0x4f41e488e30cde 0x244c4718c51028e))) (q (q (w 0x31464f783448793 0xf264718cc10791 0x265a660c54b09d9 0x33c62a58ced8d6e) (w 0x2dca69ac24b0681 0x15a427d4d67873e 0x25dc56b4d6d879a 0x35d610f831e9adf)) (q (w 0x9026bbc57b0d59 0xac41154d798e2e 0x35f61db83449af7 0x29426bfc3470639) (w 0x20926c0c347043e 0x110a677c3c919de 0x543c24d838116 0x361649980110016))))))) (q (q (q (q (q (q (w 0x312a5c2c3b11709 0x312e28685090836 0x361e2a880ab0375 0x362610f83050635) (w 0x362e2358513089d 0x176c2ef82c70479 0x363e2dc89ba9b1b 0x32325b4c4c116d1)) (q (w 0x180c33b4c8d8bf2 0x364e26d86c89b23 0x353629f84dd1a99 0x2c721b2c3650331) (w 0x365e32f8d958d6e 0x366625f84c50021 0xcb26cdc3af1585 0x367e4bc8d9d825e))) (q (q (w 0xadc6d0c35b0529 0x319a6d1c69d0d32 0x5044f84c6789ba 0xd961b281d693e3) (w 0x363a6d2c62f0ba1 0x2eb41084d8f8c1a 0x1cac363870f026e 0x12842124bad8e5e)) (q (w 0x12142034da785c2 0x1d0c52e84fc9b53 0x29f24cac995026a 0x28ba4fac2f713ea) (w 0xbcc0ff4dab85ee 0x302e605816683ff 0x22a26d6c4b7146d 0x19b44484daf8cd6)))) (q (q (q (w 0x1fa439281fe9b63 0x264c6d84db38cee 0x23ee1a388fa9327 0x2c826dac2d104f1) (w 0x2f440b34b2184a2 0x3604302887a9b6f 0x360443d8db31152 0x177444e4db39152)) (q (w 0x36ee036816c9b73 0x27a20ffc60503fd 0x15ec5bd4dbd8a96 0x36c26dfccb3073e) (w 0x1eec2ee4dc19b7a 0x370445447bb8e82 0x370e333831e9b83 0x264e35b89931151))) (q (q (w 0x216c44885831415 0x1c744bc8ac10cda 0x21ec35b81ff0402 0x22544c9834d1152) (w 0x264e6d988831b82 0x16e410f8a2b1b61 0x4bc44a4a0b913a 0x36c61008dbf065e)) (q (w 0x17dc43d8d051139 0x17d433688910c0a 0x3414301888c9a0b 0x36c44bc87df0cee) (w 0x220c4c9881b0d6e 0x2ab24c9c8a91b66 0x97c1a94d05844a 0x36fe30286769b63))))) (q (q (q (q (w 0x17dc4468a0b10f5 0x1a7a446c6030c0a 0x14943118a0b86da 0x12f42d0865b1756) (w 0x19dc4544dc185ee 0x2f526e2c9790fbe 0x336c43d4bd58b72 0x19dc3f4872503fe)) (q (w 0x18fc6dc4dc79152 0x1e726dcc2010c6a 0x168427c85130a6a 0x177c24486490b3e) (w 0xb8c123889d0bba 0x216c1cf80c31b72 0x1fec4b083c1065e 0x1d1450689c110f6))) (q (q (w 0xb9417982f70eba 0x2eac3f487df0fce 0x221c10088a90cee 0x29141c9883b1142) (w 0x228c0fe8dc706da 0x264c44c8db31106 0x22542c78ae083fb 0x21ec1a6881b025e)) (q (w 0x22443f4872503fe 0xe9c336867710b6 0x3714659832f1152 0x36cc441820103fa) (w 0x17d444688a883fb 0x158435941fd83fa 0x197c28741ff8c6a 0xfd45bc42018d6a)))) (q (q (q (w 0xd3468647fb823a 0x7f46d788ac9037 0x20ee25c85a083fb 0x216e2f68499083d) (w 0x1cf438e487b9376 0x221e1fa8ad69107 0x101a446c3090679 0x14b45d9476b8ed6)) (q (w 0x1e436e8b7e9123 0x225632f84f28dbb 0x24c44cc2f91619 0x228624885b6913b) (w 0x2cc2451c4630a75 0x19bc45448ad8612 0x264e08e84fc9153 0x271a4dec5b91379))) (q (q (w 0x22a443f49c7827e 0xf2441241fd83fa 0x13e0ea804e8793 0x350a0eac47f1a8d) (w 0x7c46c3482588de 0x22a630b8d8a90ff 0x26f256bc34d1ae9 0x185c3e049bd8c1a)) (q (w 0x274002809e8f83 0xbfc1438300813b 0x135422884d2813f 0xc061838ad685ff) (w 0x134e46380971029 0x135646380851229 0x2b5e293852d089d 0x2b860fe81091751)))))) (q (q (q (q (q (w 0x209a5bcc0151839 0x99a51ecb1b147a 0xf7258dc23700c2 0x1adc51d43dd83fa) (w 0x307611a832e9753 0xfec659c12309fd 0x26364c681669a1b 0x5a26a1c3570655)) (q (w 0x19e43344d47825e 0x361e09184fc9aeb 0x1e9a6c5c3fb09fd 0x13742874daf995e) (w 0x77c0f081989b67 0x4cc1974db983ba 0x371e163863a9b8b 0x7f435d86ef0231))) (q (q (w 0x1bbe38682148233 0x1ad26e4c13f02f1 0x187458a4dcb8c7e 0x16c26e6c5f3162b) (w 0x4dc08c48a19142 0x196208cc12f0266 0x1f026e7c2bf058e 0x37463288659053a)) (q (w 0x36826bfc3031afd 0x6ec0de82dd056a 0x143216ec1d913b6 0x14324edc05500b2) (w 0x360a6d0c049009a 0x15b427e4d8387ce 0x1dc4203456d8252 0x1324261800a8ee3)))) (q (q (q (w 0x375635b8bc49ba7 0x13ca6ebc62d0d31 0x4a40b54dd98cc6 0x167c231859a9bb7) (w 0x28fe0fe8a3e9bbb 0x1afa35dc1fd0d75 0x7f41ca46bf83fa 0x1b060fe86c0872b)) (q (w 0x1cba363c1fd0d8d 0x7f4398472f83fa 0x1cae0fe872a8e63 0x1b42362c1fd0d89) (w 0x7f414246d183fa 0x4e60fe8138850b 0x2fea4f1c1fd13c5 0x7f43a34bfb83fa))) (q (q (w 0x2e560fe8b948e8f 0xa5e9c1fd17a5 0x7f45ed400383fa 0x2df60fe8b7c97b7) (w 0x33020fec1fd1759 0x1c6411f4bad87ca 0x1ca43cd4ddf8d8e 0x24ea3cdc8a30e53)) (q (w 0x2f52451c91d1a06 0x18342f64bd58c16 0x205a681c5b90496 0x1b5a6f0c9290972) (w 0x378e03c86d78d76 0x26326f2c4b70cb1 0x37a60868de7825e 0x5400580110f89))))) (q (q (q (q (w 0xe542274deb9292 0xf1c1d08bfa9bdb 0x198434c4def8782 0xae415b81c09be3) (w 0x25ae102896a9be7 0xd245ae4df58be2 0x3ec28f81989bef 0x5246d081769bf3)) (q (w 0x276c6d089ae9bf7 0x52c56549af8292 0x37fe210850c9bfb 0xe5a700c1291319) (w 0x17ba701c287051e 0x1e02702c24d0836 0x2d52703c5670ac6 0xebc35a4e098692))) (q (q (w 0xcb44e989609c17 0xf5c6f64e0d874e 0x1fce11687f29c1f 0x384630d86210d35) (w 0x13c2709c04d083d 0x324c18e8cbb0cce 0x17b402c85ea9c2b 0x1e043af84069c2f)) (q (w 0x1d7e20d8d22880f 0x1d4270cc13514d9 0xcaa70dc13d028e 0x186c6954e1d846a) (w 0x19b44994d2b8c3e 0x38862a589969c3f 0x325a711c23504d1 0x18446954c9787ea)))) (q (q (q (w 0x38961fd842e9a57 0x187c31084d70cd1 0xe543b84e278606 0x38a633689588ee3) (w 0x2572715c13309f9 0xedc43a4e2d8cd6 0x18842b085690d6a 0x19bc46e4e2f8c3a)) (q (w 0x2dc65b886769c63 0x25625f3cbe704d5 0x87c2e64b7196e2 0x242a719c61f0c36) (w 0x2372485c61f0c3a 0x2a3a719c66f1c66 0xd0a547c61d0c42 0x1ad271ac34b0286))) (q (q (w 0x8743a84e378b1e 0x38dc43a47518276 0x1874310839f074e 0x18743108d769c6f) (w 0x38e671989589aef 0x1da71dc37f13c5 0x4dc27f46d78dae 0x38e417e4e3d8806)) (q (w 0xbf271cc2910516 0x184417e4e3f84be 0x17d41728b709c83 0x19dc4ac4b719c72) (w 0x12dc2cf87ab0fc2 0xa2c72047ab8bea 0x158435a428b8522 0x188414589250f56))))))))) (q (q (q (q (q (q (q (q (w 0x38e45b8839f0c3a 0x1eae2c186b48517 0x252435b8e2d12b1 0x292c708428b8516) (w 0x1fa43ae8e2d05ca 0xa2c71c85f50cee 0x2dc61db8b1c8517 0x9aa145c28b12b1)) (q (w 0x389c4994e1180e6 0x38e6337866d11ba 0x1f7a720c7e10ced 0x1cc43e74d639ac6) (w 0x391631c89e29c87 0x3672188c311078d 0x25dc6c54a1d943a 0x363436387189c8f))) (q (q (w 0x39264f489329b1b 0x1a7a4e1c9c3078d 0x392e2cd85251496 0x39361e28abb1bb5) (w 0x29a2606cc0d078d 0x14c2104a7994f2 0x394633589589c9f 0x394e1ca876907bd)) (q (w 0x136c185814d15cd 0x10dc23385a09cab 0x388470f4e57895e 0x1a7c2a58e1e9c43) (w 0xdb44ac861b0c42 0x1fa43ae8949078e 0xbcc4ac86050cee 0x387e4ac8e2d118a)))) (q (q (q (w 0x39660b680670d8d 0x388272dc2f30cb5 0x38864ac861b0d6e 0x23cc43a83b70f55) (w 0x188427e812f0252 0x4bc60e47ab8c3a 0x282e2928a0a983b 0x1d7430d86211c95)) (q (w 0x19dc3f389c10fd2 0x256470f88c50c0a 0x188435c86ae9c97 0xe7c70f85950c3a) (w 0x14a45bf4e1f9c96 0xe52725c59b0b3e 0xf1272ec123025a 0x19dc3f4875d1c3e))) (q (q (w 0x387e4ac88c50c0a 0x387c547c561151d 0x19dc3f4875d078a 0xbcc4ac88c50c0a) (w 0x19bc4ac4e1f918a 0x2542730c8dd1cbf 0x242e2fa85f71216 0x2562731c4650c51)) (q (w 0x38ca485ce1f1216 0xfd427d4d699ad2 0x1f7c4bb87aa9ccb 0x25644198e1f1ad2) (w 0x24fc35b8d768f57 0x39444ae89490f56 0x35a671b893e8f57 0x19426bbcb7f0b3d))))) (q (q (q (q (w 0x24fa14ec659053a 0x34ac4994e399c72 0x12dc4928e1f1c52 0x19dc3f389c10b3e) (w 0x242e48589590f56 0x4bc4ac8b2f0ced 0x17d47194b2f9066 0x38ce4ac8d2b9c3e)) (q (w 0x35a2728c6db0e55 0x242c4798e33165e 0x166c50583c09217 0x25743d5861b0c42) (w 0x27043f4875d1216 0x38cc4ac86770fce 0x19423d5c9590cd6 0x38844ae490b88d6))) (q (q (w 0xfc1974a0b9292 0x29a403c403f825e 0x185470386db17a6 0x387c12f8833121a) (w 0x743d585630ace 0x14d45da869e8db7 0x188425985a10a4a 0xfc36d4b2f8c36)) (q (w 0x4bc0b3816b1b82 0x1eac3108e2f11e6 0x1f543f486ff0e8a 0x1f9c4e08b2f0fca) (w 0x282c41989590cee 0x359456546db92ba 0x23cc3d585611c6e 0x1d1436d893f1c4e)))) (q (q (q (w 0x24cc4ac86770fd2 0x25646958e611c52 0x1eae1cf83c08db7 0x1b6e4ac866b0db5) (w 0x38b2419c07b13e1 0x25264ac89491c42 0x38c2504ca09077d 0xe7c35a859315b2)) (q (w 0x116c22c861d0c42 0x165427b89590db6 0x1d7453744599292 0x23144ac86770fd2) (w 0xc0447f445988b2 0x188447d8e1b0cd2 0x1b6c1a5861f114e 0x256471884590606))) (q (q (w 0x1494547859a88b3 0x18845d5836d0d3e 0x19dc3f389c10c36 0xf14179894912b2) (w 0x19dc3f4875d05e6 0x14ac5da445b92b2 0x12ac29289e30d3e 0x1854310859f0b36)) (q (w 0x2524597890d0c36 0x159c2b189e28b27 0xb0417783a10b26 0x243430a8bab0782) (w 0x270459787e90eba 0x116447986770fce 0xc8a2c9c94912b2 0x3a405f881b0ea2)))))) (q (q (q (q (q (w 0x1a7c29285a1094a 0x79c049859306da 0x37044628813069a 0xa2c30d862108b6) (w 0x1f9c4e088dd0db6 0x1fc443a87e50faa 0x23cc33b87e90e8a 0x38b44a4895908b2)) (q (w 0x12ac56b428b92b2 0x116e09b86c088b3 0xa2e4ac866f0515 0x164e16282c90bb9) (w 0x256430dc8470ced 0x204e500895c8ea3 0x206e4ac828b1c71 0xa2c49f8e370ea1))) (q (q (w 0xfca3a8c81b11e6 0xfd4542481b8062 0x8b411a89510be6 0x211e4a4861f0c3a) (w 0x166c42a852f1025 0x389c1a48933156a 0x2542409c9490db6 0x187411682350de6)) (q (w 0x14bc3a3461f8c3e 0x2ad42cd829b05ce 0x23144a48615078a 0x18542928e488c2b) (w 0x252430f8d430b36 0x1fa43a2875d118a 0x270440988f31c6e 0xf1230ac8dd0fce)))) (q (q (q (w 0x1d74462884704c2 0x23cc71b87790fd2 0x2704145893f1026 0x1fa43a2832b0fce) (w 0x270440988f31c6e 0xa2c49f88dd0fce 0xa2c49f8615124a 0x9864ac86770ea2)) (q (w 0x1d4430ac36d19b9 0x397c36d88dd04c2 0x187e152865a84c3 0x158430e86210d69) (w 0x2b2c499461d84c2 0x1584145893f1c52 0xeec30e426184c2 0x5140a582930522))) (q (q (w 0x1b6c145893f04c2 0x121c32c42619c66 0x160c6ea428b891a 0xa4e35b8b7a8523) (w 0x13fa30ec29f0e5d 0x188672e83950806 0x25144288d0112a9 0x1bce6d484fa8db7)) (q (w 0x99c13582bf0481 0x1d46036826a857f 0x23dc43c83031af9 0x211e14182409027) (w 0xf7242ac39313a1 0x196a1eec0210856 0xa4446b442b85ee 0x21d6465886111c2))))) (q (q (q (q (w 0xc0c1a0820516c5 0x21a2453c2610692 0x1e1a462c8e715b2 0xd2450048dd8106) (w 0x23fe10a826491e7 0x1caa486c2f31711 0x9542f749259af2 0x74012826a9267)) (q (w 0x20dc1a488f6927f 0x210c35b8a189293 0xc4a4a8c67911da 0x17424acc20d06ee) (w 0x2fc02d495d8c5a 0x9a416386549403 0xea439542c785d2 0x176432846558746))) (q (q (w 0x113c38d82409417 0x1742547c3f707f6 0x190c5d44ab58d2e 0x67e0cf83bc965f) (w 0x2ed60ee84a10d69 0x35ea680c4690cb5 0x113a695c5d10066 0xcf2680cb7f1a02)) (q (w 0xc4a6b4c207040a 0x13fa6bdc20d0706 0x1d9c3884dd58266 0x387e1b689dc9c37) (w 0x4f4710c1470f0d 0x2d5454f820316c6 0x23dc4a4830314a2 0x389e13088e1106e)))) (q (q (q (w 0x99a714c63f1751 0x37141ca80290042 0x38b6316822a84cf 0xa52717c1a50781) (w 0x984060429584c2 0x1f5e13087d68183 0x2a521c6c2610719 0x9845204a9584c2)) (q (w 0x27ee13089fa9483 0x29121d7c261075d 0x9845bb4a4584c2 0x2d6e1308b5a96ef) (w 0x20f25b1c26116c5 0x984005483d84c2 0x4613080108017 0x2fda00ac2610029))) (q (q (w 0x9846544bf784c2 0x368e1308da29953 0x36626cdc2611b35 0x9846e94d9984c2) (w 0xb7613082dc9ba7 0x382a5bcc26116f1 0x9846fa4e0b84c2 0x986130896a9beb)) (q (w 0x194432d82c30c75 0xa8615082148587 0x194431d82e90cb5 0x38c6150826492d7) (w 0x1f22719c13b0f0d 0x8c41324e378016 0xc0c1a4831c9c73 0xe943974e4991da))))))) (q (q (q (q (q (q (w 0x39865ac8e0a9cbf 0x13fa733c0150f0d 0x8b42ee4e6987ea 0x122c243842e9cd7) (w 0x540088e36890f 0x81c101831e9c6f 0x2c00a877e9cdb 0xb545e382769cdf)) (q (w 0x39ce1dc82949ce3 0x77273ac305116d 0x3260a080c906ca 0x32521b2c0a30071) (w 0x352a64ac21f0c22 0x447334d4b8c1a 0xddc3974e678016 0xff427f436f86de))) (q (q (w 0x39e61dc8b7a9cef 0x337418f8a451cea 0x77273dc21f1cda 0xee46624e7d9b4e) (w 0x39fe316869a998b 0x7a46628a4516ee 0x1aca740c6b70cf2 0x19e47304e838772)) (q (w 0x372e1dc8dca9cc3 0x3a1635a89a71ce5 0x39da743ccc516ed 0x79c3fb4e77826e) (w 0x7b43fc4e8983c2 0x5fa3fcce891072 0x87c6a54e898126 0xe3417c80e09d17)))) (q (q (q (w 0x28c0dd81c1039e 0x3a3606180e08377 0x1adc4d4c38d1351 0x27ae0a389ea9d1f) (w 0xa5265ec1291979 0x7040de80a90312 0x115c6dc4e91871a 0x52749cda7084a)) (q (w 0xeb414a4cfd99fa 0xe4c66d43ad8766 0x35ce6b9833a9d2b 0x2c00a8011002d) (w 0x70417c838c9d2f 0x3a6626380ab01d6 0xb7274dcd8111ad 0x16446f542dd830e))) (q (q (w 0x388447b4e9d8b12 0x3a7e7148e8e9c43 0x9846e5865d1b99 0xe941954ea1852a) (w 0x3a7a751c63b1b8e 0x447374e9f8aa6 0x34d61818d349cdf 0x2cde1c68b370529)) (q (w 0xa52752c2c5047d 0x4ec16e4ea786d6 0x914040827685bb 0x3aae5228a829d53) (w 0xe52707c3d91c1d 0xb72756c1030222 0xf421942dd8026 0x1f7c4bb83fd09fe))))) (q (q (q (q (w 0x9f2757c7e70ef2 0x23b2758c24d0c1a 0x280c5224e9b9d36 0xeb436182949d67) (w 0x3ade231842e9d6b 0x8b412585dd129d 0x7a40bc4eb98c32 0x53448a4ebb8286)) (q (w 0x216c2f74ebd82a6 0x215c086883490b7 0x138c22b84249d7f 0xe2760c6690d6a) (w 0x3b162e98ec383aa 0x2d82763c7ed16c5 0x85c1d74ec98ac2 0x3b366d381da9d97))) (q (q (w 0x2f3a767c0ad0371 0x35fc5e7ca450486 0x19c418188ab12be 0x86c5564ed18cda) (w 0x19b476888de9da7 0x3b441a388de9da3 0x50448a4ed18cda 0x13243f14ed58276)) (q (w 0x29c45c24ed78986 0x18fc60f4b85852a 0x307e123860f1b96 0x260a366c6cd1969) (w 0x332443b4ed98dfe 0x3b762c087e29db7 0x302a76fc5890fc5 0x20d41b683931d7e)))) (q (q (q (w 0x3b8e17b88149dc3 0x37c2772cd8b12a5 0x15d43f1854f0c56 0x87c18f8e7b0afe) (w 0xe4c1914df18d6e 0x2cfc55682949cf7 0xa041678a451b12 0x2643088ee784fa)) (q (w 0x2040bd4ee9843e 0x1ad2775c9151daa 0x29140e581cd1ce2 0x234191817b02fe) (w 0x22ac18086791dd6 0x252c2988edb043e 0x23d473d88571be2 0x39e452241cd843e))) (q (q (w 0xfec5594df18646 0x29146e589531ce3 0x39ca73cc6791156 0x36244e68b7b0c5a) (w 0x160c50c8ebf1cf2 0x22ac47a86790d6e 0x249c41a867112be 0xdb47064e798cda)) (q (w 0xa542bf8b2e9db7 0x14fc2a7862d0fc6 0x3b6c6c489d1139a 0x22ac73c88770d6e) (w 0x20d4097867112be 0x1aca597c66d11ea 0x9e41cf8561178e 0x1adc6f48abd05ca)))))) (q (q (q (q (q (w 0xe4c42b8ebf1816 0x2cbc3088cdb06da 0x4bc10f867112be 0x2cbe33688f5106a) (w 0xfd41fd8ea112a5 0x37a457e88770ac2 0xe441c588571db6 0xc8c09788ab0726)) (q (w 0x302e3368835043e 0xfd43d98a7f0881 0x2bf453fc6ff07aa 0x3afc0b385311972) (w 0x184466d839310ae 0x2cbc4a58c0b124e 0x23d40e68835025e 0x3b44336867112be))) (q (q (w 0x2bf609d87a4839b 0x2cbe04680810f0d 0xc8a605c4770c65 0x37c445b4cb9952a) (w 0x22de191838b1cda 0x3b9a66dc75d0fb5 0x260a503c21f140e 0x8ec5364d89954e)) (q (w 0x85c14a4a6d8806 0x37a618e8323060a 0x1b526f8c2ef0e5d 0x39e62b384ab0802) (w 0x3a8631c82390bb9 0x73476dc66d11bd 0xbdc553816a839b 0xe3c1904aa780de)))) (q (q (q (w 0x3bae2a989d09dcf 0x3bbe75f8eed8726 0xe9c43b86791b29 0xbac1e24d95873e) (w 0x4bc66184fc9de3 0x4bc777897e9987 0x19b44a5895f106a 0x19b44af894b1b2a)) (q (w 0x18342dc8b349b2b 0xfdc3ea89531ba2 0x2acc37d83f507f6 0x149c25b84e702ce) (w 0x139e336812f0a5a 0x2cd619689ab14d1 0x36542738835025e 0xcc2273c66d106a))) (q (q (w 0x1bec4bc87d51416 0x3ab40b38ab30dea 0x2e1460f895314da 0x1a7c42b86230c5a) (w 0x1494298859715ae 0x158433c812f1156 0x19b42b488770ace 0x129426a84488663)) (q (w 0x32d42d083e907ea 0xc1c3cb87b30b9e 0x97c19087fd0cca 0xcc4308821f025e) (w 0x3b8427389271986 0x20d40978d9512be 0x190c35a43318cda 0x2a743f1859109cf))))) (q (q (q (q (w 0x2e1419087fd8cce 0xe4c34f862d0c56 0x22ac292853110ae 0x29b633c821f1417) (w 0x1f543638df11bc9 0x1ad43d680630c6a 0x13a453484b71516 0x158433c81030222)) (q (w 0x19b441a812f18f6 0x1bfc2148c3e89d3 0x13a40b38ab3155e 0x19b441a812f14da) (w 0x19e43368a0a8853 0x2e1434887fc89d3 0x2dec52a8aad0b9a 0x3afc1c983210cca))) (q (q (w 0x2aba505c6791156 0x282c0b38ab314fe 0x18442748c7b0ac2 0xe9443b8429124e) (w 0xcc41cf83a1074e 0x87c338895f1b2a 0x238c47a8835025e 0x19b40e689cb1da2)) (q (w 0x30440b541cd84be 0x10a63bb84348663 0x73633681cd11bd 0x2ea2274ce470de9) (w 0x15fc3f14a6d8c7a 0x164476f4a7f8aea 0x73633a81cc9517 0x38ca0b4c06302d1)))) (q (q (q (w 0x369c35a4aaf8282 0x50457e4ad783ba 0x30464d3829495fb 0x97258fcb1f07a1) (w 0x2bd40ba4c1f859e 0x30fe116832e95eb 0x330e0a681530f0d 0x26562b483a71329)) (q (w 0x365625282e50cb1 0x1b0a6f8c4bd0b41 0x1b0432a46c38762 0x3b461d983449c67) (w 0xd0276fc5750fc5 0x34b44ce4ee1827a 0x349e2c18d26933b 0x37b2696c5691c01))) (q (q (w 0xf12779c4030802 0x1dd43284ef585ee 0xbec17c82948eeb 0x3be617783c69def) (w 0x3bee29f854f0fc5 0x16c4639853f0fc5 0x1e5277ec927164e 0x249a77fc23b0806)) (q (w 0x1f8a593c94b164e 0x3212639cc730aee 0x156c74c4c8585ee 0x397e1d08e5e9d33) (w 0x3c0631f83b91585 0x3bf2747c5531d1d 0x3bf64a5883503d2 0x249c77e8b2718e5)))))))) (q (q (q (q (q (q (q (w 0x31ce4a5883503d2 0xc4a77ec62d1399 0x4a40b34f03803e 0x22445c98ef29e0b) (w 0xe3434e4f0789f6 0x3bfe09b8efe9e13 0x17ac11683f50f29 0x12745bd4f0b8bda)) (q (w 0x3792786c6790d5e 0xf2c7074f0f8faa 0x291477e8b769c1f 0x2f4a5bbcb7b0772) (w 0x2cc414a4f118956 0x3c5606382949e27 0x173a78bc53110ad 0x173a716c5cb1c5a))) (q (q (w 0x22e278cc3e90452 0x18fc2f64f1b8c0a 0x3c7e30288b09e3b 0x352a790c6051181) (w 0x21da6a5c3e90442 0x9447894f2398e6 0x1eec1974f13868a 0x2c00887828f77)) (q (w 0x1cdc1894f25802a 0xa541308f1c8e6f 0x294e1f18a5284c3 0x237a789c3ad1e25) (w 0x22b414a4f1d8cea 0x39ce1d88e72915b 0x38a3dac7b50bbd 0x18fc6cd4f278982)))) (q (q (q (w 0x3cae2128ac29e53 0x3ac07182d305f9 0x3cb61d687d685a7 0x22b2797c6c706dd) (w 0x22b634f862d075a 0x3cc62c485911e49 0x166c2cf8e5d08b1 0x1be44e08167179a)) (q (w 0x5aa22cc7570eb6 0x1cc61b4f3380c2 0x3cae7868f2a986f 0x396a79ac4b7186d) (w 0x9447684f378c46 0x30360398c0c9da3 0x298279cc2eb06dd 0x29d600e893f14ea))) (q (q (w 0x24fa4d4c5531351 0x18fc5904f3b8e4a 0xc240c6836a9e7b 0x18ac14a83af0fc6) (w 0x3cf41c6869f0c5a 0x19520c6c6791156 0x35e61d383a91af2 0x2b6a722c6371c89)) (q (w 0x39f61db81431cfa 0x156c26380ab0901 0x16c279fc62b07c6 0x27141e34edf9dbe) (w 0x20541b684bd138b 0x303c3158f3f0d3e 0x19e42b085911516 0x25dc4e08f069e83))))) (q (q (q (q (w 0x3c1e2b4871d0e46 0x2a8c61b84f91579 0x17427a1c4b705e6 0x2cc15880ad07e6) (w 0x3ec28f84e28167 0xac63ea8e5a81f7 0xc2452d80fb06d5 0x19603282688a3f)) (q (w 0x1bc27a2c07b1229 0x16146d946f1806a 0x38261818e089b67 0x34d24f5c34b13d5) (w 0x50c57e4d35868e 0x2436302890c95fb 0x1b5a711c5ff1c45 0xf343b846d78792))) (q (q (w 0xf761e683dc8ee3 0x3ba25c2ca951709 0x30c46f44ee9869a 0x1af61e586bc9863) (w 0x39d2203c3cd080d 0x340644de98606 0x39861438e608193 0x391273ac3cd1de5)) (q (w 0x25c74c4e458c32 0x2a3e1fe8a8e9d33 0x1ff2740c5831d01 0xf2c68047fd8cc2) (w 0x6ee00481ba8797 0x13ba680c39313c9 0x156418e8ef38cce 0x1041ee4f478726)))) (q (q (q (w 0x32622b80c887bb 0x331a146c28d1cc1 0xf345474e618252 0x1ff61dc87fc951f) (w 0xf2a456c38d1159 0x78c0dd43cb9712 0x2dec7148da28377 0x351e0398d469e93)) (q (w 0x9927a5c73d0de9 0x160c5bb4f4d9492 0x38661d38e189e9f 0x2a223dcc6230f71) (w 0x1ac6f64a89948a 0x3b4c14a4ded8962 0x3d4e20684449ea3 0x18ac7aac6430fc5))) (q (q (w 0x6d40c5869f115a 0xedc45581dd03be 0xd127abc67915b6 0x15dc76e4f598cc2) (w 0x3d0479f8ee29dbb 0x2f7c4634ee39516 0xa5433e851e97bf 0x3b446828a45075a)) (q (w 0x3d0630583030b72 0x3ad27adc2a50ca5 0x206a5a7c3ad169e 0x87c7458a0714aa) (w 0x30842ef481b8b72 0x10ca195c2350656 0x3086303842f1bda 0x3c8a5b9cb730ef5)))))) (q (q (q (q (q (w 0x21da6f6c135025e 0xb6c56d4c5b98b6 0x14c442b88ad1dc6 0x252c33c88ab0a4a) (w 0x1b1c30e4eb58522 0x28345e682650b26 0x1ecc3d386ff0e4a 0x254c2fd8eb50b36)) (q (w 0xf141e383571e82 0x255c27284f708b2 0x8b417988ab1226 0x2b6441a83031afa) (w 0x23d4148894b1e3a 0x3b042de869e88b3 0x34025855d0886 0x114422b84931eae))) (q (q (w 0x3d042128da704b6 0x2b6c16d8bc718fe 0x48c09684590ac2 0xedc1488d7d106a) (w 0x22ac27284f715b2 0xc0c08e88c70cf2 0xc6a22cc8f51e3a 0x37dc5b18a45044a)) (q (w 0x21dc09488350692 0x22ac47a830308b2 0x2da222cc11d1e3a 0x37b22aec5910c7a) (w 0x36e230ec94b0d6e 0x1f8c5c280cb0772 0xb7423f818b0c5a 0x7040de869f0d86)))) (q (q (q (w 0x215c1c981e11dc6 0x19e445585250a62 0x64e0c9836a979b 0xa541b5c3b1060a) (w 0x2a2c3f18dcb148a 0x16e466a8d0514a6 0x22ac2fa85fb12a6 0xf7413443b18cf2)) (q (w 0x1e2c1e284eb064e 0x1ecc3d4875d0e4a 0x2a2c22f89b90b36 0x4745e6813305e6) (w 0x21dc09788350762 0x1f8a1eecf1d026a 0x294c522829506d6 0x16e46e58cd51a0a))) (q (q (w 0xdae33c88ab0c16 0xe841be801f03f9 0xf1c630826904ca 0x1d743a28725078a) (w 0x7f611a859b0f66 0x9941d0829f0e8d 0x1c941e283c718c2 0x166c3d9875d0e8a)) (q (w 0xdac4a981fd046a 0x1a0c5e683b107ba 0x3c74187891312ae 0x4cc08e88c705e6) (w 0x4bc41a813510ee 0x7f649384590c3a 0xf7635a839f1a29 0x1f4427582670795))))) (q (q (q (q (w 0x28343a287250f16 0x8d42ef87bd0f6e 0x2f341d8836b12a6 0x158427c85670ac6) (w 0x21dc41a861d03fa 0x116409a812f026e 0x249c78e8913023a 0xe1a0fec8c705e6)) (q (w 0x1d3c3a483ab0506 0x167c298852716fe 0x194a133c3570b36 0xeac14186290762) (w 0x1bb431a874f0f7e 0x159c2b18adb089e 0x22441ab82670ac2 0x1f543ad87b3078a))) (q (q (w 0x1bec37e86ff157a 0xa4441a894b02ce 0x255c34181c315b2 0x19e478e830f1226) (w 0x632133c8f505e6 0x20d20c6c5b919aa 0x14c466343879a5a 0x3c741c388f310ae)) (q (w 0x7f4133887711ea 0x20d21c3c927118e 0x8945b144599c02 0x38245ad87ed0636) (w 0x22ac22c85df8692 0x116635b8f1d0606 0xed41d78a451df9 0x116622c85610d62)))) (q (q (q (w 0x21dc1c3894b0d6e 0x3c7445588f504ce 0x7f446389270cf2 0x18ac3fe8b8484cf) (w 0x8a434f8df30642 0x215c76a839303c2 0x22ac2928531179a 0xdac4a943878cf2)) (q (w 0x31ea3a4c2350c3b 0x379c41a8f1d070e 0x1edc65f88768f6f 0xbcc27e87970eba) (w 0x1ef62fd82648f6f 0x2e146e58953046a 0xa5c1be829f10ae 0x1c843d9889113c6))) (q (q (w 0x1bec37f83a1074a 0x255c0b38d89157a 0x2f3617988ab1226 0x99400f88910d79) (w 0x1c844e084eb04d2 0x1cfc3a087430f16 0xdac4a98235065e 0x2f3441a83b1070e)) (q (w 0x15a42b3856310ee 0x3c744ab87b70ac2 0x231c17989270cf2 0x316a1d8c26703fa) (w 0x1d1437f816718e6 0x99c0fe84fd0f2e 0x1af61d8894b0d6e 0x1bd44bc8749065d))))))) (q (q (q (q (q (q (w 0x231c4938c7302ce 0x252c35b826703fa 0x1af42b08f1d0762 0x20d44be8f048e7f) (w 0x1daa3dbc3a70e93 0x8cc11a822f0da2 0x2b0427f837106fa 0x1d743a28977077a)) (q (w 0x1dae1d3878d0f12 0x16d42e28173116d 0xf5425f84410886 0x14fc2a784eb0fc6) (w 0xdb44e889cd0a4a 0x1d4c27f83bd07ea 0xcb43a1897914ba 0xe9c2b787b70ed6))) (q (q (w 0x1af42b0873f10ee 0x252c35b8a1910ae 0x7f413383250762 0x3c744ab88c705e6) (w 0x2a0a0b9c9270cf2 0x20d20feca45042e 0x22ac09782679dd2 0x3c746c088f5124e)) (q (w 0x22ac6f382668763 0x3c746c088f5124e 0x175c7a5426782e6 0x20d44a981671566) (w 0x15a443b8ee906d6 0x249c45582670ac2 0x255c0e68d8111ea 0x1af60b983b11e3a)))) (q (q (q (w 0x25e419785d70c39 0x31cc0b38ab30dea 0x7346c088f5124e 0x1adc0b983b112ae) (w 0x158478e86bd1296 0x22ac774426784ce 0x99c43b83a70e92 0x5cc6c088f50762)) (q (w 0x2d8a0b9cf1d124e 0x22ac1a48df71512 0x30dc27c8aa284cf 0x3c7425b8267106a) (w 0x2a0a1d8c11d02e6 0xd245b18b5b0b4a 0x1adc43b8129106a 0x22ac1d8894b0522))) (q (q (w 0x18ea1d8c11d1e3a 0xe841d283f71c86 0x13ec6f28e5b054a 0x1f541e383c512c6) (w 0x1e9c3d6875d12ee 0xbcc303859f0f66 0x387c1e345a5896e 0x1ddc3ae87d90f5a)) (q (w 0x383c610877b0ef2 0x169427c85670ac6 0x19e44898957096e 0x4dc09982f30c0e) (w 0x175c740894a8baf 0x4d40978877106a 0x22ac08e83b111ea 0xb1a1d8c1731e3a))))) (q (q (q (q (w 0x1c843ea8a8f0f82 0x2fa437d83d7053e 0x2c042b385630662 0x3d0c03981671546) (w 0x12dc1798607186e 0x99c70487ec858f 0x255c34182c7106a 0xec40b98f1d1226)) (q (w 0x116443b426791ea 0x99c4a582910d6e 0x19e478e88ab11ea 0x2f3443b4267918e) (w 0x34b42b085670ac6 0x1692163c4b7186e 0xe9439843d792ae 0x13ac1e582a50742))) (q (q (w 0x1e2c3ea83c7078a 0x1ecc3d487ad0eba 0x254a22cc5a11532 0x196c6e587d11c8e) (w 0x1a7c6f98623170a 0x19e4455839303c2 0x12dc2928f1709d7 0x159c2b1887708b2)) (q (w 0x20d41eb85610ad2 0x3c744ab84b7058e 0xbcc0b986070cf2 0xb1e13388c70762) (w 0x1e5c3a28f4f18b5 0x231c1d888ab09fa 0xb1c4a586b704ce 0x22ac7a744599e3a)))) (q (q (q (w 0x8d470c461d8d6e 0x1f8c536895307f6 0xdb44e8853f0a9e 0x21dc1d38c39077a) (w 0x252c22c85610c3a 0xbcc1d88267058e 0x99e0b98f1d118e 0x2ab4130838b1879)) (q (w 0x17e44a9821f0b72 0x5cc13381cd0bea 0x5ce78e88ab12ae 0x254a133c30504c1) (w 0x109c2fa85f91036 0xec60c581d8858f 0x31c222cc8a11dbd 0x2c9c22c8efb0afe))) (q (q (w 0x11664a586b7124e 0x177e45583030bbd 0x1d043908b9904c9 0x254c11a85fb1582) (w 0x27446f48efb14da 0xbc443b86790b46 0x177c47a81f3102a 0x1c9471845a38d6e)) (q (w 0x177e38887b31532 0x25dc29387a71aed 0x3ab235ec4fd18f6 0x13f435e87971832) (w 0x26dc2cf46bd825e 0x17cc2828e0a8e7f 0x94431f860b068a 0x16e428f82951e7a)))))) (q (q (q (q (q (w 0xb847ab4749875e 0x3b8c5c28ebd0d6a 0x22ac1d783930cf2 0x14b458d8bd28ed7) (w 0x39847838e790a4e 0x17ec08181110252 0x1cc1fd86ce8207 0x1dac6be8927045a)) (q (w 0x254c08188771d7a 0x1a0c27b83030e92 0x255c33c817309ca 0x40e1c988ab1226) (w 0x190c22f8c0f0ff9 0xee475686b5089e 0xc1443b803b052a 0x15a42b38563122a))) (q (q (w 0x1af44f2831d0ac2 0x8a408188f506a6 0xe4c5e0820b044a 0x19e40b988351d7e) (w 0x22ac48989571e3a 0x2a2c7414103918e 0x3bd235ec8ab170a 0x139a3a4c4bd15da)) (q (w 0xca23b5c5910772 0xf123c4c6b5073e 0x1ecc1be875d1cbe 0x1b1c703859b1386) (w 0x2a7c763478b8d82 0x22ac1a483031c12 0x1ede771836a8f1b 0xfcc04f81d119c5)))) (q (q (q (w 0x174415d81b90d6a 0x1a4411280b30c7a 0x13ac5c28c0f0ab6 0xf5c2b08b771b96) (w 0x249c30384b70bae 0x19e427281e10f6e 0x1e3447a82f31156 0x3c741c988c70206)) (q (w 0x3cec3d940b38b72 0xf5e63d859b0232 0x46427c87b5127d 0xb5417e4119846a) (w 0x25407180e90152 0x323c25284bd102a 0x254c2fd86351b4e 0xf5c08c8789118e))) (q (q (w 0x7840ce8913061e 0x8d4179899510ee 0x46646389530bf6 0xf5e05480c51e4d) (w 0x21dc33c8ee30231 0x3c743c688f5132a 0x175c3ca411982e6 0x462275c23507f6)) (q (w 0x254c2758927070e 0x23d44ca88770166 0x3c7446381030f1a 0x182c5298a8a8167) (w 0x1ad208cc5b906d6 0x18d43ae836b93de 0x168464785610f66 0x249c30384b70b4a))))) (q (q (q (q (w 0x21dc4ab86790232 0x46629882f3132a 0x1b1c44884b30bbd 0x41c08b82f30f16) (w 0x8d42fd8eff0a62 0x2cc42b811912a6 0x231c081878d11ea 0x3c7418789571226)) (q (w 0x1b32059c94b02e6 0x16ca081c23507f6 0x8d45a641198986 0x3cac1ad83ba870f) (w 0x15bc3b844c39c06 0x13f427f8233046a 0x1d4c4bc89771582 0x71a1dec36d077a))) (q (q (w 0x3bb446f419f833e 0x5cc41a8ebf0226 0x187405941c78166 0xb4435944eb9e3a) (w 0x11641de85a28adf 0x21dc1d381350b2a 0x1d74385819e877b 0x368a0cfc4fd0f2e)) (q (w 0x38a453686b11df6 0xe1c4a9819f0ac2 0xe9c08b8107077a 0x286447a8857026a) (w 0x2cc0b986790f1a 0x13ac43b81c71156 0x1adc46382f31e3a 0x367c3a940b38166)))) (q (q (q (w 0xfc0b54107878a 0xfa404283ce822f 0x67e64a8807140e 0x71e17782eb0e61) (w 0x199418283b91ea1 0x87c77183211416 0x23d41c9899510ee 0x5cc4d683471d7e)) (q (w 0x7342fa88ab04be 0xef649389570166 0x67a275ca451861 0x22ac4938f1d077a) (w 0x255c05981cd0bea 0x99c190419f9296 0x87c4d68ebf0726 0x16e47698f1d058e))) (q (q (w 0x13940cf85f912a6 0x17d4455825f02e6 0x67e4ab80b3039a 0x97c0b989ad1ddd) (w 0x67e78e819f0166 0x67c78e8e950165 0xb1c774892684cf 0x3c740cf82671d7e)) (q (w 0x2cc0b984e5039a 0x22fa059c8ab12ae 0x180c78d41738c0a 0x73630288c2833f) (w 0xcfa059c66d0165 0x104c1e842678cca 0x50c1a58266858f 0x29145ce8294877b)))))))))) (q (q (q (q (q (q (w 0x169618482608b47 0x16ce33785f711b1 0x168c1218db50679 0x174c10486930d2e) (w 0xd1c181821f0b9e 0x24822d1cd7f0722 0x48c4c645d78bee 0x187626d8ae68bbf)) (q (w 0x215a379c76d0de5 0x1c2e1b683791dd6 0x1e262e586911949 0xa5452d84d90fc5) (w 0xacc33c8f3d19aa 0x294c1f28a2b0b96 0x24d445585b90c16 0x144c547478b8166))) (q (q (w 0x29a472b8c371b9e 0x181c55184b71602 0x1ddc3ea87b305e6 0x1cc0b686fb0dfe) (w 0x23d44ab878b124e 0x1e561f28c768f17 0x1bf43ad870b078d 0x1e5449382f317be)) (q (w 0x2cc49a878b1296 0x150c2aa8e6e8e17 0x237c38588c68f17 0x136c4f9470b906a) (w 0x1ede2928a688f6b 0x167c3ecc96d02cd 0x38b23f6c5690252 0x182c1f28a2b16ca)))) (q (q (q (w 0x5b240dc5b90ab2 0x1cc304897d97a2 0xcfc3308e7e931b 0x59c1cf811d0fae) (w 0xdb43ae86ff078a 0xbcc33b8bab0fd2 0x19bc46549958c0a 0x375a4cac995135b)) (q (w 0x265464d4a0b8cf2 0x2dfa4cac70b06aa 0x19bc4694a5b872a 0x762547c0b31513) (w 0x4742b0833f1346 0x1bfc4e081670b36 0x38b2559c7e90fce 0x2c5bc86b50bca))) (q (q (w 0x35c06d80c50576 0x99c1a181fb149e 0x59c08e85951566 0x166c2b087e90dfe) (w 0xedc3eb87e71382 0x2a3c2aa85590a86 0x149434a86890d22 0x1bfc0b3811d06aa)) (q (w 0xd0206bcdbf0fd2 0x289206dc207040a 0x1984316869f06da 0x35c79683b7067e) (w 0x47406d875d132a 0x36fc3f486ff02ce 0x218206bc70b06aa 0x1c2c69680d70cde))))) (q (q (q (q (w 0x1c2c4d6870b1936 0x36e337882081af 0x36a133c2510529 0xf1206bc70b01ae) (w 0x1c2a3ebc3c11e72 0x1a0c09488750cde 0x36fc64d40d781ae 0x1bfc06b8166932b)) (q (w 0x35e38589950fd2 0x1604527c0c503b9 0x14fc2a78d84951f 0x16e43058a2a9567) (w 0x18ac1f585d09583 0x1c2c06b80da95cf 0xa16142874c81af 0x1c2e2a185550fc5))) (q (q (w 0x21dc1d685a50689 0x22ac125811d0252 0x363c76983f51316 0x169606b85b90c1a) (w 0x23d2168c2d10529 0x92c43d45a58b4a 0x10a621486fa8e9b 0x21ee2a185551d2d)) (q (w 0x6ea4c5c2ad04f5 0x88456741bb8112 0x5343e48b278b72 0x3b4c1304b4d82a6) (w 0x2d346be86650612 0x220446b8d2d10c2 0x92c059866f11a6 0x212a5a6c0d70b4a)))) (q (q (q (w 0x363a2a9c54b0aa6 0x3c1437a89771cd2 0x19bc14888610252 0x3a3c5058f2896f3) (w 0x16925cec54b0d6e 0x2d365a680d716f2 0x2de61b8837d0e5d 0x35e5a6860d01ad)) (q (w 0x2d361ba83830e5d 0x19e435b85831e91 0x169406b89ac979b 0x35c41a80db01af) (w 0x1bf43f38d9081af 0x16e459440db9306 0x25e44bb832f09fe 0x23444c1860f0dea))) (q (q (w 0x35c09780db0cde 0x265476c87e881b7 0x328206dc0d701b6 0x2f3443b45a5825e) (w 0xa641e349ad9156 0x35a14cc3770626 0x11c65a4b299306 0xa643958717047e)) (q (w 0x27f412f85d512ae 0x1bf43ad89770dee 0xcbc6ce83a50742 0x4bc59486f512f2) (w 0x287211fc0d701b6 0x8fc46f4b29874e 0x1e54493423f81b6 0x24d43a186fd1a8e)))))) (q (q (q (w 0x26b25efc8c70166 0x2cc49a854b0fe2 0xf2c21b49ad97be 0x181c25b848b0ac6) (w 0xbcc0398aa31e6a 0x3a8c5bf86568797 0xc9447185670ac6 0x36a428047cf8f9e)) (q (w 0x188c1e587cf0b3e 0x19e417983c712d2 0x397c11987310eda 0x367419783a1074a) (w 0x1f543ad87b312b2 0x27f44bc89770eee 0x1bd437d86fd0dfe 0x26b44a581670dee))) (w 0x2cc4ab8935118e 0x8fc06b812f0baa 0x36c46f40d781b6 0xd781ae))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,207993875794555023565875363844),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(21,130868728892618215167950853),(22,515044718053547161499015979150),(31,11437373169105750794247),(39,122607224676495),(40,113260906021007),(50,89464347903039054343880711),(78,900812294652559497),(79,11879645328),(89,16979255381),(96,4422080338314117699579800034803847),(100,67103020661321796974485639),(102,105014636109975),(107,76473081297118850762088468),(121,1878015339741216787),(125,117661972979867),(129,31435871731112846156963865),(131,391847256133074969),(139,93702081588658444217532423),(140,77379554490089513927573649),(141,846776247023501349),(156,212945636025492529259076435972),(176,963870386419851397),(180,10330505457795518857223),(185,1008898683628757088),(190,7416419867933875028103),(198,626467786099326732076124971128),(201,75565944255605904046964895),(207,109962438058089),(221,626464157034196879279943458949),(227,224857241894961),(230,92367097782377),(233,8228238736214193266828),(234,16913375373),(254,626453277218428270220366127266),(255,140750239948895),(256,8781650096413811916950),(264,1315075283132653572),(265,1315079681179164676),(266,1315079681447600132),(273,828761848849604741),(277,810742502202318980),(286,10846928735012546469894),(288,10847144912193109417990),(299,819750800968704134),(300,1035927981531660455),(301,1035923583082487942),(302,1035927981531652230),(304,70126220951326327857029282),(307,8523233532201361793186),(313,846776247694729353),(322,32038858770779428822024222),(325,1657381843852976176),(326,9335052401581661503663),(328,139103321907359),(329,139103322226878),(330,102266259734690),(332,1441321209106374676),(334,1657385142991847469),(336,1315111018065862660),(339,126034501461787381667758092),(344,1914089222240337961),(351,6004321182859828938078344638955526),(353,111234678907653780671168590),(355,8523301094991194112132),(358,130870278536229392593764366),(360,860289795288826018),(361,62870489056614781230874760),(364,905324691513933977),(366,67103500276667713489936531),(383,123159329702032),(384,99517144965267),(392,1441181021038223381),(404,279253416688271382),(405,3837386676580274069545),(408,31435023117832309941911560),(409,3579060207451390656543),(413,1035945575865442438),(434,7231862353554427674757),(436,124258908332187),(437,1441289335685759024),(439,1819512527668027438),(451,31133049917342388060495894),(454,1139514621251829917),(458,1842008532686258180),(460,138551150149788),(462,127558517104804),(470,860288145685758111),(471,105015642783906),(472,67103463518288104782012566),(478,8375677594009993470105),(484,548888),(487,887298196832829572),(488,896305396087570564),(489,950348591616016516),(491,512567931169877181789862240392),(493,1459212463857270853),(494,11807042237937737867281),(495,1459212463857246212),(505,954875284611965060),(514,12027664488512367419431),(515,262474119257666047147497807878),(523,8191322758109539254407),(526,1035945575865450695),(527,963883583378350214),(528,1035941177416278150),(529,1035945575462789254),(530,131407076245678),(532,10367538587771379171336),(533,1657384043480219665),(551,15053020595190753755202),(554,932334193106534532),(556,1139498674708807752),(557,119989097627488584571437060),(558,119860593524899),(579,12101532538946816909380),(580,13209454081026391023695),(591,905324690909896837),(609,633901773158558880347257553052),(617,905298849701363728),(618,7416248718502241697832),(625,981902380739747986),(627,1126021966526398639),(628,1265568125979009046),(629,9334881263145949929634),(641,423386198426705951),(642,122608969900183),(655,619038331847659695132846284983),(681,1139534415614607388),(686,8523328117690885988497),(694,1540281106178498585),(695,1153052361390170287),(702,1013428127148531847),(713,1612345848116011055),(721,9335097444175004999849),(722,1860038328989442073),(729,126455917781097),(747,1035937873579024456),(751,423386195406520339),(778,99517144965181),(781,66527433310268),(782,7859114703555652665491),(783,13577272056596035665965),(784,1012738319093439244299231444996),(788,1639378441399271468),(793,138554371571884),(797,1648378493358686254),(802,138004615635100),(807,206716306858033),(810,1783483730783207455),(861,1751936540138848260),(862,633897238727468599358969323640),(863,1769950938648330244),(864,1787965337157812228),(865,8191196629828961018006),(866,1751958533056086060),(867,1823994134176776196),(868,945855437886111891),(869,124259512500402),(870,31435871731111196889497625),(871,3578997151558109806600),(872,1769972931565568044),(873,1445714860993806384),(874,3579091736498750930966),(875,21761550277852453192908804),(877,77379738772829882695811100),(878,144295842289544232991544265405298492096516),(880,3350797),(882,3318031),(884,3481873),(885,3547409),(886,14352044320389790793794),(887,1747425245675167748),(888,108313439338637),(889,1002834798742294250698641571846),(892,3449113),(894,3514649),(895,3547417),(896,3318043),(897,3350811),(898,3416349),(899,3514653),(900,3547421),(901,1139532216055480440),(903,3252517),(905,3350821),(907,3252519),(909,3350823),(911,2892073),(912,3481897),(914,3547433),(915,14499618272979467206722),(916,12876304794493026664514),(917,1783483730447679532),(918,14942340130748496445506),(919,1819512527466643500),(920,1842030525603495980),(921,3187055),(922,3252549),(923,1265544484197007380),(925,3547445),(926,227052842434582),(927,436900846740570134),(930,3547447),(931,307041168527758110209454997532),(932,53332488470545),(934,574474002033391393988452622470),(935,3350847),(936,89464347790445215033270289),(942,3547457),(943,8523395679382683246727),(945,3219781),(946,3285359),(947,3318085),(949,137452846440607),(950,3318087),(951,3318111),(952,30830486416546749686530052),(954,1481744757793030224),(955,3481929),(956,3514697),(958,80273342496875),(959,756685010740740136),(960,14610298737421724516418),(961,900800198816596040),(962,954843394345042004),(963,1134987379439861884),(964,77682819007700594167718084),(965,9335047913926496157736),(966,100617461899384),(967,1139531116677685405),(968,3449175),(969,33249297426092078395867158),(970,139103322153161),(973,20605184100368234344513846969725632540),(974,262472003637517751443241058334),(977,963850593599782998),(978,819735405523927094),(981,21476401212),(983,436899746759016496),(984,1035908187637710950),(986,139102516387987),(987,193528878342217),(988,8744252144078855471142),(989,4058752127205888016406),(990,10920936388788704559140),(992,37480722203628425615786028),(994,1008886589873487968),(996,810728206269186100),(997,657604719426961424),(1002,3481969),(1003,1819630178432172085),(1004,194065480204308),(1006,486428896494166033),(1008,3449209),(1009,119860593524856),(1013,7268841412844082880644),(1014,3579060207449779937300),(1015,3121473),(1016,170430141227039),(1017,1071983720074371111),(1020,725163654659670032),(1021,968389374981496855),(1022,66498447156627229344243832),(1027,101167217844371),(1033,76169005104756330701701150),(1037,5132021622404738795317990031360157),(1042,1153060607123661005),(1049,716158662683533447),(1053,1585320401322975249),(1054,6789226075725002719382),(1059,10847144912193042309126),(1066,1139534415548293277),(1069,70126220951341722898841734),(1075,711649014467035166),(1082,6641386365669414961182),(1085,9335047913926496059420),(1087,1013422626637562001),(1089,163281168023574),(1091,188029844250711),(1093,8486403092793753395252),(1094,855786745887121574),(1096,193520556744781),(1098,138003474981060),(1100,62870599741582824055120008),(1102,62870599741582824055185553),(1104,1153045214430617760),(1105,70125593703468927250251848),(1107,824258249155092630),(1108,15053034108739421585474),(1110,626473225859519980254772060317),(1115,77380587507737848775614628),(1122,7379512865133846511646),(1127,122407650373614628820762655),(1134,76169742915970285777748092),(1137,1491011),(1138,828761849185247365),(1145,1139511323186667673),(1149,100617462030469),(1151,6004316231097827095129925926305796),(1153,7859263343234412232836),(1155,900819991636017215),(1157,13577299091390087168077),(1158,202318260559913),(1159,1337628469936914480),(1160,32644834489234025563234321),(1162,80273342496888),(1164,711634715513397271),(1170,262474118076966323544475885574),(1177,8560329705973257527431),(1183,10920940892388331790341),(1188,9297992278594801811480),(1192,9334872255941459755036),(1198,1139534963693428900),(1200,175925887426591),(1201,1540287703718486089),(1202,1540287703919812687),(1203,1035927977974374454),(1204,76473782525628768177332277),(1205,911234489611499771258213089321),(1206,2892057),(1207,855785096552554646),(1208,3468379737509561810952),(1209,12618009843414641926169),(1210,118211594543302),(1211,3383639),(1212,3383607),(1213,1265545583842869270),(1214,544992731194359816),(1215,279253415144636436),(1216,3416445),(1217,1261055728110739476),(1218,116011094679721),(1219,140753462083795),(1220,66498963579883554308505740),(1221,71637414880632635242348680),(1222,544975689837912084),(1223,3468379739158829252625),(1224,16846127317),(1225,188026622558295),(1226,206720266993785),(1227,140754468831452),(1228,118211594150041),(1229,689133764974657566),(1230,47833453879327),(1231,1013428127551529110),(1232,117112082866309),(1233,981885336094474395),(1234,2629929),(1235,130856783405215),(1236,9445872500151751557277),(1237,2892087),(1239,8191322753158112985223),(1240,828762947891486870),(1241,828762948696793238),(1242,1062973770363863209),(1243,194070111248406),(1244,436900847076171846),(1245,8560329705973257527465),(1246,1040449724912951465),(1247,8560329705974398525606),(1248,3514721),(1249,436900847075950640),(1250,436900846270644272),(1251,1040449724912705683),(1252,1139527817807634633),(1253,833250051756556328),(1254,140754468831420),(1255,999917328266346631),(1256,139103322210492),(1257,2629943),(1258,30239791300639),(1259,75867068878839691840135330),(1260,120960574922953),(1261,122060220457095),(1262,7464798320405253933122178593194032),(1263,13614192579538177277990),(1264,226505905651792),(1265,262470492037476332793191841836),(1266,103366442524819),(1267,7933005284632488460420),(1268,14765711573),(1269,855784545856987271),(1270,9445872513898734067869),(1271,21476401200),(1272,716158662683459719),(1273,139102516822173),(1274,53332622688273),(1275,833250047327371304),(1276,1044947826982305928),(1277,105015844151461),(1278,3416373),(1279,1153060607123431581),(1280,59847953106111429574983815),(1281,7010591510958125162646),(1282,8117526769666369167529),(1283,9335097437577800917128),(1284,544992733677715504),(1285,140754468700333),(1286,3383655),(1287,9224444011771643551799),(1288,9335052421375286984858),(1289,18135842811236782081998860),(1290,139103322153148),(1291,1153045213624918169),(1292,9445872513899069612189),(1293,101166009729078),(1294,391847256468676633),(1295,117111747322013),(1296,14295908553),(1297,1585320401323089951),(1298,21475328041),(1299,127558516768877),(1300,9482765988851544113330),(1301,1044959372659728548),(1302,13540387581146570522690),(1303,175930249445405),(1304,227055460081734),(1305,3449161),(1306,2892105),(1307,31435650392705809278091272),(1308,31435650401713008532832264),(1309,140754468847838),(1310,900803498021822473),(1311,2150190453584585897409895756611588),(1312,1135034664614461636),(1313,76171071437359852419358856),(1314,1139514621721690274),(1315,77682818922115706626941092),(1316,3449129),(1317,21476384816),(1318,117112082825309),(1319,67103020796430335752716433),(1320,101167352160420),(1321,1139538264241840329),(1322,1139538264241840292),(1323,1139534964633067667),(1324,1044959372391325892),(1325,262472608100405034158728986628),(1326,3514711),(1327,2810167),(1328,12101532540045925842952),(1329,1139534965237235890),(1330,23689936956),(1331,436900847075967036),(1332,193520556802121),(1333,188572754493532),(1334,1139537714419056847),(1335,21475344425),(1336,138000387637410),(1337,725166955677581328),(1338,257520847316015657863790895109),(1339,257515709381291302889053274120),(1340,3579082721599223398408),(1341,153941761531912),(1342,193520556818449),(1343,123710025072760),(1344,1261030437330010129),(1345,846777897297813668),(1346,12101501001654193168392),(1347,12101501001654193168409),(1348,116560313131092),(1349,122609238007928),(1350,69521425950599287018160262),(1351,68009715161141307633746065),(1352,11438107356463546949670),(1353,99135754459968184181399577),(1354,851279847053607069),(1355,202866405638224),(1356,3984965147614998298672),(1357,75566055071195379098968221),(1358,990912328638914717),(1359,101167217918125),(1360,180871340670984),(1361,3578997151558109700116),(1362,8117414157133615865989),(1363,328796859336409105),(1364,756683907134595081),(1365,3579082725447514095624),(1366,1139538264241578148),(1367,9297875169613139968124),(1368,163279154626568),(1369,9335065932723455115348),(1370,9335070436322008604836),(1371,1126030763424727199),(1372,1261038134985170951),(1373,2629913),(1374,270242367599198228),(1375,279249566853939220),(1376,127007888842916),(1377,140754468847806),(1378,6715326459403781218327),(1379,1261048029516038149),(1380,14295908445),(1381,122060220833942),(1382,1044945627622998097),(1383,1044959372659425413),(1384,176473294159880),(1385,270242367599198216),(1386,2693494877130267500566),(1387,75566350228091811432489110),(1388,100617461948569),(1389,1126030763625996447),(1390,8117414157133750182035),(1391,118211594076255),(1392,14942159953224739758086),(1393,14765695109),(1394,1126024165952250003),(1395,1139534964834541732),(1396,7859137221553789517971),(1397,175926021685265),(1398,176478126571600),(1399,3579091736498281168918),(1400,62870046267194771252543621),(1401,8117553784115428581533),(1402,6653085960294883082864707490095174),(1403,175925887311889),(1404,14765695045),(1405,1657454962383061040),(1406,716156463525953590),(1407,14430150852),(1408,2693440830086247030804),(1409,89464347903039054343880729),(1410,10920801280799883444249),(1411,963859941059395735),(1412,9445872477612233072813),(1413,12101532526851584565256),(1414,62870636662092569238446216),(1415,127558852591782),(1416,963857191877664901),(1417,8117414164280642871441),(1418,1076487317018214562),(1419,1013428127752904902),(1420,118210789040275),(1421,89464348038143194538647559),(1422,1153058958661370015),(1423,60150848751903525773131908),(1424,1071984270166646959),(1425,6789217068524942598277),(1426,13208945174268497936422),(1427,1044962121438535813),(1428,391846156621307929),(1429,8523224525002509770911),(1430,4464580488032411901977),(1431,9297920205609078169724),(1432,75564874335441879278280861),(1433,846777897163235461),(1434,3579082721601706713110),(1435,626464157218722869561577955485),(1436,138552693194873),(1437,16913170553),(1438,1044962122310688903),(1439,1022420481855627428),(1440,124806919266468),(1441,1067447680156934276),(1442,123709488152726),(1443,1017921279804940452),(1444,99135754491495030840434705),(1445,8523224525002509566087),(1446,14905446626656480772125),(1447,4503148070054836992469201363058833),(1448,62871559003799854343397511),(1449,1135011021691650204),(1450,101167217918085),(1451,140754267127919),(1452,1076461478293684399),(1453,77380587359119061139497122),(1454,828762948898250902),(1455,123709488251030),(1456,137453853196399),(1457,6789226077374270161046),(1458,8117414159882596360325),(1459,97318457376933),(1460,71939277553794800009076881),(1461,139103322153170),(1462,8781668101464324505702),(1463,117112082342021),(1464,1153058958661312671),(1465,22079324208),(1466,3579051193653321211912),(1467,9445872498502953877663),(1468,1819512527667970077),(1469,140754468716734),(1470,14647012062339038109700),(1471,15053020599039849799746),(1472,1261023840260128773),(1473,1585320401323122719),(1474,6678505075586893078685),(1475,257520848090832956003411238920),(1476,202317321011248),(1477,968371787091099795),(1478,968373436358566035),(1479,1396149973036507155),(1480,3088681),(1481,1585320401255964703),(1482,119996218156275477900419097),(1483,1004420928229703800),(1484,103366241173541),(1485,10921089541962830520356),(1486,76473081499814375541981341),(1487,67102393472023290447011975),(1488,13208337187766832390185),(1489,7674777890300112208007),(1490,118211594543305),(1491,9445872493556829487224),(1492,139104194666718),(1493,66527433293872),(1494,1139534415078768841),(1495,62871559003799854209179781),(1496,1657454962383061072),(1497,193520556802125),(1498,75566055012632637669105814),(1499,202317321011280),(1500,1261048030589820950),(1501,8302034753246612496544),(1502,85770296557629),(1503,968361341193584760),(1504,846776247023599768),(1505,1040453574143418569),(1506,1153060607727427743),(1507,1139542110049312935),(1508,1612345848115683335),(1509,13209309965838314881071),(1510,9335092956520779104415),(1511,626454788412605287702134595746),(1512,18858582120),(1513,168797668150216573936684183442075429158916),(1514,130857387614409),(1515,120960709206212),(1516,99135754491495030974652441),(1517,207993875794555024665588318212),(1518,108312969494662),(1520,175930249535519),(1521,1135044560085041342),(1522,120960709206085),(1523,4464580466589988847624),(1524,31433842382078812268691464),(1525,22079807592),(1526,103911969849392),(1527,7932955736241568268447),(1528,1396146123605008409),(1529,9298167939327208341660),(1530,8154420226473410658320),(1531,65894390187793823386845316),(1532,194065480204296),(1533,1819512527466668073),(1534,9334867745199571050648),(1535,981902380337037398),(1536,11843278096073809510408),(1537,3837202016899514548232),(1538,31434100668027089981849608),(1539,130857119236286),(1540,999917329072046230),(1541,138554371514540),(1542,2693494877130267500564),(1543,1139532215585316984),(1544,8781650073872078487711),(1545,13245230641827243393032),(1546,227053312335894),(1547,15680200863405396230152),(1549,67103316034419602213765266),(1550,11437445244293988294681),(1551,1035927981732978822),(1553,12913148744694349021214),(1554,163281637965872),(1555,1004420928631373854),(1556,1004420927825969182),(1557,31433842382079911780335624),(1558,1008921229187940551),(1559,1585335794821480477),(1561,138001058799780),(1562,999917328869679127),(1564,176475777458198),(1565,118211795820677),(1567,170435509936150),(1568,3800308532600855928854),(1569,3800277003554703794198),(1570,31435871618512959398289416),(1571,1153058958997176526),(1572,1153060608264618190),(1573,8523395679379461947524),(1574,8117490733720645378193),(1575,1153058959533662367),(1576,11806740463773598007344),(1577,53198639737299335484866695),(1578,106397573658627413702680644),(1579,1261048029516054535),(1580,99517749035069),(1582,170427993546777),(1583,122060220809287),(1584,170431214968879),(1585,1396172513024851975),(1586,1585320400517718047),(1587,14698602694),(1588,1076488417469587590),(1589,981902380739747991),(1590,3088737),(1591,1585320401457192977),(1592,9445746397715132653728),(1594,188031454339142),(1595,139103322153156),(1596,828762948696744071),(1597,436900847076171798),(1598,207264452165712),(1599,131404995559591),(1600,828750302635237509),(1601,1860043277261791305),(1602,1657384043480358929),(1603,63778253305456582278062212),(1604,1035950523265114246),(1605,828749752879423623),(1606,196819494232137),(1607,4058752123909836505136),(1608,1540282755446136863),(1609,101165808427143),(1611,8560194581487600410695),(1612,1139548159443697837),(1613,98967321780264),(1614,140754267127903),(1615,1585320400987488287),(1617,6789122479188201316485),(1618,14765695177),(1619,10810269458237556883522),(1620,77379443638467942919012514),(1621,10478448742390829391892),(1622,120960574963913),(1623,227054990180374),(1624,563003285842878486),(1625,1540278906014343187),(1627,137454457340082),(1628,6789217066326187851933),(1629,887312493034512518),(1630,10330568523584068886553),(1631,175925551824927),(1632,1139534415078768836),(1633,9297983259302731743356),(1634,9445732861074572828822),(1636,436899747228737567),(1637,120960574890117),(1638,120960709206217),(1639,122060489285782),(1640,139104194642110),(1641,103366241173637),(1642,1044962122311262409),(1643,127558852665545),(1644,68009715161149554038136982),(1645,3023169),(1646,103366241099929),(1647,8560239617486827618436),(1648,118211795476633),(1649,720660063086321797),(1650,175926021685289),(1651,13909313446075121041416),(1652,101167352160389),(1653,936859236700323973),(1654,139104060448988),(1655,66525352976425),(1656,139104060448981),(1657,905324691513876630),(1658,120960574963845),(1659,1153052361591603359),(1660,9335178530960543547549),(1661,1697904892972556313),(1662,68010194866584508416868499),(1663,1787953244006555652),(1664,1139511872942481555),(1665,130857387352233),(1666,1139538264241643693),(1667,1062977069704093860),(1668,1139548159443837116),(1669,118211594543254),(1670,12618036865012607426579),(1671,14295908557),(1672,127008023134415),(1673,34088887443478),(1674,175926021529617),(1675,226503422304287),(1676,123709353992388),(1677,123709488275613),(1678,122060220809351),(1679,999917328669024391),(1680,175925551767583),(1681,8191322758108935348359),(1682,70126036420845093461983364),(1683,1153045214430224541),(1684,1261048029516054545),(1685,8707881124070914588813),(1686,436896994691325972),(1687,3800421130838347161622),(1688,1261055728110739464),(1689,14430150857),(1690,1040432131384615062),(1691,1139528917520589001),(1692,139102651064477),(1693,9335178518314481852525),(1694,238047958655001),(1695,138003609215111),(1696,936861435925414024),(1697,1396149423549374502),(1698,14765695123),(1700,14295834771),(1701,127007083274373),(1702,1139534415481462938),(1703,1657385142991790097),(1704,138554371571901),(1705,14765744341),(1706,122060489285767),(1707,15101288661),(1708,2695489),(1709,1657385142991847465),(1710,1914090322020401200),(1711,130306423759044),(1712,14430150749),(1713,1697914241036107814),(1714,170434436251703),(1715,29059702832),(1716,104465954168995),(1717,15235457225),(1718,1540284404713676831),(1719,227059285286982),(1720,1153058958460182727),(1721,9445858992104333172870),(1722,139103389237426),(1724,32040297639329678275895302),(1725,11363433064927097757716),(1726,824256599485046934),(1727,103366375415977),(1728,12282405033),(1729,7859249834636969386117),(1730,981901280825409620),(1731,1540282755445891091),(1733,1540287703248609302),(1734,59485062437010571816014483202435497988),(1735,127006882062505),(1736,25233924169),(1737,959366236768223379),(1738,1657439573716615272),(1739,1139534414944387231),(1740,1013429776953188487),(1741,9445872507299181199522),(1742,1396163717401862169),(1743,1860034479021023257),(1744,122060220211335),(1745,77380587633858430155210914),(1746,1017926228882333860),(1747,16040902799),(1749,175930249289745),(1750,3837359667077876072456),(1751,194069641347094),(1752,101717040627753),(1753,120410953269398),(1755,544992731194376212),(1756,4503234731298638596562915014361230),(1757,1261030437329993745),(1758,139103322169557),(1759,25233924137),(1760,911230263721344437424438910993),(1761,116010826244260),(1762,1396163716931960851),(1763,1648378493358686247),(1764,968375085693083795),(1765,1126026915335233695),(1766,69823804902881143901438114),(1768,7464233776522854857858349510787138),(1769,1013429776952729733),(1770,1540278906014588947),(1771,1153060609606779053),(1772,124809335447748),(1773,1261055726500126728),(1774,193520556818509),(1775,252559716987521837668862312452),(1776,9298059812248247607377),(1777,178283314408939000453610389508),(1778,13577299091390355546160),(1780,9445872498502954016926),(1781,1008926177124515936),(1783,14906410421716219519017),(1784,193520556802065),(1785,1067474069577007261),(1786,71939646596761015184359593),(1787,824258249356419222),(1788,116010960257179),(1789,999917325514907783),(1790,999917329071923353),(1791,69521425950597087591841926),(1793,103915929854108),(1794,8560329705974398263431),(1795,119687567288493311217205314),(1796,100617461899397),(1797,9224444015624163000482),(1798,32989040074774),(1800,89464347903039054343864345),(1801,963883583378350217),(1802,7859159753297432412313),(1803,1071984270166999175),(1805,2662693),(1806,1396172513494884393),(1807,7464798320405253554815960462368816),(1808,76167972019532010070442038),(1809,89464975227449398050234376),(1810,99135754595085519656919108),(1811,1134975279442591768),(1812,1139537714419056815),(1813,1540282755446136851),(1815,1441203012210237461),(1817,262463237929012188374643032068),(1818,7010586999661312336025),(1819,981897982156111924),(1820,89464348038147043567673380),(1821,2535563670948496279326199804018734),(1822,1540287703248461831),(1823,97318457409577),(1824,28253823080),(1826,33551491928950896100589612),(1827,1860043276791914518),(1828,8264988121267895533622),(1829,123323420671528301392281666),(1830,3210012718392718598152),(1831,1035941177416278159),(1832,1193512179262144556),(1833,25390246427791075900964868),(1834,959367336615452819),(1835,106397573658627413568462856),(1836,1002816059063685925770140729350),(1837,1657384043480219689),(1838,15089828501747556081668),(1839,1819512527802261548),(1840,436899747228540953),(1841,1639378441399312428),(1842,188029843783767),(1843,1135026966690889852),(1844,188029843726358),(1845,1612380483202383975),(1846,12349513891),(1847,981897982156013608),(1848,3800421132487614472212),(1849,105014904504479),(1850,262474421489161483201370275844),(1851,1540278906215915527),(1852,463924093772226582),(1853,1139511872942538909),(1854,75566350228087963141791897),(1855,1153060609606516909),(1858,9224444015623424721055),(1859,77379443584413201310408854),(1860,828755250907390097),(1861,127006747828393),(1862,53199193144132843315757192),(1863,1139534412461129885),(1864,626464157218677832465725497489),(1865,39715351877986009869311789911239737490),(1866,1139511872942579869),(1868,626459624743009983883606466705),(1869,1008899231706431540),(1870,1008928925768999008),(1871,9335092956520913322141),(1872,1612345848115945519),(1873,13504412838869617721399),(1874,10847144917140509089798),(1875,619027450555899340452879679642),(1876,55617081744409742328144007),(1877,76471347316702669704560802),(1879,13909313453771903762439),(1880,8523224517304988532871),(1881,5131920104067335264631718816268438),(1883,99135754550044025355288644),(1884,13208693008427788361832),(1885,1013411083510341785),(1886,824246153117728888),(1887,702645112807268373),(1889,9298226474024447312005),(1890,9298203956026310459525),(1892,137451705065567),(1893,7047480494406002581666),(1894,72241804224151581202047130),(1895,6936754982421794078853),(1896,8523220018653901873302),(1897,1139538264241578153),(1898,716156463525953656),(1899,1013429776952729720),(1901,12080291892),(1902,1013432525396369528),(1904,6789226075724599992467),(1906,12618608840308165255190),(1907,815249400700108957),(1908,9334957824339279626393),(1909,139103321948317),(1912,21475344431),(1913,14765695155),(1914,21475344401),(1915,837766848812695697),(1916,21475328045),(1917,1139534415615606904),(1920,1153060608331341983),(1921,11363464594521126412293),(1922,1261055726500126740),(1924,77380587633858429014261917),(1925,71939646596776401702412310),(1926,140754468593854),(1927,15680227915793244430384),(1928,1382790498151249048522658191463833430554361860),(1929,41543060570417834259477853543242899606),(1930,6862963503626974257287),(1932,1044959371854258309),(1935,810740300024455220),(1936,1035920281392980070),(1938,981897982156275784),(1940,77380587548269695196299426),(1941,1153060608264356014),(1943,262463237855265752722788368388),(1944,1004414880512729160),(1945,1261030437330010119),(1947,1657454961980211241),(1950,127558852468911),(1951,1139523419156750481),(1954,5645361291824506896504),(1955,1139527816062607517),(1957,154485075001366),(1958,15532626910815719833636),(1959,9445872500152221319327),(1961,70125372315538792245166215),(1962,1076480171400618104),(1964,1130507972356915350),(1965,13577299091387939422253)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2608639,get4 s2608639 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2608639 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36e410866f1069 0x156478440d781ae 0xf2e337894a847f 0x42c3e7c66f10ad) (w 0xc46188826a92b3 0x11740088015079d 0x24d24d6c3f107d6 0x1042804bdf8cde)) (q (w 0x30861e684fa9833 0xf7a618c0410ee1 0x61c3c24c378ec2 0x30f60de81c10146) (w 0x316e06a86eb0f65 0x1cc3038af914c1 0x2be61168b0294c3 0x31ce6c884b718f9))) (q (q (w 0x2a6a63ec12d1e65 0x2a6e2ac867b09b2 0x32566c88ca511a1 0x1bf4390875b0621) (w 0xbcc650c16b0df6 0x331e33389f2996b 0x351e42782911071 0x35de33788ab1739)) (q (w 0x18fc328838d1a75 0x22fc12585f30c6a 0x5ac1fa842d00e6 0x1bfc4bb87d509fe) (w 0x1fa43ef87e50cc6 0x19e46c8860313e6 0x1f3c6bb894b1136 0x186a69dc0d70216)))) (q (q (q (w 0xdb431f86af073e 0x19e47758e8f0d6e 0x23d442188ed0c06 0x35c0858d3b110a) (w 0x351e6a388429a77 0x92c1aa4d779aee 0x199c6c4c33f1afa 0x35dc43789f3076e)) (q (w 0x2f344314d779a8e 0x15646bb888511da 0x34ec08e81291a8e 0x3a3a69dc0d70216) (w 0x2c74561885d0c7e 0xdb450e839f074e 0xf2c33c8eeb0d6e 0x34ec06b810b0f9e))) (q (q (w 0x15d42648d848797 0x7c474f88a10b6e 0x1bfc6ed806f1016 0x154c69387e910d6) (w 0x212c4968d910d6e 0x2cc1e589351126 0x21221e5c0d70216 0x3292264c84f0f2a)) (q (w 0x3c0411f47cf8ab2 0xb2457d4a1d8cf2 0x282c794823e9587 0x35f211fc6790ab2) (w 0x249a57dc24b1de6 0xf2c26487cf0cde 0x2cc5ef80d70216 0x23b469e886e8797))))) (q (q (q (q (w 0x1f1c45482c28993 0xf5475786bf072a 0x29a4639856709ea 0x1f9c4e08603096e) (w 0x3af2161c7e50faa 0x22a61db8d8915c6 0x4a42b489b7193d 0x19bc25b88a910ee)) (q (w 0x25642ac89f30cce 0xb8a454c0d70796 0x91c17c80c30772 0x26de0f18e910c7e) (w 0x1ad458ec63d1359 0x2a9c4c7839f0ac2 0x1cc3038cb4931f 0x31744d58c9e954f))) (q (q (w 0x2a9c46389b710ee 0x12dc097898f102a 0x22a433788ab11ea 0x19e44f984f509b2) (w 0x35c1e589590ab2 0x13fc2b38c309153 0x331c19f498f89fa 0xfc6f149ab876e)) (q (w 0x2b12553c8e31166 0x7245884ac5825e 0xd141c681c1037e 0x1f8c352863f015e) (w 0x33542f6841307a2 0x198c26d84d91376 0x92c30789f30cce 0x2be455823f0ab2)))) (q (q (q (w 0x13cc3338b2b1159 0x19e44d58ebd07ce 0x1b1a0dfc8ab0ab2 0x5ac1d4836f00c2) (w 0x1d7437f83c5078e 0x32842fa818c847f 0x327c255877100c2 0x8fc3cb87b312e6)) (q (w 0xbcc0df88770252 0x13dc0578355118e 0x1564080810f0baa 0x22a4493891312ae) (w 0xf2c06b89590cde 0x2cc43188294815f 0x18fc3f1838d19f2 0x13647858cd50d4a))) (q (q (w 0x183c4f986670cc6 0x6364558a1d0cf2 0xf1c55c83a51e5d 0x6fe3ae86ff078a) (w 0x2a11fc5d5131d 0x3354159822b09b2 0x32b41f28a530b96 0x32842fa85b91582)) (q (w 0xbcc0df8797047e 0x404087818d118e 0x249c48989570ab2 0x1044b9418d825e) (w 0xbcc52e816b1bc6 0x367c08387430dea 0x15a41d38c5d13ea 0x23d4097818d10ee)))))) (q (q (q (q (q (w 0x22a43378913015e 0x35c080810f12b2 0x130425140af8796 0x3c42083c0c50816) (w 0x5ac2cf8ddd0082 0x15a44b9856d1446 0x2bc5ef418d8252 0x1c9418840af8166)) (q (w 0x27040c641bf8eba 0x2f3211fc6fd14ba 0xb0c6c842b38a96 0x54c6a587c88587) (w 0x2b6a188cafb029a 0x158432983cb8c6a 0x69434f859b0c46 0x2eac4e087d506da))) (q (q (w 0x3c7c17987e70fca 0x234418888b1132a 0x19e446685d50586 0x235c06b810901fe) (w 0x2cc46988810566 0x2b6a318c0af11be 0x155471b863d0b22 0x2cc46986310a86)) (q (w 0x32b2318c0af0cf2 0x183c66b8e3709b2 0x18ac6ec85ca8f2f 0x22a6307879707c2) (w 0x256646880b311a6 0xf1455c8ae11cbd 0x2eac3ae86ff06fa 0x265478f82f30fd2)))) (q (q (q (w 0x175416189591162 0x42407f88cd11b6 0x220415988d701ae 0x18c446580b311a6) (w 0x29a2161c0af11be 0x2342318cd9118da 0x1d244008631020e 0x18f42c886b5073e)) (q (w 0x14942a185551c6e 0xacc46b86790586 0x237c05988d31102 0x155471b4107815e) (w 0x18d45d88cf88587 0x372c56d87d5071a 0x12dc6c885610fca 0x256633c860318e6))) (q (q (w 0x1f2440081e31549 0x5340a9836d1502 0x26ac5d586ff023a 0x3c7c1aa82f30fd2) (w 0x234418888b1132a 0x210446f855912b2 0x220415988d7020e 0xc4605780b311a6)) (q (w 0x370445889b71001 0x1de44e087d514c2 0x180c6c887e70fca 0x220415988d70cf2) (w 0x294a159c8df0ab2 0x27cc3cb87c98cc6 0x206a3cbc5590c1e 0xdb4540880103c6))))) (q (q (q (q (w 0xbcc3f48bab0dfe 0x1e5c45889951e3e 0x232c09782b311a2 0x234c08388410622) (w 0x41e05788df0166 0x21042b08c1915c1 0xbbc5ce86b10e5e 0x232c1cf83a30752)) (q (w 0x25841e083c71bb6 0x1f7c3ae86ff12ee 0x233446d8c950fd2 0xdb435b81290cf2) (w 0x2cc469854b13a2 0x218446f80d71102 0x8fa159c0af020e 0x1fa43f38725127e))) (q (q (w 0x22c44ca8f1f05e6 0x22a446688db0d06 0x234c06b8c7311a2 0x235c2b488df0166) (w 0x2bc08388610566 0x35c2928e6081af 0x41c43082b311ae 0x150c16140d7815e)) (q (w 0xd401880e2820f 0xace0f18e90847f 0x29d206dc0d701b5 0x278a161c607004e) (w 0xbcc4e243118a6a 0xbdc3ff4797896e 0xe7c537481b85e6 0x256605f80e29153)))) (q (q (q (w 0x263e2a184d909d9 0xcf24cac0230421 0x4bc54049ab8cce 0x28764bc87f09377) (w 0x297640a806f124d 0xeea530c4d90cd1 0x368a1ddc2870512 0x5b2537c6790772)) (q (w 0x1cdc0b644298852 0x29d655084348e6f 0x34ba540cc3f0bdd 0x1cc6ed4aa187f6) (w 0x19bc46b4afb924e 0x150c2aa8dea9623 0x2cc621184a29657 0x354a5cec2350d99))) (q (q (w 0x261c2774bb18a96 0x2f7e2bf85ad0926 0x2d6a2ebc6030bad 0x11741e94c19868e) (w 0x29b62bf8a6c88bb 0x3612081c6010205 0x2fea618c6990c56 0xaf45bc4bfb8e5a)) (q (w 0x32565bc8dee987f 0x12bc650c5350b41 0xe9417383c4996b 0x136c6434c95992a) (w 0x331e66584ef02ee 0x13d40a0813b079d 0x2de266bcccb198e 0x335a693cbab0b26))))))) (q (q (q (q (q (q (w 0x287468b4d2f8ab2 0x2b842ef8e589a2f 0x39c15a802c9a77 0x34f650e87a681cf) (w 0x2f144f183a11165 0x230c42f82ef0966 0x3c326a5c2c1116a 0xb243294d53873e)) (q (w 0x36263e089e31aef 0x1a72073c4cd01cd 0x4240c64d9f912a 0x182430d418d9a5a) (w 0x1e2c6a98a669a5b 0x31cc45c8ca50a4a 0x79c31580e694cf 0x1e2c40d8997194a))) (q (q (w 0x369c16a86431756 0xee446086b30bee 0x15842b4885f1e02 0x22c44ff8a4514ce) (w 0x39e43e836d0cde 0x260c280804715c1 0x1f7c37f89770e7a 0x19dc1778e5f0fd2)) (q (w 0x11e0978bab0c36 0x18fc35782d70bd9 0x17d42fb8f210b72 0x37645738e6e8e7b) (w 0xc6442f85890a4a 0x166c0c68f0d16f6 0x1bfc4bb89c116b6 0x1fa43ef87e71166)))) (q (q (q (w 0x186c33b8047073e 0x27fc522883f0e7a 0x31cc45c83e51936 0x21f445a836d0d06) (w 0x11e40f86791186 0x1f9c4f189c11941 0x19dc1778d4b0742 0xaf439e8bab0c36)) (q (w 0x326c4ff8a45107e 0x15a442f8bc51166 0x11c2b085670ac6 0x21f4461867901ce) (w 0x2eaa023c36d116a 0x11c073c2f30c0a 0xb542b7404786da 0x3fc553418d85fa))) (q (q (w 0x4bc4c1816b0212 0x63401681e7103e 0x2f1425284b71166 0x217c2c880c50b42) (w 0x1e2c3ff8a23107e 0x18b431585250ab2 0x19e44e6869d1b82 0x27043f486ff0e8a)) (q (w 0x19dc3f287d50fce 0x194c0ff859a805b 0x273434e86230a4a 0x1d741e2839f0cf2) (w 0xbcc3f389c10fd2 0xb433b87e50faa 0x33543c5402d808e 0x19e4790869d0b72))))) (q (q (q (q (w 0x17d430285f7033e 0x2fb2016c047005a 0x5cc45f804785e6 0x7c10a418d805a) (w 0x388c39582650e1e 0x1aba0ffc639046a 0x1f54329863513de 0x19e43f487e50eba)) (q (w 0x5cc45f867705e6 0xb40c689cd0c46 0xf041778e5e805b 0xbac4ee4173878e) (w 0x1cb40b9836d16f2 0x32d42b38563031b 0x335c45c84b718e6 0x22d450e885f03ce))) (q (q (w 0x37043ff88c310fa 0x2de4561869e8adf 0x1abe5d583c506da 0x4240b6801b0351) (w 0x277239ec7090dfe 0x1abc1b6872d0966 0x1cf405048b19756 0x32820d7c359035e)) (q (w 0x2d443bf49978966 0x28024ffc1e3175e 0x1dfc17e807f049e 0xdb467c8aa5055a) (w 0x2ba44ff82e51756 0x47409781e31166 0x13ec27e885f07ea 0x1294255879b0ada)))) (q (q (q (w 0x37742cd859f1172 0x22d4059868318e6 0x19e441f85591186 0x1ca6394853a93ff) (w 0x39724c9c993198d 0x19c5c04a6780ce 0x2b0e72e84fe954f 0x2ba61be82ed078d)) (q (w 0x1d74292852b1161 0x1f543f389c10fd2 0xf7a458c6770fca 0x12dc542842f00d6) (w 0x18ec14187c0950b 0x1f1c54283fb12d6 0x186437687270ec2 0x112a4b5c4b71ba2))) (q (q (w 0x33bc4b54a858c16 0x1f943ea87e70ef2 0x18843b8496b8cee 0x59c0b580ff00c2) (w 0x1f7c4bb8e5d09fe 0x1dc63f486ff154e 0x182c1058b9b0889 0x2da25a8c3e51582)) (q (w 0xfd415980e905aa 0x1bfc0b584ff00ba 0x3143ef89770fd2 0x16e43c44b818982) (w 0x17d40cf8f2107ca 0x174c2dc86128f13 0xf54311820b0ba2 0x1c45a4865b04d6)))))) (q (q (q (q (q (w 0x39ba5a4c42705ea 0x17425cdc4c70982 0x15a46394baf8cc6 0x2b6c2b788b2978b) (w 0x217c25b8dd10c6a 0x1fa43ae87df0d06 0x1f943ea87e71382 0x19e40b183c90cee)) (q (w 0x32d4059868312d6 0x158433b87e71382 0x1edc63985630ace 0x19dc3f389c1178a) (w 0x158c295859a8adf 0x2f163e08d768f6f 0xf141be83710e62 0xbcc0738b7f0956))) (q (q (w 0x1f943ea87e90eba 0x1f9c4e08ddd0b3e 0x1edc3418c9b8cee 0x248c33b87e71382) (w 0x234464a88c4998f 0x15a44cb866f0e5a 0x22e44918cc70ace 0xf243f4875d0ade)) (q (w 0x1f9c4e087b702c6 0x12f43e5456f8cee 0xfd422180950106 0x14942528ccb09f6) (w 0x1f7c4bb859b0b3e 0x35241f287e71382 0xbac11c82cc8f97 0xdc45bc8e5f1c8a)))) (q (q (q (w 0x38f40b980bb06fa 0x182c73e88c11166 0x79c5cd86e30896 0x1ffc3968727012a) (w 0xf243ae88c310be 0x2f145bc40bb82c6 0x1cb4166c3c506fa 0x2ec48682f301ce)) (q (w 0x15a433c89971b82 0x263c3e585610ace 0x1a0c3db856f07ca 0x1f7c4bb87e90eba) (w 0x1f943ea87e71382 0x2ee0b183c90cee 0x9922b7c66f11a1 0x1bcc36385d9041e))) (q (q (w 0x241c47988d106de 0x58c1e481c30262 0x4c616480451246 0x62479880c51b71) (w 0x3c94098886915ba 0x188c315811d0ca6 0x33e40de84fd09f6 0xf141b68511073e)) (q (w 0xbcc073879b03da 0x22e449188491012 0x377463985250956 0x2cc341859b0b3e) (w 0x25dc3f487250eba 0x2ec0b183c90fbe 0x1f9c4e086791b82 0x4c633b87e50faa))))) (q (q (q (q (w 0xfec1598dcb1181 0x21f441f87ff10be 0x11ac2338e5b085e 0x3742371c5250cf2) (w 0x168437187290c32 0xf240598683096e 0x5043c146e382c6 0xee40618aa503ba)) (q (w 0x156416e82b306da 0x2124404886901ce 0x1fe437188b9111e 0x15842b385630ad2) (w 0x1de433c8dc10262 0x1f943ea87e71382 0x34ba098c0bb0cee 0x2ebc27846e383c2))) (q (q (w 0x25400b80e30066 0x20e426080c9018a 0x1564348887b17ea 0x19e46e087f9194a) (w 0x35243e585610ad2 0x1a0c05d813107ca 0x1f9c4e08595005a 0x5e33b87e50faa)) (q (w 0x2f4a019c3031ae9 0x59c0b585010082 0x186c1ac873d1cba 0xbac1778b7913c6) (w 0x207c5bf872d0d5e 0x1bfc3ae86831186 0x1edc3f287d50fd2 0x1f7c4bb8c21132e)))) (q (q (q (w 0x167c255859b0a4a 0x10633b87e71382 0x3084020890d1935 0x1f543ef89770d06) (w 0x1f9c4e087b70fca 0x5cc45940418cee 0x18d41758adb16f2 0x1a0c2d08dd11162)) (q (w 0x1f943ea87e90eba 0x22d4461872d0cf2 0x19dc3f389c1132e 0x278c0d7861a8177) (w 0x1c2417582ef16f2 0x1bb436f872d0fd2 0x19dc3f389c1132e 0x4c41668baa8263))) (q (q (w 0x217c39680bb0b2e 0x1a0c45a88c3103e 0x37044cb87e90eba 0x1f543f389c10cf2) (w 0x2ee2b086770fca 0x176c63f8b511211 0xc0c08e86351afa 0x233443284ff15b6)) (q (w 0x36241e688e311f2 0xdf41b889dd094a 0x19bc4b583c506da 0x2ec48682f301ce) (w 0x1042b085670ad2 0x1a0c3db89970cf2 0x1fa4392875d0166 0x27043ef8a0d12ee)))))))) (q (q (q (q (q (q (q (w 0x19dc3f287d50fce 0x27fc3ff4041802e 0x5c3ef8977103e 0x27042cf84bd0082) (w 0x1da05dc6770fce 0x99400f829f1ca2 0x2d4441785d904d2 0xaa03bc3f5104e)) (q (w 0xa8c14f8067127e 0x1d8c36886bf07b6 0x48c09783ab0e96 0x194c16480770ada) (w 0x13f427d8623008a 0x1e6c1b683570d3e 0xbcc48680e7078a 0x12f425586790176))) (q (q (w 0x308429284a518e6 0x1a0c2cd859f1bba 0x1fa4392875d0166 0x1f9c4e087df12ee) (w 0x5c33b87e50faa 0xedc459402b8082 0x2e0408e812f03ba 0x19dc79f8e6f018a)) (q (w 0x158454d855910fa 0x372c59b407783c6 0xfec07088c10152 0x17432d842f05ca) (w 0x2fc72b846b08ce 0x18c425b877f0e52 0x1dc45c87b515c6 0x15646e087ff03c6)))) (q (q (q (w 0x207c41f885f0cf2 0x1a0c45a887d1186 0x1f9c4e087790166 0x5c33b87e50faa) (w 0x158c2b385610082 0x371a00bc02b0ad2 0xeac1328653046a 0xa7c152874f0f9a)) (q (w 0x36245bf872d0506 0x2d3a03bc4b306ae 0x13fc67c811d0c5a 0x2114432880514e6) (w 0x1dc1e688e31112 0xdb433c89dd1b82 0xbcc48680e7078a 0x159c2b18569002e))) (q (q (w 0x1a0c020802b0ac2 0x25dc3f487250eba 0x1f543f389c10fbe 0x1e2200bc6770fca) (w 0x5c2ca802d0bee 0xae29a8bd2802f 0x167c2cd852b16fd 0x1de1a684ea8083)) (q (w 0x234205dc89d1d21 0x2ec42441af918a 0x5ca05dc88f1012 0x1cb4141c4eb187e) (w 0x217443084ab069a 0xa8e0b183c910e6 0x2344049889900ed 0x2202166c88f1012))))) (q (q (q (q (w 0xb344c982d9069a 0x2de41d28ef0859b 0xf6e39683ab82e6 0xb3625284bd0599) (w 0xd343968e6d0505 0x12ac25e88011022 0x1edc15182cd03ce 0x167c0b183c9002e)) (q (w 0xa0e2cd85251bba 0x281a151c34d1d29 0x2144049834d0c1a 0x112a166c7f71082) (w 0x1abe1f280990c22 0x1d7450e866f0505 0x27043ef89770fd2 0xa0e63986770fce))) (q (q (w 0x7b405d8c9110d1 0x1abc42484bd1012 0x167c2cd84a50a4a 0x1f7c4bb8283002e) (w 0x31cc33b87e71382 0x239c6c0856e8177 0x167c05d84a50d5e 0x19dc63987e71382)) (q (w 0x360447340bb802e 0x4ce099845a8507 0x1de430885d00ed 0x1cb422dcb7902e5) (w 0xaf441c8cb50adf 0x21cc03b834d1e8e 0x1b460b183c910c2 0x63625b8cb50319)))) (q (q (q (w 0xf7a36fca6f0d65 0x1bce21a842f0042 0x222a39ecc6d0ced 0xa8c4408801136e) (w 0x119c21783fb059a 0x2cc341818d0e52 0x19e421381630792 0x37045db85a10a4a)) (q (w 0x1b443f287d50ef2 0x1fa43ae87e71382 0x158c2b4866f0cee 0x19e400b80bb0ace) (w 0xc0c146418d896e 0x27dc431886100ee 0x1cd4703428d84be 0x10bc23382a38de6))) (q (q (w 0x5c337828c859b 0x63405d85690ac2 0xb5475487a48da3 0xee452386b507e2) (w 0x87c18084eb116e 0x27dc33c88851196 0xc24749474b84be 0xcfc501824b15ca)) (q (w 0x50c56d8e35077a 0x19bc4fb874b076e 0x5c12f86790da2 0x6360c680bb0ac2) (w 0x1d436c8dd50d7d 0xfd427c8a8080eb 0x10d40108074877b 0xf241fd8e3d085e)))))) (q (q (q (q (q (w 0x1cb41b781728043 0x15be4cb856e80eb 0xd347a382bd1072 0xf24439886100ee) (w 0xaf42b7407782c6 0xd347a384eb1092 0xf24491888f11a2 0x79c16c456f82c6)) (q (w 0x1b4646d8811069a 0x21023a5c99707b5 0xb641a688811a5e 0x3704368874b0ff2) (w 0xf2400b80770ade 0x15a42b1856702c6 0x1d7433c818d0176 0x1f543f389c10fd2))) (q (q (w 0x1de33786770fca 0x232c278866711c9 0x5ec57e814307ce 0x27dc14681af0132) (w 0x158400b825f0cde 0x1dc0c680bb0ad2 0x2ee1fd8cfa80ef 0x636328846b0e51)) (q (w 0x6be08781010729 0xa362cf842d0a01 0x2f4a16cccb51c0e 0x377428084850a56) (w 0x3282242c59f0b36 0x1e42428e07096a 0x1b0435f86d905b2 0x27ca03cc01d01fe)))) (q (q (q (w 0x1edc3a542d9930a 0x2812242c32511c6 0x121440c856f8726 0x149463988270956) (w 0x1d7400b859f0b36 0x20c43f389c10fd2 0x19bc03b88210cee 0x1b661c982d88da3)) (q (w 0x1b442b384851032 0x1d7400b88311042 0x19dc3f389c10fd2 0x2eaa242c66f00ee) (w 0xc6f181a501a2 0x38ac2cf859b051a 0x1f7c4bb832511c6 0x7433b87e71382))) (q (q (w 0xa3625b8bb681a3 0x25dc07f80791bc6 0x1f543f389c10fbe 0x20e203cc01d0fca) (w 0x38da368c8610db2 0x2a6c0f18b811d32 0x210444588010ab2 0x25dc27f80db1102)) (q (w 0x6342d0474f8fbe 0x1f943ea87e71382 0x63425b86dc831b 0x1d3c36c885316c2) (w 0xc5c7839f0da2 0x159c2b18dc100f2 0xfc00e80d10ac2 0x1214097816702d6))))) (q (q (q (q (w 0x5c12f80b30d06 0x1bfc3a2867911c6 0x27043ef8a1d0fd2 0x19dc3f287d50fce) (w 0xfe3378077064a 0x1e630883e50889 0x2f3a068c611140d 0x35fc242c303068e)) (q (w 0x208c00b881d0da3 0x19bc410803f00ee 0xd1c7a346d980ee 0x1d3e73280788dbb) (w 0x31cc40088d1012e 0x5c33c866f1b82 0x1f7c4bb87e50faa 0x1f9c4e0859f094a))) (q (q (w 0x19bc46c47638cee 0x176c33c8b608f07 0xf344718865076e 0x6344cb8dd08f13) (w 0x1f9c4e085630ace 0x63633b87e50faa 0x1d740988d270789 0x19dc3ef8a0d0fd2)) (q (w 0x226445647cb8e5a 0x1f2c420855903c6 0x12cc25b88d1012e 0x20040c684a50b2e) (w 0x19e435a86351b82 0x236c4408861076e 0x1f543c4866f1196 0x1f9c3f28a0d1382)))) (q (q (q (w 0x2cc34186770fbe 0x158436c803f002e 0x1d8c2b485630ace 0x1de03b80db0f06) (w 0x1e411e83f50bc1 0x22c438d864905d6 0x1f7c506825f0082 0x167c25584a50b36)) (q (w 0x1f546e08803012e 0x19dc3f389c10fca 0x210a38dcc7311ce 0x31cc473871b0ade) (w 0x4b42cd85250cf2 0x27043ef897709fa 0x1dc01f86770fce 0x2d8a2b7c6d9002e))) (q (q (w 0xd1c5ae8a1b03fa 0x25dc27e811d0ade 0xfc03b86770fbe 0x3b2c54141fd802e) (w 0x12141a38303067a 0x7f445288f11d72 0x5c33b87df141a 0x6320fec077007e)) (q (w 0xee4098859716c2 0xe4c5228bab1086 0x1584059868306da 0x221447885630ace) (w 0x1f943ea8dc110c6 0x15a433b87e71382 0xfc33c81fd0db2 0x1844515413180ee))))))) (q (q (q (q (q (q (w 0xfec1668630831b 0x19dc3f38779096e 0x6343328320859b 0x87c09882cd11ce) (w 0x1dc0fe80b311e2 0x35a2098c017007e 0xdb4242861b073e 0x4c40fecd7f068e)) (q (w 0x1e22098c01700ee 0x28346108d6d0ac2 0x4c433b87df12ee 0x239c10f8ac08263) (w 0x1dc00b8c73059b 0x1216098803f11de 0x210c31d89971459 0x1a7c31182d90ca2))) (q (q (w 0x18c44ee852505d6 0x159c4788017096e 0x218c6e58a450ac6 0x1dc44286790ac2) (w 0x1f943ea87e71382 0x4c447785690cee 0x23bc166803f090a 0x4c403b803f002e)) (q (w 0xfe00b807703fa 0x19dc69a8d6f0fbd 0xfc1e688e31212 0xfe00b80770262) (w 0x111a03bc0db105d 0x2646a483e5058e 0x17dc01f4131964e 0x2b04101813083fb)))) (q (q (q (w 0x4c430188d0858f 0x1dc3c1866f1102 0xfc2fa801703fa 0x58c06b85b280ef) (w 0x1f7a03bc03f00ee 0x17dc41740d7943a 0x1e9c526859a8263 0x2ddc3498320859b)) (q (w 0xb362d282cc85b3 0x15842b482d910e1 0x3ba409881fd059a 0x174c33282090cc6) (w 0x17d42eb83e5031a 0x7f600b821f007e 0xe2c18289850cd1 0x223c166c67904c2))) (q (q (w 0x16e45608d050c06 0x17d400b821f03fa 0xf9447341fd807e 0x7f44b38e8b0c06) (w 0x1de01f801700ee 0xcec00887c91391 0x1abc4c78447091e 0x175c09883e50132)) (q (w 0x2c1e941318bea 0x80c104818c83fb 0xf942d185b285b3 0xfc2fa80170bae) (w 0x87c06d43cd80ee 0x27aa163cac1058e 0x34d400780db075e 0x3b4c163841f00ae))))) (q (q (q (q (w 0x340c6c785b90932 0xfc2fa8077079a 0x2a4a00bc4f7002e 0x5c588403f87f6) (w 0xf361fd8ba080ef 0x20b41e68a4b1c91 0x1fa43ae82f3002e 0xf3633b87df141a)) (q (w 0x82c27a86910ba5 0x1cc01f826b07aa 0x1c943bc8077079a 0xbcc33b87e90fce) (w 0x251401688bf123e 0xf36309819f002e 0x18ac5ef8bb11cdd 0x2742242c54b19e2))) (q (q (w 0x1d742a582f31496 0x121633b84850fd2 0x27422b7ce5d0ed1 0x67c24245a386da) (w 0xa47294485879a 0x2c1413584b1046e 0x1adc24245a597b2 0x1e5445f43cd879a)) (q (w 0x365a242c3cd002e 0x2a422d9c6b714de 0x25e422184910926 0x1f1438e8083081a) (w 0xc84105822904ca 0x392427882350cce 0x1a5434482f31622 0xf946a48ca51656)))) (q (q (q (w 0x12142fb83cd105a 0x2a7236cc017005a 0x2c6c69d471b89b2 0x382c10a871d8ac2) (w 0x2de439588ed0e1e 0x194c31a863903fe 0xdf434f86230c5a 0x2a9c1e3836d06e2)) (q (w 0x1d7444d8947120a 0x1f543f487250dfe 0x19e417986770fca 0x1742528f5283ff) (w 0xf4c1358e5b1bd6 0x188c31584db09b2 0x32b410582290b8a 0x213c1c98bfd0d3e))) (q (q (w 0x19e433788d703fe 0x58c00b889b05e6 0x1f943ea87e90e4a 0x7fe1f285f70cee) (w 0x119431487710f85 0x1f943ea8d5b0ca6 0x1d7417983c706fa 0x1c7435a44658fd2)) (q (w 0x2de4395870f042a 0xe7c23286350c72 0xf1c1e2837106fa 0x120c179866f154e) (w 0x15645958689109e 0x1d7437f872503fe 0xb436c86770fd2 0x5c3418905128e)))))) (q (q (q (q (q (w 0x12142fb83cd084e 0x17dc0238d9e83ff 0x12140ff854b07ca 0x54c1a24047879a) (w 0x7fc35b804688cb 0x11c3ca8944808f 0x318a023c017079a 0x397c39586c70266)) (q (w 0xa4458341338742 0x81c1028885068a 0xf36013843283ff 0x121609684030a01) (w 0x17160b38ae108b5 0x363236cc12f1c7a 0x31da38ec3fb1a1a 0x2f7c3b1cbb1135a))) (q (q (w 0x17823b8c54b0d6e 0x1e0e5068caf064e 0x1ad43e282d51d51 0x37ac279858907e2) (w 0x21bc1dc876b1656 0x19dc3f4875d12c2 0x13ac1b686610cce 0xc8c5738e9b063e)) (q (w 0xc0410f834d1682 0x19bc44d882d11ae 0x13dc00b80470262 0x198c0c641318ee2) (w 0xfec59644eb995a 0x213c2ac8dd88f13 0xf940c68ea10b8a 0x4bc71e8789123e)))) (q (q (q (w 0x251c48286d111da 0x1fa437f875d1136 0x19dc3ef8a0d12ee 0x5c33788d7043e) (w 0x2141e946d18bee 0x32b457187b5088e 0x217441c83e50c22 0x362a3c4c54b10d2)) (q (w 0x362a3dac977025e 0x2b8456347c58252 0x1afe38a87190d7e 0x8f417582c50789) (w 0x8f637f875d0d7e 0x1b766a386dd12a1 0xf041cf81ff1d65 0x13dc6bf834706da))) (q (q (w 0x160c59286de83ff 0x2214562823d0d6e 0x4b436e81ff11c6 0x1f1443a8e47023a) (w 0x1a0c1fd8d0d0f6a 0x152c0b1825f002e 0x25dc3f4875d0da2 0x7fe33b87df141a)) (q (w 0x1d742a585a312c1 0x3fc17b8de2847b 0x59c084816b1712 0x238c71e812f0db2) (w 0x215442445a3864a 0x16cc65646dd91a2 0x168c3c486dd05b2 0x32bc3dd83f50472))))) (q (q (q (q (w 0x25dc37f875d04be 0x152c3f287d50fbe 0x1fa40ff823d025e 0x1b7211ec6d10cee) (w 0x186431c86d9194a 0x1d7419288e3047a 0x1f7c4bb87e90dfe 0x1b442a581ff0cee)) (q (w 0x329414188d0847b 0x1b442a581ff047a 0x7fe09880470cde 0x7fa11ecd990895) (w 0x45c2e241ff8bee 0x291447782bd025e 0x19bc46c86db1832 0x242434186b713a2))) (q (q (w 0x25142a5889f129e 0x1d143ae8047002e 0x7fc33b87e90dfe 0x21411e41178262) (w 0x263c26d82210f62 0x175c1f28cad09d6 0x25142a581170bea 0x11e00b804703fe)) (q (w 0x1b1a08bc2f50ea1 0x1192098cae1158e 0x172419041ff84aa 0x22fc3048bec847b) (w 0x3042141c017123e 0x194c31a8e9d1b96 0x1a7c311862b0c5a 0x19e43f8886f0506)))) (q (q (q (w 0x1d1444d804705e6 0x19dc3f287d50fd2 0x5c48f88bf0c12 0x2d740a383d28507) (w 0x1a2c522866915ca 0x392470483030692 0xb6644d85b911da 0x11c01680770506)) (q (w 0x3a741b54283802e 0xbcc31e87f110de 0xa0c2aa8b2b0d12 0x1dc016804705b2) (w 0x19dc3f487450eba 0x5c48f88bf0c12 0x5c698882c8507 0xafc522811a85b3))) (q (q (w 0x47409686bf1da2 0x17544c6816b01fe 0x19dc3f487250dfe 0x46e18180730c12) (w 0x2ff467c85c909e9 0x46c42785590726 0x23b41818a290cbe 0x1cc6ed886f05b2)) (q (w 0x11c2dc8283105a 0x1dc016889b120a 0x182433b87e90dfe 0x46e00b891f117e) (w 0x183476982cd00ed 0x16e400b889b0236 0xfc42e84017808e 0x5e3b8801680ef))))))))) (q (q (q (q (q (q (q (q (w 0xb203bc22900ed 0x172c3ca8ca50d22 0x182c16385b907ca 0x1c7200bc017008e) (w 0x1712016c977141a 0x327a023c7530dea 0x1264212411b9a7a 0x3d6428782db0bd2)) (q (w 0xa0e35886b30cbe 0x248a15fc57b0a0d 0x7360e68603137a 0x19dc3f287d51219) (w 0x7346c088c3058f 0x236a0e6c93d129e 0x23c44ab81cd0cde 0x19bc67488da839b))) (q (q (w 0x23c40a881590efa 0xe4459f42cd927a 0xc0c5b182250cd2 0x24c446d867909ae) (w 0x19ac336866f12b6 0x24f447882cd114a 0x17fc16342cd92ae 0x19bc46d83471186)) (q (w 0x23c40e682cd12ae 0xb1e26b8506839b 0x37920e2c1c502cd 0xc0c1a042cd8c0e) (w 0xdae64189e085b3 0x3122232c3a71c99 0x6cc0ca44eb8d6e 0x1a740e480f506be)))) (q (q (q (w 0x114c22b84ce832b 0x333a0d9c53f195a 0x16c433d8d4d032a 0x13640d941958a7e) (w 0x25021afc9350367 0xd7c0cac0b3032a 0x14fc2d881eb0b5a 0x17a666d86568b47)) (q (w 0x22ec6fa84391d15 0x17dc3028635125e 0xe2c33b86570bea 0x1d6446987e10faa) (w 0xdb41e3866f0eae 0x188c252869d1bae 0x202c26782f70d32 0x114c22b80b3002e))) (q (q (w 0x333a21cc53f0cf6 0x10e44958d4d0392 0x16b42d881eb0b46 0x19b42d141c98a7e) (w 0x16b40f581b30392 0x6520e4c53f0b62 0xe7c5bd41958cda 0x2ec448d86030c36)) (q (w 0x14fc33d869d06da 0x2ec449a4439832a 0xac221cc1950872 0xf1c45d87590c0a) (w 0x27b454442b19dd2 0xac454445a383ea 0x188c1af85a305ee 0x19ec34e869906da))))) (q (q (q (q (w 0x72440584a50b62 0x10e426581b31126 0x6560ca853f0b5a 0x1de40b58c350869) (w 0x6ce3f487e70dfe 0x72610382090cd1 0x2352158c0590689 0x1e121afc8d30166)) (q (w 0x141a21cc0170166 0x99a265c5790812 0x99e2dc85f3040a 0x17ca2d1c57918e1) (w 0x65230cc5070cc6 0x19b454445738ae6 0x1a260398bf88cf7 0x3892345c5450e35))) (q (q (w 0x262c31946998bf2 0x107c709870b049a 0x2e9c35185228d7f 0x18cc130835d06ce) (w 0x172435f827b055a 0x106c1f283eb1156 0x136433f8669009a 0x183412685ed135a)) (q (w 0x140c43b435d8b72 0x140e29185611516 0x14f428c870b17c5 0xd8c47a85030cfe) (w 0x86c130830906ce 0x106c4a0835d0b9a 0xfd41f5860d1156 0x13642dc867f0cd2)))) (q (q (q (w 0x16146254261935a 0x98448a841f01ee 0x26b426c867f0cd2 0x183459385b91156) (w 0x10542f540f787ca 0x740b342618c7a 0x100c366401d82d6 0x19cc4af435d8476)) (q (w 0xa4e2bd829286c7 0x3f21b3c6790d3d 0x140e26f830b02a2 0x1e12351c6670a0d) (w 0x36fa35fc66d19c2 0xe9c1e087570fc2 0x1afc43346d18efe 0x1e943d1836d0da2))) (q (q (w 0x23ac05988e88d7f 0x1b6625d8b488da3 0x18a236dc5770329 0xeba36ec7310f86) (w 0x309413546df953e 0xb3238ac2f100e2 0x1e9a38dc5fb13be 0xfec577471d9906)) (q (w 0x1dc672286508ea3 0x1df608e84e902d5 0x13a608584e902cd 0x1dfe05980171259) (w 0x1e2610282090bdd 0xd7e46a801706bd 0x1e962e78c0b0b99 0x224a0e4c4d70391)))))) (q (q (q (q (q (w 0x119c75b47b18cda 0x193632686f28f77 0x10e43e2c66b115d 0x72633c81c88f93) (w 0x186a3e5c57b1751 0x3c3e447e18702 0xc7a3e4c0090026 0x1fde1018207069a)) (q (w 0x142a3e4c7c91155 0x135c0a58dfd1912 0xc841a486be9003 0x19bc440831f0fee) (w 0x240098203040e 0x18ac2e84207801e 0x15462a88bba8d7f 0x8023fbc55b1a11))) (q (q (w 0x8060ee849b0942 0x207445587c9040d 0x8ec1ff85e0840f 0x1f262b08c5e87ff) (w 0xe72401c48f0841 0x2a1a104c2090406 0x1ae21cec2f316e6 0x1e8a402c6b319a2)) (q (w 0x4c00484390392 0x4c0048915001e 0x10142ed41c9801e 0x7243d844058bba) (w 0x3c0098009122a 0x2fa20e4c9150f8a 0x153427a443985e6 0x1f162bd8aca8f63)))) (q (q (q (w 0x16c2408c67f188d 0x55c6be48198a7a 0x208617b83c6903b 0x4c004800f0391) (w 0x20c633689148393 0x1e1241cc58f0a1d 0xf4c1e7883109e2 0x1d943d048318392)) (q (w 0x1e8605481b88ecb 0x19a2420c1231bc5 0x2d6413348438606 0xaa61548b46908b) (w 0x322428c39f1939 0x52429c58103d2 0x16e420a86690a42 0x1dc6a88bc090ab))) (q (q (w 0x21762dc8d810452 0x191618c86450ba1 0xda66c984db06d1 0x2cc430c67112bd) (w 0x1bec1798c1690cb 0x182c4938afb00e6 0x19fc53048678bea 0x107c00283f310e3)) (q (w 0x138436548738fc6 0x21cc2098f1907a2 0x173c2e684770fc6 0x22ac1aa83530606) (w 0x24d2270c1630b72 0x21d6560887390ca 0x44c49a80f70b9d 0x106413d82e5157a))))) (q (q (q (q (w 0x1d34125837b009a 0x237c06d835112be 0x250409481630b72 0xfd44ce894081ef) (w 0x21d407b834711ea 0x181c21940f79282 0xf5403986fb0eee 0x102c2e7892715f6)) (q (w 0x16e407b88c709c2 0x194a07bc3f51282 0x1f340148dc70542 0x233c58184330e22) (w 0x12a439087770faa 0x1bec17984b112e2 0x219c187807314ea 0x231c1aa892715f6))) (q (q (w 0x3dc2fa860d0c16 0x58c2ea891312ae 0x3de1fa89410252 0x1112150c6b70329) (w 0xf943058a41098e 0x1b449a8927102a 0x5ac75f805d00e6 0x1be42dc8835157a)) (q (w 0xd4617983c70eae 0x8521bdca591481 0x1b1c3868719108e 0x9409781230d76) (w 0x9ac0b6816b0086 0xbcc30380731606 0x10663358836804b 0x51c3d144c7802e)))) (q (q (q (w 0x2343d144e1827a 0x164c5e546bb8102 0x1a1c3f78a248b27 0x171c278470d8702) (w 0x1d36098845a8b8f 0x18c01647ef8242 0x159c396402d80d2 0x21d6558826a908f)) (q (w 0x12bc43dc5330b41 0xe043ac8a2490fb 0xdc27a48858e42 0x3ac24a80e0806f) (w 0x1ef617987bc9113 0x1d42445c587199d 0x129c36a488f8ad2 0x3d2c0b548998ace))) (q (q (w 0x143211dc0630476 0x5aa24ec499093a 0x6ca44dc0630086 0x105458b489d80e6) (w 0x229626d84f0913f 0xe161c286270d0d 0x3842343cae11929 0x78416e48b18c12)) (q (w 0x118623083de85bb 0xd922c3c5871359 0x15342d7436587e2 0x23c542833a9183) (w 0xc448148c5800a 0x1ec4649817f09de 0x2382465c1ef0a9a 0x233e1af88cd8cd6))))))) (q (q (q (q (q (q (w 0x115c2af48d989ee 0x124426848db88a2 0x2fdc204800a89a3 0xf94283898f11e3) (w 0x167a481c4d71a6e 0xfac68c49098d12 0x204622b8810929f 0x16d2067c2e1019d)) (q (w 0x377c6a142e18396 0x14e629c870c92a3 0x6e24b3c4bb0661 0x1f642d0496b8312) (w 0x25c608e8c088fb3 0x10866338d550841 0x1b02067c4a1019d 0x16824c2c06900c6))) (q (q (w 0x8840c6473d8e7a 0x263e1f88afe9317 0x25d24c9cecd0d69 0x2676249848f130e) (w 0x318a4dbce7303b5 0x2e9408349bd9792 0x237c1af84d7199a 0x13aa083c8df0cf6)) (q (w 0x23c643435f8af6 0x19ee1d3861a89d7 0x272618581510681 0x41e46881071199) (w 0x14241fa85611471 0x12e439e48d18a16 0x63e0c78b8a93bf 0x2f5a4f0c29b0789)))) (q (q (q (w 0xea471d49eb87e2 0x27b65f083c5078e 0x1ac46d182df1475 0x7c42d749f78cf2) (w 0x16be2538c6483e3 0xd24453822514a1 0xd423c83f2914f 0x51c09e8784806b)) (q (w 0xd6c15582d08f0b 0x27fe335893685a3 0x141c5a284df02b5 0x182433b415b8af6) (w 0x120669584809407 0x281641584c71069 0xc3c0b183a71c4d 0x25e43f88e26940f))) (q (q (w 0x281c1e24a1b8ea6 0xbcc18781631436 0x38ca503c0171192 0x1b02514c11f024a) (w 0x24ca516c11f024a 0xebc28f4a478826 0x293616f83449497 0x292a52cc2511642)) (q (w 0xc0c2dc834506b6 0x136c32f82890026 0xc72525c0f909be 0xcd6181835b066a) (w 0x25bc1c583190f49 0x197c14485b90a3e 0x3e607c84df09b6 0x3e607c83351495))))) (q (q (q (q (w 0xc0c07c8a710cd1 0xa2414780130b72 0xcd61c0884a81f3 0x24d442b8539118d) (w 0x173415b83208a3f 0x3cf414a47a5844a 0x16e400980f90f4a 0x19ac4a140f98606)) (q (w 0x18cc1c582949497 0x17341f787a50642 0x9541e882290b9e 0x17b42f58b21040a) (w 0x81607c83030b72 0xebc07d8a451d4d 0x34146ba86790c7e 0x3ee10283030b72))) (q (q (w 0x8a45ee8a4707e5 0x114c3198a410b9a 0x16e4538866909c6 0x3ee07d80f90606) (w 0x138e18185b90f49 0x3c6420f40fb81f6 0x29642f7805707a2 0x16e407d82510c82)) (q (w 0x72410280f90606 0x173c56783ce81f7 0x17ae1148830840b 0x1e941d74205840a) (w 0x9542f78057068a 0x3e418185b9040a 0x81207dc0fb0392 0x280a2f6c5b901f2)))) (q (q (q (w 0x1e96039860919ce 0x24ca2f6c1c90bd9 0xe2c31949338836 0x2f741f783210b9a) (w 0x173a523c5b9079e 0x138c14a8a470bd6 0xc0c2f7878904a2 0x16e407d893301f2)) (q (w 0x19a434786328f13 0xfbc190800b09ba 0xf4411485cf0b9a 0x24cc07c830309c6) (w 0x3ec3c484150b72 0x80c1048d2481f3 0x1e2420780f90012 0x16e407d89330bda))) (q (q (w 0x3e631783ae8013 0x1afa07dc4dd14c5 0x80e114800b07de 0x80c41884df1ae9) (w 0x106c18185b901f6 0x31644104209882a 0x1c9408b84e38416 0x22e433b87e90eba)) (q (w 0x10d22f6c303104e 0x12ec51e862f97d6 0x207c554862e8d7f 0x17b62f684bb0d7e) (w 0x1d7439284e304d5 0xbd425d84350ef6 0x20d4463892714ba 0xd12271c3030bda)))))) (q (q (q (q (q (w 0xe4418815101f2 0x9ac10585d103aa 0x1e943f483d50e4a 0x1fd451e82f30cee) (w 0x138c40488150ffe 0x17d418185b9013a 0x106c1fa860d0c16 0x138e00481c90bce)) (q (w 0xd141d782251dcd 0x17b60e4830302a2 0x231c493839d1295 0x66c43f861b106a) (w 0x66e229839f075a 0x262406c80dd05c5 0xe2423d819b17de 0x17441b6838f152a))) (q (q (w 0x8a41f780390642 0x138c05585ed07a2 0x182c2fa83030b72 0x178c1fa81c90c1a) (w 0x114c20d80090bce 0x19b428f895e81b3 0xfbc2e880dd8c46 0xd140a883d10452)) (q (w 0x72430683030b72 0x36420d80090bce 0x183406e419b8412 0x36610480d90012) (w 0x37611483ef0ba1 0x27240e483371895 0x20c426f86690d52 0xc0c2dc80d901ba)))) (q (q (q (w 0x66c20d80090bce 0x3766a885d081b3 0x3afc0cdc2f31819 0x82641a88c7124e) (w 0x28921ceca251171 0x138e03983ef95a2 0xe760b58aa90739 0x16e400584dd0d95)) (q (w 0x147e06c84150606 0x20c426f88550a05 0x36420d83030a3e 0xd244e4883081b3) (w 0x386c23045039c12 0x2f64014829f042a 0x1c943bc83bf1162 0x19dc3f487e70eba))) (q (q (w 0xd141cf82f30f4a 0x147e181830f02a2 0x1bb4288820313fd 0x118425884a90ec2) (w 0x19dc3f3877917b2 0x6447e85b90f4a 0x20a449a851f07a2 0x140c06c88bb1236)) (q (w 0x13dc20d8415039a 0x183430585f5064a 0x242f383f50392 0x1184561876881b3) (w 0x1de44588bd90052 0x1f7c3f3872512ee 0xbcc3d286770fd2 0x24ac47e83f51052))))) (q (q (q (q (w 0xd243c283408963 0x246c49a84b11c12 0x182c2fa83031176 0x36400485e70c1a) (w 0xd247708b1e8963 0x1b7a281c3031c12 0xc0c19e81c90606 0x82228fc0090bce)) (q (w 0x7ac07145ed8cda 0x27c35c80350062 0x354417186b30ba2 0xdb42f68393152a) (w 0xf440ae82290642 0x126c22885050392 0xc602b841f091e 0xd618c839301b9))) (q (q (w 0x20d4463886710ed 0x19b404fc60d1282 0xc8401a864481bb 0x5341f980dd0416) (w 0x31ac3348031000e 0x15c20f845108ae 0x182c18185b9066e 0x179c28185e30c1a)) (q (w 0x147c06c80090392 0x1e9448e40318962 0xd645e882b1282 0x20d407b8d7d10ed) (w 0x12c428f80310cda 0x7242f3850301b2 0x21da0aec3030012 0x37207bc83501ee)))) (q (q (q (w 0x5741058225075a 0xc0c2588031068a 0x240e485e70a06 0x5341e8403181b2) (w 0x8941d6834500ae 0xeba06cc3030452 0x32bc3ef40dd850e 0xfd42fa80f70cee)) (q (w 0x47419e81c90a06 0xc0c00485e7068a 0x217455a84f481ef 0x3dc0a683d107e2) (w 0xc6402b841f08a2 0x16e406e833d068a 0x140c018860b0606 0x37600481c90bce))) (q (q (w 0x21741e8814d01ed 0xc6402b841f08a2 0x182c181833d068a 0x29142f385030062) (w 0x3de00481c901ba 0x1cc1df8d590865 0x282441a88c7124e 0x23243f0883e82bb)) (q (w 0xf540ae82f3118e 0xa5411282b70ba2 0x291407b839f06b6 0x16e41b680dd152a) (w 0xfd4306860b0bea 0x240e485e70a06 0x3de33588c881bb 0xbcc463815d802e)))))))) (q (q (q (q (q (w 0xb8e01880090c1a 0x221a05bc0b705a5 0x17d433b87df12ee 0x1fa43ae8c510012) (w 0x179c2fa83030cee 0x27a169c2e30012 0x179c281820b01b2 0xb4c19080090392)) (q (w 0x194a06ec30301ba 0x1d8431187331b8e 0xa425484610ba2 0x2c147088bd90416) (w 0x1f9439287790faa 0xf5433b87e90fce 0x250448e803505e6 0x175406e88bd1056))) (q (q (w 0x183430585f50b72 0x140c01884e507ea 0xd600481c90bce 0x1dc28d847b0015) (w 0x3640cb40dd93d6 0x3e427985d10aae 0xd1442a852107d6 0xf440a88d9306d2)) (q (w 0x105426b866901ba 0x179c01880350836 0x240e483030b72 0x354201acb190063) (w 0x1dc190868d08f6 0x17ca06cc9eb0452 0x56412a850f0d4e 0x36401a883081bb)))) (q (q (q (w 0x16e426b866901ba 0xc8206cc0310606 0x293206ec2250722 0xc0c14a826704a2) (w 0x2eaa07cc0310392 0x269451742d39036 0x249c4af8857160a 0x206c1698835118e)) (q (w 0x1ae42d385ab01d6 0x1644359822d1a8a 0x26b41db8d7d0c7a 0xad404d85d1032e) (w 0xdb415b838f0556 0x2a7c06e83210692 0xda429080f9044a 0x182c2fa83031b26))) (q (q (w 0x3400380090c1a 0xe72169c5b915ca 0x2bea171c75d0dfe 0x231c43b8a251576) (w 0xb8c3f486771282 0xcde263882a85c7 0xa52171c2e31409 0x2a7c1adc361108a)) (q (w 0xc40e4830313ca 0x37321b4c5b915ca 0xc419c839d8392 0x16e4572836105a6) (w 0x16a467e43f386d2 0x3841f5849303ee 0xaac15a864501ca 0x2b9426d83f3071e))))) (q (q (q (q (w 0x33c003809b01ea 0x16e41b483390be6 0x534171800d0062 0x364169811d027a) (w 0x242fa860b0c1a 0x26e2e38320800f 0x2426d8303000e 0x1c1b6809a800f)) (q (w 0x1e00484db0606 0x2c7204dc6811b99 0xf3c12a85f30cfe 0xe3c15b864500ee) (w 0xc0c2dc82250642 0x33e00380310392 0x19a401881c90135 0xc8204dc5b90606))) (q (q (w 0x95413383610bd6 0x24067809b0bca 0xc0c33480070062 0x2c54133409b8b72) (w 0xc72067c0310392 0x19a404d8a9f06b6 0xc40e483030b72 0x3d62aa869e8137)) (q (w 0x21b400b866b10f1 0x99e6af85d083ef 0x24a215ac3eb0416 0x18400b8d7906fe) (w 0xf141358265123a 0x24341798a251162 0xb4c0ae88bc85a7 0x1f943ae87250faa)))) (q (q (q (w 0xad419b86770fd2 0x182c2fa85b90baa 0x7dc06c80090c1a 0xe241a8415d81b2) (w 0x82c1908ae706da 0x231c04f88770252 0x16e40ae8941106a 0xc4004860d0606)) (q (w 0x99a06cc0cf01b2 0xf4c11483eb0b72 0x26c003830303fe 0x8946d2415d8392) (w 0x7fc0a380d883ef 0xc0c12a83af068a 0x16e41f581f70392 0x3641d6815c83ff))) (q (q (w 0x26c0ff83d31c12 0xfac0fb80070392 0x21c4008409b8b72 0xc412a85f30c7a) (w 0x3662dc83030136 0x33a0aec1471695 0x2174190862d0716 0x20c4704822900ee)) (w 0xc0c2dc809b01b2 0x7800e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,207993875794555023565875363844),(3,127007888695477),(4,127558852468917),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,139102516093015),(14,153933305790469),(16,465560778405296640293640415946263891214352),(18,6004286519933712720883259478974489),(21,1382790498151249048521751127997607798269591556),(22,68623504908037006635269986841375481865),(24,127006949171381),(25,1139534964633034933),(26,1040449723704975507),(27,120960574595205),(31,812120101642940573180854870041),(32,123323420585954960468361245),(35,8356615219942122087955563033051142),(39,122607224676495),(40,113260906021007),(50,89464347903039054343880711),(58,6490633543660572011995913402097710),(59,1062973771169046661),(60,7859249834636969582728),(78,900812294652559497),(79,70428452352171395116892196),(87,76473081297118850762317849),(89,16979255381),(91,4219246329085584953432720050028676),(93,13909308950172276285465),(96,4422080338314117699579800034803847),(100,67103020661321796974485639),(102,105014636109975),(104,9334957825989352431752),(107,207263780757535),(109,1139537711398584407),(110,139100369076397),(115,8120664105),(121,1878015339741216787),(122,9335178530960543686844),(123,138549740380200),(124,8523233532201965813910),(125,1139534965237276850),(129,3800421132487614603289),(131,98964167262260),(139,10920940888539705581585),(140,77379554490089513927573649),(141,436896997979906079),(152,1002816059322052934992117514246),(153,421967749342211455522458759611280638754820),(156,212945636025492529259076435972),(173,68010010345087378566348934),(174,8523224525002509590663),(176,963870386419851397),(180,10330505457795518857223),(185,1819630178432155703),(190,7416419867933875028103),(198,1017930627264356516),(199,968376736168534163),(201,75565944255605904046964895),(202,1153060607929073883),(205,328795760898547732),(207,109962438058089),(215,15089733919008555704326),(217,7647018130941633363885791708913672),(221,626464157034196879279943458949),(223,130870057134768111030018056),(226,10330604557878645956628),(227,224857241894961),(228,163),(230,7181353014),(233,8228238736214193266828),(234,16913375373),(248,8302034753246813462673),(254,65894242622850079749456006),(256,67103316020913201512439958),(257,9335070434673412186245),(258,70126036425336046155350150),(259,1335320),(260,60452489789385337951920188),(264,1315075283132653572),(265,1315079681179164676),(266,1315079681447600132),(273,828761848849604741),(277,810742502202318980),(285,3800358072195213344775),(286,1067461426200092850),(287,7674732831760427630725),(288,10847144912193109417990),(299,819750800968704134),(300,1035927981531660455),(301,1035923583082487942),(302,1035927981531652230),(304,1044962122311327951),(313,846776247694729353),(321,9445732883066818846870),(322,32038858770779428822024222),(325,1657381843852976176),(326,1657383493724545097),(328,139103321907359),(329,139103322169534),(330,102266259734690),(332,1441321209106374676),(334,1657385142991847469),(336,139103322226907),(337,3657466509564528247290731527540701578840817730),(339,126034501461787381667758092),(340,124257968726189),(344,7342659925882862485639),(345,76472675441733133778788497),(351,123709488251078),(353,3578997139463481761797),(355,122060220833990),(358,13577299087540454031401),(360,105016045478050),(364,828762948898177174),(366,8191345248066774179987),(368,77379554490082915784056983),(383,123159329702032),(384,99517144965267),(392,17614238568165740544017971682778382365),(404,279253416688271382),(405,3837386676580274069545),(408,31435023117832309941911560),(409,3579060207451390656543),(410,954848891298807869),(413,1035945575865442438),(430,3837386685925652897799),(431,1139537164663185614),(433,16912416821),(434,7859051652060552429701),(435,139104060407996),(437,3800466180030908203081),(439,1819512527668027438),(445,1135034664614502596),(450,1711436584051908637),(451,31133049917342388060495894),(454,1139514621251829917),(458,1842008532686258180),(460,138551150149788),(462,8523413684433733386406),(469,1819630178432114717),(470,860288145685758111),(471,105015642783906),(472,67103463518288104782012566),(477,105015575683230),(478,767592950577887046731829927991),(484,548888),(485,1126021964915531887),(486,99135754459968181027012613),(488,896305396087570564),(489,950348591616016516),(491,512567931169877181789862240392),(493,792313664997628419433094897693),(494,11807042237937737867281),(495,1459212463857246212),(503,270238519308501000),(511,108202919607636518232317959),(514,886463599641382996313480216648),(515,262474119257666047147497807878),(523,8191322758109539254407),(524,138548666638360),(526,1035945575865450695),(527,963883583378350214),(528,8486502193434623328456),(529,1035945575462789254),(530,131407076245678),(532,31435023117833409453522952),(533,1657384043480219665),(540,3837107434709196111880),(551,15053020595190753755202),(554,932334193106534532),(556,1139498674708807752),(557,14906410421715883900957),(558,65894242622850078675615876),(560,1459212464192790532),(562,3209981193195327004680),(576,584376010969011970168549965992),(578,12618036868861837647879),(579,12101532538946816909380),(580,13209454081026391023695),(590,131406069620886),(591,905324690909896837),(609,633901773158558880347257553052),(612,15975889274215164805145),(613,1013428127752904905),(616,1008928926104912016),(617,905298849701363728),(618,7416248718502241697832),(624,7896030706402270937174),(625,328795760898547734),(627,1126021966526398639),(628,31133049917337438513209366),(629,7785431311701242953865),(641,7342628399585154056345),(642,122608969900183),(668,563009332753801245),(680,8302034745000006516893),(681,1139534415614607388),(686,8523328117690885988497),(694,1540281106178498585),(695,11990775497364351410180),(697,1153060607929049303),(702,1013428127148531847),(707,8228216247906159075487),(713,1612464595439247407),(721,9445746393866841956512),(722,245465777906872094792579359218396359899705183972769800),(727,1585320400450560031),(729,9335065932173631832223),(738,53174799168548895017744276937077080070),(747,126457259958377),(751,423386195406520339),(756,1445715960773869616),(758,7379454319993327099964),(778,99517144965181),(780,8781690632659889864870),(781,66527433310268),(782,7859114703555652665491),(783,13577272056596035665965),(784,1012738319093439244299231444996),(788,1639378441399271468),(792,66526963793993),(793,138554371571884),(797,1648378493358686254),(806,6653432568090270711082964692287537),(807,206716306858033),(810,1783483730783207455),(829,544992733543456799),(835,6490633536406168386434417777876998),(836,1589810803387867158),(837,120410818732189),(844,12101528030949210136644),(849,122060220711091),(855,959381083329470617),(861,7895967656007152246870),(862,633897238727468599358969323640),(864,1787965337157812228),(865,8191196629828961018006),(866,1751958533056086060),(867,1823994134176776196),(868,945855437886111891),(870,31435871731111196889497625),(871,3578997151558109806600),(872,1139528367697477686),(873,1445714860993806384),(874,3579091736498750930966),(875,21761550277852453192908804),(876,911223011752477435471038062609),(877,1153060607929049247),(878,37480722275684918933962796),(880,3350797),(881,76472417308913291784069273),(882,3318031),(884,3481873),(885,3547409),(886,14352044320389790793794),(887,1747425245675167748),(888,108313439338637),(889,812186592599899358982828531782),(892,3449113),(894,3514649),(895,3547417),(896,3318043),(897,3350811),(898,3416349),(899,3514653),(900,3547421),(901,1139532216055480440),(902,563009333223563293),(903,3252517),(905,3350821),(906,31434764813871285134458897),(907,3252519),(909,272377942061635888737635606566),(910,1589827299619561545),(911,2892073),(912,3481897),(914,3547433),(915,14499618272979467206722),(916,2515281262251981731506388558430236),(917,1783483730447679532),(918,14942340130748496445506),(919,1819512527466643500),(920,1842030525603495980),(922,3252549),(923,2213847999418284015624),(925,3547445),(926,544992736026787920),(927,436900846740570134),(930,3547447),(931,307041168527758110209454997532),(932,53332488470545),(933,7140200494150643926110192521371677),(934,435607954788769882470789233889333920022534),(935,846815369845845438140689137751),(936,3800466180030908145686),(942,3547457),(943,8523395679382683246727),(945,139103322153166),(946,3006815),(947,3318085),(949,137452846440607),(950,3318087),(951,3318111),(952,61146678563865985865969347980081709100),(954,1481744757793030224),(955,3481929),(956,3514697),(958,5571380628855558709256),(959,1139533859148005463),(960,14610298737421724516418),(961,1022571721747150195295640870967),(963,1134987379439861884),(965,9335047913926496157736),(966,100617461899384),(967,1139531116677685405),(968,3449175),(969,33249297426092078395867158),(970,139103322153161),(971,436900845800882217),(973,20605184100368234344513846969725632540),(974,262472003637517751443241058334),(976,6936754982421794078865),(977,963850593599782998),(978,4464440867097980248089),(981,21476401212),(983,436899746759016496),(984,123709353918621),(986,15237474523479364001817),(987,1585320401255981085),(988,8744252144078855471142),(989,12101532537847171063878),(990,1333122117302272036),(992,37480722203628425615786028),(994,123709488275606),(996,118211593625671),(997,139104194666711),(999,139102516748445),(1002,3481969),(1003,1819630178432172085),(1004,3579082725447514112020),(1006,486428896494166033),(1009,119860593524856),(1013,7268841412844082880644),(1014,3579060207449779937300),(1015,435607954788769882470789233889333920063494),(1016,170430141227039),(1017,1071983720074371111),(1019,1139548158437064861),(1020,725163654659670032),(1021,968389374981496855),(1022,66498447156627229344243832),(1024,69521167687169556727668870),(1025,1035942826683719814),(1026,130856917909694),(1027,101167217844371),(1032,140752925212891),(1033,76169005104756330701701150),(1036,9445746397715938058400),(1038,968374537145335967),(1040,21475328017),(1042,1153060607123661005),(1048,9798992004),(1049,716158662683533447),(1052,968389381894430870),(1053,1585320401322975249),(1054,6789226075725002719382),(1056,14456814951072598404406563834676953092),(1057,1126024165750923445),(1059,1002763471934474052089535889474),(1064,140754266349631),(1065,8301967165713808564359),(1069,70126220951341722898841734),(1072,16912416853),(1074,8053776469),(1081,14228062295),(1082,31433842382078812268707848),(1085,1585335794821365837),(1086,1585335794821341257),(1089,163281168023574),(1090,163285865668637),(1092,7637744768020833730696),(1093,120410952949910),(1094,855786745887121574),(1095,3800466176181677580310),(1096,193520556744781),(1098,138003474981060),(1100,3579060206902843064342),(1101,1261048030455603207),(1102,7647018130941633363885791709044761),(1103,1040455223410835663),(1104,1153045214430617760),(1105,70125593703468927250251848),(1106,14295793811),(1107,100617461899414),(1108,21476401193),(1110,626473225859519980254772060317),(1112,89464975092337560468619289),(1115,77380587507737848775614628),(1120,8302034749398522790045),(1122,529901208557726609681908179077),(1125,8301994201055870820505),(1126,138550545686580),(1127,117659824758836),(1128,532377691032734936044090761224),(1132,98964167385140),(1133,1135030266232430748),(1134,76169742915970285777748092),(1137,1491011),(1138,828761849185247365),(1144,8043748802220925706402),(1145,1139511323186667673),(1149,100617462030469),(1151,6004316231097827095129925926305796),(1153,9335052418626105188514),(1155,900819991636017215),(1156,29319919473868719998050326),(1157,13577299091390087168077),(1159,1337628469936914480),(1160,32644834489234025563234321),(1162,80273342496888),(1164,711634715513397271),(1170,262474118076966323544475885574),(1183,10920940892388331790341),(1188,9297992278594801811480),(1191,15101239501),(1192,421967083977700032731452289480930111832068),(1196,62870046294216368882516103),(1198,1139534963693428900),(1200,175925887426591),(1201,1540287703718486089),(1202,1540287703919812687),(1203,31434764840873640169971720),(1204,76473782525628768177332277),(1205,6936818032816711508108),(1206,2892057),(1207,855785096552554646),(1208,999917329072046103),(1209,12618009843414641926169),(1210,118211594543302),(1211,3383639),(1212,3383607),(1213,1265545583842869270),(1214,544992731194359816),(1215,279253415144636436),(1216,3416445),(1217,1261055728110739476),(1218,14647043593583743614985),(1219,140753462083795),(1221,1017930627264356485),(1222,544975689837912084),(1223,14430150789),(1224,16846127317),(1225,75566350228091811432489114),(1226,1315075283132653581),(1227,193520556679197),(1228,118211594150041),(1229,689133764974657566),(1230,1153043564827648207),(1231,1013428127551529110),(1232,117112082866309),(1233,981885336094474395),(1235,130856783405215),(1236,9445872500151751557277),(1237,950363987329343654),(1238,119861063303365),(1239,8191322753158112985223),(1240,828762947891486870),(1241,828762948696793238),(1242,1062973770363863209),(1243,67101729398244386517762190),(1244,436900847076171846),(1245,10330568524684251570193),(1246,13209264929842041118727),(1247,8560329705974398525606),(1248,3514721),(1249,436900847075950640),(1250,436900846270644272),(1251,1040449724912705683),(1253,833250051756556328),(1254,140754468831420),(1255,999917328266346631),(1256,139103322210492),(1257,2629943),(1258,30239791300639),(1259,75867068878839691840135330),(1260,120960574922953),(1261,122060220457095),(1262,7464798320405253933122178593194032),(1263,4464580493531446583313),(1264,175926021693485),(1265,262470492037476332793191841836),(1266,103366442524819),(1267,7933005284632488460420),(1268,14765711573),(1269,120960709206149),(1270,6490680590218210865775342847918111),(1271,21476401200),(1272,716158662683459719),(1273,139102516822173),(1274,53332622688273),(1275,1153060607727730850),(1276,1044947826982305928),(1277,105015844151461),(1278,3416373),(1280,59847953106111429574983815),(1281,206716306792489),(1283,527417166827704686764421210143),(1285,140754468700333),(1286,3383655),(1287,9224444011771643551799),(1288,9335052421375286984858),(1289,18135842811236782081998860),(1290,139103322153148),(1291,1153045213624918169),(1292,9445872513899069612189),(1293,97025594741581326923849752),(1294,227054990057503),(1295,117111747322013),(1296,14295908553),(1297,1585320401323089951),(1298,21475328041),(1299,127558516768877),(1300,262463237929012188375112933380),(1301,1044959372659728548),(1302,14647012049144898576388),(1303,175930249445405),(1304,227055460081734),(1305,3449161),(1306,2892105),(1307,31435650392705809278091272),(1308,31435650401713008532832264),(1309,140754468847838),(1311,2150190453584585897409895756611588),(1312,1135034664614461636),(1313,76171071437359852419358856),(1314,1139514621721690274),(1316,3449129),(1317,138552827387990),(1319,67103020796430335752716433),(1320,101167352160420),(1321,1139538264241840329),(1322,1139538264241840292),(1323,1139534964633067667),(1325,262472608100405034158728986628),(1326,900799098364567561),(1327,2810167),(1330,23689936956),(1331,123615875086324775648419849),(1332,193520556802121),(1333,188572754493532),(1334,139103724904655),(1338,31435023117833409453539336),(1339,257515709381291302889053274120),(1340,3579082721599223398408),(1341,153941761531912),(1342,193520556818449),(1343,123710025072760),(1345,846777897297813668),(1349,122609238007928),(1350,69521425950599287018160262),(1351,68009715161141307633746065),(1354,851279847053607069),(1355,202866405638224),(1356,3984965147614998298672),(1357,9335052420825128099997),(1359,101167217918125),(1360,3800421132487614603286),(1361,3578997151558109700116),(1362,8117414157133615865989),(1363,1261030437598470149),(1365,3579082725447514095624),(1366,1139538264241578148),(1367,9297875169613139968124),(1369,9335065932723455115348),(1371,1126030763424727199),(1372,1261038134985170951),(1373,2629913),(1374,270242367599198228),(1375,279249566853939220),(1376,127007888842916),(1377,123625283020393905364606980),(1380,14295908445),(1382,1044945627622998097),(1383,1044959372659425413),(1385,270242367599198216),(1386,2693494877130267500566),(1387,75566350228091811432489110),(1388,100617461948569),(1389,1126030763625996447),(1390,8117414157133750182035),(1391,118211594076255),(1392,14942159953224739758086),(1393,14765695109),(1395,1139534964834541732),(1396,175924880678941),(1397,175926021685265),(1398,176478126571600),(1400,62870046267194771252543621),(1401,8117553784115428581533),(1402,6653085960294883082864707490095174),(1403,175925887311889),(1404,89466672332417674561003545),(1407,14430150852),(1408,2693440830086247030804),(1409,89464347903039054343880729),(1412,9445872477612233072813),(1413,12101532526851584565256),(1414,62870636662092569238446216),(1415,127558852591782),(1417,8117414164280642871441),(1420,118210789040275),(1425,6789217068524942598277),(1428,391846156621307929),(1429,9335061429123894853728),(1431,9297920205609078169724),(1432,4827783005190447967763901656973446),(1433,846777897163235461),(1434,3579082721601706713110),(1435,626464157218722869561577955485),(1436,138552693194873),(1437,16913170553),(1438,1044962122310688903),(1439,1022420481855627428),(1440,124806919266468),(1441,1067447680156934276),(1442,123709488152726),(1446,14905446626656480772125),(1447,4503148070054836992469201363058833),(1449,1135011021691650204),(1450,101167217918085),(1451,140754267127919),(1453,77380587359119061139497122),(1455,123709488251030),(1457,6789226077374270161046),(1458,8117414159882596360325),(1459,97318457376933),(1460,71939277553794800009076881),(1461,139103322153170),(1462,8781668101464324505702),(1463,117112082342021),(1464,1153058958661312671),(1466,3579051193653321211912),(1468,1819512527667970077),(1469,140754468716734),(1470,14647012062339038109700),(1471,15053020599039849799746),(1473,1585320401323122719),(1474,6678505075586893078685),(1475,257520848090832956003411238920),(1478,968373436358566035),(1479,1396149973036507155),(1480,3088681),(1481,1585320401255964703),(1482,119996218156275477900419097),(1483,1004420928229703800),(1484,103366241173541),(1486,31435871731111196889522201),(1487,67102393472023290447011975),(1488,13208337187766832390185),(1489,7674777890300112208007),(1490,118211594543305),(1492,139104194666718),(1493,66527433293872),(1494,1139534415078768841),(1495,129756533653668),(1497,193520556802125),(1498,75566055012632637669105814),(1500,1261048030589820950),(1502,85770296557629),(1503,968361341193584760),(1505,1040453574143418569),(1507,1139542110049312935),(1510,9335092956520779104415),(1512,18858582120),(1513,168797668150216573936684183442075429158916),(1514,130857387614409),(1515,120960709206212),(1517,207993875794555024665588318212),(1518,108312969494662),(1520,175930249535519),(1522,120960709206085),(1523,4464580466589988847624),(1524,31433842382078812268691464),(1528,1396146123605008409),(1529,9298167939327208341660),(1533,262470492037476332793191866409),(1535,981902380337037398),(1536,11843278096073809510408),(1537,3837202016899514548232),(1538,31434100668027089981849608),(1539,130857119236286),(1540,999917329072046230),(1543,1139532215585316984),(1545,13245230641827243393032),(1546,227053312335894),(1549,67103316034419602213765266),(1550,11437445244293988294681),(1551,1035927981732978822),(1553,12913148744694349021214),(1555,1004420928631373854),(1556,1004420927825969182),(1557,31433842382079911780335624),(1558,1008921229187940551),(1559,1585335794821480477),(1560,633901773896568274677445279828),(1561,138001058799780),(1563,1747442840008957956),(1564,176475777458198),(1565,118211795820677),(1566,4462655056205441690654772925874260),(1568,3800308532600855928854),(1569,3800277003554703794198),(1570,31435871618512959398289416),(1571,1153058958997176526),(1572,1153060608264618190),(1573,8523395679379461947524),(1574,8117490733720645378193),(1575,1153058959533662367),(1577,53198639737299335484866695),(1578,106397573658627413702680644),(1579,1261048029516054535),(1581,13023761630398553096200),(1582,170427993546777),(1584,170431214968879),(1586,1585320400517718047),(1587,14698602694),(1588,1076488417469587590),(1590,3088737),(1591,1585320401457192977),(1593,66526963810377),(1594,188031454339142),(1595,139103322153156),(1596,828762948696744071),(1597,436900847076171798),(1598,1261055727171215367),(1600,828750302635237509),(1601,1860043277261791305),(1602,1657384043480358929),(1605,828749752879423623),(1606,196819494232137),(1607,4058752123909836505136),(1610,14906410421715883859997),(1611,8560194581487600410695),(1612,1139548159443697837),(1615,1585320400987488287),(1617,6789122479188201316485),(1618,14765695177),(1619,10810269458237556883522),(1620,77379443638467942919012514),(1621,10478448742390829391892),(1622,120960574963913),(1623,227054990180374),(1624,563003285842878486),(1625,1540278906014343187),(1626,1585320400316342301),(1627,137454457340082),(1628,6789217066326187851933),(1629,887312493034512518),(1630,10330568523584068886553),(1631,175925551824927),(1632,1139534415078768836),(1633,9297983259302731743356),(1634,9445732861074572828822),(1636,436899747228737567),(1638,120960709206217),(1641,103366241173637),(1642,1044962122311262409),(1643,66498779297092601159868569),(1644,68009715161149554038136982),(1646,103366241099929),(1647,8560239617486827618436),(1648,118211795476633),(1649,720660063086321797),(1650,175926021685289),(1653,936859236700323973),(1654,139104060448988),(1656,139104060448981),(1657,905324691513876630),(1658,120960574963845),(1659,1153052361591603359),(1660,9335178530960543547549),(1661,1697904892972556313),(1663,1787953244006555652),(1664,1139511872942481555),(1666,1139538264241643693),(1667,1062977069704093860),(1669,118211594543254),(1670,12618036865012607426579),(1671,14295908557),(1672,127008023134415),(1673,34088887443478),(1674,175926021529617),(1675,47832782790687),(1677,123709488275613),(1678,122060220809351),(1679,999917328669024391),(1680,175925551767583),(1681,8191322758108935348359),(1684,1261048029516054545),(1686,544975691247484969),(1689,14430150857),(1691,1139528917520589001),(1692,139102651064477),(1695,138003609215111),(1696,936861435925414024),(1697,1396149423549374502),(1698,14765695123),(1700,14295834771),(1703,1657385142991790097),(1704,138554371571901),(1706,122060489285767),(1707,15101288661),(1708,2695489),(1709,1657385142991847465),(1710,1914090322020401200),(1712,14430150749),(1713,1697914241036107814),(1714,170434436251703),(1715,29059702832),(1717,15235457225),(1720,1153058958460182727),(1721,9445858992104333172870),(1722,139103389237426),(1724,32040297639329678275895302),(1725,11363433064927097757716),(1726,824256599485046934),(1727,103366375415977),(1728,12282405033),(1729,7859249834636969386117),(1730,981901280825409620),(1731,1540282755445891091),(1733,1540287703248609302),(1736,25233924169),(1738,1657439573716615272),(1740,1013429776953188487),(1741,9445872507299181199522),(1742,1396163717401862169),(1744,122060220211335),(1747,16040902799),(1749,175930249289745),(1750,3837359667077876072456),(1751,194069641347094),(1752,101717040627753),(1753,120410953269398),(1755,544992731194376212),(1757,1261030437329993745),(1758,139103322169557),(1760,911230263721344437424438910993),(1761,116010826244260),(1762,1396163716931960851),(1763,1648378493358686247),(1764,968375085693083795),(1765,1126026915335233695),(1766,69823804902881143901438114),(1769,1013429776952729733),(1772,124809335447748),(1774,193520556818509),(1776,9298059812248247607377),(1780,9445872498502954016926),(1784,193520556802065),(1785,1067474069577007261),(1787,824258249356419222),(1788,116010960257179),(1789,999917325514907783),(1790,999917329071923353),(1791,69521425950597087591841926),(1793,103915929854108),(1794,8560329705974398263431),(1795,119687567288493311217205314),(1796,100617461899397),(1797,9224444015624163000482),(1798,32989040074774),(1800,89464347903039054343864345),(1802,7859159753297432412313),(1803,1071984270166999175),(1806,1396172513494884393),(1807,7464798320405253554815960462368816),(1808,76167972019532010070442038),(1809,89464975227449398050234376),(1812,1139537714419056815),(1813,1540282755446136851),(1815,1441203012210237461),(1820,89464348038147043567673380),(1821,2535563670948496279326199804018734),(1822,1540287703248461831),(1823,97318457409577),(1824,28253823080),(1826,33551491928950896100589612),(1829,123323420671528301392281666),(1831,1035941177416278159),(1834,959367336615452819),(1835,106397573658627413568462856),(1837,1657384043480219689),(1838,15089828501747556081668),(1839,1819512527802261548),(1841,1639378441399312428),(1843,1135026966690889852),(1844,188029843726358),(1845,1612380483202383975),(1846,12349513891),(1847,981897982156013608),(1848,3800421132487614472212),(1849,105014904504479),(1850,262474421489161483201370275844),(1851,1540278906215915527),(1852,463924093772226582),(1853,1139511872942538909),(1854,75566350228087963141791897),(1855,1153060609606516909),(1858,9224444015623424721055),(1859,77379443584413201310408854),(1860,828755250907390097),(1862,53199193144132843315757192),(1863,1139534412461129885),(1865,39715351877986009869311789911239737490),(1873,13504412838869617721399),(1874,10847144917140509089798),(1877,76471347316702669704560802),(1880,8523224517304988532871),(1885,1013411083510341785),(1886,824246153117728888),(1887,702645112807268373),(1889,9298226474024447312005),(1890,9298203956026310459525),(1892,137451705065567),(1895,6936754982421794078853),(1898,716156463525953656),(1899,1013429776952729720),(1901,12080291892),(1902,1013432525396369528),(1906,12618608840308165255190),(1912,21475344431),(1914,21475344401),(1915,837766848812695697),(1916,21475328045),(1917,1139534415615606904),(1921,11363464594521126412293),(1922,1261055726500126740),(1926,140754468593854),(1927,15680227915793244430384),(1929,41543060570417834259477853543242899606),(1930,6862963503626974257287),(1932,1044959371854258309),(1941,1153060608264356014),(1947,1657454961980211241),(1951,1139523419156750481),(1954,5645361291824506896504),(1955,1139527816062607517),(1958,15532626910815719833636),(1959,9445872500152221319327),(1961,70125372315538792245166215),(1962,1076480171400618104),(1964,1130507972356915350),(1965,13577299091387939422253)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2608639 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x38241a4815d1061 0xe3c07c409b8606 0x2a7c41e40cf8712 0x1c59d40d98606) (w 0x7de335892882bb 0x36da0ffc66d1175 0x197c7894267823a 0x61c19080fd044a)) (q (w 0xad60e48303019e 0xb4e49a8bbd0bd9 0xad4190820b013d 0xc0c01a82d3019e) (w 0x1e344af80070c16 0xd6004815d0c1a 0x20c412a83af0689 0x7241818229044a))) (q (q (w 0xdb40678208813f 0xc0c01a809f0642 0x1e3400389350c16 0xd6004815d0c1a) (w 0xc0c190836d07dd 0x231c3c6883500e6 0x182c0ae89270c1a 0x33e01a811d0012)) (q (w 0x474067820b10e9 0x1cc17985f5006a 0x1834463878d106a 0x24305815d124e) (w 0x19a426f809e806b 0x3e41c5867d0642 0x250418185b901ba 0xd400389350166)))) (q (q (q (w 0x1c8457c85f2813f 0x80c0b586fb0c7a 0x4740a881591062 0x250403980fb013e) (w 0x1e3405982f3106a 0x16e449a88c7124e 0x183430585f50606 0xd400380310012)) (q (w 0x94419c8eaa813f 0x19045228320819f 0x8a410180cf0be6 0x16e407d81591062) (w 0xd401881c90606 0x20a4059882a819f 0x22c41c98b9881f3 0x43448e884d05e6))) (q (q (w 0x94495410d8166 0x434012c8fd1236 0x1bfc181830f04ce 0x3e433b87e90e4a) (w 0x22ec05988bc821b 0x33c086c10d02bb 0x182c2fa85d50136 0xd400380090c1a)) (q (w 0x4f4086409b813e 0x17d42ea809b02a2 0x1c004860d0c16 0x9204dc09f006a) (w 0xc3c07c866d0baa 0x19dc3f487250dfe 0x26c453402582ba 0x33c58c8024819f))))) (q (q (q (q (w 0x18340188007013e 0xd400485f50c16 0x576112895c821b 0x9542f986ab0689) (w 0x3ec2c582031062 0x27c04d80cf004a 0x182c3068031000e 0xc0c01a80090bea)) (q (w 0x94286810d0b72 0xd404f809b019e 0x182c3068031000e 0x2502003c0090bea) (w 0x1202004c9350166 0x11f423f847908e6 0xc618489fa804b 0xd65538c7d0d81))) (q (q (w 0x8a418e83071061 0x3a94197409b8646 0x1adc4fb409f865a 0x14f42a487e2819f) (w 0x436336886481f7 0x2caa104c54b1565 0x52c27042518a96 0x99e2ba82a084ab)) (q (w 0x2a920c7c30d031d 0x7ac54742a183da 0xb4e2c5899c856b 0x1b72100c5910401) (w 0x180401f42e38c2e 0xc360e48e86807f 0x1fda19bc1e3169d 0xfdc44c43398cf2)))) (q (q (q (w 0x36673680d886a3 0x1e6a1adc1e31879 0x1bc4b3436188c6 0x8ee095823a86d3) (w 0xe62016c0730059 0x192c32643998986 0xfbe12f86d8879f 0x25521f9c6051191)) (q (w 0xebc44644798bee 0x11fe0e483ae88fb 0x2322258c6031251 0x2d4a261c9290c12) (w 0x15ec06744c7850e 0x182c1f485ce89c3 0x147e1ab832c8a37 0x14862dc860b137d))) (q (q (w 0x34722d3c47b1481 0x5c49745a98af6 0x261439545c78166 0x17966ec85ce8bc7) (w 0x29a22f3c38d19f1 0xa3c17e45eb8d12 0x5c45d42fd8512 0x118421945ed9192)) (q (w 0x15dc40c4461886a 0x185e16985b48be7 0x5da317c1f31d11 0x263c49b4641811e) (w 0x24da322c95f0cda 0x148a325c66d1a66 0x32b2291c18b0a82 0xef22a0c4d90a7a)))))) (q (q (q (q (q (w 0x171c1dec60d0b72 0x19341de89548c9b 0x13f427f8d8b0bda 0x2cba1dec12f0cd6) (w 0x7a40bf464d900e 0x1a2611488e08cfb 0x2bdc40b81e702fd 0x2324344832306da)) (q (w 0x1a2618787e90eba 0x2ccc40b836d15ed 0x1d744648689010e 0x318409946898fd2) (w 0x19fc0c589928267 0x23e04788dc8317 0x1a3633f85890d61 0x23ec353c13d1c41))) (q (q (w 0x14d43ae83da8d53 0x1cf42b385630fd2 0x1aae25b8c730cee 0x1afe47b88fb1c41) (w 0x1afc1d38a1b0789 0x5ec33e887905ee 0x18bc4038817165e 0x18be1a68163061e)) (q (w 0x25343558d8111ed 0x256c49484b10c5e 0x23da258c95f122e 0x199c4d0462f8d52) (w 0x18544b046a991ca 0x21e40b1830f1436 0x33cc31786a9155e 0xd3408689370962)))) (q (q (q (w 0x199c59144b190b2 0x18be557861596de 0x21e2353c6a711ed 0x2abc353836d0cf6) (w 0x43449b81791c2a 0x130e258895f0986 0x1aa6043807b0f0d 0x102355c4ab0f01)) (q (w 0x1b041ca86bf9c0e 0x4fc3c346cb8006 0x35c33b46d98292 0x281c49b40d787e6) (w 0x352404746dd821a 0x34c25d89290dbf 0xe7c2c181dd0172 0x390437387571a2a))) (q (q (w 0x7a40bb805d05e6 0xd34464895f07e6 0xdb411283208173 0xad41cf83bf1ce6) (w 0x22943648191135a 0x205c35484db060e 0xbcc72087570172 0xd341f988c9115e)) (q (w 0x2e64af81e902ee 0x1f9c392877907dd 0x390433b87d30fd2 0x3b0c03b43bf92be) (w 0xf9c4d086630452 0x1b9e05c8171155e 0x2942788df9136d 0x3a4578823f05fa))))) (q (q (q (q (w 0x399c6e98581018a 0x2b8c2a4854d0a7a 0x1b9c49483bf102e 0x7a405c8aaf02e2) (w 0xd341f988c9115e 0xe9c38a40b992be 0x7cc47b8879102e 0x130c63c88531252)) (q (w 0xdb41f288c907e6 0x12c4105803717ba 0x22bc465831f063a 0x355c4a78e6712be) (w 0x13bc33384f51a8a 0x250a17ec9e91286 0x257c1a689e90dba 0x253417e80b910f2))) (q (q (w 0x257c1a68a0685fb 0xefe4a680b910f2 0xfd428686450db1 0x227c2bc89550656) (w 0xe9c1df894309ae 0x2e446483f310f2 0x257c0b18949069a 0x25346ab894f1cce)) (q (w 0x1f1408e8c388173 0x281c1798943078a 0xcae4af88c9074e 0x23dc6fe8a071285) (w 0x399c2bf895f0656 0xcae4a68d57129e 0x7a433e862f02f1 0x21e21dfc0b9129a)))) (q (q (q (w 0x25d2195c3bf0656 0x16ac26389d71ae2 0x12c44a18579115e 0x130e326817e877f) (w 0x15e468f8cbb077e 0x12c44a18aff09ae 0xbf42a680b90656 0x25346ab894f1cce)) (q (w 0xbf61a684c28173 0x21e44af83f30cf5 0x18541b686a7155e 0xbf40bc817f1c2a) (w 0x142408e851e8657 0x12bc2b0856513c6 0xf542d0859b18aa 0x27a457f84d70a4a))) (q (q (w 0xf144a182ed05ce 0x256c1d3867b01ae 0x58c4a483f3122e 0x1de43f487450eba) (w 0x232450187e71382 0xcac4af80b905fa 0xbb61f88aae85cf 0xbb4278866719a5)) (q (w 0x24a41738879155e 0x6dc053855e85db 0x13c427a803909b2 0xc6457b881707e2) (w 0x5c455782ed06da 0x280c3f4875d0b2a 0x257c05c82fd1192 0x24a417388790656))))))) (q (q (q (q (q (q (w 0x6440c38bf2836f 0x1ca2176c4db0d92 0x395c2458513034e 0x167c21a85a101aa) (w 0x205c6f082f115ee 0x5dc02e82ed0d52 0x27041738879036e 0x1f9c3ae86eb0ef2)) (q (w 0x256c4948a030fd2 0x23242ca84e5122e 0xbf44af83f30172 0x5dc176808e836f) (w 0x23e0db80b90b2a 0x1ae47338493130d 0xfd42b0844308de 0x1f7c4bb84ff09fa))) (q (q (w 0x26844a1867709b2 0x5c4557814507ce 0x22bc66b808f023a 0xbf41f980b90b2a) (w 0x23e0db832b12be 0xb9e06b864b1285 0x257c0db808f10f2 0x58c17e832b1292)) (q (w 0x6de36f817a811f 0x25241a682e712bd 0x166a0dbc163036e 0x135c4e0852515be) (w 0x280c4a187e713d2 0x24a405c895f01ae 0x6de4648879036e 0xd344038b2f02f5)))) (q (q (q (w 0x23dc4a480d885cf 0x3660b182e7036e 0x36447b8e090d4d 0x5241b68cba836f) (w 0x30e44a183c115fe 0x257c1d3811d01ae 0x23c06c816f10f2 0xfc436c40d7836e)) (q (w 0xf946f042e795fe 0x1e9c292859f09ea 0x12c40f68a1d1992 0x36417389430ad2) (w 0x21e405c80d7011e 0x1a2433b40d7836e 0x250c258895f07e6 0x7840b78aaf028a))) (q (q (w 0x211a06cc08f01ae 0x1cf42cf85130a6a 0x6de33b87e71382 0x12d425687b713c5) (w 0x345464a83a5036e 0x1fa43f3875d1382 0x2eac33b837d06e2 0x245c4ad895f07e6)) (q (w 0x232417888590172 0x79c40b81e10962 0x23da0dbc08f01ae 0x6de06b81b715b2) (w 0x250c26b888b17e5 0x35c0f080d9036e 0x23e05c8595011e 0x5240be40b99672))))) (q (q (q (q (w 0x4fc26f8b5e81af 0x2e605c895e81b3 0x5f657081211b6d 0x11220dbc55917ad) (w 0x299c0b642e7881a 0x2dfc43d42ed82ce 0x392c2b38563089e 0x1664764865885fb)) (q (w 0x1f943ea87e71382 0x18e411885dc8657 0xefe1b98d128463 0x45a1f3c4d71a1d) (w 0x14dc3d743f38e3e 0xfdc51c44ad8702 0x158c4dc43f7894e 0x28dc01687a68963))) (q (q (w 0x12d65ca8780805b 0x130e32f8c750d69 0x167a263c5370b41 0x165c21744a7894e) (w 0x41e08388de885f 0x41c46a8d610c61 0x3b6c46988d711be 0x33a083c8df11b2)) (q (w 0x22042bd88cd0a96 0x237c0838edb11a6 0x41e00e8e74819f 0x33e46f80cf119d) (w 0x25cc0948d87020d 0xe9436241078ad2 0x165e11685208af3 0x5a22ccc2b91685)))) (q (q (q (w 0x15340f841698256 0x160c0f288c083e3 0x185624d8e4e8bbb 0x11cc26684910191) (w 0x2fc03d80e901c2 0x382412a896e80f7 0x3a62ba81948193 0x6562ba857f17fd)) (q (w 0x2ee212acd950891 0x1ac2239c12f17a2 0x15a448445758cfe 0x18be2a28af28aff) (w 0x2e5a322ca6514d1 0xd2418f464b8b16 0x4ec418464d8606 0x250c08689368cfb))) (q (q (w 0x1a9e2c288108d13 0x148a12ec2d704b9 0x20c41842d78aee 0x2762291c64102ee) (w 0x35c41845778a92 0x2bfa06bc49f1b92 0x12c221449f9976 0x544418464180b2)) (q (w 0x2e441b415182b2 0x14bc29b884a82b3 0x1b16336892c8d53 0x24ea364cddd0e51) (w 0x1dfc49c45c78b8e 0x17a62f483c68db3 0x14021d8c5890761 0x2b7441846dd94d6)))))) (q (q (q (q (q (w 0xbdc2f446df954a 0xbd448781168bd3 0x1c566a288308dcf 0x1cc238fcd870069) (w 0xbb417e473386fe 0x10542c6850e8ec3 0x24243e48a74882b 0x1da603988d1023a)) (q (w 0x1c322bfc1290afd 0x156c6c2477b8a6e 0xc1c19045478a8e 0xdbc72f8ef08ab7) (w 0x1e1636381730eff 0x2b4a3c3c56309f9 0x138a3c4c12f06da 0xe841df44e38702))) (q (q (w 0x14dc1c08644877f 0x19f633e81788f37 0x14023d7c2f71389 0x20c21fec13707fa) (w 0x5441845018292 0x153c00ac00b0022 0x14062808c4a8f93 0x312a24fc49f019d)) (q (w 0x342a280c501027e 0x102c2ae47e1823a 0x322c640867c8abb 0x12dc08d467d83ce) (w 0x94e1298dcc8237 0x76e06183b903b5 0x76c5c28a950f41 0x2a45c247a1830e)))) (q (q (q (w 0x33920dcc1db0372 0x36640fe47f58702 0x111a0fec4c5097e 0x1172209c413167a) (w 0xe24129445d8016 0x3e0078a95071e 0x28ba11ec6670479 0xe04426425385e6)) (q (w 0x1ffe09785ea8fef 0x5aa403cc5d10d1 0x162c51d4811824e 0x315c2e248178c7a) (w 0xc9447187550dee 0x1176008845c9033 0x206e2b1852b18f5 0x21162a185550029))) (q (q (w 0x37c2262c4c50029 0x30da423cdbb12da 0x35c462346ed8dda 0xb4c170849c90ab) (w 0xb862bd835f0f96 0x53e26f814f0a11 0xb9e00a8d9905cd 0x15e23dec2350f79)) (q (w 0x26b427645798742 0x21964d68bd690bb 0x162c4ba84991475 0x19ac33685ec90cf) (w 0xc7618e80ce90e3 0x293a43dc5911769 0x197c278487f8b22 0x231c6b081fe9103))))) (q (q (q (q (w 0xf5421784fa83ff 0x22f433688bb09ea 0x1f7c4bb852503fe 0x231c33b87e70ef2) (w 0x19ac2f641ff87ea 0x7fc318442f917a 0xf9c73741ff918e 0x13ee63384d7174a)) (q (w 0x13ea2f6c78b01ed 0x10bc66685ed0812 0x2dac07b440989ca 0x10be29484b081ef) (w 0x338a253c567094d 0x161421044fb83ce 0xc1c067442188ae 0x256c00b8930860f))) (q (q (w 0x1e2e08582988bdb 0x33a443c01b0d8d 0x85c067438f871e 0xc6e18d80ce842f) (w 0x33a18fc31f019d 0xc8406742238446 0xc8e19180ce8643 0x33a1a6c34d019d)) (q (w 0x9cc067421d843a 0xd1e1a380ce84e7 0x33a1a4c349019d 0xc3c1cb43038606) (w 0xc5618a80ce872f 0x33a18bc317019d 0xe240674305860a 0xe2e1c580ce8713)))) (q (q (q (w 0x33a10fc21f019d 0x8a40674225844a 0xd5618783548453 0x8aa1a7c30f069d) (w 0xc64067422b861e 0xe4e1c980ce8633 0x33a1c8c391019d 0x2a54067488d9506)) (q (w 0x22be56c80ce9133 0x33a460cb09019d 0x291406748cd953e 0x23465ad80ce919f) (w 0x33a469cb63019d 0x2cfc06748d596aa 0x23665a080ce91af 0x33a46ecb8d019d))) (q (q (w 0x286406748df978e 0x239666e80ce91c3 0x33a47dc30f19bd 0x294406749099b02) (w 0xc0618080ce921b 0x380a487cdf7019d 0x23cc0674933861e 0x204e40980ce91e7)) (q (w 0x33a4a4cde9019d 0x35fc067495d970a 0x25be65c80ce92db 0x33a45bc8b7019d) (w 0x3d1c06749739cf6 0x261e7a780ce92eb 0x33a4c4cd05019d 0x1e3406749939a02)))))))) (q (q (q (q (q (q (q (w 0x1af635e80ce8f1b 0xe624cecf19019d 0xc3c0574399861e 0x34606880ce815f) (w 0x36a03bc077019d 0x210c06740db861e 0x26964f280ce9087 0x33a019c033019d)) (q (w 0xc3c0124205840a 0x80e10180ce804b 0x33a187c30f0901 0x140c06740dd81ba) (w 0x26e04d80ce8903 0x33a0aec15d019d 0xb640674007800e 0x2e605c80ce85b3))) (q (q (w 0x33a047c08f019d 0x370c06745039866 0x32606480ce936f 0x33a326c64d019d) (w 0x229c067415982b2 0x156e2ad80ce914f 0x33a3d0c7a1019d 0x3c06741b98372)) (q (w 0x33e11e80ce801f 0x10d211ec5b90a35 0x5221ac2690fe6 0x21b228dc5450aae) (w 0x13822a2c86b0166 0x13863e5863d1df6 0x170c4e68399119d 0x56c6d082e70886)))) (q (q (q (w 0x114417085730af6 0x3a3c1af8499097e 0x1f2c16f81c90d6e 0x22c675415b8526) (w 0x3a3c0ad815103ea 0x12fc2d18499133e 0xb7c270835f05c2 0x72400482930f96)) (q (w 0xb864af87950d6e 0xb9e03f8d831229 0x300c5b8823511e9 0xb9c40a82f503ea) (w 0x12641cf844300ba 0x542da86ad0d62 0x7246a481fd0cbe 0x32942a68a7f0a82))) (q (q (w 0x231c30589530bea 0x28843318a410c22 0x15dc170868307ca 0x17405b881483eb) (w 0x9ac08b822500ee 0x1744524820b0ce6 0xbcc51286230eae 0x7d42d5870d0702)) (q (w 0x29042fa8611118e 0x153433181fd10ae 0x32945108d490a4a 0x20d40e4854107ca) (w 0x2de2bb82e10d06 0x7d634083050cd1 0x2572170c4bf0989 0xc821ccc8991626))))) (q (q (q (q (w 0x2fc21c4c3050712 0x14740cb44bf93a6 0x1346b58204832f 0x110645284410896) (w 0x20c33880b71269 0x150417083e50886 0x2eba05bc671126a 0x8a401c84f103aa)) (q (w 0xa52262c8a5122a 0x11ec2e844e1860a 0xfac333831709e6 0x8d46098ba08a3b) (w 0x82c190457391ea 0x1c944a985fb04ca 0xc0c162800705e6 0xdb41b88379050a))) (q (q (w 0xbcc5128ae9078a 0x1d7447a81c312ae 0x168e1b987328aef 0x183c30c80cd0d69) (w 0x197c2868cd50c7a 0x33620785070cc6 0x6e60dc81db1131 0x141e28c846f0fc5)) (q (w 0x20122d5c4d71749 0xe7c77285b58c7a 0x1c2c2c88977182a 0x149425b85a10f4e) (w 0x1be438f46199296 0x1a063a9875712ee 0x254a2efc0ff0bbd 0xb2432985fb000e)))) (q (q (q (w 0x23d434f87310c46 0xf141b6837906e2 0x289402084ab07b6 0x3774292852b05e6) (w 0x19e4574859b0b3e 0x1f543d98c2f12be 0x1a0401a86fb0dfe 0xb262ef891312ae)) (q (w 0x167c6ee852b0d55 0xe942bb87b30b36 0xdc432a872b10ee 0x255c1798a25078a) (w 0x15de1648ae91226 0x522efc66f06c5 0x152429e84d70996 0x153c47844cb999a))) (q (q (w 0xc140c9454f8a7e 0x14340b7831e8327 0x15ec30b46818d46 0x1aae1bc8d128c2f) (w 0x1c36308821f0ba5 0x166c25785650e59 0x8d44ea471f8b42 0xc1c30e473385e6)) (q (w 0xe9c696891c8c3b 0x19344db88eb1442 0x25d452547959282 0xe7c06447f39282) (w 0x250433d861b11d6 0x1c45f340c98c12 0x2474406860905e2 0x199c3d18a211916)))))) (q (q (q (q (q (w 0xc744d2820b0452 0x9aa478c9410646 0xbc43ab8a490c0a 0x79c02e880d15ee) (w 0xdb44a0817902f6 0x82c114899b11e2 0x277c49c499f90da 0x5e427781e90a4a)) (q (w 0x266c3d18c8b101a 0x250448e860910da 0x13cc34b8a4a9373 0xc1c4dc83f100ee) (w 0x23644db831f1442 0x21b44a088f1133e 0x267e34b863291e3 0xfc403b84f3056e))) (q (q (w 0x236418f851d136e 0x266c0bd451d843e 0x239418086bb0a3a 0x186a478c8f1117a) (w 0x2474758893b0bfa 0x1aec1d3818d0f46 0x23ac46c836d0a3a 0x242410f88e50602)) (q (w 0x23c2180c8f11282 0x147618088bd0f2a 0x22f447880c91281 0x383447540c98602) (w 0x17f60bd811d18f2 0x13ac2fe82290f45 0x32448e8d491442 0x225c1b6851d062e)))) (q (q (q (w 0x31b438f431791e2 0x24e44d684831406 0x2de44a18b6b0a86 0x240449e884d0fee) (w 0x250427884ef0a4a 0x3243f98a21123a 0x288414a891d057a 0xc741128667060a)) (q (w 0xc0445e83170646 0x24aa064c89711e2 0x250406483018cda 0xc5e1a7817a8193) (w 0x5840e5834f02fd 0xae401c4161862e 0x582113c2270ba2 0x22f20b0c6b51c16))) (q (q (w 0x89c0b042b990e2 0x125c1e8866302c3 0xf942218499081a 0x135c6a484eb0d5e) (w 0xc8218bc1c90cbe 0xc5c1148077133e 0x10341e88ca5044e 0x110c331866708a2)) (q (w 0xf946a481c909d6 0x215c44287bc844f 0x19ac4a988f5118e 0x11ec04785d10416) (w 0x120465285570aaa 0x136422e86af0cc6 0x135c113833b0c82 0xf94221844b0c16))))) (q (q (q (q (w 0x23e6a481c909d6 0x3941a78d7d03f1 0x5ec2e8822b0552 0x155c2a4847b02ee) (w 0x15c32088c50cce 0x182c26b833b00a6 0x13ac1f284430896 0x117404780250392)) (q (w 0x198c6a484d9044e 0x18ac2ef40258d5e 0x11740478025061e 0x198c1f286af044e) (w 0x157a012cd4909b2 0x123c005405388de 0x5de2958310811f 0x111c238848f08b9))) (q (q (w 0x198c1f28611136a 0x35240e484eb09b2 0x294c04741f9804a 0x23e331844711f6) (w 0x16a113c84509e9 0x99447a822d028e 0xe7c4bc8a491c3a 0x2bdc35a87530eae)) (q (w 0x197c1e982f512d2 0x231c4a9881502c2 0x174410584d70cde 0xf720a3c65f0cc6) (w 0xbd432d87db0eba 0x188c33788c7102a 0x12542608491028e 0x182c21d82270926)))) (q (q (q (w 0xf942ef808f0bea 0x9425284eb0cbe 0x7e46a484d90392 0x8d409a8328811f) (w 0xe7c73988f510ee 0x25040ae86b51c16 0x231c40a82f512a6 0x51c35c86ac828f)) (q (w 0x82c11a8f4c828f 0x174447582f30eae 0x382c45e880d1a2a 0x57400b85c70d22) (w 0x1ab435a839f0d72 0x111c2fa860b028e 0x124c260848f0922 0x23c652846f08ba))) (q (q (w 0x13ac01281fd03f2 0x197c33184d909ae 0x966a483e50392 0x15246cc8ba30029) (w 0x20c65683e50a82 0x944d08d491062 0x23e2608ba28107 0x961f2802509e1)) (q (w 0x25320a3c54b0db1 0x136422e415d8cd6 0x1b640ae416189b6 0x11540428f5283f3) (w 0x12c024834483fb 0x15c1584049888a 0x8ae3358954844f 0xd8a024c2270091))))))) (q (q (q (q (q (q (w 0xaa61f284f50ab2 0xf943868d5104e5 0x323c1cf8b5684e7 0xbcc40a84bd0e92) (w 0x10fc21e88c705ce 0x290435c82730bea 0x156433386631296 0x220450f85250a9a)) (q (w 0xaa46a484f51442 0xba45a6427387ca 0x289441084d28553 0x5b437e875b06f2) (w 0x9cc42b805d0216 0x23d2158c025106a 0xbdc26a855b0f12 0x134c048821f1212))) (q (q (w 0x1740128835118e 0x3540d18df085cf 0x1be437489c11b76 0xbcc3ab87590eb6) (w 0x316c6f8430f897a 0x68625e81a50342 0x1bec0d386e901a9 0x20840d0816d108e)) (q (w 0x68617984bd061e 0x27040d3c9970d95 0x21d40848723025a 0x254c2fd843904d6) (w 0x156c1a9820b000e 0x255c48984e5134a 0x3b4179825f106a 0x5b463e81a6861f)))) (q (q (q (w 0x1d6c37c89c1154e 0xc3c1b68a250eae 0x22c03f891501da 0x139417381a1102a) (w 0x215c02e89571226 0xac4012883504e6 0x22e699894080ff 0x19cc190407f80fe)) (q (w 0x20c20d0c5d11aa2 0x10f40d0802f016e 0x257c33386631482 0xf944a78c771442) (w 0xf94452807f1296 0x1fe07f86ca805f 0x152c07d840d0989 0xf942a082e10886))) (q (q (w 0x68665280b7805e 0x69e3ad87b30e95 0x15a443b8ebd1365 0x235418e836d1386) (w 0x12cc73a42738606 0x25e44e08dc50b42 0x270c3a9875b0ac6 0xac611a82f3144a)) (q (w 0xc8c10588830f79 0x30ac03382b106da 0xbcc2fd8b9d046a 0x21142d342b1825e) (w 0x16e43058cd50b96 0x9cc47a82b112a6 0x3294292895707ca 0x20d40d0894b05e6))))) (q (q (q (q (w 0x290a0d0c08b004a 0x184438680d108f6 0xf9465281a1118e 0x354419040d1805e) (w 0x1a5c19041a188f6 0x63433281a18342 0x9ce1f2821f0e1a 0x195c16587190481)) (q (w 0x17ec57089bb04c6 0x1c9437587d501a6 0xbd437388470dfe 0x20543d987ad00da) (w 0x111425284c10b42 0x906489803b081a 0x130440a806d061d 0x9441a8273118e))) (q (q (w 0x296a036c0b71296 0xc3c54c806100ce 0x244440a80e505ca 0x126c25889530bf6) (w 0x1b422283f50816 0x1664120820501da 0x1c2c2ac894110ae 0xc642df86331a66)) (q (w 0x6841058229044a 0x20d448983e50392 0x3440178957004a 0x231c05b894b0a4a) (w 0x18623d862304e6 0x1b633283151455 0x12645ce8e0b11e9 0x9062fd83f5092e)))) (q (q (q (w 0x13042d083f31029 0x1c2c1208445094a 0x98e4a585fb0a4a 0x130428386b9188d) (w 0x1ecc3928117102a 0x17ec29284a50b42 0x122158c94b12a6 0x35ca024c33b075e)) (q (w 0x23d435c8049081a 0xac422283f5173a 0x34cc2fd894104c6 0x16e4105822512a6) (w 0x1842e585d30cba 0x20d41f281c900da 0x2dc068802f004a 0x2452024c273118e))) (q (q (w 0x23d2030c4db011e 0x20540308843183a 0x1ecc3a28725022e 0x128a036c5250b36) (w 0x257432180cb0482 0x1b42b0856910ee 0x1b62fa88811296 0x182c1f288810561)) (q (w 0x236a047c025106a 0x3fc176406d80da 0x381c22786f9006a 0x270c25587570ac6) (w 0xe042568a2f0c4a 0x146c42b82f30ef6 0x7244af808f00da 0xbc4ab891307ca)))))) (q (q (q (q (q (w 0x254c13988c70a4a 0x16ec11282290416 0x2dc4a58025106a 0x1243058d331282) (w 0x21ec03081fa80db 0x39cc75e86790066 0x1c2c4a5856910ee 0x38e439540338ab2)) (q (w 0x1ecc1b8837d0e4a 0xcc2cd82c91386 0x156442b835305e6 0x16ec699894100da) (w 0x7241058229044a 0x255c012883507ca 0x252c29280d1005e 0x17d413988c7016e))) (q (q (w 0xce024860b12a6 0xc0c0d08d6b0ba1 0x941a9803307ca 0x69a019c27301a2) (w 0x1afa024c6fd0dfe 0x2a9c0918e5d006a 0x1fc0b34035932e 0x2a9c63e8997006a)) (q (w 0xce0198ca4806b 0x252c652854b06c5 0xd8c01940618066 0xbb463e81ae80db) (w 0x23e2b6810680ff 0x2de2b384011461 0x102068c7cf00d9 0xba43d981078e62)))) (q (q (q (w 0x2fa437f838306ea 0x19c1078aa70e6e 0x255c48988c70bf6 0x1d3a08bc835021e) (w 0x25dc3d9859f094a 0x18401786f50dfe 0x6141ac83c08343 0x6c402085150e06)) (q (w 0x1c1c4e087550352 0xde4189873913fa 0x32f40b6801f0036 0x44ab89130342) (w 0x34442b8117021e 0x20d403680af12a6 0x6012803300c2 0xc4a024c0491305))) (q (q (w 0x1c144fe81a90046 0x7c00d8a128047 0x60401186f702da 0x2b6c1db8da703be) (w 0xde402488f51d7a 0x43c00c89571226 0x9441a8033015e 0x21dc2b185670ac2)) (q (w 0x18400086790ad2 0x1f3c42b400180da 0x6045806d0002 0x1b466685ab0e15) (w 0x2b6c02488f48037 0x1b742b488770cf2 0x255c48983f50932 0xaa4329408b8216))))) (q (q (q (q (w 0x2da405086350362 0x1cb43e088770dc2 0x35ec4cb8a23089e 0x1c144fe87d50f66) (w 0x205437b86fb0dfe 0x231c2fa884702ce 0x244c1f28079088a 0x4341802f12ae)) (q (w 0x215c40d808b0216 0x39e4292870b0ab2 0x6c4a080af12a6 0x20d4019806100da) (w 0x12943ec408b804a 0x156442b810b0116 0x1b401980610a4a 0x60a045c025106a))) (q (q (w 0x4cc72f80f30e02 0x25fc02487f10742 0x25dc3c389791cf2 0x1bf43ad82990dea) (w 0x1260b386f713fa 0x37644d5898b06a9 0xedc56d82db195a 0xf940e48ebd115a)) (q (w 0x4740458033004a 0x288a050c06d0cf2 0x28443b87ed06c2 0x39e434184e510ae) (w 0x25dc3c386ff0f66 0x12447a81670dea 0x1b40578953023a 0x184000801b1282)))) (q (q (q (w 0x9441a89570066 0x289467f40499226 0x265c1bc87810626 0x255c48982990092) (w 0x27f44a98e790002 0x1ecc37e875b0dee 0x1bd44bb87870dfe 0x2bc08e806102ce)) (q (w 0x9441a806d0066 0x7f2024c01b1282 0xf940e486111316 0x194c1bb862881e7) (w 0x1fc51282f30f86 0x5407988c70bf6 0x167c40a84a51e7e 0x1a0c4898ddd14fa))) (q (q (w 0x2504057895300c2 0x20d403680330036 0x1e9c37a8753004a 0xddc3bf407f8fa2) (w 0x57c01d86c702e6 0x15a443b80a111ea 0x404000875300fe 0x136426d83e51bb2)) (q (w 0x250408e808b195a 0x244c4ab80610036 0x20d4024810b10ae 0x17a203fc033004a) (w 0x3184311881506de 0x1dac47a85e70566 0x117c43b80150142 0x39d42b48b7f0d8e))))))))) (q (q (q (q (q (q (q (q (w 0x13fc27e86210806 0x1fc4bc89770f0e 0x197c08080010392 0x4740458cad09b2) (w 0x6c4a080af12a6 0x215c489895700c2 0x9441a80490216 0x21da03fc06d0066)) (q (w 0x13f447a85690142 0x215c4bc89771b3a 0x1fc31a86b5073e 0x9441a80330216) (w 0x197c030801b1282 0x4740458049195a 0x327c73988768093 0xf144b486490c5a))) (q (q (w 0x1243a987a70782 0x1fc31a86b5073e 0x4740458cad0cbe 0x1b401980610392) (w 0x2102024c01b1282 0x5b45128821025a 0x215c085837902ce 0xcc489842701a2)) (q (w 0x250401288350002 0x1fe37a87530036 0xc4c4cb8ca70421 0xbcc17789fd0f66) (w 0x59c55e86f70dfe 0x215a045c10b06f2 0x25dc3c3808b01a2 0x2bc4a98e7900fe)))) (q (q (q (w 0x400d894100da 0x20d44ab803300c2 0x63203fc913004a 0x35f419f835504de) (w 0xf946568dd90cce 0xcfa045c3b7004a 0x12644d1807906aa 0x1c2c2a185590926)) (q (w 0xedc6d381df0116 0x2bc017867915b6 0x23d4024806d0066 0x1fc0948877025e) (w 0x9441a801b1282 0x117c4b2844e8093 0xe5409488771516 0x254c24280011b0e))) (q (q (w 0x244c0368033015e 0x2504012883512ae 0x1242b080610036 0x2504024856109fa) (w 0x1554045407f8036 0x4bc43b88f51516 0x1fc3c3856d023a 0x124036803312ee)) (q (w 0x20d4030801b1282 0x404360407f804a 0x2a2c43b8f050caa 0xf1442b83771e7e) (w 0x31f41798577144a 0x29f440a89571226 0x144400a408b8ac2 0x13940ce8f3f0e52))))) (q (q (q (q (w 0x397402040a18d06 0x28442b810b02ce 0x22c4638079092e 0x401789571226) (w 0x1bd43a9806d0066 0x29f440a8ddd0b36 0x1e9c2cf84ab094a 0x2504012883500fe)) (q (w 0x18402485610036 0xae426b80f68003 0xbe11283208037 0x2322024c5571899) (w 0x21c445e866b1a72 0x13cc1ea848680c3 0x18c0b38bd300db 0x30240d9811d00d2))) (q (q (w 0x14ac2b086ff0ef2 0x1fa43f385250a6a 0x36443188c7303fe 0x22d4461819f096e) (w 0x19ac43888bd09ae 0x22fc030883f1172 0x37f445940798036 0x15ac2b0856507b6)) (q (w 0x32d4670885f18e6 0x1fa43f3875d1382 0x22f445a88c30cee 0x1e440f88b910e2) (w 0x18441f801b117e 0x16b200dc409033e 0x4d4355406185c2 0x6c4634079874e)))) (q (q (q (w 0x1fe33688c68037 0x186a045c4a90ca1 0x270453440a193c2 0x6c03f88ba81a3) (w 0x1adc13380608037 0x14fc3e440618af6 0x196304806480ff 0x1d4a079c5810231)) (q (w 0x8244e840f7943a 0x18b4186411794da 0x46635b8583139a 0x1e0c31a86b719ed) (w 0x824618412d873e 0x5c33c80e914da 0x1f7a074c6b70166 0x462096c677025a))) (q (q (w 0xdb408e80f903d2 0x4b41e08d8b19f6 0x171c1fd87f10a8a 0x1d743a2897701d2) (w 0x180c33b87e90fbe 0x29fc4fb40e9802e 0x152c35b8cf10c56 0x13d43f588a681f3)) (q (w 0x3e201bc64d006e 0x167a07cc0091156 0x1e9c253874b0ac6 0x1ea08cc4b70ea6) (w 0x13dc07c407b83ce 0x197c6e5895281f3 0xfc400d84f31542 0xacc05181bb03a6)))))) (q (q (q (q (q (w 0x13dc00488ab0ab2 0x50c47a8ed5023a 0x114c266823e825b 0x37e40cc84f308ae) (w 0x79c0ed4133851e 0xb541678b6c8303 0x29c6ec80e10ea2 0x15842828a8b07da)) (q (w 0x2421381330302 0x21c27b813b023a 0x79c07c894b1daa 0x2430c80c3025a) (w 0x50c47a811d09ee 0x186400440a781f2 0x13d2099c0f909ee 0x4ee76a80a50de2))) (q (q (w 0x22ac5b389a71ded 0x6041f880388303 0x124424984f70012 0x79c0628af101c2) (w 0x13c50840e1810e 0x2c2668af1039e 0x2e0f384f307da 0x9c413685ef0849)) (q (w 0x3a92027cb670302 0xcbc73b87d5059a 0x25e44bb875905de 0x4641ed8e5f0baa) (w 0x269c3558635084a 0x3d446782af072e 0x22ac02780eb08e2 0x13dc00483ed0072)))) (q (q (q (w 0x244c22f872d0e32 0xd4442b881b12ae 0x158439f404f9296 0x197c3318161009e) (w 0x4ec070841f0016 0x4b40538133096e 0x79c04380f91296 0x3b5408e8009084e)) (q (w 0x50c47a84f70282 0x3cac499869c8017 0x273c493404f8cf2 0x381400d40a78292) (w 0x514005894081c3 0x2437189268017 0x3d645581450016 0x6a07cc66d1051))) (q (q (w 0x19b4474411992da 0x176478786fa825b 0x1cc5518b0102da 0x10aa099c2f30bf6) (w 0x16445ff413b8976 0x25020a0cab70d6a 0x79c52741818602 0x636140801a8307)) (q (w 0xc720ccc21f0035 0xc1c18f419f8cce 0x69e0a5890e8343 0x4fe09f81491229) (w 0x347c2808d3f188d 0x1340cf850a8353 0x35020d7c14902f6 0x249c40a809513ce))))) (q (q (q (q (w 0x167425284b7097a 0x21dc65f875b1382 0x81c2b0858f0c96 0x23d4002800d02c6) (w 0x6bc4e582f30692 0x3a1443b40959282 0x184c39986351312 0x279c35c82350e36)) (q (w 0x34fc4a9866307ea 0x142428681a9014e 0x81c17980950a02 0x524002800d02c6) (w 0xd2447a89cb069a 0x2562ca8941035e 0x135c687864b0a11 0x82c03885728353))) (q (q (w 0x7cc1908601102a 0x37ec33383f512a6 0x16a45a28c4b014e 0x140b182070af6) (w 0x6bc1a489cb0292 0x27c43998876814f 0x146258da112a6 0x18ac32541bb8292)) (q (w 0x215c33c869f0376 0x149429785310172 0x24d4053894b012a 0xd244e588f50352) (w 0x5240b18207035e 0x3b545cf40959282 0x198418e40a7922a 0x24b42b4886a8353)))) (q (q (q (w 0x206040801a8377 0x6a0e7c23514ed 0x150c00841d384fa 0x271c41840118aaa) (w 0x52c1a488d283b7 0x17e4301895283fb 0x81e335815883ff 0x3d6a104c0071289)) (q (w 0x159435a89e30c6a 0x27043ea859b0ac2 0x1f9c3f284ab0966 0x1b42107c6770e7a) (w 0x52108c8eb002e 0x23d210fc5850b16 0x7b4671423f8cda 0x98e2ac85468483))) (q (q (w 0x17b2136c1451071 0x58c057426f821a 0x6562bd8194815f 0x332138c1ed1945) (w 0x7ac07940cd8b16 0x8c62fd823081e7 0x812139c6b7130d 0x78c36f42058392)) (q (w 0xa062b383f684fb 0x8a009c0130f41 0x16240c54023822a 0xa3e25e87ae8317) (w 0xe620dcc1e30371 0x18941e742a983c6 0xac617d801a855f 0x6a10cc2190035))))))) (q (q (q (q (q (q (w 0x183400d4217842e 0xb26308801a8573 0x6a165c60f0035 0x24c00d42e785f2) (w 0x25e04b801a8127 0x6a04cc0990035 0x22400d408d811a 0x1f603e801a8113)) (q (w 0x6a042c0850035 0xd2c00d421d843a 0xbb61a3801a85d3 0x6a121c2430035) (w 0x91c00d4245848a 0x936126801a848f 0x6a125c24b0035 0x88400d421b8436))) (q (q (w 0x246048801a8443 0x6a13ac2750035 0xd3400d42498492 0x9e613c801a85eb) (w 0x6a13bc2770035 0x9ec00d427f84fe 0x96612f82588037 0x96a12bc25f04ad)) (q (w 0x97c04e425b84be 0x9ee12f8612813b 0x2e0a12fc25f069d 0x163c60442f98a52) (w 0xc060cc85ce85f7 0x3aa187c099088d 0xc4605282b10112 0x2012124c2491061)))) (q (q (q (w 0x3b3a18ac3b90c7e 0x72c73981d1071e 0x140c3b5895c8397 0x19d449a42238446) (w 0xd9c25b8f36862f 0xfb4279432f9296 0x1144607893509ae 0x205452e8b0a8677)) (q (w 0x2fc12d4347924e 0x292468685a48697 0xfc03983fb0f22 0x188c09d434d9466) (w 0xd1c6ac8820869f 0x18dc0454347902a 0x20d405783628117 0xd4e00b891a815f))) (q (q (w 0x31121aac53d0029 0xd862fc807305e6 0xdd62ab83eb09e9 0x135c688825109dd) (w 0x310c476438382ba 0x342c6fe811d05e6 0x25140ae82510b16 0x33844f4886f0706)) (q (w 0x2e82128c94b09ae 0x8845674383941a 0xc8a1cac2b90b72 0x66418f4399843a) (w 0x74a1e7c2f5060e 0x9fa1e8c18d183e 0xc61a183410062 0xc241a182430529))))) (q (q (q (q (w 0x92213fc83d075e 0x9264d989b10616 0x61c0c48f151061 0x24320c3c1d903ba) (w 0x13dc0fc43418332 0x68441841f99296 0x9d6040808d04ea 0xac4054807d18a5)) (q (w 0x78c72a83371062 0xc601881d2866f 0x9e619e82d104f1 0x20c2168cd0d1309) (w 0x137c4d784eb19d6 0xebe03f89f68687 0x15ec0e483dd902e 0x219c169834287e7))) (q (q (w 0x15ec3e5807f0942 0x1860e480610a9e 0xb4e2bd85a91519 0xd0e2778d0f06a9) (w 0xaea1a5c0c30695 0xd5610d80a90562 0x86e316821b0b99 0x2041fbc08d1061)) (q (w 0x100e10b888c8803 0x2b5a10ec21d063d 0x1f5a204c58f076e 0x1eea205ca290d8e) (w 0xa34491440d87ea 0xbb41c88402883f 0x90c467831c8807 0xc0c201847f067a)))) (q (q (q (w 0x10e6337842b85da 0x10ee0e486b9025a 0x46221ec1f91271 0x55c141443f91a2) (w 0x10fa141c58f076e 0x113a21fc2ed0392 0x11164f681c7838e 0x4b4337843f1675)) (q (w 0xa6c30f412d8876 0x10ee0cc82768537 0x278c29a85330e8d 0x24c21d822d1a86) (w 0xbac17b85131016 0x31cc2d082e505de 0x238c65f867b0b5e 0x1d143ae82f5064a))) (q (q (w 0x107c3f389c10fd2 0x175c33b87e50faa 0x5d221dc91b096e 0x202c223c09303ce) (w 0xbd449b86791b82 0x1f943ea87e71382 0x2bd2225c5d70cee 0x1aa43ce81e10916)) (q (w 0x31cc2d0887d0a26 0x19dc3f389c10ef2 0x514225886b096e 0xbd419288e309ee) (w 0x19dc3f287d5083e 0x10ec435891b0bae 0x10ee096866f0cda 0x158c15283a11c89)))))) (q (q (q (q (q (w 0x353c77a84691756 0x1a6417b8c6f0276 0x12dc21d892b0042 0x1f54336891b125e) (w 0x1d744bb87791382 0x1fa43ef87e70fca 0xc9447185d70cee 0x863628163025a)) (q (w 0x11ac4f1848b0bb5 0x1ad431a8651053a 0x238c1cf83a1074a 0x10ee2898561064a) (w 0xfd404587bb0f39 0x47434f850d0c46 0x10ec30d832d06da 0x283419288e309ee))) (q (q (w 0x1f543f387790fbe 0x158429284b70fca 0x1d1462e8c730a26 0x112e33c86770fd2) (w 0x24dc22583bd1255 0x1f7c4bb87e90e8a 0x1d9c0b9444b8cee 0x122c04582af0d0a)) (q (w 0x14cc05d879d0516 0x31cc2898c5d0896 0x246c414892f0c62 0x1de43ea841f0cda) (w 0x1f9c3f2875d0e8a 0x238c2eb86770fd2 0x1b14010812d064a 0x4b617483408043)))) (q (q (q (w 0xabe10083b10029 0x185c24c81990d01 0x2e435b835f0f96 0x1eac14943b18af6) (w 0x115e33383208897 0x5fa22ec2f50191 0xbd40f78dfb07ee 0x1d742258b3a87ef)) (q (w 0x842eb86770fd2 0xec41fb83348897 0x116a06cc57b01b2 0xffc329813105d6) (w 0x154c31188e9171e 0x1a6c21f839f0c6a 0x19e414987cb13a2 0x23f449889370d6e))) (q (q (w 0x1bfc50687d50cd6 0x1f7c3f2875d0e8a 0x36441486770fd2 0x84337844b06da) (w 0x19b4497891b0bae 0x3a421f88e881b3 0x19bc59d892b0d6e 0x84336891b01b2)) (q (w 0x19fc26e82d68043 0x14cc342877081b3 0x12ac63240e98a52 0x18635b806085af) (w 0x41a19ac62d06a9 0x24c443581bb0746 0x23a083c92d11fa 0x1bfc64f8a2308c6))))) (q (q (q (q (w 0x27043ef89770fd2 0xb3c46743558fce 0x6640c6832303a6 0xb3e17a80990592) (w 0x521d8c5850029 0xcd43c7895d0ed6 0xcd633c83931e7e 0x1ac462383d71ce5)) (q (w 0x20c21ebc1e30392 0x197c4ce850902aa 0xb2446e83d70cba 0x56a1ebc0970b1e) (w 0x72401080610856 0xfde332832080c3 0x182225c6230b9a 0x90c44c40618cde))) (q (q (w 0xb240cc811904f2 0x238208cc2ed0606 0x9141e842798cf2 0x26417a896f03a6) (w 0x370419a880a88df 0x1f9c4e088930cf2 0xcd633b87e50faa 0x32146f886851041)) (q (w 0x24dc35c83d71016 0x1f5462e886b066a 0x1f943ae87451382 0x20a433b87e90fce) (w 0x84164819908de 0x24bc2fb88930cde 0xcd633688e9125a 0x19bc19a842b1675)))) (q (q (q (w 0x143a19ac66d1126 0xf5e208815508ae 0x4844be88870355 0x26f422d85c515c2) (w 0x14ac2cd851718c2 0x27044cb848907b6 0x1d1437f8709141a 0x1fa43ef87e70eba)) (q (w 0x224c16788290cee 0x23a42fb88fd1262 0x224c33780210856 0x24b419a884b125e) (w 0x2cea0d5cb3b0cda 0x11ba030c1ab00c2 0x841648199025a 0x6ae33688930cde))) (q (q (w 0xfd42ec82550035 0x1746e28cb3045a 0x260c00e816b0006 0x1bfc3a2812f1c7a) (w 0x1f543ef89770fd2 0xb242fb86770fca 0x46447442558332 0x67447e889304aa)) (q (w 0x19bc01081ab1052 0x19b449780611256 0x24dc4c484e08233 0xdb41c088d70636) (w 0xf4417282451756 0x664096818d03a6 0x24bc2fb88930592 0x19bc17a80210132)))))))) (q (q (q (q (q (q (w 0x8633681191096 0x20c2096c6b7087d 0xcf402a814d11aa 0xc0c17683b71366) (w 0x1edc43583db11d2 0x24c44cb8355016e 0x1fa43ae884b11fa 0x19dc3f389c10fbe)) (q (w 0xe9419640b78bee 0x5360978e3d0b8a 0x534474812d1675 0x1bfc4bb80b7125a) (w 0x1fa43ef875d0e8a 0x212c01088290cee 0x24c433785f70232 0x184495892f11fa))) (q (q (w 0x1641e840218cda 0x3774047405983a6 0x24b4498886b0376 0xaec23884cc80c3) (w 0xac405480eb1112 0x2de35b83f2811f 0xb2c18783e903b5 0x3ae290824d081e)) (q (w 0x295c41882210479 0x86c00a829509ba 0x9342dc82cb14a6 0xc8a08cc521048e) (w 0x6642e6812d8d26 0x18fc70b41ab8b72 0x16e466a81188377 0xec445b41198596)))) (q (q (q (w 0x6640d5826114aa 0xc6a0d5c5b90572 0x11fc19e41db860a 0xc0c176824b0806) (w 0x15ec35b83ae847b 0x15ec35b83dc84ab 0x15ac29981c68577 0x1cf45d583a30a26)) (q (w 0x12dc301861b18e6 0x12ac2b3859e838f 0xb3e3db899707b6 0x216c02680570061) (w 0x92c2dc82b9161e 0x19bc00380208063 0x19bc17a81aa861f 0x6ae59d830f0042))) (q (q (w 0x123431d87651845 0xbac31186510637 0xc5446789dd06ce 0x27043ea8c5d10d6) (w 0x1f9429285610e8a 0x18c463987e90fce 0x72425b86031b22 0x23a427b80210baa)) (q (w 0x24b40d58829061e 0x6ae33786790cda 0x7240d581191235 0x46659d866d0042) (w 0x1f7c65f864f193d 0x23a450e87530f4e 0x19b4010866f047a 0xcd617a867c8357))))) (q (q (q (q (w 0x202c19a83bd1051 0x25dc4e087d51b82 0x1f7c3f387e50e8a 0x246c3018d910fd2) (w 0xa5219ac92b125a 0x1a346e586930326 0x262400a8e730b12 0x6645298cd50b9a)) (q (w 0x72419a82cb0b72 0x19bc11e88e90cf2 0x24ac0d5886b0042 0x2cec336892d0232) (w 0x1cac5be85c48233 0x72415d8b3a8327 0x21aa0d5c0210232 0x45c5e6836d1a2e))) (q (q (w 0x840e48a6d00fe 0x24ac18788e90232 0x3542010c66d0356 0x8459d411788ee) (w 0x19611b80648043 0x7747ac834b00a1 0x1460ab84090402 0x46628683f50705)) (q (w 0x96a028c3b700a1 0x89c35a834505b6 0x1adc30b835e8357 0x356c73186528403) (w 0x3132113c6350f7e 0x3cfc00a41ed83da 0x8f63158cec846f 0xd240a589ef067d)))) (q (q (q (w 0x89c35a42cb8606 0xf14574839f0af2 0x164c3a3422785e6 0x18d432982a5061f) (w 0xf141cf83570d6a 0xcd61798605144a 0x224416b8b930969 0x20c44f38d22867b)) (q (w 0xd5c1d4820e8697 0x1fa43ae83c5073e 0x2d94190420f8cee 0xe8e68e883086bf) (w 0x9e2017c38f005d 0xfd415f42798d6e 0xe3e33383a2857f 0xcd21d7caf30029))) (q (q (w 0x19e40ce8f3f043e 0x83c0d28db68763 0x1fa43ae83c51452 0x82c1eb41a58cee) (w 0xaf4162825b04ca 0x21ac6138285103a 0x212c5538ae9034a 0x24bc25b891b0762)) (q (w 0xd5c003880b13ba 0xf144148dc106da 0x19bc18182cb01ce 0x1c9450689c10faa) (w 0x1f9c3f2875d0dfe 0x24c433b87e90fbe 0x24b4474860511fa 0x24dc33c802105e6)))))) (q (q (q (q (q (w 0x2eca107c66b0cda 0x127412a42cb8a66 0x22a414942558f96 0x19dc3f4875d1676) (w 0x83e010820f0c0a 0x356c15284b305c5 0xe9435a86350ca6 0xf14613839f0742)) (q (w 0x1f943ae87d5197e 0x19e45d586770fd2 0x24b41078605126e 0xa96010866d05e6) (w 0xb8e3568661005d 0x95a152c66b0549 0x182c2dc84130c7e 0x95e1f18bd50a42))) (q (q (w 0x233c11a87b91399 0xbcc31a82df125e 0x1adc3e582930576 0x19b430281c9126e) (w 0x19bc1528021041e 0xea4083420f8cd6 0xf14435884b06fa 0x24ac45788f301ce)) (q (w 0x27043f4875d05e6 0x83c33786770fce 0x41e010866d0c0a 0x1a6472d84691c0d) (w 0x1b5c36084b71906 0x1ef47118dc5003e 0x1d1417982351c7a 0x1f7c4bb87e90e4a)))) (q (q (q (w 0x1f943ea87e70ef2 0x90200fc6050cee 0x4c0dc883103a2 0x1494131832b0b22) (w 0x72425b883306b6 0x32fc3fc886b1016 0xb3c425839305e6 0x41c47487e90eba)) (q (w 0x27043f287d51b82 0x19e430286770fce 0x24ac496866f126e 0x8449888fd041e) (w 0x98c1d741b98cda 0x24bc0dc891b0aba 0x212c1c98339003e 0x32fc167886b0ff2))) (q (q (w 0x3704405810711d2 0x23f449889370cf2 0xbcc0b1892d1256 0x1f9c4e087e90eba) (w 0x19bc33b87e50faa 0x843368605041e 0xd5c187401f8cd6 0x25743b58236820f)) (q (w 0x78c0c58107052e 0x25dc0e485d500c2 0xf141cf87df141a 0x212c6e0880b0eba) (w 0x24ac49888fd006a 0x12dc48d87e90dfe 0x19bc5d5836d13ba 0x1f9c4e089370cf2))))) (q (q (w 0x83c33b87e50faa 0xbcc00f88290c0a 0xd6336892d0042 0x19bc01a8007125d) (w 0x12cc20340618cda 0x277465980350956 0x2ee400e836d0006 0x2eac16781671572)) (q (w 0x1d7447e893105e6 0x1f9c4e087e90dfe 0x19e433787e50faa 0x23a40978787126e) (w 0x19dc3ef897700c2 0x84302801f1052 0x19b4107892b125a 0x6b)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14295834744),(1,207993875794555023565875363844),(3,15503646772),(4,139102583947384),(5,76470424844374500784930889),(7,69823804902882792161992756),(8,1139532216055480455),(9,67101286662874168533590068),(10,14631420108),(11,139102516093015),(13,8560081975006121230376),(14,153933305790469),(15,123159530643577),(16,14228070440),(17,15384854802590412783621),(18,14295834777),(21,1382790498151249048521751127997607798269591556),(22,3936223102121072162151465431521208025517309977),(23,97868145991732),(24,8523359642337582440488),(25,117111478222900),(26,123159530406009),(27,8117526759769019457588),(31,99135717629532080812924953),(32,123323420585954960468361245),(35,8356615219942122087955563033051142),(36,7859236316688711655569),(39,77380587543786437540544565),(40,69521425950584440523841577),(41,9298167940976811319452),(44,574473698805677192465142054952),(50,89464975227459293654884359),(54,812155164550547053441431756873),(58,6490633543660572011995913402097710),(59,1062973771168653364),(60,391843407708020765),(61,554657590384801166672232849543),(62,79723788034088),(63,139103322218702),(64,84121834545192),(65,123709353959577),(66,110510113611816),(68,79723788017704),(69,13577290084191503507529),(70,84121834528808),(71,37222440829416121639645421650490490920),(72,110510113595432),(73,84122371432488),(74,6936664896682867736628),(75,110510650499112),(76,110511187370024),(77,103366442139700),(78,900803498022608937),(79,93702598165046503502168070),(80,1441218408191868973),(83,4503165397588498816952375146741880),(87,1040415084860071989),(89,16979255381),(91,139103724904663),(92,138548733771828),(93,13909308950172276285465),(96,4422080338314117699579800034803847),(100,963871485595402292),(102,127008023109833),(103,1067469123385524276),(104,235851754471497),(107,968384433152589977),(108,1013430327111311517),(109,1139537709519003701),(110,139100167708724),(112,8560329705974397984808),(115,8120664105),(116,500916415404681201276350636928748671680556),(117,1040449724912705576),(121,9445746396615620681873),(122,76470424862389999208898680),(123,176477455179807),(124,116558434082840),(125,1013431426489106552),(129,3800421132487614603289),(134,712789),(139,138554371514557),(140,1022605575765488267806602879017),(141,436896997510144031),(150,9482765994896911532084),(152,1002816059322052934992117514246),(153,3800466168482948653076),(156,212945636025492529259076435972),(157,1657384043480162321),(159,968358042658701432),(160,75566645339975892361011286),(163,9335047914476721348704),(166,465559453355915470247164900542973988806681),(167,122060220391571),(168,118209782145156),(172,138546787024920),(173,76473044606327328842629272),(174,138553498476640),(176,117112150016204),(180,10330505474288394600455),(185,1819630178432155703),(187,2150175606465101724096830399414301),(190,8214675502402940111637174663929862),(192,14363033686),(193,67103020796429785594249361),(195,4503165401215386987793049950797956),(198,8560118009300698333224),(199,118210050646163),(201,3568500365629460880526439213829927637583183876),(202,123710025072726),(203,995397782834741403),(204,11073388584),(205,328795760898547732),(207,116011094704180),(208,101166076813364),(210,22837312422676874705612908914253536499617495195652),(211,968374536943902772),(212,138001327259700),(213,5071171920433714529451068477325353),(215,7932946729590391365684),(217,7647018130941633363885791708913672),(219,1139528917520515229),(221,1044962122311000199),(223,130870057134768111030018056),(226,10330604557878645956628),(227,309521583738535044184199888927),(228,163),(229,57732185347837087536160820),(230,7181353014),(231,2109625638609076444636702149255176),(233,8560118003803140194344),(234,16913375373),(237,846779546632224820),(246,8117490733720444018833),(248,8302034749398522765457),(250,124258908332084),(251,138551887863880),(252,15033172055),(254,7932924204995788873780),(255,15435898953),(256,1139537164663185568),(257,9335070434673411792948),(258,8560307180824805031988),(259,138546585698328),(260,1008906928690823220),(263,14430142585),(264,1139528365683712054),(265,1315079681179164676),(266,1315079681447600132),(267,95118829191208),(268,95118829854760),(269,1139538264241578024),(270,828760196896948264),(271,14967038156),(272,11074052136),(273,512562792903111433488352452660),(274,11611185204),(275,61150978796216418289059506280831721501),(276,11074052148),(277,138553901129830),(280,196819493969961),(285,463910897484767239),(286,139103322210509),(287,12214509622),(289,100617059360808),(290,96218475716648),(291,127005338427432),(292,6789226065278165614632),(293,127005875298344),(294,127004801294376),(296,8265109736050020581417),(297,175930249388061),(298,1139534415212593302),(299,8523364148687129722921),(300,1035927981531652137),(301,1035923583015108649),(302,1035932929870848134),(303,101717039816745),(304,1044962122311327951),(307,16980386011),(310,968389381894430873),(311,68177841971287),(312,6789108968389319204997),(313,1139534411655798836),(314,8597011484801921089576),(315,6789194543930004275240),(316,139103321694260),(317,128108541313065),(318,8117414156583860052102),(319,6789226072425796649000),(320,3837359664329499680776),(321,140751918260383),(322,32038858770779428822024222),(325,1657381843852976176),(326,1657383493724545097),(327,53332622671889),(328,139103321907359),(329,139103322169534),(330,102266259734690),(332,1441321209106374676),(333,1657381842846195757),(334,1657385142991847469),(336,8117414155484079988869),(337,3657466509564528247290731527540701578840817730),(339,126034501461787381667758092),(340,66497340275412816878510132),(343,64987289931640292439728278),(344,97318390079528),(345,76472675441733133778788497),(346,8301967182756440096913),(348,15638257704),(351,123709488250951),(353,3578997139463481761797),(355,122060220833990),(356,15638011944),(357,193522435891277),(358,13577299087540454031401),(359,871606505633623524486425272349),(360,983027758150590121552694681609),(361,8486515702034146640072),(363,193520556695583),(364,828762947891413044),(366,8191345248066774179987),(368,123709689569481),(369,9445804944508006408244),(371,97318524297256),(372,101717107744808),(374,101717106917416),(378,101715093651496),(380,1585335794821455903),(381,968391031161872534),(382,123323420671528301392224322),(383,123159329702032),(384,1044959371517657128),(385,12282388532),(386,12550823988),(387,12013690932),(390,9445732859425305387158),(392,7674624745369370665000),(394,1040454674124497055),(395,14228062261),(396,103916265316404),(397,33551455057990094009253918),(398,103366442500148),(399,101167016476724),(400,103366039732276),(401,103366442385460),(404,279253416688271382),(407,7464553199511656430986061039607849),(408,31435023117832309941911560),(409,3579060207451390656543),(410,4103824454053256425402658156069809619393126428),(411,36890397489412015019796282836197081128),(412,139101979771037),(413,76472491113901234607554644),(414,7140101458947501073163603706896409),(416,101167351103528),(417,123709354033358),(419,60451604183513821673390105),(420,101717107744820),(421,549710364954050951927578116228),(422,69952732903821922914033695318264324121),(423,1657454961980153873),(424,436896997912944662),(425,9334953287748799856712),(426,113945169672346519912833049),(430,3837386685925652897799),(431,66497856856305024539598900),(432,3800358076045517463577),(433,16912416821),(434,7859051652060552429701),(435,139104060407996),(436,3837251567489458028561),(437,3800466180030908203081),(439,1819512527668027438),(442,14295867549),(445,1135034664614502596),(449,15237479035874883067945),(450,1711436584051908637),(451,31133049917342388060495894),(452,102815344336948),(453,139100906020916),(454,1139514621251829917),(455,999917326789918852),(456,139100905906228),(457,139100905775156),(458,127007888285736),(459,851282595698409525),(460,846777893941313576),(462,8523413684433733386406),(465,999917328870293636),(469,1819630178432114717),(470,860288145685758111),(477,105015575683230),(479,68723436609558),(484,548888),(485,1126021964915531887),(486,99135754459968181027012613),(487,84122504953896),(488,574473698252265853157117050920),(489,950348591616016516),(491,549710364621951012905161908276),(493,792313664997628419433094897693),(495,1459212463857246212),(499,14430150861),(503,111233277801780906744422417),(507,124807187562548),(510,12617996332615961337863),(511,108202919607636518232317959),(512,84122438541352),(514,886463599641382996313480216648),(515,262474119257666047147497807878),(517,435579043268515652152937797741997107232772),(518,12101960385860158988361),(522,8523364151436311257238),(523,8191322758109539254407),(524,138548666638360),(526,1035945575865450695),(527,1657434621216620641),(528,126458535796936),(529,1035945575462789254),(530,131407076245678),(532,31435023117833409453522952),(535,563003285842878534),(538,446499651663900788226638423720145010892808),(540,1139511321911304232),(541,500955132131297668840517741263241758629943),(542,15034138720),(543,1153060605109108776),(544,70125556787483128968265780),(546,6490680590218210865775342848000031),(547,6789117975588573945896),(549,1044938478649712692),(551,15053020595190753755202),(554,932334193106534532),(555,116011094540340),(556,1139498674708807752),(557,14906410421715883900957),(558,963854438668599336),(560,812186592599899355134134648836),(562,3209981193195327004680),(569,36573843357963167568568345),(572,1135033558257049705),(574,6899911046515666501794),(575,12819292332),(591,7933059321782179250228),(595,1585320400987480137),(598,563003285104361501),(607,1445685719506083865),(609,12618644919139875610694),(611,1585335794821365789),(612,15975889274215164805145),(613,123709488275657),(616,1008928926104912016),(617,905298849701363728),(625,4612014803742120681494),(627,1126021966526398639),(628,31133049917337438513209366),(637,716156463458951301),(641,138001058660404),(653,121510330744989),(655,1396149423549374486),(657,905311496300576914),(668,563009332753801245),(672,123709756711113),(680,8302034745000006516893),(685,103365100068916),(695,11990775497364351410180),(698,140752388317374),(700,1751958533391704108),(702,1013428127148531847),(703,29319661219451688064376857),(707,8228216247906159075487),(715,127008023060519),(721,1842040974185308206),(725,118211795869897),(727,1585320400450560031),(729,9335065932173631832223),(730,1040454674124759230),(738,53174799168548895017744276937077080070),(739,1139537163924217958),(747,126457259958377),(750,1013427028106666141),(753,2150116177182228783602249391816713),(754,1044956074124804260),(755,76473782525628771802038429),(757,3579082721600297181206),(761,9445746396066267529375),(778,126457260597391),(781,66527433310268),(782,7859029134062751211572),(791,8080633274370245255325),(792,66526963793993),(793,138554371571884),(797,1648378493358686254),(802,436899746289270844),(805,122609976574072),(810,1783483730783207455),(830,101165741318289),(835,6490633536406168386434417777876998),(836,138552828133500),(837,120410818732189),(844,12101528030949210136644),(849,122060220711091),(851,140752925188311),(862,633897238727428059815362887732),(864,1787965337157812228),(865,8191196629828961018006),(867,1823994134176776196),(868,479138177808791629520348145696749822427164),(870,31435871731111196889497625),(871,3578997151558109806600),(873,1445714860993806384),(874,3579091736498750930966),(877,1153060607929049247),(882,3318031),(884,3481873),(886,262470492258846274375257702404),(887,1747425245675167748),(888,108313439338637),(889,812186592599899358982828531782),(894,3514649),(895,3547417),(896,3318043),(898,3416349),(900,3547421),(901,1139532216055480440),(903,3252517),(905,3350821),(906,120960574341252),(907,3252519),(909,272377942061635888737635606566),(910,1589827299619561545),(912,3481897),(914,3547433),(915,14499618272979467206722),(916,2515281262251981731506388558430236),(917,1783483730447679532),(918,14942340130748496445506),(919,1819512527466643500),(921,56628540153887),(922,3252549),(925,3547445),(926,544992736026787920),(930,3547447),(931,307041168527758110209454997532),(932,53332488470545),(933,7140200494150643926110192521371677),(934,435607954788769882470789233889333920022534),(936,3800466180030908145686),(942,3547457),(943,8523395679382683246727),(944,58491711198742370810111272034475646996),(945,139103322153166),(947,3318085),(948,532377689335602946719101558809),(949,137452846440607),(950,3318087),(951,3318111),(954,1481744757793030224),(955,3481929),(956,3514697),(958,5571380628855558709256),(960,14610298737421724516418),(962,6490633536406168440485859173646340),(963,1540284404982276118),(965,11807303344999421419545),(966,100615582580788),(967,1139531116677685405),(969,33249297426092078395867158),(971,436900845800882217),(973,563003284634714141),(974,262472003637517751443241058334),(978,4464440867097980248089),(984,123709353918621),(986,15237474523479364001817),(989,12101532537847171063878),(990,1333122118241820708),(992,37480722203628425615786028),(994,123709488275606),(999,139102516748445),(1002,3481969),(1003,1819630178432172085),(1004,3579082725447514112020),(1006,486428896494166033),(1008,118211594543127),(1009,119860593524856),(1015,435607954788769882470789233889333920063494),(1018,1441220604396380189),(1021,968389374981496855),(1022,66498447156627229344243832),(1023,29319845718417623491092505),(1024,69521167687169556727668870),(1025,1035942826683719814),(1026,130856917909694),(1027,11437882132491646984217),(1032,1261038134314082312),(1033,76168451630362227028426782),(1036,1029998151913128534421014781974),(1038,968374537145335967),(1040,21475328017),(1042,1153060607123661005),(1048,9798992004),(1053,1585320401322975249),(1058,139103053717710),(1059,3579082704007037354001),(1064,140754266349631),(1065,8301967165713808564359),(1066,1153058958997176519),(1070,990911779084845262),(1072,16912416853),(1074,990911779219087566),(1075,1153060607257886927),(1081,14228062295),(1082,31433842382078812268707848),(1086,1585335794821341257),(1087,7637807818416556523665),(1092,7637744768020833730696),(1093,120410952949910),(1094,846777897297674292),(1095,3800466176181677580310),(1098,138003474981060),(1100,851275997957562420),(1101,1261048030455603207),(1102,7647018130941633363885791709044761),(1103,1040455223410835663),(1104,1153045214430617760),(1105,70125593703468927250251848),(1106,14295793811),(1110,626473225859519980254772060317),(1112,89464975092337560468619289),(1115,77380587507737848775475252),(1120,9445872477611964604468),(1125,8301994201055870820505),(1126,101167016550452),(1127,1139514621251829812),(1130,101167016222772),(1132,124806919127092),(1134,968361341596360756),(1135,1139542110049198132),(1137,1491011),(1151,6004316231097827095129925926305796),(1153,9335052418626105188514),(1155,900819991636017215),(1157,13577299091390087168077),(1158,101167352021044),(1162,80273342496888),(1164,711634715513397271),(1170,262474118076966323544475885574),(1183,10920940892388331790341),(1188,9445872498502819627060),(1191,15101239501),(1192,421967083977700032731452289480930111832068),(1196,62870046294216368882516103),(1198,6420241645857945133108),(1200,175925887426591),(1201,1540287703718486089),(1203,31434764840873640169971720),(1204,76473782525628768177332277),(1205,6936818032816711508108),(1207,6789185535631103860788),(1208,999917329072046103),(1209,1139511871801630772),(1210,1139527816062410804),(1211,3383639),(1212,3383607),(1213,1265545583842869270),(1214,544992731194359816),(1215,279253415144636436),(1216,3416445),(1218,14647043593583743614985),(1220,1139538264241578036),(1222,544975689837912084),(1223,14430150789),(1224,16846127317),(1225,1139511871331786804),(1226,1315075283132653581),(1227,193520556679197),(1228,118211594150041),(1230,1044959371853865012),(1235,130856783405215),(1236,9445872500151751557277),(1238,119861063303365),(1240,828762947891486870),(1241,828762948696793238),(1243,116010826104884),(1248,3514721),(1256,139103322210492),(1261,122060220457095),(1262,7464798320405253933122178593194032),(1267,7933005284632488460420),(1268,14765711573),(1269,120960709206149),(1273,139102516822173),(1274,53332622688273),(1275,1153060607727730850),(1276,1044947826982305928),(1278,3416373),(1280,59847953106111429574983815),(1281,206716306792489),(1285,140754468700333),(1286,3383655),(1287,9224444011771643551799),(1290,139103322153148),(1291,1153045213624918169),(1294,227054990057503),(1298,21475328041),(1299,127558516768877),(1301,1044959372659728548),(1302,14647012049144898576388),(1305,3449161),(1306,2892105),(1307,31435650392705809278091272),(1308,31435650401713008532832264),(1309,140754468847838),(1311,2150190453584585897409895756611588),(1316,3449129),(1322,1139538264241840292),(1326,900799098364567561),(1327,2810167),(1332,193520556802121),(1334,139103724904655),(1338,31435023117833409453539336),(1340,3579082721599223398408),(1341,153941761531912),(1343,123710025072760),(1349,122609238007928),(1355,202866405638224),(1356,3984965147614998298672),(1357,9335052420825128099997),(1361,3578997151558109700116),(1363,1261030437598470149),(1365,3579082725447514095624),(1366,1139538264241578148),(1372,1261038134985170951),(1373,2629913),(1374,270242367599198228),(1375,279249566853939220),(1376,127007888842916),(1377,123625283020393905364606980),(1380,14295908445),(1382,1044945627622998097),(1386,2693494877130267500566),(1387,75566350228091811432489110),(1389,1126030763625996447),(1392,14942159953224739758086),(1393,14765695109),(1395,1139534964834541732),(1396,175924880678941),(1397,175926021685265),(1398,176478126571600),(1400,62870046267194771252543621),(1403,175925887311889),(1407,14430150852),(1408,2693440830086247030804),(1409,89464347903039054343880729),(1414,62870636662092569238446216),(1428,391846156621307929),(1432,4827783005190447967763901656973446),(1434,3579082721601706713110),(1435,626464157218722869561577955485),(1438,1044962122310688903),(1461,139103322153170),(1466,3579051193653321211912),(1469,140754468716734),(1470,14647012062339038109700),(1471,15053020599039849799746),(1475,257520848090832956003411238920),(1479,1396149973036507155),(1480,3088681),(1492,139104194666718),(1493,66527433293872),(1494,1139534415078768841),(1500,1261048030589820950),(1503,968361341193584760),(1505,1040453574143418569),(1513,168797668150216573936684183442075429158916),(1515,120960709206212),(1517,207993875794555024665588318212),(1520,175930249535519),(1522,120960709206085),(1528,1396146123605008409),(1533,262470492037476332793191866409),(1536,11843278096073809510408),(1538,31434100668027089981849608),(1539,130857119236286),(1540,999917329072046230),(1546,227053312335894),(1549,67103316034419602213765266),(1553,12913148744694349021214),(1556,1004420927825969182),(1557,31433842382079911780335624),(1558,1008921229187940551),(1565,118211795820677),(1568,3800308532600855928854),(1572,1153060608264618190),(1575,1153058959533662367),(1578,106397573658627413702680644),(1582,170427993546777),(1587,14698602694),(1588,1076488417469587590),(1593,66526963810377),(1595,139103322153156),(1602,1657384043480358929),(1605,828749752879423623),(1606,196819494232137),(1607,4058752123909836505136),(1610,14906410421715883859997),(1611,8560194581487600410695),(1612,1139548159443697837),(1615,1585320400987488287),(1618,14765695177),(1620,77379443638467942919012514),(1621,10478448742390829391892),(1623,227054990180374),(1624,563003285842878486),(1626,1585320400316342301),(1627,137454457340082),(1631,175925551824927),(1632,1139534415078768836),(1633,9297983259302731743356),(1634,9445732861074572828822),(1636,436899747228737567),(1644,68009715161149554038136982),(1648,118211795476633),(1656,139104060448981),(1658,120960574963845),(1659,1153052361591603359),(1660,9335178530960543547549),(1667,1062977069704093860),(1669,118211594543254),(1672,127008023134415),(1673,34088887443478),(1674,175926021529617),(1677,123709488275613),(1678,122060220809351),(1680,175925551767583),(1684,1261048029516054545),(1689,14430150857),(1691,1139528917520589001),(1692,139102651064477),(1697,1396149423549374502),(1704,138554371571901),(1706,122060489285767),(1707,15101288661),(1709,1657385142991847465),(1710,1914090322020401200),(1713,1697914241036107814),(1714,170434436251703),(1715,29059702832),(1722,139103389237426),(1724,32040297639329678275895302),(1736,25233924169),(1741,9445872507299181199522),(1742,1396163717401862169),(1747,16040902799),(1749,175930249289745),(1750,3837359667077876072456),(1751,194069641347094),(1752,101717040627753),(1753,120410953269398),(1758,139103322169557),(1760,911230263721344437424438910993),(1763,1648378493358686247),(1765,1126026915335233695),(1774,193520556818509),(1784,193520556802065),(1785,1067474069577007261),(1788,116010960257179),(1790,999917329071923353),(1791,69521425950597087591841926),(1795,119687567288493311217205314),(1798,32989040074774),(1800,89464347903039054343864345),(1807,7464798320405253554815960462368816),(1812,1139537714419056815),(1813,1540282755446136851),(1815,1441203012210237461),(1821,2535563670948496279326199804018734),(1823,97318457409577),(1834,959367336615452819),(1837,1657384043480219689),(1838,15089828501747556081668),(1839,1819512527802261548),(1844,188029843726358),(1845,1612380483202383975),(1848,3800421132487614472212),(1849,105014904504479),(1852,463924093772226582),(1854,75566350228087963141791897),(1855,1153060609606516909),(1862,53199193144132843315757192),(1865,39715351877986009869311789911239737490),(1873,13504412838869617721399),(1885,1013411083510341785),(1887,702645112807268373),(1890,9298203956026310459525),(1898,716156463525953656),(1899,1013429776952729720),(1902,1013432525396369528),(1916,21475328045),(1921,11363464594521126412293),(1926,140754468593854),(1954,5645361291824506896504),(1962,1076480171400618104)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2608639 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x168c49f82c511fd 0xbf43b0837f0e26 0x1d7417983c51756 0x27043f487250dfe) (w 0x18630286770fce 0x12cc5bf84071585 0x18401a41078956 0x24b4337801f1052)) (q (w 0x24ac01088fd1262 0x1fa00fc66d041e 0xdb41cf89d11e1a 0x1fa43ae8a25078a) (w 0xbcc35b86050cee 0x84336801f126e 0x17fc104401f8cd6 0xd62bc86ee8043))) (q (q (w 0x18623f8e7310c5 0x27a434a81af093d 0x7c35c866f05ea 0x54433820680ff) (w 0x19bc57f89e908ea 0x7c210816309ae 0x87c481407f80fe 0x1fa0c5c1c91a6e)) (q (w 0x105a03fc01f004a 0xe3413e815582aa 0x156433c84d70ed6 0x2f4c31a890a835f) (w 0x1a0c1cf81c50d6a 0x6e62b085130cf2 0x28b4287840d0f01 0x15460441c5823a)))) (q (q (q (w 0xfd42de82050036 0x1eec2e185c901da 0x38bc5e98bd70006 0xb941b381c502ce) (w 0x6e430d83c506da 0x238c27288630b5e 0x149427b81cd0d06 0x1fa437f875d0a26)) (q (w 0x1f543f389c10ef2 0x1a4031805d0fca 0x135c63985610366 0x23b425b8d91003e) (w 0x11ac646879c8373 0x238c0e2c6350ca2 0x74628984b70bae 0x1ad403083911931))) (q (q (w 0x1f540dc81c303a2 0x1f942928561141a 0x36443188c730fbe 0x73447788e71046) (w 0x1fc0e484f711da 0x18633786790bae 0x1d1c3dd85d91a85 0x22c328874b0e52)) (q (w 0xdb417583670c46 0x10ec30d80a1078a 0x31cc39e85250a26 0x7c33c868309ca) (w 0x28343f487450eba 0x1f9c4e087790fbe 0x12dc33b87e50faa 0x1a2c0d789ac8117))))) (q (q (q (q (w 0x22c41741af836e 0x1c5c5be809e83a3 0x1ad431a829d0e56 0x27e1cf83a1074a) (w 0x1b1c17589510e5d 0x2e3c30d83c50142 0x6cc0318069013e 0x7c26b84b70116)) (q (w 0x1fa43a2875d0cf2 0x27e33b87e50faa 0x33e423b86430029 0x6dc1c982a90d16) (w 0x8262ac86790392 0xfd42168a7b1811 0x238c04f81d0846f 0x107c35c80610cde))) (q (q (w 0x1fc33b87e50faa 0x10ec39e41d18bae 0x27043ef8a0d0b3e 0x19dc3f287d50fce) (w 0x90425584048483 0x824424845b0eda 0xe7c1d286b50c6a 0x20243ef8a0d09ee)) (q (w 0x1f9c4e086791b82 0x107c62e8869003e 0x1d743a287e50faa 0x39ca120c6770fd2) (w 0x194431a86b51932 0x1cf429283670c46 0x1f943ea86790392 0x176a131c8690cee)))) (q (q (q (w 0xfd4131827d8c92 0xdb4196811d0a1e 0x3174120861b078a 0x135c0e88921104e) (w 0x1ae4030866f003e 0x28343f487450eba 0x175c03f86770fbe 0x30a462e882683a3)) (q (w 0x7442b0859f096e 0x1fa43a286b900c2 0x1fc33b87e71382 0x64c42741d18bae) (w 0x1ad431a8209053a 0x19e41cf83a1074a 0x213a131c58f128e 0x1b1c175845b035e))) (q (q (w 0x203c1318b8f078a 0x6cc037806300d2 0x1d143ae81c909ae 0x1f943ea87e90dfe) (w 0x1712037c58f128e 0xffc2f0884f064e 0xe9435a86350412 0x163c4a38679073e)) (q (w 0x6bc13e83c4835f 0x1bc25d8237101e 0x1f7c50686ff003e 0x1d1462e886f0b1e) (w 0x1be33b87e90eba 0x7444a2891f105a 0x19bc2eb807f11c6 0x22a0d7c6b900c2)))))) (q (q (q (q (q (w 0x1f5420f88e30cde 0x20bc2eb86770fca 0x3152045c07f1046 0x22441841d197ca) (w 0x22c20c407d80fa 0xa6c074408980fe 0x31543ce81c717c2 0x23dc43e8bd707aa)) (q (w 0x238c27b88ef00c2 0x27043bc87e90eba 0x1f943ea841f0fce 0x31cc31885130a4a) (w 0x175c33b84b7003e 0x21f40e8879c80c3 0x27043bc84f710f2 0x1aca045c5130a4a))) (q (q (w 0x1584289839f038a 0xdcc226853a838b 0x1e7c395845b1846 0x261436382eb0f32) (w 0x2e3c30d83c50142 0x31cc289801f09ca 0x1d7462e806900c6 0x28633b87e90e8a)) (q (w 0x27c05081c50455 0x6cc0308c5d0cde 0x18c425b8c730ac2 0x238c00f84d709ee) (w 0x28343f48745035e 0x1f943ea841f0fbe 0x18604485d70cee 0x90424c8d651811)))) (q (q (q (w 0x248400f8c491476 0x1d144738c5d1852 0x7dc2eb86770fd2 0x6bc03088270cde) (w 0x1bc0ae406180fe 0x247c4a288e30cde 0x175c03f882d11da 0x85c047406180c2)) (q (w 0x7241dc8e731132 0x2f8417c844480df 0x20c4042844280ff 0x229428d805313ce) (w 0x72426b8c3b09da 0x1ae4353801507c2 0x184029c5ab0316 0x72421c4061803e))) (q (q (w 0x32a2047c0610113 0x19bc18182ed119a 0x1840e4808f0d72 0x2865f08444811f) (w 0x23e4614807f1251 0x167c6ee8c730956 0x73404780890ac2 0x1fa43ae84f7064a)) (q (w 0x18433b87e71382 0x47c205407f8bae 0x184044815c811f 0x14e00f805300fe) (w 0x6cc5ed82370799 0x135c272816b12fa 0x1de43f486ff003e 0xbb410e40618fce))))) (q (q (q (q (w 0x81a03fc1510606 0xb1c24c8ba90cde 0x7c26b805305a6 0x358c11c85c48113) (w 0x23dc4aa895b10b2 0x1fa437f875d11c6 0x47421980630cd6 0x1de457f83d51a36)) (q (w 0x175c03f86770fce 0x12645d4866f03ee 0x1f1416982c707ea 0x22400f84d700a6) (w 0x47e11083648113 0x22400f84cb00a5 0x344442284ee80a7 0x7c029808989ae))) (q (q (w 0x6e20d7c66f040e 0x2f0c534841f013e 0x2704471866f00a6 0x19dc3f287d50fce) (w 0x239a04fc1af003e 0x13243a2809f100e 0x2f0c0d786770fd2 0xc6a04fc01f00a6)) (q (w 0x12dc32d865105d6 0xa520d9ca6918e6 0x7240c7855b042e 0x6e61ca8830831f) (w 0xc543af88cf031e 0x19bc02984d7013e 0x28204fc1c9003e 0x317416b88f70596)))) (q (q (q (w 0x29a463985130116 0x1d143ae88e3003e 0x19dc3f389c10fd2 0x1fa4264841f03ee) (w 0x22e33b87e50faa 0x144c235806d0f39 0x29a463981b30a4a 0x27043bc85d509ee)) (q (w 0x107c26b81c30fce 0x2f0c33b87e50faa 0x2f0c0fb801f00a6 0x1712036c01f00a6) (w 0x1b40ae40a18fde 0x14c5e1808b11c6 0x1b604f81af003e 0x92c176807f05b1))) (q (q (w 0x135c44f834280ff 0xc1c07088308117 0x173c4d6867f196e 0xe540cc85b904c2) (w 0x1fc045806d0bea 0x7c26b80530cde 0x1b60be813080a7 0x208c03fc4b71139)) (q (w 0x39a045c4d711ce 0x12dc17989dd06da 0x182433781590cf2 0x1f943ea87e71382) (w 0x18204fc0531406 0x18244c68ab90d0e 0x280c3f486ff0eba 0x58c045805300e6))))))) (q (q (q (q (q (q (w 0x19bc00f828d013e 0x1f943ea860911c6 0x3102030c0531406 0x241c2848921023a) (w 0x239c26b8ce10112 0x1f54113408b85e6 0x1fa43f288490eba 0x22c6d8867712ea)) (q (w 0x239c49486790c0a 0x14c00f80611246 0x1f5470f40618cde 0x1f9c3f280e71382) (w 0x19e450184b705e6 0x280a045c60902b2 0x7c26b808b00fe 0xa1203fc0530c12))) (q (q (w 0xd5c5538ae9034a 0x1f541e28231066a 0x1f943ae86ff141a 0x39c17987e90fbe) (w 0x1c30289210cee 0x23e449488270cf2 0xc946fe81cd00fe 0x14c00f84f700c2)) (q (w 0x19ac00f8d330cde 0x213c0368c9480c3 0x36c458189750466 0x1d74482894705e6) (w 0x36443f487250dfe 0x1814128882d11da 0x14c00f818b123e 0x1840ae80610cde)))) (q (q (q (w 0x226c6bc813880db 0x3bc1ab829f147e 0x2c0c45883c5127e 0xbcc4c68a2502d6) (w 0x1d741928905128e 0x19dc3f487250dfe 0x37f441680730042 0x14c337806d003e)) (q (w 0x247a010c06109ee 0x7c03080211a66 0x1e946de82068043 0xb1c1fa8aff07aa) (w 0x7c02980210cde 0x846de84cb03ee 0xf9c00a4021803e 0x8400f858b0b0a))) (q (q (w 0xb1451f89248043 0xf1449f8357053e 0xbcc5128b031162 0x61a029c98d0c12) (w 0x72405180a91ce6 0x1d7439d829880c3 0x1fe4bd816680db 0x3832045cd391269)) (q (w 0x27a449a409f824e 0x7fc00089268147 0x38615c85cc8153 0x1eca077c58d0b0d) (w 0x14940514131837e 0x28c27283168147 0x5762c783148147 0xdb43d687d5065d))))) (q (q (q (q (w 0x181c2ca87970b3e 0x326414a417d896e 0x19e418a86c3071a 0xa1c159418f8392) (w 0x163c02841af8392 0x185440180e280a3 0x6ce1738e8c81c7 0x20c20dfc9c10679)) (q (w 0xa41ef41c593d6 0x1c843bb84348053 0x2dd20e8c6fb038f 0x2aaa0fbc3d900d2) (w 0x249c40a8a5d0972 0x1d7437f874c840f 0x1ecc1d2812b0242 0x12dc53486450fb2))) (q (q (w 0x19cc0c5895e8257 0x4ac4938675126a 0x255c05183790216 0x1e12095c8351226) (w 0x5b40b4812100d2 0x1d7425b87d900da 0x5a653487b30dfe 0x249c0b481130115)) (q (w 0x28c4ab89131296 0x418b408b86c6 0x4ac42b808b0227 0x178a045c94b106a) (w 0x5b4160835901e2 0x1e2c0d683c70fb2 0x3c61bc810b0782 0xabc19b833b0d71)))) (q (q (q (w 0xedc2c781e30506 0x21da095c1c909ca 0xf4034812b011e 0x1f64036816d023a) (w 0x1c240788857040e 0x1ecc3ae86ff0e76 0x252c49384b714d2 0xf605189571226)) (q (w 0x36b472a81b90151 0x5ac092804510ee 0x2052022c03b00c6 0x55c09c812b1a52) (w 0x23d448984f70386 0x19541b78ef880db 0x1f5c03688770752 0x40402286c70d82))) (q (q (w 0x215c47a803d021e 0x1bfc39d870901e2 0x12dc53487b30eba 0x255c489894b124e) (w 0x22c08983170146 0x1cc53c403d906a 0x181c0984045924e 0x249c022807314d2)) (q (w 0x252c01e800105e6 0xf618b80a3106a 0xe32022c1c90529 0x72444c406d8392) (w 0x23e0e488ce8117 0x1152051c1c907a5 0x7246cd40f18392 0x43e0e483ac8203)))))) (q (q (q (q (q (w 0x25ba095c1c912b9 0x72413941318392 0x5a60e489a88273 0x2cda0b6c1c91159) (w 0x7242d9418b8392 0x6e60e48e72835b 0x179a103c1c913ed 0x72422042098392)) (q (w 0x8760e488ca842f 0xda110c1c90551 0x7240fe40378392 0x61e0e4818683fb) (w 0x72a111c1c90445 0x72413f41cb8392 0x8de0e4847c8457 0x952120c1c90695))) (q (q (w 0x36f418b41c98392 0x217201ec363007a 0x135c685888b108a 0x21143f08e0c84a3) (w 0x135c67089e910ee 0x19d41bc803d126a 0x27a4685801084ab 0x52c49a84d71002)) (q (w 0x95447a8675007a 0x24d2008c85706c6 0x4433a83630112 0x4401283168023) (w 0x383443b4011807a 0x24d469c8362807b 0x2452008c6750022 0x112044cc8b04e2)))) (q (q (q (w 0x1b60d9806d12d6 0x323c3d68635038d 0x181c25b80711076 0x524685414b85e6) (w 0x137c05140f181e2 0x118c3ba87ba8147 0xa421b414988d6 0x1f4c3928a3304d6)) (q (w 0x25020d9c6590fb6 0x27ca0e3c011015e 0x1dcc31a89770986 0x43439487bb0292) (w 0x9546d78a6884ab 0x29742ac81af0372 0x29d42b1887710ae 0x1d4444783fb09d2))) (q (q (w 0x255c4898927096e 0x23d409789531cf2 0x240548941106a 0x40e3801112be) (w 0x19cc008895f0012 0x3862dc80e0838f 0x444a080af12a5 0x381c38e8040815f)) (q (w 0x10a403489851cba 0x42c27485350246 0x522020c3fb096e 0x1a656d87290c6a) (w 0x1d4443b85610ac6 0x255c4898351111e 0xfec2ea80a909ca 0x1a2085c95f0cf2))))) (q (q (q (q (w 0xdac2b085630ace 0x104085812910ee 0x2a427289571226 0x25041fd84b70baa) (w 0x1064af86790022 0x244c020802d14d1 0x12dc2ea80a9064a 0x249c008894107f6)) (q (w 0x2bc43980010ce6 0x20d40088941038e 0x10617085dc805b 0x5a411e868b1ea9) (w 0x250409784e910ae 0x282c0dc8cf70022 0x249a034c6b70a96 0x21dc0d68069175a))) (q (q (w 0x28542a5836d1652 0x2bc1b180111282 0xb44a588f5106a 0xfec3e7892680d3) (w 0x13c00889410f26 0x11fc31a81290ac2 0x282c0808877040e 0xa442a589530152)) (q (w 0x444a080db0d6e 0x1a4016894b106a 0x1b4c1e3402d86c6 0x2504016887280d3) (w 0xecc66c402d8022 0x18ac31680b48153 0xfec3008a38815f 0xb7415080a6816b)))) (q (q (q (w 0x36e28d81ec814f 0x195a043c0871e89 0x3a8c15c85b9144e 0x1f1c014869912a6) (w 0x82c70387270e6a 0x1f544e08313196a 0x1d6c4bc89fd1466 0x1d4c3aa87570eb2)) (q (w 0x255c48982f7078e 0x159c2b188f506f2 0x249c25c80111282 0x35402f86c08053) (w 0x37c465a81a31c0e 0x1d643ad86e91382 0xa41e38105022a 0x25044ab891305ee))) (q (q (w 0x12e427283790022 0xac40dc4029924e 0x79c05f807b03ba 0x24d41ca895280bf) (w 0x1ee0088941021a 0x133206ac1e715ad 0x864444803907da 0x2961588311014a)) (q (w 0x175405281b901a9 0x19e404981e700f6 0x158401488150016 0x249c08689350b2a) (w 0x1ee01680111282 0x764385819110b9 0x29626d81e70306 0xf5408a8f030861)))))))) (q (q (q (q (q (q (q (w 0x149470384f30d82 0x28cc4e085a1196a 0x1d543ab875b13fa 0x344c1e0813709f2) (w 0x3b426d80a5073e 0x12dc02f807b122a 0x6742ca89571226 0xb4005856106f2)) (q (w 0x43449a8029102a 0x444a0892711ea 0x14ac0d8400b86c6 0x1c3c1898995030a) (w 0x1b1c39581150046 0x1c041d283a105de 0xf041e38e2b07fa 0x1cec384897702e6))) (q (q (w 0x1ecc3d487a70eba 0x2c1bc84b70b3e 0x23d40e189571226 0x2e0088941124e) (w 0x1f1c10687bd1d45 0xb3465a87270f82 0x25e452487d51382 0x1d643ad84ad00d2)) (q (w 0xbcc30387530eae 0x159c1bc84b7144a 0x23d44ab89130ac6 0x2c0088941124e) (w 0xde4493800b0f2e 0x19847498ada8017 0xedc19f830b0612 0xba44d882430496)))) (q (q (q (w 0xfb401c40238286 0x2a2c08680b1126a 0x8ac04682190046 0x8e0a182e90492) (w 0x257c16686790795 0xbcc3ac84ad0faa 0x2c01184b7144a 0x2504493802d06f2)) (q (w 0x15843cb40298022 0xb400580230052 0xde40088941124e 0x249c01881fe8017) (w 0x25042b489628053 0x254a01cc977124e 0x327c3d380390062 0xba449384b70063))) (q (q (w 0x2c43b807911ea 0x1e5c01680111282 0xde400588770ad2 0x2e0088941124e) (w 0x20543f180f510fd 0xf1c39682f708be 0x7844ab891302e6 0x1a642da89528073)) (q (w 0x1ca422f84670fc6 0x1d6c51989c10b42 0x16544ab89130eae 0x159c2b18561096e) (w 0x32c3218b3080bf 0xbfc0c58005072a 0x29c6f980af0fc6 0xdb44b481c10672))))) (q (q (q (q (w 0x7842ca805f0072 0x2cc34185670ac6 0x21dc2b08a9b0ab2 0x19e44a089270236) (w 0x2c42b80110012 0x37cc1044039805a 0x19e401c81b90772 0x21dc0f080090ab2)) (q (w 0x444a089270236 0xd8c016800b10ae 0x184036403991ea 0x242ac80f5035e) (w 0x2ba02fc09303c2 0x397c0e086c70032 0x27d41b6837712d2 0x255c4898815051e))) (q (q (w 0x38ac08d887703c2 0x15644a0892707fa 0x215c00880090cf2 0x1b200cc02d0016) (w 0x17c0d78a8b0156 0x242ac80190126 0x23d408d887703c2 0x215c0088941124e)) (q (w 0xd8c01c802d0016 0x12dc2cf87a712ee 0x21da00cc039124e 0x6417480230062) (w 0x12dc0088941005a 0x119c3ee4019924e 0xe9431180751532 0x244c57b8d1512d2)))) (q (q (q (w 0x181c17984b712ae 0x5f42b385630cf2 0x2c42b80090ab2 0x444a089270032) (w 0x29243ea83ee8047 0x8c3ab87591466 0x8e49380190c0e 0x8c40a80f50111)) (q (w 0x15640be856105ba 0xb400588570012 0x23d408d887704be 0x444a089270032) (w 0x50c0c78e7c8047 0x15842b4887703c2 0x5f433c85590b2a 0xb400485590046))) (q (q (w 0x215c0088941124e 0x41b180190016 0x3b5c2674001862e 0x152c2db88a1104a) (w 0x7a42f983630017 0x43449a807910ee 0x44a580111282 0x1adc1b14019805a)) (q (w 0x23d442b80190047 0xd8a00cc0011296 0x7a400c842708b2 0x250442b807910ee) (w 0x23d4000894b005a 0x11b453f40198022 0x1ec401185b10b6e 0x252c00c81ef0a9a)))))) (q (q (q (q (q (w 0x6618b802d0002 0x33c2011c2e91d75 0x1d643ea8029069e 0x64008892705d2) (w 0x4601680011296 0x282c1cb824b046d 0xe7c35b8a15009e 0xba42a5801115d6)) (q (w 0xb449a885706f2 0xd8c000894b0032 0xba40bf81f3102a 0x44a58019005a) (w 0xa240cb84ee8023 0x4f418580fd0456 0xba4008840109b6 0x252c00c89350046))) (q (q (w 0x1002008c02d0002 0x7bc0bc817f027a 0xba4000894b0022 0x20c33a802d0032) (w 0xc5c01680011296 0x18041fd81ce8023 0x188c67883628033 0x1d643ea86070276)) (q (w 0x44000894b144a 0x99c005401186f2 0x7cc005c3630d6e 0x249c42b8011102a) (w 0x24d4000894b005a 0x440f7800a8023 0x44a5802d126a 0x6a000c1130cea)))) (q (q (q (w 0x12dc1b5400b85ce 0x8e364859a8023 0xa604880851061 0xb629984af146d) (w 0x2552000c66f0001 0x5c42640318b8e 0x15bc230403990b2 0x1d7c418404f82ca)) (q (w 0x1b6010894280bf 0x23da03ac0211271 0x1a2c02040798422 0x3bc0aa88308083) (w 0x1ee26b89ad13d6 0x2c32041c26f1279 0xd4c48e408585ce 0x24e1648d068113))) (q (q (w 0x29631780490029 0x263c26b83cf01e1 0x4fc68540a78002 0x27a44c788450042) (w 0x2ae00080b909ae 0x2be000839319f1 0x1dbc289828b0ae1 0x213464a8c730e7a)) (q (w 0x396c3118679015e 0x1f943ae87d5197e 0x182425b86770fd2 0x139400b82f30112) (w 0x2bc1c980ce8163 0x65410340b38002 0x10f40a3894f0d6e 0x3241a480790162))))) (q (q (q (q (w 0x2e400b808308ba 0x2c600080ab004a 0xb542e6827504ed 0x2dec35a869311be) (w 0xbd40cc81b91516 0x326000808f0722 0x8b41fa839d12a5 0x15a419986d50ea2)) (q (w 0x12dc0648877026a 0x3260008391060a 0x23d40648b6b1295 0x23642818ae7124e) (w 0x24344db831f0646 0x4012819905ea 0x3d454580608193 0x15641c980490382))) (q (q (w 0x5da065c00103ce 0x1a454c837d06e2 0x77403b8ed480d3 0x23c0dc80c3180e) (w 0x5f42b083670722 0x40f38025124e 0x2ba401a87bc81ab 0x1ecc3ae8725078a)) (q (w 0x188c06a85250b42 0x2054065885700d2 0x1c431a86370c72 0x8d400c871b00d6) (w 0x255c0b183c907f6 0x21dc25b82f30c0e 0x9449380c90236 0xd6000878d11ea)))) (q (q (q (w 0x20140fa863d02c1 0x326431581b9008a 0x158418a808f06ce 0x16e433c859502fa) (w 0x359c40240698002 0x1684545863d0f66 0x1a42928555108a 0x46c43b803512a6)) (q (w 0xbcc25b878d11ea 0x16540648025124e 0x254a01ac0011282 0x4d41d3838714da) (w 0x2cc47a885310ee 0x2b8c38a8037124e 0x1d8c63b8b6b1322 0x32401a843d0a96))) (q (q (w 0x2c40008941004a 0xd600080b90156 0xc0c4d988d51985 0x197442840378002) (w 0xb245158d9d0046 0x2704494814d0f0e 0x1d743a286ff12ee 0x1fa43ef87e70176)) (q (w 0x13942fb8e790cee 0x165435c895b122e 0xd441b806d025e 0x2b22011c0010332) (w 0x24a46a88631019e 0x384560830108ee 0x8c01885b90572 0x403684f70332))))))) (q (q (q (q (q (q (w 0x1ef4083829a8047 0xb3c10583a50e8e 0x147c00e8ab90f0e 0x27043ea8323078a) (w 0x1d1437f872512ee 0x1f7c3f387e50eba 0xdb433b84730fd2 0x39c30282f31b62)) (q (w 0x245c192812f0046 0x1b401a883712b6 0x8b440940238002 0x82c11482651986) (w 0x1ae190800110f2 0xbb407382f306da 0xd543928879006e 0xc423c86770fd2))) (q (q (w 0x8c03c80070606 0x256c41b806d09ee 0x24a2011c001006a 0x1ed443c80390082) (w 0x1bfc4bb8c5d029a 0x1fa43ef875d0e8a 0x256c48b85f70cee 0x6a01bc4f7129a)) (q (w 0x81401cc24d167a 0x18cc6a882ad0ab6 0xae4070830108ee 0x66401b80310b72) (w 0x13dc0118035106e 0x85a020c00100da 0x16e41f2860b06f6 0x2ee449440ab8002)))) (q (q (q (w 0x1bfc01b80310156 0x10430286770fd2 0x1b427b8023025e 0xd0201bc035106e) (w 0x2ae03c804185da 0x403684f7006e 0x5ac013804e8163 0x1cc01f898d07f6)) (q (w 0x1f9c3bc87e90dfe 0x4a403540278cee 0x41818035106e 0x1747348442807f) (w 0x28941b6803f02d6 0xf942a082e105e6 0x25dc05880271252 0x1f7c3ae86ff0e4a))) (q (q (w 0xc423c86770fd2 0x13dc01b8079000e 0x1394011894d00da 0x448b8035106e) (w 0x1dac017812a8047 0x8441540278cce 0xde01a8023002e 0xc1c2ad868f196d)) (q (w 0x1d9c22d403f8002 0xa2c24582eb0de6 0x102027c99707b6 0x325c32840418002) (w 0x25c0a086350bb6 0x3214436880d0372 0x28343f4874518ba 0x19dc3f287d50fbe))))) (q (q (q (q (w 0x330449c80170bee 0x18b4315865d0cc6 0x24c4518a2b0c46 0x139404483e50592) (w 0x5c01080370332 0x27ca035c0010046 0x1b6000839308ae 0x144c036804f1099)) (q (w 0x139425b86310b3e 0x1d7430180171202 0x1f9c4e087790fd2 0x13e6c887e50faa) (w 0x208400a80f31019 0x1adc11e836d0db6 0x13c49c8147142a 0x1d740cc8c5d10da))) (q (q (w 0x5c6c887e90e8a 0xdc011806b0002 0x8405580210106 0x1ec0db40378002) (w 0x42ad878f0ab2 0xfc4077805e809f 0x3940fd405f89ae 0xe94553819280d7)) (q (w 0xf14426835706fa 0xbcc4ba80e71572 0x1bfc3ae89011b62 0x20ac30286770fd2) (w 0x20c0008325002e 0x840118035006e 0x694118828480db 0x1f3c4268ae9154e)))) (q (q (q (w 0xd5c4ee84b70112 0xbcc07383c506da 0x1bfc3ae890109ca 0x27043ef8a0d0fd2) (w 0x19dc3f287d50fce 0xc400b86790c0a 0xdc0368079000e 0xd401180171056)) (q (w 0x24e00080210106 0x82c33b8b911161 0xe4c65283210112 0x25e000860509ca) (w 0x1d74392806500a5 0x19dc4c687e901fe 0x181417989010112 0xc404b884d194a))) (q (q (w 0x1b403c80070606 0x20c049814705e6 0x139401b80211056 0x40118017006a) (w 0x20d2011c95f002f 0x2efa018c017006a 0x2a01bc251131e 0x914198881500ba)) (q (w 0x21dc022812706d2 0x71464c83d50b86 0x6dc0278389015e 0x23d469989270ab2) (w 0x40cc855b0082 0x59c7178a688017 0x25e437e89c10ea6 0x49c1d38c5d0e86)))))) (q (q (q (q (q (w 0x13c01b8876809f 0x2c42b804111ea 0x249c25b867903fe 0x5c01180311a66) (w 0x37fc026806a8017 0x2efc26682fb15ae 0x2f5c4f584530de2 0x34cc00b803510ca)) (q (w 0x163c0dc86b51b4e 0x1dac35a870b05aa 0x13c43b858f0372 0xe4c1c8808f10ae) (w 0x10447a89270016 0x19e40188d330b2a 0x2e0008023002e 0xfc02281bb1229))) (q (q (w 0x3841ca81f5155a 0x5c00585b90572 0x40cc802309ae 0xde6de894a8017) (w 0x2e01180170016 0x2e1c36787fb1855 0x181c1798073046a 0x1494068403f896e)) (q (w 0x170470884f30e46 0x13e30382f30416 0x158408e81ab0a1d 0xc841b6879715aa) (w 0x35d406e847f009e 0x254c01f88f50606 0xbcc019892709ae 0x21d2027c0010cf2)))) (q (q (q (w 0x26c105841b12e2 0x5da029c0010646 0xdc41be848b045e 0x66c5518b011556) (w 0x12dc0398b8705e6 0x57448c40658c0e 0xdb4047806b95aa 0x36c45c3856100a6)) (q (w 0x12dc027800711ea 0xd42ca82f30c0e 0xcc49380730046 0x4018800b002e) (w 0x2e0118017006e 0xf545348a350d31 0x12dc27784f10a4a 0x1f8c3b5808e8047))) (q (q (w 0x198c26c832115ce 0xcc49380230cce 0x15a443b80010cf2 0xcc49381990022) (w 0xc1419040118002 0x2a2c18a808f008a 0x23d44c4811b10ee 0x16e400382b915ce)) (q (w 0x249c2ca801112a6 0x257c00589410066 0x4600080170332 0xfec1ae8caf008d) (w 0x38a4097895303fe 0x215c53f82bd11ea 0x9e411e808f087e 0x252c2a58a150d6e))))) (q (q (q (q (w 0x249c48989570022 0x250401a88350066 0x400b895f0016 0x2bc06784f48023) (w 0x42ac839313e6 0x424021802a8047 0x1b3c6d68a750ac6 0x12dc1fd80b50266)) (q (w 0xae03986070502 0x1a447a85250ffd 0x215c0158953000e 0x15fc43b86790046) (w 0x249c4898957096e 0x250401a88350066 0x4400b895f0016 0xd344a940238002))) (q (q (w 0x29fc5128e290eae 0x285411e836d011e 0x252c2a582f30c0e 0x244c27280110046) (w 0xd441a8033124e 0x5c4af800b1282 0x14646aa400b8002 0x263c0d080151062)) (q (w 0x4617a80a713d2 0x5e000845d1055 0xf9c00081990021 0x9dc02a817a8023) (w 0xfc415588310102 0x68427883050736 0xc8c4db831f043a 0x664005868305ea)))) (q (q (q (w 0x19ac00540238002 0xc6000861c8057 0xd6000822906c9 0xae407081170b9d) (w 0x40cc800b0d06 0x26b428d84f2806f 0x26dc34581310ed6 0x111a021c0010a06)) (q (w 0xbdc03b88151daa 0x215c1cd84ad056e 0x46c25b88770086 0x10f4182802b124e) (w 0xc7c46c832308ba 0x664008802305ea 0x4012800b0d06 0x225431f8c4e8023))) (q (q (w 0x2944d6851b0116 0x3b12011c0010d16 0xc1c65b404387e2 0x75c41886a11bf2) (w 0x269c06284fb10fe 0x1422023c0010c7a 0xf9c4c7864b027e 0xf12027c94109ae)) (q (w 0x37745f084a717f6 0x15a465887530f4e 0xc94471843d143a 0x1561d3813509ee) (w 0x3b5c0f887f510ad 0x3dc6ab8d15102a 0x1544a78a7f074e 0x2c0128957124e))))))))) (q (q (q (q (q (q (q (w 0x1c4178801880ab 0x30b450040698972 0x22c12c89590092 0x1260008cc500c2) (w 0xfac2ab83190bc9 0x124545859101b6 0x3b5401881751062 0x9ec40a805d006a)) (q (w 0xc942ea80690032 0x215c0f086830d72 0x9449384b7095a 0xbcc00584f7087a) (w 0x301431d40198002 0x1cd43e681b31b8e 0x14cc29487810e5a 0x238c038814b0502))) (q (q (w 0x12dc1798607064a 0x18f417186bc8063 0x205401184510b22 0x644a985b90062) (w 0x12dc256885703c2 0x139421e86b905e6 0x249c4ab800b0d06 0x15443b84f7004a)) (q (w 0x264401340198002 0x8e000854d09de 0x181c6d580711801 0x8a4021402785e6) (w 0x1a9415a8ed502e2 0x19f40628a170946 0x108c01388151dae 0x1a0c2ea823504f6)))) (q (q (q (w 0x3b7401289270016 0x1f8c011885310ae 0xd60008d57129e 0x2f46e386e50f99) (w 0x1ba43ea80d31ab6 0x9c3ac8233045e 0x181c6d584bb00e2 0x754578402785e6)) (q (w 0x285c0238ed500ee 0x9c40a8ed7018a 0x214c01a89530b72 0x1f8c241802310ae) (w 0x355c4a781e91dba 0x13dc02a88770032 0x440158927009e 0x40058683004a))) (q (q (w 0x4401588348023 0x88403e80848023 0x7ac2c1854d0026 0x15c00740198002) (w 0x372c0ee81a902be 0x4c11083b90186 0x40f585830a9a 0x16bc11c8e3a801f)) (q (w 0x238c5f8896105f2 0xd1a009c87d064a 0xbc1b6830d03c6 0xfd442a86610642) (w 0x49c43b858f05f6 0x1ae40088199023a 0x249c0ff800b0d06 0x8e000802b0066))))) (q (q (q (q (w 0x1f544e080e914d1 0x27c3a0874306fe 0x12dc19288e318ba 0x2fc03781dc804b) (w 0x21dc2c781e3177e 0x47c0768915004a 0x1740318a5d0006 0x13940b58167003a)) (q (w 0x249c0ff832511c6 0x215c01183bf0066 0x254c005894b0022 0x1ea001c0010056) (w 0x149443b8bd711ba 0x1d6c3d98a690026 0x1bd437e86ff12f2 0x1a9c01183bf0006))) (q (q (w 0xcc493895712a6 0x1a0c35c80111296 0x401588570016 0x17c1dd85748007) (w 0x156c4d6821f0c66 0x98401b830108ee 0x1a0c2dc82b901c2 0x4e00081990016)) (q (w 0x1d7437f823b0141 0x1e6c26383a50f66 0x1ae400989530006 0x255c19288e30d06) (w 0x249c25b800b0022 0x4015894b0066 0x4745df803c8007 0x263c00583810f8a)))) (q (q (q (w 0x25040018d1b10ae 0x21f415140038056 0x1d4465787730f4e 0x238c0ff895307f6) (w 0x4e25b8957064a 0x156c15680391229 0xdc18084770c66 0x16e415c80e1072a)) (q (w 0x2c34184e50026 0xc09789270332 0xac4a580110066 0x297c16840138002) (w 0xdfc0b5872b1b3a 0x238c60a8d130dea 0x7609783bf064a 0xf5440a8a5d12cd))) (q (q (w 0x19943fe85d10442 0x1a0c0e0832103aa 0x401989270016 0xd1c76b80188047) (w 0x1a2c0f2802306da 0x253c00e83a710ee 0x66400588570a9a 0x8e4009812f12ae)) (q (w 0xc00883fb0d9a 0x254c019892703fe 0xa9a009c0010056 0xbbc1c286270346) (w 0x2b84388872f0426 0x20644c08e710212 0x1b3411c80130702 0x7fc4a9835d07f6)))))) (q (q (q (q (q (w 0x249c4ab832511c6 0x2c01583bf0066 0x40088003025e 0xbdc31a8d5c8027) (w 0x20542f886fb0976 0x17403e804d02d6 0xab4102824d0036 0x188c23b86330ab6)) (q (w 0xae407080370602 0x2c34180130b72 0xcc09789270332 0x401580030022) (w 0xdb4035808a8007 0x158401f895300a6 0xc941798b871b62 0x4426b807302c6))) (q (q (w 0x249c25b80030c0e 0x215c68d894b0066 0x21da009c0010056 0x5ac408811d05f6) (w 0x36b43d983f50dfe 0x2c29b860714d2 0xc019892700e6 0xac4a080130022)) (q (w 0xe9c1b040138002 0x443e28bbf10ee 0x263c01989270006 0xac4a080131296) (w 0x3ec27740198002 0x252c00c8953113e 0xac4a084d70026 0x149411088148027)))) (q (q (q (w 0x255c2f58031062a 0x15fc43b8595025e 0x40818953096e 0x12dc2bf88771516) (w 0x16e400584e506ea 0x44009810312a6 0xac01989270006 0x18f40e840198002)) (q (w 0x205400a84bb1a52 0x119443b800f0d16 0x58c19282f31b62 0x254c09784f700e6) (w 0x252c4a786070206 0x40c4a985b90032 0x249c00180110026 0x3e000802b0066))) (q (q (w 0x4bc00784e310ad 0xac01989270026 0x4008800b0006 0x1f144c781508007) (w 0x29404e805a801f 0x2a412780c7083a 0x15340de8189008a 0x23d2008c15303ca)) (q (w 0xac41a80030f1a 0x10447a40138002 0x2f6a00cc02b0006 0x1bb200ec001024a) (w 0xcc4299852907f2 0x21dc00e85eb14ea 0x1ae416184ad0506 0x13941798133096e))))) (q (q (q (q (w 0x244c4ab800b0d06 0x249c00c860100e6 0x3c4a5800712a6 0x4c00188f51282) (w 0x3e000802b0066 0x12dc1618e5d14e9 0xb422782f30266 0x255c005842f0502)) (q (w 0x6430080731226 0x249c00783fb0026 0x23d400389530066 0x7600080030056) (w 0xc0c008835f1229 0x40f28e550a9a 0x61c0b08cf48023 0x253c0f2854d19b2))) (q (q (w 0x3b74008808b0efa 0xc0c017894f021e 0x1cc0b1800712a6 0x3c27b89270032) (w 0xc47a80130066 0x4015801d1296 0x82c09488748023 0x215c008832110ee)) (q (w 0x1d5c512825306da 0x2c27282f3069a 0x180403983031226 0x1c4a989270032) (w 0xcc007800311ea 0xe00080130056 0xbd4005c0f91069 0xf42007c0010006)))) (q (q (q (w 0x1342008c831011a 0x76c022401381be 0x74c4608245011e 0x660008081031a) (w 0xe640e98247011d 0x644188011011a 0x4a00cc0010342 0x1644ed844913f2)) (q (w 0x35c008818d03a6 0x68407582c90132 0x562009c0010332 0x83c00ec9350ce2) (w 0x112a011c0010006 0xb941228a99011e 0x44040818d03a6 0x4600081990342))) (q (q (w 0x162c2c288d90405 0x91412e88310d6a 0x196c31a82e504ee 0x19e40cc81a10ca2) (w 0x39ac13b40258002 0x40cc82e50c8e 0xf0c31a8a0e804f 0x23c0128027191e)) (q (w 0x1ecc3ae867906da 0x1eb43ea87a7141a 0x9d447a89530b42 0x25cc42b85310022) (w 0x400189350332 0x12dc0cc81ff0646 0x4b400c40118002 0x8c00882b901c2))))))) (q (q (q (q (q (q (w 0xc009820f124e 0x5c00781990b2a 0x3e001800b0002 0x5140f088dd0a45) (w 0xc00f40118002 0x103c63387e28027 0x5e4a980cd04ae 0x6600080030039)) (q (w 0x215c3a987d1044d 0x163c0a280110232 0x19e42fd873310ee 0x3c00c8683002e) (w 0x250441a88f512ae 0x199c4cc40118026 0x5140f0830d005e 0x6600089410b1e))) (q (q (w 0x6443b8aed197d 0x1ae429784ad10ae 0x24d441a859502b2 0x449384b70006) (w 0x105404380e28033 0x2b4333881504da 0xe7c0dc83211a2a 0x20c400a82af0452)) (q (w 0x23740f080950672 0x25040a283930f1e 0x2a5c113401d8002 0x163c00e88570a62) (w 0x25044ab8cbf10ee 0xc49a860705e6 0x19e43418927096e 0x14c41c98856803b)))) (q (q (q (w 0x270400085a113ba 0x743ac875b0faa 0x181c25b80190cf2 0x20d41798011124e) (w 0x3c009893511ea 0x4c439400f8006 0xfda007c00f0006 0x134c00d40118002)) (q (w 0x1fc17282f7045a 0x6609383a7157e 0x6e409584e70029 0x7600086790f1e) (w 0x270401d82d717a5 0x31744ce87431062 0x4441908665060e 0x87c00e88770032))) (q (q (w 0xe4c34f8c990c56 0x4344af89410cf2 0x149429785270a5a 0x6644ab8003126a) (w 0x72011c0010592 0x163c0088a550436 0x4344af89410726 0x40cc8003126a)) (q (w 0xb9c122801a8023 0xa440a8831008a 0xc1c3a4899d0436 0x21dc19083a70cca) (w 0xb244af80110726 0x19c400081990712 0x23d400189350046 0x6e00988e3001e))))) (q (q (q (q (w 0x19a200ec6670a11 0x8e000899d0146 0x7401186630a11 0x163c4af86790592) (w 0xc49a810d1282 0x2441f48acc803b 0xb2408e8bbf0fb2 0x6e406381de8047)) (q (w 0xe44047838b1bf2 0x3400283d70482 0x25042c78023003a 0x3afc0cc810d12be) (w 0x24d442b853102c6 0x21dc33880010006 0xb2400d8ebf0032 0x24d400781630332))) (q (q (w 0x400988f50006 0xca42cb89528033 0x250409383a70e66 0x67c120401b85e6) (w 0x1400d88770b1e 0xe4c6d889930136 0x24d4086895f1282 0x58c00c88f50006)) (q (w 0x160008013001e 0x6fa00dccc90035 0x19c4002401d8dfa 0x160098003126a) (w 0xe3a011c0010645 0x404d831d001a 0x25042c780230452 0x40018935021a)))) (q (q (q (w 0x77c3828caa801b 0x6e40618755023a 0xe440478a25157a 0xbcc2c7800d06da) (w 0x21dc42388151b62 0x3afc42b85310036 0x23d400c8163000a 0x4344a0895f001e)) (q (w 0x40098003126a 0x4c00189350ce2 0x199c1838c1a800b 0xd9c315821f0642) (w 0x3c4af81630a4a 0xc49a810d1282 0xe9c59a80010026 0x249c47a8877024e))) (q (q (w 0xe4c0078199000a 0x36000801312be 0x347463481cb0d69 0x4428486a30746) (w 0xc8433086670b1e 0x141c9800d11ba 0x24d4086894112be 0x400981990006)) (q (w 0x1b1c3ae83aa801b 0x29a403181210f66 0x14c40fb8aab0fb2 0x238c00688571d7e) (w 0xc49a800f02c6 0x249c25b88f512ae 0x1da2006c013000a 0x257c25b8393033e)))))) (q (q (q (q (q (w 0xc49a810d1282 0x36c400289270c0e 0x3c0098163001a 0x3afc03240118002) (w 0x24d4471801110ae 0x249c47a89570006 0x3c0b1800d000a 0x4c49a86710026)) (q (w 0x419040058006 0x3e0008302801b 0x892008c0010429 0x411440198002) (w 0x8e000888c8037 0x2352012c001011d 0x44a440278002 0xae00088b68053))) (q (q (w 0x372016c0010271 0x4003402f8002 0xc60008158800f 0x662019c0010691) (w 0x417a40358002 0xe600081fc806f 0x88a01dc001034d 0x413c403d8002)) (q (w 0x19c400486888003 0xfe00f89348013 0xfa021c0751295 0x11e4af80458ce2) (w 0xae2bd86b70055 0xac018c6710061 0xfc01a8835006e 0x250400280430006)))) (q (q (q (w 0xc022402b8026 0x4c021800112be 0x49c4bf4001800a 0x2dec016839f10ee) (w 0xfc75f88610d6e 0xac00081630006 0x10c00989410af6 0xc01f810d000a)) (q (w 0xae0fc80428003 0xa409f816f004d 0x1adc01681c90402 0xfc2ea80310af6) (w 0x9e002802b0006 0x9c4a980b70061 0xac001803f0026 0xc0058181000a))) (q (q (w 0x2e001803f021a 0x3482013c01f1295 0x154400a4029897e 0x20c40f280d9007a) (w 0x562be857b029e 0x174433182bf0705 0x14e412986230ea6 0x6c1f4801510ae)) (q (w 0x15f40a78db11062 0x56c4af802910ee 0x5c2ea82350bf6 0xfc00989270af6) (w 0x9c000800b02c6 0x204200ac003000a 0x540398d211576 0x2c00988770002))))) (q (q (q (q (w 0x9c01680468003 0x4c0008003000a 0x1600f80088003 0x6001803f0002) (w 0x4001823f11d1 0xfa004c0410003 0x64011400b8006 0xcc01d8039004a)) (q (w 0x6c00640138002 0x28941b6800f02a2 0x734489801d0eb6 0x4005832509ee) (w 0x844af8013106a 0x1c3c32a400d8012 0x994033829f0022 0x341a2822d04d2))) (q (q (w 0x1c8c1e28a25073e 0x734007801d0eb6 0xbcc005832509ee 0x1c4a985fb1226) (w 0x4c41a80090002 0x5b2006c02112be 0x302008c001036a 0x440fd802f1c7e)) (q (w 0x109402584510926 0xb6c6d981df04b6 0x14456d81ab1b4e 0x55c1db881d0b1e) (w 0xc013800d10ee 0x40048007001e 0x844af80130cf2 0x11fc0128e7e800f)))) (w 0x1c35b8293076a 0x4010895f0cf2 0xfa000c00b0ce2 0x8003000a))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h28 h32 h44 h56 h58 h64 h74 h108 h114 h123 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2608639 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3901,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 (R u1 Z842 1) 21),Z1782,Z2657⟩,⟨⟨Z175,Z3984,Z175,Z175⟩,Z1041,Z1957,(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z462,Z4083,Z462,Z462⟩,(R (R Z1234 u96 96) u120 120),(R (R Z2195 u44 44) u59 59),Z3447⟩,⟨Z618,(R u32 Z1516 32),Z2417,Z3665⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3923,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u114 Z925 114),Z1814,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z270 u5 5),Z4005,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1083 21),(R u101 Z2000 101),(R u127 Z3241 127)⟩,⟨⟨Z515,Z4107,Z515,Z515⟩,(R (R Z1339 u74 74) u122 122),(R u101 Z2322 101),Z3512⟩,⟨Z688,(R u32 Z1554 32),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3754⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3944,(R u1 Z92 1),(R u1 Z92 1)⟩,Z962,(R Z1865 u108 108),Z2851⟩,⟨⟨Z333,Z4027,Z333,Z333⟩,(R u21 Z1131 21),Z2044,Z3321⟩,⟨⟨Z543,(R Z4130 u124 124),Z543,Z543⟩,(R Z1391 u123 123),Z2359,Z3577⟩,⟨(R Z723 u74 74),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R u114 Z2577 114),Z3816⟩⟩,⟨⟨⟨Z149,Z3964,Z149,Z149⟩,Z995,(R u37 Z1906 37),(R u121 Z2941 121)⟩,⟨⟨Z400,Z4048,Z400,Z400⟩,(R u85 Z1171 85),(R u121 Z2109 121),Z3380⟩,⟨Z564,(R u85 Z1482 85),Z2382,Z3632⟩,⟨Z804,Z1749,(R Z2619 u59 59),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3906,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 (R u65 Z875 65) 85),Z1796,Z2667⟩,⟨⟨Z179,Z3991,Z179,Z179⟩,(R u85 Z1062 85),(R u37 Z1961 37),Z3187⟩,⟨⟨Z470,Z4089,Z470,Z470⟩,(R u121 Z1274 121),(R (R Z2219 u108 108) u123 123),Z3458⟩,⟨Z647,Z1532,(R u127 Z2424 127),Z3707⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3929,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u114 Z929 114),Z1819,(R Z2778 u50 50)⟩,⟨⟨Z287,(R Z4011 u124 124),Z287,Z287⟩,(R u85 Z1103 85),(R u56 Z2017 56),(R u127 Z3253 127)⟩,⟨⟨Z519,Z4112,Z519,Z519⟩,(R (R Z1362 u25 25) u28 28),Z2332,Z3519⟩,⟨(R Z692 u16 16),(R u32 Z1561 32),Z2476,Z3759⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3949,(R u65 Z116 65),(R u65 Z116 65)⟩,Z970,(R Z1869 u108 108),(R u56 Z2869 56)⟩,⟨⟨Z344,Z4032,Z344,Z344⟩,(R u21 Z1144 21),Z2052,Z3327⟩,⟨⟨Z547,Z4136,Z547,Z547⟩,Z1423,Z2366,Z3604⟩,⟨Z751,Z1659,(R u114 Z2586 114),Z3822⟩⟩,⟨⟨⟨Z156,Z3969,Z156,Z156⟩,(R Z1014 u28 28),(R u37 Z1911 37),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z404,Z4054,Z404,Z404⟩,(R u56 Z1189 56),(R u58 Z2137 58),Z3395⟩,⟨(R (R Z589 u28 28) u44 44),(R u85 Z1493 85),Z2389,Z3641⟩,⟨Z810,(R u114 Z1754 114),Z2639,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3912,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z906 u50 50),Z1800,(R u114 Z2689 114)⟩,⟨⟨Z183,Z3995,Z183,Z183⟩,(R u85 Z1068 85),(R u101 Z1986 101),Z3198⟩,⟨⟨Z474,Z4094,Z474,Z474⟩,Z1305,Z2276,Z3495⟩,⟨Z657,Z1544,(R u127 Z2428 127),Z3719⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3934,(R u65 Z65 65),(R u65 Z65 65)⟩,Z943,(R Z1840 u44 44),Z2799⟩,⟨⟨Z292,Z4017,Z292,Z292⟩,(R u85 Z1108 85),(R u56 Z2023 56),(R u127 (R Z3260 u123 123) 127)⟩,⟨⟨Z525,Z4118,Z525,Z525⟩,(R (R Z1366 u28 28) u59 59),Z2342,Z3525⟩,⟨(R Z697 u16 16),(R u127 Z1595 127),(R Z2484 u108 108),Z3763⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3954,(R u65 Z126 65),(R u65 Z126 65)⟩,Z980,(R u101 Z1889 101),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z372,Z4038,Z372,Z372⟩,(R u85 Z1157 85),(R Z2061 u120 120),Z3338⟩,⟨⟨Z554,Z4149,Z554,Z554⟩,(R (R Z1443 u96 96) u124 124),Z2370,Z3613⟩,⟨Z762,(R u101 (R u65 Z1698 65) 101),(R (R u114 Z2592 114) u122 122),Z3826⟩⟩,⟨⟨⟨Z160,Z3974,Z160,Z160⟩,Z1028,(R u101 Z1934 101),(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨(R u1 Z417 1),Z4059,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u32 Z1199 32),(R (R (R Z2167 u74 74) u108 108) u122 122),Z3417⟩,⟨Z599,(R u32 Z1503 32),(R Z2408 u63 63),Z3651⟩,⟨Z818,(R u114 Z1758 114),(R Z2645 u123 123),Z3875⟩⟩⟩,⟨⟨⟨⟨Z35,Z3918,Z35,Z35⟩,Z921,Z1810,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z187,Z3999,Z187,Z187⟩,(R u21 Z1077 21),(R u101 Z1996 101),(R Z3205 u122 122)⟩,⟨⟨Z480,Z4100,Z480,Z480⟩,Z1325,(R u101 Z2304 101),Z3505⟩,⟨(R Z669 u69 69),(R Z1549 u96 96),(R (R Z2456 u44 44) u64 64),Z3745⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3940,(R Z87 u74 74),(R Z87 u74 74)⟩,Z954,Z1845,(R u56 Z2813 56)⟩,⟨⟨Z300,Z4022,Z300,Z300⟩,(R u85 Z1112 85),Z2029,(R (R (R Z3316 u96 96) u120 120) u124 124)⟩,⟨⟨Z538,Z4124,Z538,Z538⟩,Z1375,Z2348,Z3569⟩,⟨(R Z718 u74 74),(R u127 Z1599 127),(R u121 (R u114 Z2516 114) 121),Z3787⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3959,(R u65 Z130 65),(R u65 Z130 65)⟩,Z984,(R u101 Z1896 101),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z384,Z4043,Z384,Z384⟩,(R u85 Z1167 85),(R u121 Z2096 121),Z3352⟩,⟨⟨Z558,(R Z4157 u124 124),Z558,Z558⟩,(R u21 Z1461 21),Z2374,Z3617⟩,⟨Z773,Z1727,Z2613,Z3831⟩⟩,⟨⟨⟨Z164,Z3979,Z164,Z164⟩,Z1037,(R u101 Z1938 101),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨(R u65 Z447 65),Z4079,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1214,Z2188,Z3434⟩,⟨(R (R Z614 u74 74) u108 108),(R u32 Z1512 32),Z2413,Z3658⟩,⟨(R Z827 u96 96),Z1771,(R u56 Z2653 56),Z3897⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3902,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 (R u65 Z862 65) 85),Z1785,(R u56 Z2664 56)⟩,⟨⟨Z176,Z3985,Z176,Z176⟩,(R u21 Z1044 21),Z1958,Z3158⟩,⟨⟨Z463,Z4084,Z463,Z463⟩,(R u121 Z1265 121),(R (R Z2196 u41 41) u59 59),Z3449⟩,⟨(R Z642 u5 5),Z1517,(R u127 Z2418 127),Z3666⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3924,(R u1 Z41 1),(R u1 Z41 1)⟩,Z926,Z1815,Z2753⟩,⟨⟨Z284,Z4006,Z284,Z284⟩,(R u21 Z1084 21),Z2009,(R u127 Z3245 127)⟩,⟨⟨Z516,Z4108,Z516,Z516⟩,(R (R Z1340 u74 74) u122 122),Z2325,Z3514⟩,⟨Z689,(R u32 Z1556 32),Z2465,Z3755⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3945,(R u1 Z102 1),(R u1 Z102 1)⟩,Z967,(R Z1866 u108 108),(R u127 Z2852 127)⟩,⟨⟨Z334,Z4028,Z334,Z334⟩,(R u21 Z1133 21),Z2046,Z3322⟩,⟨⟨Z544,Z4131,Z544,Z544⟩,(R Z1392 u123 123),Z2361,Z3578⟩,⟨Z724,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R u114 Z2579 114),Z3817⟩⟩,⟨⟨⟨Z150,Z3965,Z150,Z150⟩,(R Z1010 u28 28),(R u37 Z1907 37),(R u121 Z2942 121)⟩,⟨⟨Z401,Z4051,Z401,Z401⟩,Z1180,Z2112,Z3384⟩,⟨Z565,(R u85 Z1484 85),Z2383,Z3633⟩,⟨Z805,(R u114 Z1750 114),Z2626,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3907,(R u65 Z23 65),(R u65 Z23 65)⟩,Z883,Z1797,(R u114 Z2676 114)⟩,⟨⟨Z180,Z3992,Z180,Z180⟩,(R u85 Z1064 85),(R u37 Z1969 37),Z3188⟩,⟨⟨Z471,Z4090,Z471,Z471⟩,(R u121 Z1277 121),(R (R Z2220 u108 108) u123 123),Z3467⟩,⟨Z648,Z1533,(R u127 Z2425 127),Z3708⟩⟩,⟨⟨⟨Z61,Z3930,Z61,Z61⟩,Z930,Z1822,(R u114 Z2796 114)⟩,⟨⟨Z288,(R Z4012 u124 124),Z288,Z288⟩,(R u85 Z1104 85),(R u56 Z2019 56),(R u127 Z3257 127)⟩,⟨⟨Z520,Z4114,Z520,Z520⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2333,Z3521⟩,⟨(R Z693 u16 16),(R Z1579 u63 63),Z2477,Z3760⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3950,(R u65 Z117 65),(R u65 Z117 65)⟩,Z971,(R Z1870 u108 108),(R u56 Z2872 56)⟩,⟨⟨Z346,Z4034,Z346,Z346⟩,(R u21 Z1145 21),Z2055,Z3328⟩,⟨⟨Z548,(R Z4138 u124 124),Z548,Z548⟩,Z1428,Z2367,Z3608⟩,⟨Z756,(R u37 (R u1 Z1666 1) 37),(R (R u114 Z2588 114) u122 122),Z3823⟩⟩,⟨⟨⟨Z157,Z3970,Z157,Z157⟩,(R Z1015 u28 28),(R u37 Z1913 37),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z405,Z4055,Z405,Z405⟩,(R u56 (R u32 Z1191 32) 56),(R (R Z2139 u41 41) u44 44),Z3399⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1496,Z2391,Z3644⟩,⟨Z812,(R u114 Z1755 114),(R Z2641 u123 123),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3913,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z907 u50 50),Z1801,(R (R Z2698 u120 120) u124 124)⟩,⟨⟨Z184,Z3996,Z184,Z184⟩,(R u85 Z1073 85),(R u101 Z1987 101),Z3199⟩,⟨⟨Z475,(R Z4097 u124 124),Z475,Z475⟩,(R (R Z1309 u25 25) u28 28),(R u37 Z2278 37),Z3496⟩,⟨Z660,Z1545,Z2430,Z3721⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3935,(R u65 Z67 65),(R u65 Z67 65)⟩,Z944,(R Z1842 u44 44),(R Z2803 u120 120)⟩,⟨⟨Z293,Z4018,Z293,Z293⟩,(R u85 Z1109 85),(R u56 Z2025 56),(R u127 (R Z3262 u123 123) 127)⟩,⟨⟨Z528,Z4119,Z528,Z528⟩,(R (R Z1367 u25 25) u59 59),Z2343,Z3528⟩,⟨Z700,Z1596,Z2485,Z3764⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3955,(R u65 Z127 65),(R u65 Z127 65)⟩,Z981,(R u101 Z1891 101),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨(R Z378 u16 16),Z4039,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u85 Z1158 85),(R Z2062 u120 120),Z3339⟩,⟨⟨Z555,(R Z4151 u124 124),Z555,Z555⟩,(R (R Z1445 u96 96) u124 124),Z2371,Z3614⟩,⟨Z763,(R u101 (R u65 Z1703 65) 101),(R (R u114 Z2593 114) u122 122),Z3828⟩⟩,⟨⟨⟨Z161,Z3975,Z161,Z161⟩,Z1029,(R u101 Z1935 101),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨(R (R Z429 u25 25) u41 41),Z4060,(R (R Z429 u25 25) u41 41),(R (R Z429 u25 25) u41 41)⟩,(R u56 (R u32 Z1200 32) 56),(R (R Z2168 u74 74) u122 122),Z3427⟩,⟨Z608,(R u32 Z1504 32),Z2409,Z3652⟩,⟨Z821,Z1760,(R Z2646 u123 123),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3920,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u114 Z922 114),Z1811,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z191,Z4000,Z191,Z191⟩,(R u21 Z1078 21),(R u101 Z1997 101),(R Z3206 u122 122)⟩,⟨⟨Z484,Z4103,Z484,Z484⟩,(R Z1336 u122 122),(R u101 Z2310 101),Z3506⟩,⟨(R Z670 u69 69),(R Z1550 u96 96),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3746⟩⟩,⟨⟨⟨Z88,Z3941,Z88,Z88⟩,Z956,Z1850,(R Z2832 u63 63)⟩,⟨⟨(R Z322 u5 5),Z4023,(R Z322 u5 5),(R Z322 u5 5)⟩,Z1128,(R u56 Z2030 56),Z3317⟩,⟨⟨Z539,Z4126,Z539,Z539⟩,Z1384,Z2354,Z3570⟩,⟨(R Z719 u74 74),(R Z1600 u96 96),(R u114 Z2571 114),Z3789⟩⟩,⟨⟨⟨Z139,Z3961,Z139,Z139⟩,Z985,(R u101 Z1901 101),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z387,Z4044,Z387,Z387⟩,(R u85 Z1168 85),(R u121 Z2100 121),Z3353⟩,⟨⟨Z559,Z4158,Z559,Z559⟩,(R u85 Z1475 85),Z2375,Z3618⟩,⟨Z774,(R Z1733 u50 50),(R (R Z2615 u49 49) u59 59),Z3832⟩⟩,⟨⟨⟨Z172,Z3981,Z172,Z172⟩,Z1038,(R u101 Z1939 101),(R u121 Z3137 121)⟩,⟨⟨(R u65 Z450 65),Z4080,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1220,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3436⟩,⟨(R (R Z615 u74 74) u108 108),(R u32 Z1513 32),(R u127 Z2414 127),Z3660⟩,⟨(R Z829 u96 96),Z1773,(R u56 Z2654 56),Z3898⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3904,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 (R u65 Z868 65) 85),Z1787,(R u56 Z2665 56)⟩,⟨⟨Z177,Z3986,Z177,Z177⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1959 37),Z3178⟩,⟨⟨Z465,Z4085,Z465,Z465⟩,(R u121 Z1268 121),Z2214,Z3452⟩,⟨(R Z644 u5 5),Z1520,(R u127 Z2420 127),Z3668⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3926,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u114 Z927 114),Z1817,(R u56 Z2767 56)⟩,⟨⟨Z285,Z4007,Z285,Z285⟩,(R u21 Z1085 21),Z2011,(R u127 Z3246 127)⟩,⟨⟨Z517,Z4109,Z517,Z517⟩,Z1341,Z2329,Z3515⟩,⟨Z690,(R u32 Z1558 32),Z2471,Z3756⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3947,(R u1 Z103 1),(R u1 Z103 1)⟩,Z968,Z1867,(R Z2855 u120 120)⟩,⟨⟨Z335,Z4029,Z335,Z335⟩,(R u21 Z1140 21),Z2048,Z3323⟩,⟨⟨Z545,Z4134,Z545,Z545⟩,(R Z1393 u123 123),Z2362,Z3579⟩,⟨Z743,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R u114 Z2580 114),Z3818⟩⟩,⟨⟨⟨Z151,Z3967,Z151,Z151⟩,(R Z1011 u28 28),(R u37 Z1908 37),(R u121 Z2943 121)⟩,⟨⟨Z402,Z4052,Z402,Z402⟩,Z1182,Z2117,Z3388⟩,⟨Z567,(R u85 Z1487 85),Z2386,Z3635⟩,⟨Z807,(R u114 Z1752 114),Z2627,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3908,(R u65 Z25 65),(R u65 Z25 65)⟩,Z894,Z1798,(R u114 Z2677 114)⟩,⟨⟨Z181,Z3993,Z181,Z181⟩,(R u85 Z1065 85),(R u37 Z1972 37),Z3192⟩,⟨⟨Z472,Z4092,Z472,Z472⟩,(R u121 Z1280 121),(R (R Z2221 u108 108) u123 123),Z3488⟩,⟨Z654,Z1536,Z2426,Z3715⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3931,(R u65 Z62 65),(R u65 Z62 65)⟩,Z936,Z1825,(R u114 Z2797 114)⟩,⟨⟨Z290,Z4013,Z290,Z290⟩,(R u85 Z1106 85),Z2020,(R u127 (R Z3258 u123 123) 127)⟩,⟨⟨Z521,Z4115,Z521,Z521⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2340,Z3522⟩,⟨(R Z694 u16 16),Z1591,(R Z2482 u108 108),Z3761⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3951,(R u65 Z118 65),(R u65 Z118 65)⟩,Z972,(R u37 Z1873 37),(R u56 Z2875 56)⟩,⟨⟨(R Z349 u69 69),Z4036,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1154,(R Z2058 u120 120),Z3335⟩,⟨⟨Z550,Z4139,Z550,Z550⟩,Z1434,Z2368,Z3610⟩,⟨Z757,(R u37 (R u1 Z1672 1) 37),(R (R u114 Z2589 114) u122 122),Z3824⟩⟩,⟨⟨⟨Z158,Z3971,Z158,Z158⟩,Z1016,(R u101 Z1932 101),(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨Z406,Z4056,Z406,Z406⟩,(R u32 Z1193 32),(R (R Z2164 u108 108) u122 122),Z3403⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1500,Z2395,Z3645⟩,⟨Z814,Z1756,(R Z2642 u123 123),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3915 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z908 u50 50),Z1808,Z2700⟩,⟨⟨Z185,Z3997,Z185,Z185⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1988 101),Z3200⟩,⟨⟨Z476,(R Z4098 u124 124),Z476,Z476⟩,Z1316,(R u37 Z2285 37),Z3500⟩,⟨(R Z665 u69 69),Z1546,Z2435,Z3722⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3937 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,Z945,(R Z1843 u44 44),Z2806⟩,⟨⟨(R Z296 u69 69),Z4020,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1110 85),Z2026,(R u127 (R Z3263 u123 123) 127)⟩,⟨⟨Z531,(R Z4121 u124 124),Z531,Z531⟩,Z1372,Z2344,Z3543⟩,⟨Z701,(R u127 Z1597 127),(R Z2486 u108 108),Z3784⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3956,(R u65 Z128 65),(R u65 Z128 65)⟩,Z982,(R u101 Z1894 101),(R u56 Z2882 56)⟩,⟨⟨(R Z379 u16 16),Z4040,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u85 Z1159 85),(R Z2063 u120 120),Z3341⟩,⟨⟨Z556,Z4152,Z556,Z556⟩,(R (R Z1446 u96 96) u124 124),Z2372,Z3615⟩,⟨Z768,Z1712,Z2594,Z3829⟩⟩,⟨⟨⟨Z162,Z3976,Z162,Z162⟩,Z1031,(R u101 Z1936 101),(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨(R u65 Z443 65),(R Z4062 u124 124),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u56 Z1201 56),(R (R (R Z2169 u74 74) u108 108) u122 122),Z3432⟩,⟨(R Z612 u74 74),Z1506,(R u127 Z2411 127),Z3654⟩,⟨(R Z824 u96 96),Z1765,Z2647,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3921,(R u1 Z37 1),(R u1 Z37 1)⟩,Z923,Z1812,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z192,Z4003,Z192,Z192⟩,(R u21 Z1080 21),(R u101 Z1998 101),(R Z3207 u122 122)⟩,⟨⟨Z512,Z4104,Z512,Z512⟩,(R (R Z1337 u74 74) u122 122),(R u101 Z2311 101),Z3508⟩,⟨Z671,(R Z1552 u96 96),(R (R Z2459 u16 16) u64 64),Z3752⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3942,(R u1 Z90 1),(R u1 Z90 1)⟩,Z957,Z1854,(R u127 Z2849 127)⟩,⟨⟨(R Z326 u5 5),Z4024,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1129,(R u56 Z2031 56),Z3318⟩,⟨⟨Z541,Z4127,Z541,Z541⟩,(R Z1389 u123 123),Z2356,Z3572⟩,⟨(R Z720 u74 74),(R u32 (R (R Z1627 u16 16) u28 28) 32),(R u114 Z2573 114),Z3792⟩⟩,⟨⟨⟨Z141,Z3962,Z141,Z141⟩,Z988,(R u101 (R Z1904 u69 69) 101),(R u121 Z2939 121)⟩,⟨⟨Z396,Z4045,Z396,Z396⟩,(R u85 Z1169 85),(R u121 Z2102 121),Z3359⟩,⟨⟨Z560,Z4159,Z560,Z560⟩,(R u85 Z1478 85),Z2377,Z3619⟩,⟨Z775,(R Z1735 u50 50),(R (R Z2616 u49 49) u59 59),Z3854⟩⟩,⟨⟨⟨Z173,Z3982,Z173,Z173⟩,Z1039,(R u101 Z1940 101),(R u121 Z3138 121)⟩,⟨⟨(R Z455 u74 74),Z4081,(R Z455 u74 74),(R Z455 u74 74)⟩,(R (R Z1230 u96 96) u120 120),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3437⟩,⟨(R Z616 u108 108),(R u32 Z1514 32),Z2415,Z3661⟩,⟨Z830,Z1774,Z2655,Z3899⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3905,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 (R u65 Z873 65) 85),Z1788,(R u56 Z2666 56)⟩,⟨⟨Z178,Z3989,Z178,Z178⟩,(R u85 Z1060 85),(R u37 Z1960 37),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z466,Z4086,Z466,Z466⟩,(R u121 Z1271 121),(R (R Z2217 u108 108) u123 123),Z3456⟩,⟨Z645,Z1525,Z2421,Z3670⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3928,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u114 Z928 114),Z1818,(R u56 Z2768 56)⟩,⟨⟨Z286,Z4008,Z286,Z286⟩,Z1102,Z2016,(R u127 Z3251 127)⟩,⟨⟨Z518,(R Z4111 u124 124),Z518,Z518⟩,Z1358,Z2330,Z3517⟩,⟨Z691,(R u32 Z1559 32),Z2475,Z3758⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3948,(R u1 Z104 1),(R u1 Z104 1)⟩,Z969,(R Z1868 u108 108),(R u56 Z2863 56)⟩,⟨⟨Z343,(R Z4031 u124 124),Z343,Z343⟩,(R u21 Z1142 21),Z2050,Z3325⟩,⟨⟨Z546,Z4135,Z546,Z546⟩,Z1422,Z2365,Z3602⟩,⟨(R Z747 u16 16),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R u114 Z2583 114),Z3820⟩⟩,⟨⟨⟨Z155,Z3968,Z155,Z155⟩,(R Z1013 u28 28),(R u37 Z1910 37),(R u121 Z2944 121)⟩,⟨⟨Z403,Z4053,Z403,Z403⟩,(R u32 Z1187 32),(R u58 Z2136 58),Z3394⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u85 Z1490 85),Z2387,Z3639⟩,⟨Z808,Z1753,Z2630,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3909,(R u65 Z26 65),(R u65 Z26 65)⟩,Z897,Z1799,Z2683⟩,⟨⟨Z182,Z3994,Z182,Z182⟩,(R u85 Z1066 85),(R u101 Z1985 101),Z3193⟩,⟨⟨Z473,Z4093,Z473,Z473⟩,Z1288,(R Z2222 u123 123),Z3491⟩,⟨Z656,Z1543,(R u127 Z2427 127),Z3716⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3933,(R u65 Z64 65),(R u65 Z64 65)⟩,Z941,(R Z1839 u44 44),(R u114 Z2798 114)⟩,⟨⟨Z291,Z4014,Z291,Z291⟩,(R u85 Z1107 85),Z2022,(R u127 (R Z3259 u123 123) 127)⟩,⟨⟨Z522,Z4117,Z522,Z522⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2341,Z3524⟩,⟨(R Z695 u16 16),(R u127 Z1592 127),(R Z2483 u108 108),Z3762⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3952,(R u65 Z125 65),(R u65 Z125 65)⟩,Z979,(R u37 (R Z1888 u5 5) 37),(R u56 Z2878 56)⟩,⟨⟨(R Z352 u69 69),Z4037,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1156 85),(R Z2060 u120 120),Z3337⟩,⟨⟨Z551,Z4148,Z551,Z551⟩,(R (R Z1442 u96 96) u124 124),Z2369,Z3612⟩,⟨Z761,(R u101 (R u65 Z1692 65) 101),(R (R u114 Z2591 114) u122 122),Z3825⟩⟩,⟨⟨⟨Z159,Z3972,Z159,Z159⟩,Z1017,(R u101 Z1933 101),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨(R u1 Z408 1),Z4058,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u56 (R u32 Z1197 32) 56),(R (R (R Z2166 u74 74) u108 108) u122 122),Z3412⟩,⟨Z597,(R u32 Z1501 32),Z2400,Z3649⟩,⟨Z816,(R u114 Z1757 114),(R Z2644 u123 123),Z3874⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3916,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z920,Z1809,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z186,Z3998,Z186,Z186⟩,Z1076,(R u101 Z1995 101),Z3204⟩,⟨⟨Z477,Z4099,Z477,Z477⟩,Z1319,(R u37 Z2291 37),Z3501⟩,⟨(R Z668 u69 69),(R Z1547 u96 96),Z2437,Z3724⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3938,(R u65 Z71 65),(R u65 Z71 65)⟩,Z946,(R Z1844 u44 44),(R u56 Z2812 56)⟩,⟨⟨(R Z298 u69 69),Z4021,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1111 85),(R u56 Z2028 56),(R u127 Z3293 127)⟩,⟨⟨Z532,Z4122,Z532,Z532⟩,Z1373,Z2345,Z3564⟩,⟨Z717,(R u127 Z1598 127),(R Z2487 u108 108),Z3786⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3958 u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,Z983,(R u101 Z1895 101),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z381,Z4041,Z381,Z381⟩,(R u85 Z1166 85),(R u121 Z2093 121),Z3351⟩,⟨⟨Z557,(R Z4156 u124 124),Z557,Z557⟩,(R u21 Z1449 21),Z2373,Z3616⟩,⟨Z772,Z1723,Z2604,Z3830⟩⟩,⟨⟨⟨Z163,(R Z3978 u124 124),Z163,Z163⟩,Z1036,(R u101 Z1937 101),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨(R u65 Z446 65),Z4063,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u56 (R u32 Z1202 32) 56),Z2170,Z3433⟩,⟨(R (R Z613 u74 74) u108 108),(R u32 Z1511 32),Z2412,Z3656⟩,⟨(R Z826 u96 96),Z1770,(R u56 Z2652 56),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3922,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u114 Z924 114),Z1813,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z193,Z4004,Z193,Z193⟩,(R u21 Z1081 21),(R u101 Z1999 101),(R Z3209 u122 122)⟩,⟨⟨Z513,Z4105,Z513,Z513⟩,(R (R Z1338 u74 74) u122 122),(R u101 Z2320 101),Z3510⟩,⟨Z677,Z1553,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3753⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3943,(R u1 Z91 1),(R u1 Z91 1)⟩,Z959,Z1863,(R u127 Z2850 127)⟩,⟨⟨Z331,Z4025,Z331,Z331⟩,(R u21 Z1130 21),Z2042,Z3319⟩,⟨⟨Z542,Z4128,Z542,Z542⟩,(R Z1390 u123 123),Z2358,Z3574⟩,⟨(R Z722 u74 74),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u114 Z2574 114),Z3810⟩⟩,⟨⟨⟨Z148,Z3963,Z148,Z148⟩,Z989,Z1905,(R u121 Z2940 121)⟩,⟨⟨Z399,(R Z4047 u124 124),Z399,Z399⟩,(R u85 Z1170 85),(R u121 Z2106 121),Z3372⟩,⟨⟨Z562,(R Z4165 u124 124),Z562,Z562⟩,(R u85 Z1481 85),Z2379,Z3620⟩,⟨Z776,(R Z1737 u50 50),(R (R Z2618 u49 49) u59 59),Z3858⟩⟩,⟨⟨⟨Z174,Z3983,Z174,Z174⟩,Z1040,(R u101 Z1941 101),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z460,Z4082,Z460,Z460⟩,(R (R Z1233 u96 96) u120 120),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3439⟩,⟨(R (R Z617 u74 74) u108 108),(R u32 Z1515 32),(R u127 Z2416 127),Z3663⟩,⟨(R u21 (R u1 Z836 1) 21),Z1775,Z2656,Z3900⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
