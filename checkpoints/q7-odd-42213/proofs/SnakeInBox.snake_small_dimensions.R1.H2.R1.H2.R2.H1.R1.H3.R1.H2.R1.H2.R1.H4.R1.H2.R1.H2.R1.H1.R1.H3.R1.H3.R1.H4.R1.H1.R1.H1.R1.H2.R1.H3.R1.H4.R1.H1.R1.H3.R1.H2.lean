import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s2742718 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3539297) (lf 155653) (lf 155653)) (lf 3288653861) (lf 1794255) (lf 9298226494919463764140)) (node (node (lf 42333143965709) (lf 13087408144) (lf 42333143965709) (lf 42333143965709)) (lf 62126769446957) (lf 1761491) (lf 1859763)) (node (node (lf 12147925125) (lf 16644333688) (lf 12147925125) (lf 12147925125)) (lf 35738221912093) (lf 53332689936415) (lf 141304358904001)) (node (node (lf 18144022470673) (lf 138553498501216) (lf 18144022470673) (lf 18144022470673)) (lf 12953559217) (lf 13208364209366475784230) (lf 3457325))) (node (node (node (lf 872488965) (lf 3309933) (lf 872488965) (lf 872488965)) (lf 1433763) (lf 15906480269) (lf 140203907735727)) (node (node (lf 113810124972175) (lf 13087506460) (lf 113810124972175) (lf 113810124972175)) (lf 1466419) (lf 47834326425623) (lf 8523849851)) (node (node (lf 963857191810515078) (lf 138550545711156) (lf 963857191810515078) (lf 963857191810515078)) (lf 103915996946589) (lf 123710025162911) (lf 9482761497348356702400)) (node (node (lf 106113677910161) (lf 16108052592) (lf 106113677910161) (lf 106113677910161)) (lf 1679557) (lf 7584161895) (lf 3522875))) (node (node (node (lf 1105927) (lf 3539315) (lf 1105927) (lf 1105927)) (lf 15906250925) (lf 16040845519) (lf 13577312605488242360368)) (node (node (lf 1204243) (lf 117658348077086) (lf 1204243) (lf 1204243)) (lf 1387141674136010772) (lf 1827035) (lf 1711436586065690684)) (node (node (lf 120407194820755) (lf 15033172035) (lf 120407194820755) (lf 120407194820755)) (lf 69823350956079) (lf 6510223393) (lf 3178761)) (node (lf 811043) (lf 15503843527) (lf 16712081641) (lf 3211591))) (node (node (node (lf 13355901063) (lf 3506557) (lf 13355901063) (lf 13355901063)) (lf 91277957943850287122137102) (lf 132505178595473) (lf 9445818463007429755056)) (node (node (lf 29139004465157) (lf 1335363) (lf 29139004465157) (lf 29139004465157)) (lf 12819341499) (lf 16980385997) (lf 141304358887647)) (node (node (lf 10537312397) (lf 17047249022) (lf 10537312397) (lf 10537312397)) (lf 140200551768223) (lf 13134568226422340206628) (lf 3359007)) (node (lf 125906229436549) (lf 15638077637) (lf 68727060930605) (lf 3490135)))) (node (node (node (node (lf 9518817198302440767492) (lf 3424613) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1333091880531165192) (lf 1679437) (lf 62129856897071)) (node (node (lf 95118293082253) (lf 126453501706256) (lf 95118293082253) (lf 95118293082253)) (lf 62126769446929) (lf 14430134419) (lf 16712130791)) (node (node (lf 2080563207) (lf 17046986878) (lf 2080563207) (lf 2080563207)) (lf 68723570810925) (lf 69825364451359) (lf 141304224751809)) (node (node (lf 53328528793617) (lf 15772450916) (lf 53328528793617) (lf 53328528793617)) (lf 9445602264933595480224) (lf 131407143297191) (lf 3391797))) (node (node (node (lf 2483200005) (lf 3285391) (lf 2483200005) (lf 2483200005)) (lf 1925307) (lf 7449747535) (lf 131407143362735)) (node (node (lf 927837190414786694) (lf 126454307012636) (lf 927837190414786694) (lf 927837190414786694)) (lf 483379) (lf 1108007568553951430) (lf 8523833403)) (node (node (lf 1319061) (lf 117660629778496) (lf 1319061) (lf 1319061)) (lf 9298023808194401697964) (lf 140202699612375) (lf 3252619)) (node (node (lf 12953329821) (lf 16913358972) (lf 12953329821) (lf 12953329821)) (lf 1613957) (lf 8121032805) (lf 3375425))) (node (node (node (lf 4764852231) (lf 3424633) (lf 4764852231) (lf 4764852231)) (lf 12684992653) (lf 1712209) (lf 132507192074449)) (node (node (lf 5570224147) (lf 10604077086) (lf 5570224147) (lf 5570224147)) (lf 170427658059798) (lf 16846151899) (lf 17249050813)) (node (node (lf 981886983952621714) (lf 15435874371) (lf 981886983952621714) (lf 981886983952621714)) (lf 69823216705567) (lf 123710025113761) (lf 3490067)) (node (lf 1859747) (lf 15503777927) (lf 909419) (lf 3162443))) (node (node (node (lf 1140924423) (lf 3408255) (lf 1140924423) (lf 1140924423)) (lf 12819226791) (lf 132506252353741) (lf 811091)) (node (node (lf 1220755) (lf 15033172003) (lf 1220755) (lf 1220755)) (lf 16845856923) (lf 1679517) (lf 9445881521099733975230)) (node (node (lf 86441664369572614550765582) (lf 14362173526) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 35738356260913) (lf 1062977070778040516) (lf 3375401)) (node (lf 1026919682161262724) (lf 114362498449544) (lf 110016824881924623630434348) (lf 3227993)))) (node (node (node (node (lf 1597573) (lf 3408231) (lf 1597573) (lf 1597573)) (lf 1333122667527831560) (lf 14027432133) (lf 69826438291503)) (node (node (lf 918828892453707908) (lf 138548129792016) (lf 918828892453707908) (lf 918828892453707908)) (lf 132503030849681) (lf 14094467220) (lf 16577781975)) (node (node (lf 10256777031044682629126) (lf 117659824472116) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 95509714816837451367415836) (lf 69825364353055) (lf 141303956250849)) (node (node (lf 53330676293661) (lf 139653278580836) (lf 53330676293661) (lf 53330676293661)) (lf 680003) (lf 9076843046387410583718) (lf 3522869))) (node (node (node (lf 11074084997) (lf 3441009) (lf 11074084997) (lf 11074084997)) (lf 4094042157) (lf 7449731087) (lf 9372026984762365821102)) (node (node (lf 26940249612297) (lf 138548935098396) (lf 26940249612297) (lf 26940249612297)) (lf 12550824083) (lf 1108007568553853078) (lf 16980598971)) (node (node (lf 17044376608787) (lf 12885778496) (lf 17044376608787) (lf 17044376608787)) (lf 1564735) (lf 122609976598687) (lf 3326211)) (node (node (lf 15100813457) (lf 138554572243056) (lf 15100813457) (lf 15100813457)) (lf 125907840311429) (lf 136904835916005) (lf 3506497))) (node (node (node (lf 9597689991) (lf 3539321) (lf 9597689991) (lf 9597689991)) (lf 4228259887) (lf 53331750395921) (lf 141303419347153)) (node (node (lf 12013707411) (lf 138549069316126) (lf 12013707411) (lf 12013707411)) (lf 2039989) (lf 16980386011) (lf 69827243663455)) (node (node (lf 33537051025429) (lf 1925315) (lf 33537051025429) (lf 33537051025429)) (lf 69823216607263) (lf 1859683) (lf 3277079)) (node (lf 3557072901) (lf 127008023044231) (lf 1958123) (lf 3342667))) (node (node (node (lf 9731907719) (lf 3539327) (lf 9731907719) (lf 9731907719)) (lf 16040583343) (lf 15101206673) (lf 2056439)) (node (node (lf 10537312389) (lf 15435874339) (lf 10537312389) (lf 10537312389)) (lf 35738222026781) (lf 1826911) (lf 141304359002361)) (node (node (lf 105014032031895) (lf 138552827412566) (lf 105014032031895) (lf 105014032031895)) (lf 1441187619047702560) (lf 1062977070777794724) (lf 3506473)) (node (lf 319495) (lf 127557309071496) (lf 132507057823917) (lf 3539291)))) (node (node (node (node (lf 1335443) (lf 3539303) (lf 1335443) (lf 1335443)) (lf 1433773) (lf 15906480325) (lf 140203907735783)) (node (node (lf 9961593105863934074886) (lf 10940022812) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 132504104607889) (lf 6376054807) (lf 16712130793)) (node (node (lf 14429708439) (lf 12080472116) (lf 14429708439) (lf 14429708439)) (lf 139101174472885) (lf 140202833862875) (lf 9482770506747171700928)) (node (node (lf 123705863954589) (lf 136354877866086) (lf 123705863954589) (lf 123705863954589)) (lf 1728707) (lf 62129454243941) (lf 3473719))) (node (node (node (lf 13221601413) (lf 3539313) (lf 13221601413) (lf 13221601413)) (lf 90673421238059478307602444) (lf 14027448463) (lf 62129856946225)) (node (node (lf 7674638247921714299016) (lf 98966650126366) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1387141674136125476) (lf 23086432342) (lf 68727732019261)) (node (node (lf 87421711769747) (lf 138551351017536) (lf 87421711769747) (lf 87421711769747)) (lf 4362592303) (lf 9371954918371161129118) (lf 3482023)) (node (node (lf 1335331) (lf 139654889193596) (lf 1335331) (lf 1335331)) (lf 56630687883271) (lf 16712016103) (lf 3260741))) (node (node (node (lf 10134610055) (lf 3391869) (lf 10134610055) (lf 10134610055)) (lf 7449468967) (lf 16174948559) (lf 9445818464107210014896)) (node (node (lf 14161240211) (lf 12885426211) (lf 14161240211) (lf 14161240211)) (lf 4228341811) (lf 16980336797) (lf 1720444884831944766)) (node (node (lf 10478020865789331144716) (lf 16644595832) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 106115691307167) (lf 8634112179769926238370) (lf 3391773)) (node (lf 55528894275589) (lf 13356277897) (lf 68727060930661) (lf 3359063))) (node (node (node (lf 1122437) (lf 10939924496) (lf 1122437) (lf 1122437)) (lf 7583703087) (lf 1728595) (lf 2056419)) (node (node (lf 1220741) (lf 1925283) (lf 1220741) (lf 1220741)) (lf 68723570860061) (lf 53332690001999) (lf 141304358969585)) (node (node (lf 8191210140627843104918) (lf 15033262176) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12953575601) (lf 13208364209916567371846) (lf 3244331)) (node (lf 6912532487) (lf 1679555) (lf 139104127590573) (lf 3408225))))) (node (node (node (node (node (lf 286725) (lf 3309923) (lf 286725) (lf 286725)) (lf 2617548809) (lf 1925327) (lf 1957999)) (node (node (lf 24740957888517) (lf 117657408552976) (lf 24740957888517) (lf 24740957888517)) (lf 4362477585) (lf 1794259) (lf 1728691)) (node (node (lf 1237015) (lf 16912449571) (lf 1237015) (lf 1237015)) (lf 68723839311917) (lf 69825498701855) (lf 141304358772929)) (node (node (lf 35736342749213) (lf 139653010145376) (lf 35736342749213) (lf 35736342749213)) (lf 17248559293) (lf 131407277777063) (lf 3457327))) (node (node (node (lf 1409359877) (lf 3342701) (lf 1409359877) (lf 1409359877)) (lf 1532079) (lf 1695823) (lf 132507191861423)) (node (node (lf 113811198713999) (lf 117658213859356) (lf 113811198713999) (lf 113811198713999)) (lf 434227) (lf 52232641372183) (lf 8389615707)) (node (node (lf 1237141) (lf 139650057355316) (lf 1237141) (lf 1237141)) (lf 139100905971885) (lf 140202833862863) (lf 3162371)) (node (node (lf 123705863954577) (lf 16643981419) (lf 123705863954577) (lf 123705863954577)) (lf 15369609413) (lf 8121032807) (lf 3277117))) (node (node (node (lf 1543577607) (lf 3252619) (lf 1543577607) (lf 1543577607)) (lf 12684992677) (lf 14966972559) (lf 13577312604388730732592)) (node (node (lf 1543675923) (lf 123155906297886) (lf 1543675923) (lf 1543675923)) (lf 846776247694688404) (lf 2056411) (lf 208915598770236)) (node (node (lf 981871590655615122) (lf 15033983072) (lf 981871590655615122) (lf 981871590655615122)) (lf 69823350956063) (lf 1585320401457250336) (lf 3293449)) (node (lf 1351843) (lf 13893165191) (lf 1117024664621465828) (lf 3227975))) (node (node (node (lf 13356032135) (lf 3539325) (lf 13356032135) (lf 13356032135)) (lf 11879702695) (lf 15101206733) (lf 1007715)) (node (node (lf 1243008891726479364) (lf 1597603) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 12685107355) (lf 15101173917) (lf 141304358887615)) (node (node (lf 6936696433977169445004) (lf 123159664394326) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 864796144299262110) (lf 13134550210374361710628) (lf 3490079)) (node (lf 810742502000967812) (lf 14027366537) (lf 68726792429645) (lf 3539287)))) (node (node (node (node (lf 1106053) (lf 3457381) (lf 1106053) (lf 1106053)) (lf 1333122667527847972) (lf 5436448837) (lf 69826572574799)) (node (node (lf 112710479126669) (lf 15771762704) (lf 112710479126669) (lf 112710479126669)) (lf 91882494649641645491191824) (lf 14698569875) (lf 16712130775)) (node (node (lf 47830836371463) (lf 105565196386356) (lf 47830836371463) (lf 47830836371463)) (lf 68723570810909) (lf 69825364418639) (lf 141304224686305)) (node (node (lf 53330676293663) (lf 131956697071716) (lf 53330676293663) (lf 53330676293663)) (lf 1597507) (lf 9076870068535266394310) (lf 3424565))) (node (node (node (lf 4630683653) (lf 3342703) (lf 4630683653) (lf 4630683653)) (lf 1053944579064430754) (lf 6375989319) (lf 140203773255855)) (node (node (lf 927837191354318991) (lf 15771861020) (lf 927837191354318991) (lf 927837191354318991)) (lf 417811) (lf 999917328870719638) (lf 8255135803)) (node (node (lf 1220745) (lf 123158187999296) (lf 1220745) (lf 1220745)) (lf 9298023808194401697948) (lf 122610245099679) (lf 3260675)) (node (node (lf 15100813469) (lf 17046683755) (lf 15100813469) (lf 15100813469)) (lf 15369543813) (lf 8121098345) (lf 3408193))) (node (node (node (lf 2617434119) (lf 3449251) (lf 2617434119) (lf 2617434119)) (lf 15906349229) (lf 62128917192783) (lf 141303419363537)) (node (node (lf 82814444134824463330082835) (lf 15771877406) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 170428463366166) (lf 14967070875) (lf 16980484285)) (node (node (lf 1286173) (lf 15436636262) (lf 1286173) (lf 1286173)) (lf 4228243487) (lf 17248821457) (lf 3178773)) (node (lf 1351717) (lf 127008023109831) (lf 876643) (lf 3195211))) (node (node (node (lf 1140924421) (lf 3441023) (lf 1140924421) (lf 1140924421)) (lf 11745419407) (lf 123709085556881) (lf 811059)) (node (node (lf 99516339626131) (lf 15033720928) (lf 99516339626131) (lf 99516339626131)) (lf 9224227824150620029082) (lf 2072733) (lf 9445881521099197104318)) (node (node (lf 105014166282395) (lf 15772336214) (lf 105014166282395) (lf 105014166282395)) (lf 35738221944865) (lf 1062977070778040484) (lf 3408169)) (node (lf 1368103) (lf 1044949476048404616) (lf 110016824868412175078228012) (lf 3277145)))) (node (node (node (node (lf 1204359) (lf 3424615) (lf 1204359) (lf 1204359)) (lf 385059) (lf 1712333) (lf 110620845065368920025317422)) (node (node (lf 1171471) (lf 139647641436176) (lf 1171471) (lf 1171471)) (lf 106114751766673) (lf 1761367) (lf 2039929)) (node (node (lf 10671546515) (lf 123157382692916) (lf 10671546515) (lf 10671546515)) (lf 139101174472891) (lf 105784551419033653416149022) (lf 141303956250817)) (node (node (lf 53330676293649) (lf 15435915366) (lf 53330676293649) (lf 53330676293649)) (lf 811075) (lf 9076870068535266164902) (lf 3359031))) (node (node (node (lf 13221568645) (lf 3457393) (lf 13221568645) (lf 13221568645)) (lf 7315267629) (lf 14027448519) (lf 9372022478413690945710)) (node (node (lf 44533509398537) (lf 139648446742556) (lf 44533509398537) (lf 44533509398537)) (lf 837768498751226002) (lf 9076798001593970114710) (lf 17114816731)) (node (node (lf 32437673631771) (lf 15772155968) (lf 32437673631771) (lf 32437673631771)) (lf 4362592315) (lf 140202699579551) (lf 3350935)) (node (node (lf 15101075617) (lf 139654083887216) (lf 15101075617) (lf 15101075617)) (lf 15369543813) (lf 15638257893) (lf 3522881))) (node (node (node (lf 10134560903) (lf 3187075) (lf 10134560903) (lf 10134560903)) (lf 7449485359) (lf 62128917192721) (lf 141303419314353)) (node (node (lf 10403111059) (lf 139648580960286) (lf 10403111059) (lf 10403111059)) (lf 2040001) (lf 15101288605) (lf 69827243663423)) (node (node (lf 33537319477269) (lf 16107044931) (lf 33537319477269) (lf 33537319477269)) (lf 96114251527134608856825886) (lf 6913040483) (lf 3293463)) (node (lf 6778429477) (lf 8486466157489704943750) (lf 1925347) (lf 3178833))) (node (node (node (lf 1122439) (lf 85771570872336) (lf 1122439) (lf 1122439)) (lf 16040452239) (lf 16174948497) (lf 2023651)) (node (node (lf 12147990677) (lf 15436374118) (lf 12147990677) (lf 12147990677)) (lf 68723839311931) (lf 53332690034775) (lf 141304359002353)) (node (node (lf 122606218076311) (lf 139652339056726) (lf 122606218076311) (lf 122606218076311)) (lf 1441187619047604256) (lf 1892455) (lf 3522857)) (node (lf 843815) (lf 630851) (lf 139104396091597) (lf 3211615)))) (node (node (node (node (lf 1597587) (lf 3178857) (lf 1597587) (lf 1597587)) (lf 1417379) (lf 13758931085) (lf 132507192058063)) (node (node (lf 87420906365063) (lf 98966515908636) (lf 87420906365063) (lf 87420906365063)) (lf 864788446912544912) (lf 5839052823) (lf 17249018089)) (node (node (lf 14429642887) (lf 15772057652) (lf 14429642887) (lf 14429642887)) (lf 106115557073053) (lf 123710025195679) (lf 9482770506747171569856)) (node (node (lf 10805829777) (lf 138553901154406) (lf 10805829777) (lf 10805829777)) (lf 1859779) (lf 66527500755045) (lf 3506487))) (node (node (node (lf 11074183301) (lf 3359091) (lf 11074183301) (lf 11074183301)) (lf 11879686309) (lf 14966972615) (lf 13577312605488510992464)) (node (node (lf 7674638256168252850316) (lf 105563719991326) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1387141674136125460) (lf 23086432352) (lf 208915598884972)) (node (node (lf 102815008792731) (lf 139650862661696) (lf 102815008792731) (lf 102815008792731)) (lf 4362592287) (lf 9371950412022486253726) (lf 3514795)) (node (lf 303139) (lf 12027664488512300269574) (lf 136905372803301) (lf 3293509))) (node (node (node (lf 11208351879) (lf 3416479) (lf 11208351879) (lf 11208351879)) (lf 4228243471) (lf 14027448465) (lf 8892402629997261095088)) (node (node (lf 7748434236364146507923) (lf 12886237248) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8254906427) (lf 1843405) (lf 1720444884026638398)) (node (node (lf 10478020867438799912972) (lf 16912449603) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 140200686117039) (lf 1876069) (lf 3440925)) (node (lf 88255274414894044026257412) (lf 15638077639) (lf 62129722662989) (lf 3408215))) (node (node (node (lf 1187977) (lf 98965710602256) (lf 1187977) (lf 1187977)) (lf 62126769446959) (lf 6107619411) (lf 2056403)) (node (node (lf 1482901) (lf 16107044899) (lf 1482901) (lf 1482901)) (lf 35738221977645) (lf 69825498701911) (lf 141304358969569)) (node (node (lf 8191210140627843072142) (lf 15772418144) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 12953575585) (lf 13208364209916567371814) (lf 3260715)) (node (lf 95668720124038) (lf 1794253) (lf 130307497500845) (lf 3473761))))) (node (node (node (node (node (lf 286727) (lf 3375461) (lf 286727) (lf 286727)) (lf 7046750245) (lf 1794243) (lf 69826572574823)) (node (node (lf 86321394720901) (lf 123154966773776) (lf 86321394720901) (lf 86321394720901)) (lf 7583834161) (lf 1728659) (lf 1126035161941164210)) (node (node (lf 2080563219) (lf 16912769148) (lf 2080563219) (lf 2080563219)) (lf 68723839311901) (lf 69825364451415) (lf 141304224751857)) (node (node (lf 53328528793629) (lf 126459138850916) (lf 53328528793629) (lf 53328528793629)) (lf 17248559281) (lf 128108608413863) (lf 3178801))) (node (node (node (lf 2483101701) (lf 3211631) (lf 2483101701) (lf 2483101701)) (lf 1925295) (lf 5436465223) (lf 140203773452495)) (node (node (lf 96217938911367) (lf 123155772080156) (lf 96217938911367) (lf 96217938911367)) (lf 3959857203) (lf 12617996332616565440534) (lf 8389615675)) (node (node (lf 1319063) (lf 12885450816) (lf 1319063) (lf 1319063)) (lf 139100905971869) (lf 123710025097375) (lf 3187075)) (node (node (lf 123708011454623) (lf 16644923512) (lf 123708011454623) (lf 123708011454623)) (lf 13758931077) (lf 66528037642341) (lf 3162431))) (node (node (node (lf 2617319431) (lf 3375481) (lf 2617319431) (lf 2617319431)) (lf 11611185293) (lf 16040714383) (lf 132507192107241)) (node (node (lf 1812111379) (lf 125354929586206) (lf 1812111379) (lf 1812111379)) (lf 170428463464486) (lf 1794203) (lf 16980599021)) (node (node (lf 981886983952629915) (lf 15301640259) (lf 981886983952629915) (lf 981886983952629915)) (lf 4228341791) (lf 15101321425) (lf 3326217)) (node (lf 1368227) (lf 15503909063) (lf 1925227) (lf 3293511))) (node (node (node (lf 7305658333200028598407) (lf 3359103) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12819243183) (lf 16174948557) (lf 1007699)) (node (node (lf 10537312403) (lf 14362001443) (lf 10537312403) (lf 10537312403)) (lf 12819325083) (lf 16980385949) (lf 9445881521099734106334)) (node (node (lf 1302559) (lf 125358687682646) (lf 1302559) (lf 1302559)) (lf 1144019871287689390) (lf 13134568226422339960868) (lf 3522847)) (node (lf 1026919682631049378) (lf 15637979273) (lf 68726792429613) (lf 3178841)))) (node (node (node (node (lf 1204357) (lf 3539301) (lf 1204357) (lf 1204357)) (lf 1333122666856742920) (lf 7315529805) (lf 69826572574767)) (node (node (lf 95118293049477) (lf 131951059927056) (lf 95118293049477) (lf 95118293049477)) (lf 106114751783057) (lf 1728661) (lf 17114783975)) (node (node (lf 5838725143) (lf 12080144436) (lf 5838725143) (lf 5838725143)) (lf 68723570745373) (lf 52232641437727) (lf 141304224686273)) (node (node (lf 35736342732817) (lf 136354743648356) (lf 35736342732817) (lf 35736342732817)) (lf 565315) (lf 9076870068535266394278) (lf 3473717))) (node (node (node (lf 9463472261) (lf 3375473) (lf 9463472261) (lf 9463472261)) (lf 1417261) (lf 7449731143) (lf 9372026984762366017742)) (node (node (lf 927837191354310790) (lf 131951865233436) (lf 927837191354310790) (lf 927837191354310790)) (lf 12550840499) (lf 1108007568553951382) (lf 17114833147)) (node (node (lf 87970997764232) (lf 125357211287616) (lf 87970997764232) (lf 87970997764232)) (lf 9298023808194401632412) (lf 140202699612319) (lf 3293443)) (node (node (lf 106113677893777) (lf 17047576702) (lf 106113677893777) (lf 106113677893777)) (lf 15369609413) (lf 13282196226605860044900) (lf 3440961))) (node (node (node (lf 4764917767) (lf 3473785) (lf 4764917767) (lf 4764917767)) (lf 15906218125) (lf 53331750412305) (lf 141303419363505)) (node (node (lf 10134659219) (lf 131951999451166) (lf 10134659219) (lf 10134659219)) (lf 1581237) (lf 14698569883) (lf 1153060609606910140)) (node (node (lf 18143888236565) (lf 1925187) (lf 18143888236565) (lf 18143888236565)) (lf 8523341871) (lf 15101206689) (lf 3277077)) (node (lf 3557138469) (lf 118211393151111) (lf 1007723) (lf 3244363))) (node (node (node (lf 1188959098322862084) (lf 3473791) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 16040452263) (lf 132505178579089) (lf 679987)) (node (node (lf 10537312403) (lf 15301640227) (lf 10537312403) (lf 10537312403)) (lf 1548349) (lf 16980222109) (lf 9445881518900173848766)) (node (node (lf 122606352326811) (lf 131955757547606) (lf 122606352326811) (lf 122606352326811)) (lf 11806208975238779502624) (lf 1044961022799544484) (lf 3424553)) (node (lf 385063) (lf 127556637982856) (lf 139104396091621) (lf 3293529)))) (node (node (node (node (lf 1335431) (lf 3457383) (lf 1335431) (lf 1335431)) (lf 483363) (lf 15906513101) (lf 110621361578709332567638062)) (node (node (lf 17043571204103) (lf 86871887822876) (lf 17043571204103) (lf 17043571204103)) (lf 132504104607917) (lf 5839151175) (lf 25233924200)) (node (node (lf 14429642899) (lf 125356405981236) (lf 14429642899) (lf 14429642899)) (lf 103916399665309) (lf 105785658228184424664121374) (lf 141303956119745)) (node (node (lf 10805829789) (lf 15772467302) (lf 10805829789) (lf 10805829789)) (lf 1614019) (lf 9076870067985174806694) (lf 3408183))) (node (node (node (lf 10000375941) (lf 3482023) (lf 10000375941) (lf 10000375941)) (lf 4094009381) (lf 14966989007) (lf 1974385)) (node (node (lf 6493974569610265067656) (lf 10603487262) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1482805) (lf 8120967255) (lf 17114816699)) (node (node (lf 50029859676187) (lf 131954281152576) (lf 50029859676187) (lf 50029859676187)) (lf 35738356244511) (lf 140202699514015) (lf 3416479)) (node (node (lf 123708011454609) (lf 138555109113976) (lf 123708011454609) (lf 123708011454609)) (lf 1630279) (lf 136905372803303) (lf 3547567))) (node (node (node (lf 11208302727) (lf 3219847) (lf 11208302727) (lf 11208302727)) (lf 4228243495) (lf 12396644407632502292496) (lf 132506789224625)) (node (node (lf 12013723795) (lf 12080021539) (lf 12013723795) (lf 12013723795)) (lf 16644571316) (lf 2072795) (lf 1720444884832075870)) (node (node (lf 10478020867438799962132) (lf 16107724912) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 106115691405471) (lf 106993846205060452603936802) (lf 3326231)) (node (lf 6778298373) (lf 14027382981) (lf 2056427) (lf 3211601))) (node (node (node (lf 9731907717) (lf 86871082516496) (lf 9731907717) (lf 9731907717)) (lf 1450033) (lf 132506252353681) (lf 2023635)) (node (node (lf 1286293) (lf 1925155) (lf 1286293) (lf 1286293)) (lf 33539064504349) (lf 69825498701915) (lf 141304359002337)) (node (node (lf 7010483411371519295630) (lf 125359358771296) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 1441187618913386528) (lf 61029808365639) (lf 3162411)) (node (lf 6912532487) (lf 12175328519692063703106) (lf 139104396091565) (lf 3318163)))) (node (node (node (node (lf 873787397950718084) (lf 3260777) (lf 873787397950718084) (lf 873787397950718084)) (lf 1532077) (lf 1941709) (lf 132507192058031)) (node (node (lf 113809185431687) (lf 105563585773596) (lf 113809185431687) (lf 113809185431687)) (lf 1080969475564880044) (lf 52232641470535) (lf 140754200477928)) (node (node (lf 118208171532435) (lf 131953475846196) (lf 118208171532435) (lf 118208171532435)) (lf 139101174472877) (lf 123710025162959) (lf 9482770506746634698944)) (node (node (lf 12953329823) (lf 139653412798566) (lf 12953329823) (lf 12953329823)) (lf 1613893) (lf 7047274597) (lf 3522871))) (node (node (node (lf 13221798021) (lf 3391859) (lf 13221798021) (lf 13221798021)) (lf 12685025453) (lf 16040714439) (lf 13577312605488510992432)) (node (node (lf 7674638256168252850312) (lf 10603749406) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1387137825643986964) (lf 8255135771) (lf 1711436586065690684)) (node (node (lf 120407194837147) (lf 14362001475) (lf 120407194837147) (lf 120407194837147)) (lf 8523358271) (lf 1843297) (lf 3547567)) (node (lf 319523) (lf 12027736546106338197510) (lf 16175145189) (lf 3342661))) (node (node (node (lf 13355835527) (lf 3441021) (lf 13355835527) (lf 13355835527)) (lf 7449600047) (lf 132506252353743) (lf 9445818464107209818288)) (node (node (lf 1220629) (lf 548899) (lf 1220629) (lf 1220629)) (lf 8254873627) (lf 2072801) (lf 14093884496544365527102)) (node (node (lf 10805813403) (lf 16913031292) (lf 10805813403) (lf 10805813403)) (lf 140200686117023) (lf 59930162274341) (lf 3490077)) (node (lf 125906229502117) (lf 14027382921) (lf 62129722662957) (lf 3424599))) (node (node (node (lf 1155085) (lf 105562780467216) (lf 1155085) (lf 1155085)) (lf 4362477613) (lf 5839151123) (lf 2056371)) (node (node (lf 99516339626117) (lf 16107462768) (lf 99516339626117) (lf 99516339626117)) (lf 35738221977629) (lf 53332690001951) (lf 141304358969537)) (node (node (lf 8191210140077751713934) (lf 131956428636256) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 17248559295) (lf 13208337187768711561254) (lf 3309867)) (node (lf 126455515504802) (lf 1925325) (lf 8855504637150434525356) (lf 3490145))))) (node (node (node (node (node (lf 286739) (lf 3391845) (lf 286739) (lf 286739)) (lf 7046832167) (lf 1053962173398220994) (lf 62129856897103)) (node (node (lf 112709673787525) (lf 125353990062096) (lf 112709673787525) (lf 112709673787525)) (lf 7583703057) (lf 14698602707) (lf 17114800375)) (node (node (lf 5838659603) (lf 17046683683) (lf 5838659603) (lf 5838659603)) (lf 33538661785629) (lf 52232909938719) (lf 141304224751841)) (node (node (lf 35736342749201) (lf 15301697636) (lf 35736342749201) (lf 35736342749201)) (lf 17248559265) (lf 127008828350631) (lf 3375413))) (node (node (node (lf 4630585349) (lf 3244399) (lf 4630585349) (lf 4630585349)) (lf 1532067) (lf 6376005711) (lf 140203773452463)) (node (node (lf 113810124955783) (lf 125354795368476) (lf 113810124955783) (lf 113810124955783)) (lf 3557187603) (lf 122609976533143) (lf 8523833435)) (node (node (lf 1237129) (lf 13087801408) (lf 1237129) (lf 1237129)) (lf 7084401006900703232156) (lf 140202833862815) (lf 3227907)) (node (node (lf 10805813393) (lf 16912449643) (lf 10805813393) (lf 10805813393)) (lf 1876165) (lf 7584161893) (lf 3350935))) (node (node (node (lf 4764803079) (lf 3408249) (lf 4764803079) (lf 4764803079)) (lf 15906218149) (lf 8781650092566125265038) (lf 141303419363565)) (node (node (lf 1812127763) (lf 126454441230366) (lf 1812127763) (lf 1812127763)) (lf 170428463464470) (lf 14967070931) (lf 17249050861)) (node (node (lf 981886983818403986) (lf 15302418532) (lf 981886983818403986) (lf 981886983818403986)) (lf 8523341883) (lf 17248821471) (lf 3244303)) (node (lf 1466531) (lf 14430036103) (lf 893035) (lf 3342663))) (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (lf 11879702671) (lf 14027432081) (lf 1007667)) (node (node (lf 12147925139) (lf 14362632278) (lf 12147925139) (lf 12147925139)) (lf 12550824091) (lf 2072781) (lf 9445881521099734106302)) (node (node (lf 86441664369572614550798358) (lf 126458199326806) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1581121) (lf 130307766132901) (lf 3178789)) (node (lf 1026915284114751620) (lf 127557309087940) (lf 110016382146554406048989228) (lf 3211609)))) (node (node (node (node (lf 1335429) (lf 3359079) (lf 1335429) (lf 1335429)) (lf 1333122667527847944) (lf 7315497029) (lf 69826438291535)) (node (node (lf 918828892453732493) (lf 136349106503696) (lf 918828892453732493) (lf 918828892453732493)) (lf 132504104607919) (lf 1613973) (lf 17114783959)) (node (node (lf 5838659591) (lf 13087703092) (lf 5838659591) (lf 5838659591)) (lf 95509714830349899919622172) (lf 69825364418591) (lf 141304224555201)) (node (node (lf 53328528777233) (lf 138553766936676) (lf 53328528777233) (lf 53328528777233)) (lf 581699) (lf 8781695141208057757862) (lf 3506485))) (node (node (node (lf 10000343173) (lf 3408241) (lf 10000343173) (lf 10000343173)) (lf 3288703013) (lf 7449862223) (lf 8855513644349823500462)) (node (node (lf 1187857) (lf 136349911810076) (lf 1187857) (lf 1187857)) (lf 12148170899) (lf 1108003719927611542) (lf 16980599003)) (node (node (lf 1269787) (lf 126456722931776) (lf 1269787) (lf 1269787)) (lf 9298023808193998979228) (lf 140202699579599) (lf 3318163)) (node (node (lf 12953329809) (lf 136355548954736) (lf 12953329809) (lf 12953329809)) (lf 13758931077) (lf 132506789404901) (lf 3473729))) (node (node (node (lf 4765048839) (lf 3506553) (lf 4765048839) (lf 4765048839)) (lf 3288719399) (lf 62128917192781) (lf 132507057856689)) (node (node (lf 10403094675) (lf 136350046027806) (lf 10403094675) (lf 10403094675)) (lf 16711688373) (lf 1843419) (lf 2089087)) (node (node (lf 33537319477275) (lf 1597547) (lf 33537319477275) (lf 33537319477275)) (lf 8523341855) (lf 1153045214564843680) (lf 3227927)) (node (lf 6778363941) (lf 127007486173319) (lf 1941739) (lf 3293515))) (node (node (node (lf 9731907719) (lf 3506559) (lf 9731907719) (lf 9731907719)) (lf 12819226767) (lf 16175079633) (lf 1666398938913718322)) (node (node (lf 12147925139) (lf 15302156388) (lf 12147925139) (lf 12147925139)) (lf 35738222026805) (lf 1135030266031079580) (lf 9408965512754617893054)) (node (node (lf 105014166282391) (lf 136353804124246) (lf 105014166282391) (lf 105014166282391)) (lf 1441187619047702576) (lf 1062975421309026468) (lf 3457321)) (node (lf 6912598055) (lf 127557309087880) (lf 132507057823949) (lf 3391835)))) (node (node (node (node (lf 1597575) (lf 3506535) (lf 1597575) (lf 1597575)) (lf 10994736881380318609442) (lf 1679557) (lf 110621361574202983892762670)) (node (node (lf 25840603766799) (lf 10469269532) (lf 25840603766799) (lf 25840603766799)) (lf 132503030833297) (lf 6376054855) (lf 17249018103)) (node (node (lf 10671546503) (lf 126455917625396) (lf 10671546503) (lf 10671546503)) (lf 139100906021045) (lf 123710025195735) (lf 141303419248833)) (node (node (lf 106113677910173) (lf 131956831289446) (lf 106113677910173) (lf 106113677910173)) (lf 1630403) (lf 1908841) (lf 3424567))) (node (node (node (lf 11074117765) (lf 3506545) (lf 11074117765) (lf 11074117765)) (lf 7315365933) (lf 16040730831) (lf 62129856946257)) (node (node (lf 7674566190327676371080) (lf 10940039198) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 33538661720085) (lf 23086235734) (lf 2072701)) (node (node (lf 10404369013426501148690) (lf 136352327729216) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 69823350956091) (lf 8265145767599913156766) (lf 3449251)) (node (node (lf 8265006124671624773776) (lf 139654620758136) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 56630687948871) (lf 16175145191) (lf 3227973))) (node (node (node (lf 13355786375) (lf 3375485) (lf 13355786375) (lf 13355786375)) (lf 3154436111) (lf 15101206735) (lf 9445818464107210014928)) (node (node (lf 12013756563) (lf 12080930868) (lf 12013756563) (lf 12013756563)) (lf 4228358203) (lf 1794205) (lf 1720444884832075838)) (node (node (lf 10478020867438799962124) (lf 16643981379) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 140200686117051) (lf 15504023779) (lf 3293467)) (node (lf 55528894341157) (lf 15637995717) (lf 1941613) (lf 3293521))) (node (node (node (lf 9731907717) (lf 9663963152) (lf 9731907717) (lf 9731907717)) (lf 4362477615) (lf 8855446076609906966672) (lf 2023603)) (node (node (lf 12147925125) (lf 1335403) (lf 12147925125) (lf 12147925125)) (lf 68723570860085) (lf 53332690034719) (lf 141304359002305)) (node (node (lf 8191075032088930599054) (lf 126458870415456) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 12953575613) (lf 61029808365607) (lf 3195179)) (node (lf 6912598055) (lf 1695949) (lf 139104127590605) (lf 3375457)))) (node (node (node (node (lf 1089541) (lf 3178861) (lf 1089541) (lf 1089541)) (lf 1925293) (lf 1679501) (lf 140203907735759)) (node (node (lf 96217938927759) (lf 10469531676) (lf 96217938927759) (lf 96217938927759)) (lf 1080961229026328720) (lf 52232641470487) (lf 2056315)) (node (node (lf 118208171532423) (lf 136351522422836) (lf 118208171532423) (lf 118208171532423)) (lf 139101174472861) (lf 140202833862871) (lf 9482770504547611443392)) (node (node (lf 15100813471) (lf 16107044971) (lf 15100813471) (lf 15100813471)) (lf 1459208065340948484) (lf 66528037642343) (lf 3391803))) (node (node (node (lf 7231862348606289805445) (lf 3506547) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11879686285) (lf 13893165199) (lf 13577312605488510795824)) (node (node (lf 7674638256168252833928) (lf 13087522846) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11363464594523139899412) (lf 12765696389844703002650) (lf 208915598884924)) (node (node (lf 102815008776339) (lf 14362894422) (lf 102815008776339) (lf 102815008776339)) (lf 35738356146207) (lf 6510338081) (lf 3383707)) (node (lf 417827) (lf 14430101703) (lf 16712016101) (lf 3162439))) (node (node (node (lf 11208417415) (lf 3473789) (lf 11208417415) (lf 11208417415)) (lf 7449468943) (lf 123709085573265) (lf 9445818464106941382832)) (node (node (lf 29139004465171) (lf 1597475) (lf 29139004465171) (lf 29139004465171)) (lf 94905178124558541550665754) (lf 1843357) (lf 141304358985967)) (node (node (lf 12684894365) (lf 17046683715) (lf 12684894365) (lf 12684894365)) (lf 140200551866527) (lf 13134568226422340206660) (lf 3522845)) (node (lf 125905692565637) (lf 15637995657) (lf 68727060930637) (lf 3473751))) (node (node (node (lf 24740957921293) (lf 9664225296) (lf 24740957921293) (lf 24740957921293)) (lf 7583703085) (lf 6107586579) (lf 1859795)) (node (node (lf 10537312389) (lf 16643981347) (lf 10537312389) (lf 10537312389)) (lf 68723839311925) (lf 69825498701903) (lf 141304358904033)) (node (node (lf 1318945) (lf 136354475212896) (lf 1318945) (lf 1318945)) (lf 141300197744801) (lf 13208364209916567142438) (lf 3326251)) (node (lf 1035923583015338118) (lf 1695939) (lf 9298240007368015970476) (lf 3514795))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x60c4ddc33b06e1 0x24a425a892a937b 0xbf427588ae937f 0x270e35086d89383) (w 0x9140b149c5869e 0xd6c11549c78486 0x199436c435786ae 0x1cc03c801c8ccb)) (q (w 0x201e42d88069393 0x272e347852f0951 0xb223ecc8670fb1 0x1e4a4e6c57d0cd6) (w 0x140c4e249cf90ce 0x274e42d885893a3 0x7b416249d58ff2 0x1de410b834d13af))) (q (q (w 0x276600487270e52 0x1b5a4edc2730151 0x27405c49dd8c0a 0x1b9204ec4070122) (w 0xb1a4efc6750cf6 0x278e36c89e18cce 0x1cdc39d886b0f36 0x101a39bc7dd0fc2)) (q (w 0xb1a4f2c5250a36 0x27a608689e78546 0x4644f5c68f0959 0x27be433886493db) (w 0x45c00e49f190ae 0x19d425849f38226 0x14741df84ab8956 0x27d61d484908963)))) (q (q (q (w 0x274c41749f78202 0x27ee31d86bb13f3 0x27f638487071255 0x27f44c087151271) (w 0xd541ac822a93fb 0x28062a9857893ff 0x21123acc85b0eb1 0x1d6a501c86510ce)) (q (w 0x1eaa3adc78b1096 0x1bc449c4a0590b6 0x1c2449d4a078dfa 0x1f2a504ca071372) (w 0x6744614a0b90aa 0x20ec3374a0d8366 0x1bc434e483b8e7e 0x284634485b9141f))) (q (q (w 0x19023c5c84b0f15 0xf1c0324a138b3e 0x26dc37b8936942b 0x1e1a504ca09136a) (w 0x28661628a17939e 0xe9c50dc5ed0ad1 0x56c3ad82be943b 0x1ff63ff87fc8eb7)) (q (w 0x150a50fca050f11 0xb7409b4a218ffa 0x1fe42a14137897a 0x12f61e284ae85bb) (w 0x1b32511c5210959 0xf1c2554a258d5a 0x28a619e86d8944f 0x25d2515c8670f51))))) (q (q (q (q (w 0x273c3d44a2d8b36 0x28c607d889a945f 0x95e12d82570589 0xaf212dc7930589) (w 0x1b1c2b44a338546 0x1a1c3458972946b 0x203c433882c946f 0x28ee29984aa9473)) (q (w 0x1d4a51ec0fb123d 0x1cec3ae472f8e5e 0x1d4e07d89228e77 0xfd43be87f50f9d) (w 0x3bc00e475d842e 0x29061e3801c947f 0x1dfe10b87330efd 0x4b250cca191465))) (q (q (w 0x6a44854a4381ea 0x1e2442d8846948b 0x28661518a18948f 0x27b2524c66b0ac5) (w 0x65409649ed8a66 0x1d3e421874e9497 0x101a518c0f51461 0xfba526c4d709d2)) (q (w 0x1d52527c3ed0822 0x216c3c447558e66 0x24044ac801c94a3 0x294e1e384ae92b3) (w 0xdcc432ca2b10c9 0x295650f83749457 0x295e48981b31215 0x230a520c3971481)))) (q (q (q (w 0x212252cc1ab032a 0x29763d68a5b9096 0x29861b98a5f8d2a 0x12aa531c1ab0259) (w 0x219c4074a658a42 0x1b62534c80514cf 0x29a42be4a6b8d4e 0x1df63be821694db)) (q (w 0x29be0cf85270a9d 0x20cc34a87391099 0x29c620c86568e73 0x10ec2608417080d) (w 0x203c2bc4a738a9e 0x22fc00e4a758e7e 0x46c08a88bf916e 0x27cc4604a778232))) (q (q (w 0x27ce53b88e7127e 0xb3c0fd82230565 0x28bc1b84a77838a 0x1e2e3c5885c94f3) (w 0x1afa53dc84b10b9 0x40451f4a7d8f16 0xfc401882c2947f 0xe842738413065a)) (q (w 0x120c2428407003a 0x130c3424a7f8d06 0x7420382af1503 0x29fc24883a90742) (w 0x104c1f84a3f947e 0x101c4e483a114ff 0x1c724e4c483090a 0x130c37786010cb6)))))) (q (q (q (q (q (w 0xf5420384c109aa 0x272424883a1074e 0x3a400e49c9872e 0x27261cb89c901f2) (w 0x150a541c07b0259 0xecc2484a85831e 0x2a2624084ac950f 0x14cc4f6867b0ddd)) (q (w 0x2a3642b86be9517 0xcf4162879310ce 0xcf41624a8f8d42 0xcf453c82c49523) (w 0x281650288589527 0x216c3b54a9586e2 0xae41058a978f12 0x2a660e982850b4e))) (q (q (w 0x2a6e3b6884b0f59 0x1e74252873d0fc5 0x7141e089c8953b 0x16262c4858500c6) (w 0x16224e4c2ff151d 0x864112826904c6 0x71429e82d303f6 0x1614344869d00c6)) (q (w 0x2a7e1d3856c8b13 0x2a8635f873d10c5 0x8641118a4d147d 0x29f415c4a3f83f6) (w 0x28fa53ec30b149b 0x209251fc1c5059e 0x1f72551c3f51416 0xd0c1b947dd9096)))) (q (q (q (w 0x1ab43724aa58316 0x21ac4258796954f 0x2aa636c82c50f2f 0x243bc88430e4d) (w 0x15b412385fe9557 0xc8c1154aad8ad2 0x1db6425876c955f 0x1afa18bc317155d)) (q (w 0x2ab2557c73510b2 0xa8c15c4ab18766 0x2ad633185609567 0xb1255bc5f70ad1) (w 0x74c2b14ab98546 0x5dc17283649577 0x1ccc3984abd82f6 0x1cce15780da8e63))) (q (q (w 0xfc23f0c7ff0fc1 0x74c1054abf80ee 0x2ae2561c5a71583 0xcf45544ac5867a) (w 0x2b2635086be958f 0x1a84281834f1551 0x2b3654a86be9597 0xaec567ca1f06e1)) (q (w 0x197c120865695a3 0x2b5632b860115a7 0x8aa56bc26303f5 0x281435e46b58d6a) (w 0x2b6e17f837515b3 0x1af256ec5e10d79 0x1c9c0044adf8c72 0x1cfc12d47278e52))))) (q (q (q (q (w 0x1ca620e856884b7 0x1aea39fc03d03c5 0x1cf43b94ae1881e 0x1e7639e879c8ee7) (w 0x1cf43c84ae3858a 0x2aae555821695cb 0xb123bcc779042d 0xcc43774ae78cd6)) (q (w 0x2bae331855e95d3 0x8aa3e6c7cd07e9 0x1b0a576c321062a 0x20d44194aef940a) (w 0x2642578c7fb1067 0x26c2579c98f0de2 0x26ca57ac6f10df2 0x2bde57a89b90e0a))) (q (q (w 0x2b0a53bca770d09 0x201c3b54af9850a 0x190c39e883895f7 0x35c159473d8f66) (w 0x2bf615082c281af 0x2257fc6670db1 0x1dba391c7250e46 0x175435a4725906a)) (q (w 0x2c0629686ee8d6b 0x1b9a581c33b0595 0x71456b4b058d5a 0x2c1e15182c895af) (w 0x28fa584c44907e1 0x18c34483970782 0x15b251fc5870b0a 0x2a843d94b0b8766)))) (q (q (q (w 0x1a8419e8acc9543 0x2b6e1428ada961b 0x1afa53cca791571 0x2c4615d8b0f8cce) (w 0x1cd639a878910b2 0x2c423c4c13901b5 0x2da42cc8610f1e 0x219c3b4486180ea)) (q (w 0x197a3c9c7931627 0xa0c4484b158e0a 0x2c6619d8ab8962f 0x1aea58dcacf0571) (w 0xa8c5654b1d8bb2 0x178418486bc963f 0xfd450587f29643 0x2c8e04288609417))) (q (q (w 0x2272592c28306e9 0x20d442f4b278616 0x2be4333876f0d7a 0x1dbe2ec82ff1532) (w 0xcae195821d065d 0xb2a197ca170575 0x1a72594c373145e 0x1a72595c6890b0a)) (q (w 0x17ec0f14b2d8d12 0xfc42b4856d0062 0x15aa597c4630746 0x2cba598c56d0832) (w 0x1cfc2b54b2f856a 0x2cbc39fc5ff155a 0x7ec10c876f1322 0x26b403181c503d6))))))) (q (q (q (q (q (q (w 0x1c1c4dc87151276 0x161415a87111366 0x2cac2c489830b0e 0x248c4d68a3e965f) (w 0x1e41f84a3f965e 0x15b42b481e3082a 0x1dbc4ba873f0746 0x25ec0e281eb1226)) (q (w 0x82a39fc97d1302 0xb4439f476f8ee6 0x18c0e281fb0432 0x1be437885870b0a) (w 0x1bec2c486fd1256 0x12422c2cb2b147e 0xd0c36c45878902 0x19ac2b0473f8a1e))) (q (q (w 0x2024595c2bd147f 0x21743da884b0f22 0x105432c479190c6 0x27c05e4b2f8cbe) (w 0x2cce30286d4813f 0x1d7259ac46f0cb9 0x21aa09ac133026a 0x155c2c84b379096)) (q (w 0x8aa59cc6890b62 0x29ec4044b3b8c4e 0x2cfe28e84a8967b 0x2d0624385170951) (w 0x12ba5a1c489095d 0x160c3304b458902 0x10f431845838cba 0x18f451c8578968f)))) (q (q (q (w 0x20c642588309473 0x1d725a4c8130c7a 0x17841a3834d0a0a 0x1b5c36a8427081a) (w 0x20b443586410c7a 0x203c40988671096 0x181435081f30afe 0x2d265a4857a9697)) (q (w 0x12925a6c50f1389 0x212c4044b4f8cda 0x1b0459e85609013 0x2682360c5e5039e) (w 0x175c3664b518b82 0x2cde59b881296a7 0x22e25aac4f10a9d 0x2796487891b13ca))) (q (q (w 0x15f440ac8351029 0x2d6622e854e96af 0x1b025adc5210a9d 0x14742a746c1861a) (w 0x2c4c4074b5d88ba 0x25404b8aaa901f 0x59c0b481330262 0x176435e40958302)) (q (w 0x26e428788d08263 0x20d44054b1392e2 0x2d7e01984909017 0x1afc53dca7b1091) (w 0x2d8e1da857c96c3 0x7ea5b2c13b05d5 0x1b325b3c26900be 0x1b344d44b698bda))))) (q (q (q (q (w 0x2db602b859096d7 0x12425b7c4f102f5 0x27e43214b7181f6 0x19e437349f98d76) (w 0x2dd6348859496e7 0x225bbc48116e1 0x1fc09a47318e62 0x1fe0c0815502b6)) (q (w 0x12aa0aac68d0b19 0x147c2554b798a2e 0x2df6120856e96f7 0x2dfe2d585a91315) (w 0x23325c0c287111d 0x11242a74b83821a 0x2e1e43286da970b 0xfba5c4c5530af5))) (q (q (w 0x20c44244b8b8792 0x212628f89ea9063 0x2e36006800b0241 0x2e3e43787e10949) (w 0x22325c8c6050c79 0x1eca5c9c2850506 0x154c2be47b38f6a 0x2e5e0508446972b)) (q (w 0x26c25ccc6b50dcd 0xfba5cdc891050e 0x2d25cec46f0b6e 0x204a02dc05500b6) (w 0xc4c11548139096 0x155c2c5484b863a 0x2e863018594973f 0x2e8e43e82871269)))) (q (q (q (w 0x2e723b2c7b50ec9 0x1a8439f4b9d8792 0x1ba431086b48e7f 0xc144544ba58dda) (w 0xcc43744ba79336 0x1cfc1a18a2a9753 0x155c26d8aac9457 0x168c5bf8997074e)) (q (w 0x1ba25d5c5970b56 0x2eb635a822b06be 0x1bae37586710dd9 0x79a376c2af0241) (w 0x276a5d7c037048a 0x7145b349db888a 0x2ebe0e18bae96cf 0xaca0fec1c503f9))) (q (q (w 0x174431942b3838e 0x18b62e8862c8c67 0x18ba1e9c39707a5 0xe6c2ac462f8ba2) (w 0x7ee0e281fa8ab3 0x18c20ffc1c503fd 0x173c2fe46318ba2 0x17fe2e785fe8bfb)) (q (w 0x79a300c5cf0c01 0x70c0f141e78386 0x7a60e181e883c7 0x1a720f2c1c303c9) (w 0xb9c06b4bb18d16 0x2d1e2e88b4681af 0x17a22f5c5c70bd5 0x171c2f345e98b8e)))))) (q (q (q (q (q (w 0xeee1c783ba8bcf 0x18521dec38f0779 0xe341cf46158b92 0x185e2e48616873f) (w 0x1552309c5c90c25 0x6ec0ed45558b96 0x2c8e0d38b2283b7 0x29ca581c10d1605)) (q (w 0x5c04e4a73872a 0x2d2e2d08b4a813b 0x224ecc1bb13b1 0x1cac004472d8e5a) (w 0x32e3a480ca8013 0x85a395c775042d 0x1dec10b47498eee 0x8e63c08238842f))) (q (q (w 0xb7a130c78304c1 0x1e8416f47758f3e 0x1dde3e483f485bf 0xfd23bdc7cb07e9) (w 0x1f441fa47818f9e 0x1e0e3f784be87eb 0x155225fc7f1097d 0x20f433745559006)) (q (w 0x1e86420866e8f3f 0x1d82337c83f0cdd 0x216c3ba476190ce 0x1e0e42d87828eeb) (w 0x8e23cfc85b0f3d 0x20d41304239906a 0x1d8e3ff876284c3 0x1d7a065c7ff0195)))) (q (q (q (w 0x1ed416f475f8f6a 0x1e9642987a485bf 0x1caa3dac8530f7d 0x214c3bb472b90a6) (w 0x1d2642a87488eef 0x1eda3bdc8550ef5 0x210c3e147b79086 0x1f0e42187e88f7f)) (q (w 0x1ee23e4c8291039 0x20a400447b99052 0x85e41482168013 0x1d5a3a1c7f50e85) (w 0x1fd43dd47578fea 0x1f163fa87c48f77 0x1fb23e5c7f50fad 0x1fd439647cf8fea))) (q (q (w 0x1e063fa87808e5b 0x723a2c7a70e89 0xffc00e47a792a2 0xe661cc801c87ff) (w 0x721cac3950039 0x253c00e47d191be 0xe2e1c5801c8faf 0x721cbc3970039)) (q (w 0xfe400e439b8736 0x1016202801c87f3 0x723f4c9470039 0x257400e47ed924e) (w 0x1fc64b0801c8fdf 0x723fac9550039 0x252c00e47ff927e 0x20764a1801c9007))))) (q (q (q (q (w 0x72414c90f0039 0x228400e48359102 0x6e00d8406803b 0x101a41ec8e3080d) (w 0x5c20340118022 0x101e47c883c802f 0x15623d3c8f90f4d 0x71c06b45598392)) (q (w 0x1f460dc87d081af 0xe2a3ebc8f70fad 0x7241cd438b91c2 0x15560e085548737) (w 0x1fb23f4c8ef0fd1 0x24143f747ed91b6 0x1fc648487f08fdf 0x1ffa3fac8fd0fe9))) (q (q (w 0x23cc40147ff91ce 0x2076475881c9007 0x20d2414c8d71051 0x226400e483590f2) (w 0x276005809c803b 0x2aaa41ec1d31655 0x7c406f8029039a 0xaec15c834b068a)) (q (w 0x43415189e90592 0x15ba41fcae50f3a 0x124433f86c30bae 0x210e52f83749083) (w 0x27a41b6ca2f06d9 0x74c2b248538676 0x74c52482b890ab 0x219e1a18a6090b7)))) (q (q (q (w 0x22c243cc0731739 0x2aaa440c2fd05fe 0x744450c2a7054a 0xfc246dc2c10576) (w 0x237e23785bd074e 0x216e528880710b5 0x4400b801b12b1 0xeac1f848e3934a)) (q (w 0xae2487c5bd08de 0x2b944048927947e 0x176435e886310ba 0xb1a49fc1d30b4e) (w 0xb1a4a1c33b021a 0xd3c5a688710f3a 0x5a4a3c10d0546 0x27a24a5c5190a46))) (q (q (w 0x291c15d494f869e 0xdc24a8c2a30d2a 0xbf4421495594ba 0x25564aa869492bb) (w 0x141e28685070f01 0x143648e8605122d 0x26f24b0c2a31285 0x16944d94a3f94be)) (q (w 0x16944cb4a499322 0xc1444d4a618b36 0xbf44294b2b85fe 0xa8c19789e890a7) (w 0x20c64188642865f 0x2e763c6880b0ac1 0x169c49f82b90cc6 0x2fa5d9c5d903a6)))))))) (q (q (q (q (q (q (q (w 0x199c5d94bb588ce 0x274c361493f927e 0x2ee65778374976f 0x274c2b086630d75) (w 0xf142ca4bbb900e 0x7d45554bbd8d22 0x1ab43744bbf83de 0xa4c146822a9783)) (q (w 0x18140f9857a851b 0x13d45354bc38aa6 0x112c22783f4978b 0x2f260f98b88978f) (w 0xdd25b2c2ad16c9 0x172431e4bcb850a 0x6ec1054bcd8b8e 0x119c4714bcf837a))) (q (q (w 0x122408e80da97a3 0x3ac09c82af17a7 0x1e0441085ea81d7 0x208615582c68bd7) (w 0x2f562d585a71319 0x2f5e34785331781 0x28925ecc68f1781 0x10742fe4bdb8bae)) (q (w 0x2f7e0e582c297bb 0x1e8a5f0c0a10175 0x242188c311042e 0x14cc254441b8836) (w 0x2f960f9857c97c7 0x140c36d4be78aa6 0x4041c54be9869e 0xf0c1f4410181de)))) (q (q (q (w 0x13c408189e297d7 0x272a5f6c4a9095e 0x14ac4714bef877e 0x2fce2568bf18a62) (w 0x4400b801b0fd9 0x2fde33382c497eb 0x1fc25fcc1f10591 0x2fee4d68011002e)) (q (w 0x15e25fec35d0711 0x2fa5ffc5530c0a 0xd2436c4c0188b6 0x7042b088ec9807) (w 0x47c5134c058376 0x1d963b28166944f 0x1fdc3ce89ef13c5 0x17642af4c079002))) (q (q (w 0xe341c9894512b6 0x173435e89a69813 0x173435d4c0b8b8e 0x303e29884aa981b) (w 0xbe4608c6a50d7d 0x305634786ee9827 0x305e12882530dad 0x2ff260cc6f71449)) (q (w 0x207c2f44c1b832e 0x305a60ec5c70eee 0x305e128824f17ee 0x1e125fec70117f9) (w 0x1592145c28b0e56 0xd1c16247858056 0x1a441e284a8983f 0x17a611985e89843))))) (q (q (q (q (w 0x1ef260fc2a9183d 0xac611c39f0e62 0x1bcc5534c25871a 0x30a62e58560984f) (w 0x15f2615c6f317b1 0x9441624c2d8cd6 0x30362e38c0c985f 0x30c60de81bb0419)) (q (w 0x2ff2619c2f31821 0x2bac35d4c358342 0x15f261bc5e30816 0x93c5c44c39809a) (w 0x202c4264c3b84a6 0x30e60258c38987b 0xb12205c40b073d 0x186432f4c3f8662))) (q (q (w 0x310e2a9855e9883 0x208a3c2c1d50f09 0x208e2e385e90efe 0x31162e685c90da9) (w 0x1b62623c6630da9 0x1baa624c3370d52 0xf142c54c4b8c32 0x313e30c85b7189b)) (q (w 0x1582628c5531871 0x171c6144c538aa2 0xcde19b83709853 0xe5262acaeb0d79) (w 0xa41064c57807a 0x6c00b87e898b3 0x18643904c5b8022 0x315a62ec6e90dde)))) (q (q (q (w 0x13c42554c578386 0x2fd64998bf498bf 0x40c62fc3b518bd 0x318e35486d698c3) (w 0x3196248841709dd 0x2892633c8151099 0x2ea191c3230bea 0xe5a634c0a108c2)) (q (w 0x20ac3094c6b8036 0x31be19886e698db 0x158a638c3570dcd 0xbcc19b4c7383aa) (w 0x9dc13e877c866f 0xc8e379832298eb 0x6c00880170ffd 0x2a6c1074c7792d6))) (q (q (w 0xe841f44a9b86e6 0x14a402988e308ca 0x1a3c5f784a9095e 0xdc263cc3c70902) (w 0x2e1c1b94c7b8f66 0x13b426c88e2970f 0x31fe59b86da98fb 0x1d8c0b44c819792)) (q (w 0xb1c3338a289907 0x83a642c9cf13de 0xd5c5cc4c87901e 0x2e663808295051e) (w 0x7cc2b18afb0419 0x139c4714c898aa6 0x32364f786d89917 0x15f2647cb3d0abd)))))) (q (q (q (q (q (w 0x154c2ce8bc9085a 0x18645974c9183e6 0x1c0430c8b990b6e 0x32561d084909927) (w 0x15f2610c4811841 0xed42554c979022 0xf141f74c998206 0x238a64ec5b71937)) (q (w 0x2d8a64fc45908ca 0x2a545644b6394ce 0x328635886cc952b 0x8ac18b85f50d99) (w 0x329600b8c569947 0x1b94653c6790b19 0x32a62da86f90c32 0x162437286790b15))) (q (q (w 0x1be42da8ca90c32 0x32ae3ce88189953 0xdc2566c3051599 0x13d43c04ad995b2) (w 0xf042c94cad89fe 0x96c3b44caf8c36 0x32ce57d85629963 0x2fee4d6801b17f5)) (q (w 0x2fd265ac6f91761 0x15f265bc52b0a62 0x16742a981f3190e 0x32e63788a24990f) (w 0x8aa65dc5d90c85 0x164214ac295051e 0x12ba65ec4b30cfe 0xf1c6354cbf87a2)))) (q (q (q (w 0x5c3fa4c6b877e 0xb1a660c9a10036 0x325a661c7a9139e 0x2bc42a14c9783e6) (w 0x27da662c64315e3 0x1a8c35d4cc78902 0x2c261ce8b089993 0x332e18185e11771)) (q (w 0xfba666c3c50955 0x116c1f74ccf80e2 0x321619e8c8499a3 0x16442c5826d03f5) (w 0x335613a8c8699a7 0x335e038847307dd 0x33661f78a4f08ed 0x336e66c843507dd))) (q (q (w 0xf9a2acc5d30ab1 0xdca66ec3ef0066 0x337e19e8c850f52 0xcec670c1f31651) (w 0x3396077849099c7 0x82a54dc1f31535 0x33941cb4ce783e6 0x331c24083c707ae)) (q (w 0x33ae138862e99d3 0xfa2676c41d1971 0xbb45a94cef88ce 0x2e24100863c96a7) (w 0xe62678c8330ac2 0x1a8436a4cf38912 0x33de30f8ad499eb 0x33e62818343170d))))) (q (q (q (q (w 0x1a7267dc6830585 0xb0a67ec6870df2 0x1a1c5074cff891e 0x340621b8630941f) (w 0x340e19c8c3b06e5 0xb12027c04f0775 0xb22682c33903ee 0x10942bc41f983f2)) (q (w 0x14a42544d078852 0x18642db858a9a13 0x313e3478c4e9a17 0x162c2c2c5850b19) (w 0x1af2686c6870d9e 0x166c34a4d0f85fe 0x344e1d381e69a23 0x2ec05e802d0121))) (q (q (w 0x345622b854e805b 0x1a844fd4d178a4a 0x9bc05449fb8c0a 0x21a2137c17902ee) (w 0x5840484d198f3e 0x2f411f8035083e 0x10ec1e94035816e 0x1a3430c8b9882c3)) (q (w 0x347617181469a37 0x2db2511c1191445 0x17bc3304b6d80aa 0x2c2e0188b0a9a3f) (w 0x150a5d0cba10db5 0x323c36149d593aa 0x21a2647c2ff0bb2 0x270c557c6a1155e)))) (q (q (q (w 0x1bdc5824d218616 0x349622986429a47 0x1b6a693c0730731 0xea46894d298c0a) (w 0x34ae04480be9a27 0x16262c585890b19 0x15a2696c5570ad5 0x1622697c5b10aae)) (q (w 0x34c634485b10aae 0x1b5a699c6871781 0x16642b04d35966e 0x11bc2a74d378aa6) (w 0x6f40df82c49a73 0x34f64e788449a77 0x129269fc2ff127d 0x350628787378e6e))) (q (q (w 0x1b5a6a1c0cf0715 0x21a442b836f15be 0xbfc3cf883b0f56 0x1a841c983910546) (w 0x143c5c74adf867a 0xe441c7810d0e7e 0x351631086ea971f 0x351e375827302f5)) (q (w 0x157a6a1c0f91a85 0x16946a4c695187a 0x352e2ec8393071a 0x162a6a6c4b51279) (w 0x1a343128d4f8782 0x354e2d485629aa3 0xb0c0e581e1128a 0xe341c5814705ce))))))) (q (q (q (q (q (q (w 0x186437242e78726 0x1d943f14d558d1a 0x1f8e24089ec8ecb 0xe2c0a184e90021) (w 0x325400d4d57929a 0x25343f18bef1aae 0x2a326abcd430902 0xe4415182ff1076)) (q (w 0xf9456a4a8d8726 0x11040968953086a 0x6c0ae8d4b0956 0x13bc635894501a6) (w 0x27dc20b83a70716 0x1c6c546890d16e2 0x253447086b70d42 0x257c6a184810d26))) (q (q (w 0x208a6acc9251aae 0x340c2af8bff0462 0x27bc624837106e6 0x21143d9880714ce) (w 0x166c34a8851108e 0xe4c1c688dd071e 0x25221f9c33d07e6 0x12ac27883f30d22)) (q (w 0xe2c63580d3095e 0xe9c1d48191128a 0x13ac2738491113e 0x25344708d5912b6) (w 0x355c4af8d430902 0x12d449e89251282 0x50a1f9c4c51282 0x313246ec1ab033e)))) (q (q (q (w 0xe3c6a04c498d22 0x1292681c10d0722 0x1d961c8838f0eca 0x350630f85230dd5) (w 0x50c0a2801b05ca 0x6c008838a9aaf 0x2534209845d1ab3 0x136c26f8d569ab7)) (q (w 0x355e4a686ff14de 0x2af405d82190121 0x34069801b0142 0x357468e82e69abb) (w 0xdbc4e1827509e2 0x21fc3d989ef1012 0x218c42b885d117a 0x5fc0c1818d121a))) (q (q (w 0xc1454a8a8d0d7e 0x137c4ad889f0d42 0xcf44a684dd09b6 0xfcc6ad8d5712be) (w 0xb52173c925098a 0x17fc33f856f03c2 0x51c1d9821d0922 0x124268ec4c50716)) (q (w 0x347406c8d57874e 0x137c4ad8d4b128a 0xfcc34984dd09b6 0xb9e6a182e712a6) (w 0x354a1f9c691095d 0x34761c9838d03a6 0x1a441e2855719a5 0x168c2d48949128a))))) (q (q (q (q (w 0x211c34a4d5d8b2e 0x3586350879f1abf 0x358e2408d431aad 0x34746b2c8071abd) (w 0x24346ae8d63128a 0x78a68ec2e7059a 0x15a403c8d5d848e 0x155c1d388df153e)) (q (w 0x16a44a98949128a 0x358e2cb85ab0b46 0x72c6b3c3a71081 0x216c15c89451ad3) (w 0x21444238ae513a6 0x227c1858d630d2a 0x250426e84df12b6 0xa8c6a1838d096a))) (q (q (w 0xb3468e893d121a 0x4e444f42e785ce 0x12f634884bc9a3b 0x35ae1c9838f17c9) (w 0x1baa6b6cd650ac5 0x35c630f8d6f8a6a 0x17e4356831d0d99 0x33c07f838a9ae7)) (q (w 0x35de1d385709aeb 0x4268ecd1d1179 0xb8c5d68ced0a6a 0x51c0a1821d0446) (w 0x1bc4343894d11c2 0x43427e87649af3 0x35ee1d4838a8ecb 0x66c0f2808f007d)))) (q (q (q (w 0x1cda047c12d05a2 0x7961c8838f0206 0x16fc39bca350d39 0x13ec03c81e5011e) (w 0x19fc24084e7127a 0xcf46bd84910cea 0x50c6bc821d12be 0x250407c84eb028e)) (q (w 0x2522047c38b09ba 0xe3455d41e58b72 0x1dbc4064a358726 0x255c262808e8edf) (w 0x2032047c92505ce 0x35ee15e8d7995ca 0xb9c4ab82d3011d 0x35f61df84ae811f))) (q (q (w 0x25026bfc68b0959 0x66c5414d8189ba 0x36160e982b89b07 0xdc46c3c7ab14a2) (w 0x1ba26c4c2a305fa 0x22f434386f10a6a 0xcc419e833b12be 0x36362e08cfc9b17)) (q (w 0x25141688d891219 0x124444f83a70322 0x64468e4d8f89d6 0x33c6c74d1d8316) (w 0x6c6c08d8b01b2 0x2534169892509ce 0x3646168890c9b17 0xcf426e8d8f1281)))))) (q (q (q (q (q (w 0x33e4af80d9019e 0x33c6c7c2d31249 0x34ca067cd8b0d5a 0x16e45964d338de2) (w 0x1314067808e9b17 0x1ca2047c2e712ae 0x2ecc4a28ab10766 0x253434d86f912a6)) (q (w 0x5b409640cf92b6 0x1e406786e902e6 0x249454686a112be 0x2434151830b05a6) (w 0x51c0a182e505a2 0x19ec33f80d90732 0x227c6a18c650cea 0x21fa0b6c95b11c2))) (q (q (w 0x5c437447298326 0x1d92090c12102e6 0x5fc0ca88bd0676 0x257c067812082e7) (w 0xa8c17f8a8d0d42 0x5cc09682d1121a 0x23c4ad812f00f2 0xb9c4ab838b1aea)) (q (w 0x24f433f867b0cea 0x255c16989250902 0xe2c6ba89f505ce 0x48667e895e819f) (w 0x255c04780cf02d9 0x33e4a084c505ce 0x35fa5d9c3cb1395 0x1d944af893d0a5e)))) (q (q (q (w 0x347419d82ff152a 0x34c09782d3124a 0x325400d8d9101b2 0x33c06c8139117a) (w 0x13144a6816d1aea 0x23c4ad82e712ae 0x330c1b840cf9282 0x5b6141837281b3)) (q (w 0x249448681f31631 0x293a3b2c2d305a2 0x2e9254ac3c50b72 0x6ac0a2821d05ca) (w 0x23846ad854f14de 0xba417286e8974b 0x34763508a2885d3 0x24326a1c4811445))) (q (q (w 0x35d635082d1151a 0x35fe34386fb0d39 0xcec0868a9d13d1 0x149c28f88bd127a) (w 0x364e2788391071e 0x34663508d191a39 0xe442788d9312be 0x2ea26c9c2a30726)) (q (w 0x16fc34e4ba98d3e 0x254c49f89451b2b 0x257c34386fb174a 0x243417f8d931aea) (w 0x2cdc2bc4ba585a2 0xe4c1c7860513ba 0x256c2628ba49b2f 0xb9c4ab80cf011e))))) (q (q (q (q (w 0x23e17389571b1e 0x33e34485b50d39 0x2e12173c5b11659 0x217c35d4b8582fe) (w 0x25142ec8c091016 0xa8c3374ba592b6 0x19be35083930722 0x35aa6ccc6870d39)) (q (w 0x35ea604cc0914d2 0x12a26bdca3503a6 0x1842564d9b8902 0xf342554d9d8952) (w 0xdca6cfc11f079b 0x36726d0c33b0316 0x365a6d1c68b0902 0x1d8c3cd4d978b42))) (q (q (w 0x294e08d8a529b4b 0x157a6d3c4810d16 0x369c0474da98d72 0x36ae22086309b4f) (w 0x12ac21a8487002d 0x1a2c1f78a4f095e 0x1a726d6c05500be 0x15aa6d7c68b0e22)) (q (w 0x17c2574db18bda 0x252c27181429b67 0x4c4a684cb0a4e 0x36de26281489b6b) (w 0x1a742cb85b11749 0x18944a986e50d3e 0x1394271801708ba 0x25340a381990a9e)))) (q (q (q (w 0x1a2437d82e90026 0x4c1748db7098a 0x36d437d8689011e 0x34fc48642e9811e) (w 0x2e964ad894505a2 0x17ee2b685fb03c5 0x133400b83ad0ad2 0x1b7c16880d70d0a)) (q (w 0x2e942ab8d310c4a 0x1a24047800b129a 0x1bf449282e91282 0x33f44a985b90de2) (w 0x35e34485b90d3a 0xb3c4ad866f1219 0x169c51a42e98e12 0x254c1688945121a))) (q (q (w 0x256c30187051a62 0x249419e8d1d0db6 0x1f84403886f05d2 0x227a174c4fb0fb6) (w 0x5ce0bf81731b12 0x3d444f81911b11 0xe9c4a28173025a 0x249448683ed067a)) (q (w 0xb4c16883c900e6 0x16e417484a50206 0x5ce1c8838f09f6 0x254c4928adf1b21) (w 0x1c1c388871512b6 0x362c4af81731282 0x24f4047812f01ae 0x45c0bd40d79b4e))))))))) (q (q (q (q (q (q (q (q (w 0x1ba20b9c01311ba 0x1a1c266c6e519d6 0x2494167890c8dbf 0x257c3f08b8f0cde) (w 0x153c278894b094a 0x5744ad801708ae 0x13140a184e509c6 0x4c1c8894d071e)) (q (w 0x24f445e810d1282 0x256c5c7892482bb 0x1bec383871512be 0x250449e88bd02ba) (w 0x1a8419e8d9682bb 0x257c4ad8953124a 0x1bec38387110e2a 0x21be6ba8d8e8cdf))) (q (q (w 0x33ae40c879d1521 0x365c2c08d758cce 0x7cc1c9838f0c0a 0x29cc1f84d89867a) (w 0x11bc039819f07de 0x254a539c08f129a 0x5745398d979b12 0x35c4a489410cde)) (q (w 0x5a539c08f1b4e 0x69468b84e1098a 0x29cc2e08d96834b 0x21bc4ad81a5124a) (w 0x2504337815d129a 0x23c6d380d71292 0x170468b86de834b 0x1ab4699869d02d6)))) (q (q (q (w 0x254a0b5c5270d0e 0x165c2df85c11812 0x1a1c0b5869d10df 0x57433781a512be) (w 0x25246d3808f1282 0x7cc554415d81ae 0x2494486833d0546 0x13ec35082d305a2)) (q (w 0x5ac6cc895e82d7 0x15a20d2c95b10de 0x28744a2466f874e 0x1e6440a8d6b0b3a) (w 0x7cc6c48ac512a6 0xb4c49282d1121a 0x1a74339868712be 0x249457c890c90df))) (q (q (w 0x1dcc0f982d305a2 0x25144a98d6b1032 0x21bc2cb85bf0b82 0x25246d3893d034a) (w 0x34720d2c15d01ae 0x1c244924a1d89f6 0x1b6c350833d12b6 0x29ce27d86051666)) (q (w 0x256a604c2a30575 0x35aa0b5c70502d6 0x254c2d08a73166e 0x374420416b82d6) (w 0x274c15c82bb0396 0xe9c15182ff15ca 0x2e9448688191022 0x256c2d082d11ad6))))) (q (q (q (q (w 0x1bc44a98841924a 0x5ac4af86f90dfa 0x35c4a4815d034a 0x161a06bcda7127a) (w 0x14c400b415d874e 0x69625e894882d7 0x12ac265816b0285 0x5ae00983c709ce)) (q (w 0x5aa1c3c3870259 0xaea0b5c11b09d6 0x168c6b54a738616 0x257c350879f1022) (w 0x243434789490546 0xb344ad84af097a 0x25341e3816b0902 0x365e08d83930722))) (q (q (w 0x166c07d8d571289 0x296c1518695121a 0x3474434886b0f3e 0x13c4347895f0d42) (w 0x12ac257895b1292 0x25341e3816b097a 0x120408d83930722 0x255c0478d97124a)) (q (w 0x35c4ab8d4d01ae 0x35361e483ec82d7 0x4b26c0c16b1b01 0x14840a14d9780e6) (w 0x36941634da78996 0x14845134da582ce 0x369c079890c9b6b 0xf1c09684ab1b26)))) (q (q (q (w 0x369e03980130236 0x1a544a58597149d 0x1f645c7884512be 0x18408b84a5117a) (w 0xe444a6838f0206 0x4b26dcc4f100e6 0x364c4868db901f6 0x293c00b4d9380e6)) (q (w 0x165c0b9805d014e 0x51c595895105ca 0x3ec07a890d0286 0x364c039894d01ba) (w 0x4c46e8da7127a 0x364e15a82d482e7 0x137c0a14da786ce 0x5cc09681170287))) (q (q (w 0x255c4ad88dd00e6 0x25046c084c50026 0x5ce04780d702d6 0x29444238d630d29) (w 0x227c151830b0576 0x37407d80f5121a 0x45c262814291bb 0x6cc00988dd025a)) (q (w 0x256c0b9892500e6 0x255c0b589411b02 0x356a047c08f01ae 0x211434a40d7802e) (w 0x35ac0b5ca670287 0x9945b9858c82e7 0x2b4c32f829b04c6 0x257c37f868d0c32)))))) (q (q (q (q (q (w 0x249443f828310ce 0x67c0d981b1117a 0x122406d487f82fe 0x237608a80e7055e) (w 0x35626adc4810979 0x17b46504d59802e 0x11744a680d69943 0xc1444f40d78826)) (q (w 0x1a844e986bf09be 0x358e4ad895f108e 0x24f445e810d0949 0xe441c78b5d0a4a) (w 0x25346ac4d8189e2 0x35646c0854e9ab3 0x16dc32b4d8181ae 0x157c6b585d71292))) (q (q (w 0x1f7c2208807102a 0xe346c08d590fb6 0x35c2a785a90726 0x1c5c26d80d7899e) (w 0x16dc43f47df8366 0x15340b58d6b1292 0x1a522a6c9450b52 0x35c38586ff1ac6)) (q (w 0x136c4a285a90a9a 0x35e4a287df124a 0xe621e6c11b0799 0x4046ab848500f2) (w 0x237c1d383e700ae 0x4062de846f11c2 0x35a2a6c079121d 0x115c5f540d78202)))) (q (q (q (w 0x133c26d83a71ab2 0x9342ff410180e6 0x78401f856f0fbf 0x2dc433f84850732) (w 0x136c1d380fb09ba 0x21fe06b810111c2 0x39c487c4851aad 0x40443f80790716)) (q (w 0x352c26e895a8203 0x35c080894512a6 0x145c28e8d5881af 0x145e19e836e8203) (w 0x21fe21a84370dd5 0x274c6b1cd690571 0x374428884715ca 0xc2c15189510d2a))) (q (q (w 0x352c4a284df113e 0xf9a6b4c4dd12b6 0x25241d38d818782 0x25146b485970b3e) (w 0x356426e895b1a96 0x25226a5c4db099e 0x25126b4c3c10b46 0x35a41f383a70b52)) (q (w 0x165c26d84cf1ab2 0xe4c1c88d609ad3 0x36e63cf87949ac3 0x6cc45e8a3f1249) (w 0x1bfc291854f14de 0x254c6b48d6112be 0x356444f830b1a96 0x133c26f84db12b6))))) (q (q (q (q (w 0x2a326a5c2a309ba 0x115c6ac4a8d8d42 0x352c6b0c413099e 0x43454e894e9a97) (w 0x35c6a5890c953b 0x352e03c83e881af 0x256c4a98adf1249 0x1c1c388871512be)) (q (w 0xa1466f4adf8df6 0x2b761818adc9ad3 0xa8c6ddc33d058d 0x35c59689569b7b) (w 0x255c6c48d8e965b 0x2cb44a48dbf81ae 0x37066c48924965b 0x1a74596868712bd))) (q (q (w 0x22f2596c0d712ae 0x24344928b1914de 0x35ac40c879d05a6 0x2cb42cb82d103e6) (w 0x36fc4af80d712ae 0x35c4ab8b2d03ca 0x257c54e88bc83cb 0xe3c28c851b153b)) (q (w 0x2a72596c4f10722 0x2cb46ac85250a46 0x24f42788391071e 0x227a080cd910202) (w 0x2c3445e83050332 0x24f426e895b171e 0x170467e8daf12be 0x6660bf82cf124a)))) (q (q (q (w 0x256c546ca8d12bd 0xb4c49284dd19fa 0x170448680d712ae 0x254c080854f0332) (w 0x35c4ab84db03ca 0x66612585fe8203 0x255c0808adf1b21 0x252206bcd6101ae)) (q (w 0x28d46c841019ad6 0x25146b58811100e 0x165c2dc85bf1292 0x257c6e0894883cb) (w 0x1a74343868905a6 0xa1432041e583ca 0x1504419863e953b 0x1b6c5c385d710da))) (q (q (w 0x34c41d386031a5e 0x360c39483728c7f 0x35ec40680dd0f66 0x18fc4a285a7146a) (w 0x252417484a50206 0xa8c45e82851b12 0xe3c168890d1a06 0x249419e84fb0722)) (q (w 0x79406b894105a6 0x18fe17f82b885d3 0xe9c697841d1559 0x25342dc8ba50aae) (w 0x1bc416989250c6a 0x1ca60f282e912be 0x257c37882d31081 0x1ca44a481e505d2))))))) (q (q (q (q (q (q (w 0x48c3b281a485d3 0x12043f18d57117a 0x1ca624484bc834b 0x1a2c6698dad0b21) (w 0x2be23b2c5b9078a 0x34c42c9894503d6 0x1da443886db0c06 0x13c41638c850f3a)) (q (w 0x30841e285b90206 0x1a2c06b8941097a 0xba449e84810546 0x2494378895f067a) (w 0xb1a420c1e50e12 0x36244a448bd8206 0x1bc4492895f1082 0x692420c1e50e12))) (q (q (w 0x37415d8787139e 0x24f424082a31aae 0x1c744ad82ff05d2 0x18d406b884106ce) (w 0x166464741a583ca 0xe4c1c681a5128a 0x6966c7884112b6 0x251469886e11841)) (q (w 0xb4c492871d1a7e 0x21044ad81a51292 0x79431a80d71282 0x1d920d2c2e9127a) (w 0x6946c841e58aae 0x1be45468924834b 0x2ec4382895b0e26 0x254c2e082d1121a)))) (q (q (q (w 0x13ec68c42e9834a 0x35c4a083930722 0x254c2e081210546 0x3644174893d034a) (w 0x21bc34489488243 0x254c38285c10d3a 0x363c090895b034a 0x11b404580be8243)) (q (w 0x69622c865e8117 0xba633084370cb1 0x11642de83a707cd 0x16dc0804391877e) (w 0xf041f741018b2e 0x21be0c883709083 0x2fb4492c34f13e5 0x2ffc4a48691097a))) (q (q (w 0x299c4f7810112a6 0xea442888450f3a 0x355c2488695128a 0x12040908957071e) (w 0xfa2080c597127a 0x46c2558073086a 0x3a424783ff146b 0xffa546c3bf01f2)) (q (w 0x19dc1f780db00e6 0xefc25584af086a 0x46c08a838a95bf 0x4041d48adf165b) (w 0x272c4af8a8d0922 0x12d449e83bf0902 0x238426a84e71ab2 0x255c06b8941011e))))) (q (q (q (q (w 0x166c0b9408f8242 0xea459684bd1292 0x12046ab8491128a 0x35c4a084b5127a) (w 0xfb2080c12112ae 0x1cc1e389510b2e 0x24341c5889f0616 0x3e407480f5091e)) (q (w 0x23c4ad80dd01f6 0x35c4a084b5127a 0x23e080812112ae 0x2fba06bc0f9150d) (w 0x40c16441018902 0x5ce0958d568243 0x15a21c5c4870959 0x35742b4489f8cfe))) (q (q (w 0x252633f89458ada 0x243a543c46f07e1 0x147c3724a8d81d2 0x2cb612281e295bf) (w 0xfa209fc13f05d5 0x117467b42eb80ee 0x2d925c7c6ff07ee 0x1ad45768b6586be)) (q (w 0x2e9614b82910456 0x12ac25683d119e5 0x30c5554bed8d22 0xb1468282c90666) (w 0x323e346858a97ff 0x33ce30c868d0b25 0x33de1a3834d0eb9 0x90c681c03d03c5)))) (q (q (q (w 0x34662b582438ad2 0x21d25cbc45b172d 0x51a6acc1930316 0x118c00b42e585ca) (w 0x446604d5d88ae 0x13a426b8cc19342 0x228645082ba9ac3 0x342634784871a11)) (q (w 0x5da6b5c1171495 0x100429a8bc105ca 0x35ee18586be85cb 0xc2435f4d898d42) (w 0x2fe60878bf89b1f 0x18ba6c8c77d0e5a 0xca26d6c273088a 0xef2194c2190446))) (q (q (w 0x1e4c5e74425884a 0x6fc31f4dbf9522 0xbfc567863f8376 0x1a2c5444acf91aa) (w 0x13c427d88e51b83 0x6fc0de833d1552 0x36fa554c6a111b2 0x5fc0964dbf850a)) (q (w 0x1ea4104837300ce 0xcf43cc89cf0e4a 0x6fc0de82851522 0x1c1447d8dc38376) (w 0xb4c46c8aa91206 0x295431f4aa981ba 0x2a5c31f4a5585fe 0x6f416888d50412)))))) (q (q (q (q (q (w 0x19c1428dc58376 0x1be447d82d311b2 0x2aa448386f11206 0xb4452a88d49b8f) (w 0xb4c46c812d02fe 0x23ec4818dc7050a 0x2aa448386f90de2 0x295606e82d311b2)) (q (w 0x1bec47d8dc3120d 0x236452a88e90e22 0xdba52ac0dd05a6 0x16e44784aa98f52) (w 0xea447d83ed0c0a 0x240c2528705076a 0x13ec4e186650db6 0xb4446a4dc3867a))) (q (q (w 0x3726481863f1b8f 0x23646e189070de2 0x1f843ca8a5105a6 0xb243ce88710f36) (w 0x37226e1c1bf037a 0x29446e188e90e0e 0x23943e882c90f2a 0x6f408c8113022e)) (q (w 0x40c16988d9037e 0x62c6b44dc3824e 0x241c47488fb0a06 0x240c37887070e0a) (w 0xb2c3ca8a510c7e 0x370c45a81bd0676 0x371c16988d90206 0x203c2bd4a5594aa)))) (q (q (q (w 0x370e25a88e49ad3 0x15ea6e3c0730fa1 0x213434a4dc98c0a 0x319c2bd4dcb8e4a) (w 0x60c1b84c678d2a 0x373e237865a9b9b 0x1f426e8c6a1120d 0x6c405e4dd3951a)) (q (w 0x2e544784dd588ea 0x375e0de83b5078a 0x16ac6ecc285179d 0x377669e86949bb7) (w 0x4400b801b0fa1 0xcc458289069bbf 0x15ec69d86030c0a 0xe9c6a988ec9bc3))) (q (q (w 0x12d44728b77073a 0x7040dd8795100e 0x2c126a9c4dd11d2 0x1b26f1c6190d1a) (w 0x1854141882b0e8a 0x15f41db820d179e 0x370a6f2c5a30af6 0xcec48388b517ae)) (q (w 0x354c69d8a910662 0x6fc0de82cd11b2 0xb4447f84dd11d2 0xc0de8de497af) (w 0x84c0e081bb000a 0x211453388510ee6 0x46c08a87d09aa7 0x12d44728d5b198e))))) (q (q (q (q (w 0x23a416888ff1b87 0x6fc0de8a909bcb 0x37a624487d09bcf 0x23c2626c5571899) (w 0x23fa6e1cdc30b46 0x13744748dc305a2 0x241c6df88fa9b87 0x1c24378870511b2)) (q (w 0x158a6dfc1bf037a 0xe9c42388ed100e 0x23945bb8695073a 0x6ec6df88ff096a) (w 0x2f5c26e88e90382 0x31fc2bd4bd79b86 0x370e3cb86d698ff 0x34b26f5c1e511e1))) (q (q (w 0x19ec2594ded8bae 0x19ec2564def8dde 0x37ce533857a9be3 0x37260e081bd1b91) (w 0x37d635084fb0da9 0x23fa6fbc79d0591 0x374a6fcc2d1096a 0x23c447688790a9a)) (q (w 0x1a542d185a91756 0xb4447f8bd711ea 0x23c25d5cdf911d2 0x354c29386ff1896) (w 0x241c19888b511f6 0x379c69d8b031bb6 0x2eac428879d0ee6 0x23a416888ff037a)))) (q (q (q (w 0x1a845634bab9bf2 0x6f4278851f120e 0x23945eb8903037e 0x168c47f4ac79756) (w 0x37ba5ebc8f105a2 0xed434788b50a66 0x40c198833b0c06 0x34ec2bd857d120e)) (q (w 0x1e745338de70592 0x2f5c34a8851108a 0x7040df81bd11e2 0x2eac47282d111fe) (w 0x350a6a9cde517af 0x2eac4728bd70d22 0x19fc6694d439aa6 0x1a4425584a90236))) (q (q (w 0x2b1c5d588e517ae 0x211434a85971aa6 0x22d419d8d3b139e 0xf1416888ff1a86) (w 0x2b1e5d588e517ae 0x30125d5c441002d 0x23625ebc695187a 0x225a563cac7059a)) (q (w 0x3d415f8c3d8616 0x23540dd81bf01ba 0x178c1cf42bf958e 0x6ec00185630ac2) (w 0xb4c47f4d438382 0x1d343dc8d430b52 0xc2c46c82bd01c6 0x1c00181bf05fe)))))))) (q (q (q (q (q (q (q (w 0x201c56388d50376 0x355c47682b914a2 0x2b1c46a81bb037e 0x11e415fca51057e) (w 0x1d360df81c10f3e 0x1ee6563863f11a9 0x1a720d2c61f0349 0x31c26a1c6870dfa)) (q (w 0x155c2b485f10e02 0x23ec3468619074e 0x16a42d588f111da 0x23646a188ff0b46) (w 0x1a7c47a81b90f72 0x31c62cb86a1120e 0x30126a9ca510f71 0x6fc15c86b90b7e))) (q (q (w 0x31c456388d50376 0x241c6a988d91a86 0x350e52888070d42 0x34ec164810d06a5) (w 0x1e74071874b0f4a 0xae4185869510a2 0xc0df81bd057a 0x85410981bb000e)) (q (w 0x31c43508ac711aa 0x1d346a188ff0f72 0x64444b400394a2 0x4b437d80f511d2) (w 0x165c0bf80670d3a 0xa146ec83751b8a 0xbfc3438d8d11f6 0x241c16a8ac711aa)))) (q (q (q (w 0x2b1c46a88d9158a 0xb24081876b0f56 0x6fc0de80030f2a 0x84e2d58694800f) (w 0x78c07c80310259 0xe9c54f85690be2 0x16a447888ed0aae 0x23ec34a85970b46)) (q (w 0xb4c0ce88ff0426 0x43408188b5000e 0x2b1c0df81bd0592 0xe00188470f2a) (w 0x3432003c4150ad1 0x2b1448342158c32 0x214457282b886a7 0x1e9616988d88e9b))) (q (q (w 0xbf4638c4eb112d 0x29446e2c2b91a87 0x1a1c4838a910f2a 0x23540dd81bf037a) (w 0x23640018903158e 0xaf26e9c69d05a6 0x6f4548879514a2 0x2b1c46a81bb037e)) (q (w 0x374c378890714aa 0xb4c46c80031206 0x376e57288189ba7 0x22d4096819d11b1) (w 0x434033836901ba 0x2f3c15e82b90206 0x2b9469d82c91862 0x6fc0de879d0ee6))))) (q (q (q (q (w 0x165c56388d50376 0x36341a943699ba6 0x2a643c388fb139e 0xb4c17688d90572) (w 0x6fc0de867b0d9a 0x175c00189031b7e 0x7041b4880d0ac2 0x23546e985970376)) (q (w 0xb944834353958e 0x235456286990252 0x40c2cb8dbf158e 0x1e940df81bd0592) (w 0xb2408688b5014e 0x1f443c38017139e 0x3a427384d5057a 0x13ac24880dd01f2))) (q (q (w 0x20342b1839d06a6 0x23d40df81bd06d2 0xc48181c10376 0x2b1c46a8dd30b2e) (w 0xb942df88ec85cb 0x29446af42e59ba6 0x12d426e88e886a7 0xb9447f80031206)) (q (w 0x23b42cd88f08007 0xda62da8cfc85cb 0x2b3a10ac5b50429 0x218c5644acf958e) (w 0x18fc6e9cae51b7f 0x1be4481890705fe 0x18fe56388d50e0a 0x18fc6f2c5c11761)))) (q (q (q (w 0x379231fc00311ca 0x239431f88d90e26 0x29546f0463f8006 0x1e342d882c111e2) (w 0x1c9447689cf14ce 0xbf45e78a990ed2 0x225c16988d9050a 0x6ec0df81bd09d6)) (q (w 0x1a2c56388d50382 0xc472863f11f6 0x1dac6ec4de18b2e 0x165c31f88fb1aa6) (w 0x1e963d28de11206 0x1ee41608d431205 0x350e56388d50376 0x2be42d08deb11d9))) (q (q (w 0x350c3c68725179e 0xb4c46c8a55050a 0x23d40de87a51762 0xc4728ac711aa) (w 0x377a31fc63f11f6 0x1e41f647a591ea 0x1ca25e7c3ab14ab 0x121c5d54729822a)) (q (w 0x2db425e84ab149e 0x2f3c39487d10236 0x1a442ab83c50b16 0x2eae00188e511ea) (w 0x21144838a671b91 0x10d400b86951a12 0x1cc25583ef149e 0x239447a811b078e)))))) (q (q (q (q (q (w 0x2eac478859f0006 0x37226a1c63f11fe 0x18fc47f859f02d6 0x18fc0b588fe9aa7) (w 0x2f3c6f484ae9b93 0x6f46e4857d076a 0x18fc47f859f0382 0x354c483868f1a86)) (q (w 0xc4728bab11e2 0x1e641da8b569b93 0x4543e882c9179e 0x167c6a18dc90206) (w 0x6fc0de8bab11e2 0x23fc00188e50382 0x1dcc6184b578c7e 0x2f3e34a806710a2))) (q (q (w 0x2a9c29787a5149e 0x2e246eb86031a12 0x2d5c47685a5037a 0x241c347863f11fe) (w 0x350e00188e51aa6 0xae460282ed17b5 0x20644088ae5100e 0x6fc6a989071a86)) (q (w 0x169456388d50376 0x18fc47f8b5711da 0x6f4033820c97b7 0x6f40904c058376) (w 0x10d43d24d43837e 0x350c25e84ab090e 0x1dcc60283ef149e 0xc47283c50f3a)))) (q (q (q (w 0xfb403c8dc6980b 0x30144068563073a 0x2f6c47883c50e52 0x6ec5ab88ed0b4a) (w 0x23fc00188e50382 0x18ca5abc8fb0c7e 0x2f6e32c8661086e 0x23fc2d48bab11d9)) (q (w 0x377447f4bab8c7e 0x2f3c0964c058c7e 0x2f3e1a788b5033a 0x34ec1988de3120e) (w 0x301631f88ff180a 0x37469dc3530579 0x6ec0df8bab180a 0x23fc5ab8ac711aa))) (q (q (w 0x6fc69d4c058c7e 0x23fc56388d50376 0x17cc60c4d3b8c7e 0x187c294884b0f4a) (w 0x6e45828bd90c42 0x17ce00188e511ea 0x18fc47f85a3179d 0x241c34785f2979f)) (q (w 0xc4728331179e 0x23fc2d18d3b01ba 0x377455c45f38c7e 0x301447885a30be6) (w 0x235431f88ff037a 0x37122f9cb57158e 0x2b1c46a81bb037e 0x225c17e886e979f))))) (q (q (q (q (w 0x2f6656388d509d6 0x21dc45a847516b5 0xdc40bf818d0306 0x239456388d505fa) (w 0x2f644748c710006 0x23645e78a510f56 0x1e925adcb570be6 0x2394297852909ce)) (q (w 0xcf44834bcf8006 0x23645ad8bcf17b3 0x30ac5ec4bcf8be6 0x23645ad8331179e) (w 0x2d5c00188e50be6 0x2d5e24089f48be7 0xaf406e800311ca 0x2b1c46a81bf14a2))) (q (q (w 0x350c3e887950376 0x17cc3e8c11b022a 0x23fa2f9c00311ca 0x23925adc63f17ae) (w 0x350c5e7c0031ab6 0x23943e88bce97af 0x14bc3d247d18006 0x2894372841d0a52)) (q (w 0xae42bd82ed0c06 0x21444228ae514ce 0x7040dd81bf037a 0x17cc2cb8ac711aa) (w 0x1ab400188e50d1e 0x23fc2f985970d2a 0x23c46a989070c7e 0x153a3e8c8fb0fa2)))) (q (q (q (w 0xeea5e7c1b108ea 0x15ec40f842d0f6a 0x158c20785e90afa 0x23b45ad88f10416) (w 0x201c53385bd0b6e 0x214442388450ee6 0x6ec00281bd0d2a 0x18fc47f80030382)) (q (w 0x1f4431a85f30b2e 0xbfc56440059206 0x2b944318ac711aa 0xb922f4c0050f72) (w 0x120407a8d5b1aae 0xc47286951a86 0x2cba172c63f11fe 0xdd42cb860304ea))) (q (q (w 0xed40c5857d0b02 0x22d447885290f4a 0x2f5c5448bef095e 0x1a3c6a187e30902) (w 0x7040de85e9120e 0x235417f800311ca 0x1e1c53389cf158e 0x143dc8a510f56)) (q (w 0x2b3c5d486be8bd3 0x1a3c28f8d3902fe 0x235417f800311ca 0x1ee45728863158e) (w 0x17a62f488e9000a 0xbfc2f48ac9120d 0x2b944318ac711aa 0x225a2f4c0050f72))))))) (q (q (q (q (q (q (w 0x29f43ca884705ca 0x23540dd81bf057e 0xc4728481158e 0xae41728c3c8be7) (w 0x20645338ae5108a 0x350c25783b50b02 0x7040dd81bf037a 0x2b1c46a800311ca)) (q (w 0x239424082be85cb 0x2e6459742bf8006 0x1e942be86030b2e 0x12bc29483b505ca) (w 0x6f43478bef13d6 0x23640e088f50372 0xc47284810bd2 0x2f5c4788d431022))) (q (q (w 0x374400282bf0f2a 0x1a52001c0050be6 0x2f5c47881b98b3e 0x23ec15f8795108e) (w 0x18fc47f80050006 0x1628f84a88007 0x165c2d18bab11e1 0x21da0e0c63f11fe)) (q (w 0xbf41418897034e 0x350c1c3812d11b2 0xae40de820b0f3a 0x3743b98c3100ce) (w 0x1a544288ae5057a 0x6fc31f88ff0006 0x7040dd8ac711aa 0x6ee1c985548007)))) (q (q (q (w 0x35ca0dec4210fbd 0x1bcc6f141bf8dee 0xafe2cd8b948383 0x3142172c59b1711) (w 0xa6461a43938b36 0x16063468ca88aab 0x2f0a2c4c6890b11 0x60c42945e98b42)) (q (w 0x18fe2018b8e8be7 0x2b322f5c5c70bd5 0x1a3464947a58322 0x1f460c58cf88f73) (w 0x32223efc59d1901 0xa0466548538b3a 0x225e3468c5c90ef 0x163e2c786730b25))) (q (q (w 0x1ee22c9c59d1791 0x16a44c243fd87fa 0x3345a147b98b46 0x23562a98aba916b) (w 0x2aaa46cc01b1949 0x94416b80c31872 0xb2410582bd0572 0x1e743b98ae51572)) (q (w 0x94600181f30546 0x94410582310571 0x7cc151877315ca 0x974658820a84a3) (w 0x164c0f9859d1876 0x30e4061872c91cb 0xaf42b182c90056 0x1da45288807139e))))) (q (q (q (q (w 0x154c04782a30ed6 0xc0f9859d03a6 0x94401182bc91d3 0x94604782a315ca) (w 0x1584013840f073d 0x834128880d0ac6 0x16743be87bb11d2 0xa8c472855303e6)) (q (w 0xc2c985c903a6 0x1aac23f87a091cb 0x1f343db839e88ff 0x308a3d0c40f0d57) (w 0x8cc47287a108fe 0x20342b18561081e 0x1724648808f04a2 0x834023820b0b26))) (q (q (w 0x154c0f9859d0afa 0x76415e447f8006 0x17d414b86608f43 0xaf46bc85628f6f) (w 0x23b6573857a91d3 0x316a478c59312ed 0x4543f848f59312 0x1fcc28a48fb8236)) (q (w 0x6540a345158ef6 0xb223f9c17b02fa 0x76a47fc1070556 0x13f44b941db8ece) (w 0x13ec46947678a06 0x4c23b3c7671182 0x63c44a4903956a 0x624439490790ea)))) (q (q (q (w 0x2cea483c907030a 0x2aae34685950ba2 0x2a9a4e4c2a31391 0x9643204ab58de2) (w 0x201c41e424f849e 0x2aee661836e907b 0x442563c33d0546 0x2b3616382c50096)) (q (w 0x2b3e02980570955 0x2714501ca030d29 0x103c2ee875c95cf 0x2cee00185630ac2) (w 0x2d0e34883c51681 0x2d6e1a7810d0595 0x1b52175c3a905d5 0xef25c7c6a70a0a))) (q (q (w 0x142c3ae4b958f8e 0xdba5ccc0030a0a 0x2eae4318ba98f66 0x1a725e1cadd0502) (w 0x2f5e3458bc98e0a 0x4d204ac0030129 0xc03f41358006 0x2d2e0018b4a80ff)) (q (w 0x236a41fc003107d 0xc5df48db8006 0x1c8e0018722977f 0x1cc2004c0030011) (w 0xc39347318006 0x1cb6001872c8e4f 0x1dfa3bec0030ef9 0xc3bc477f8006)))))) (q (q (q (q (q (w 0x1cae001872a8ef3 0x85a3a4c0030e91 0xc3ae42178006 0x2f660018c748ebb) (w 0xc42145c0030515 0xc61243118006 0x208e0018822980b 0x33da5ffc00317fd)) (q (w 0xc4504c238006 0xe0018d909143 0x22b229bc4c10a6d 0x13ac4544c2589d6) (w 0x39407889589857 0x30d61d483ec9863 0x140c57f818b15a1 0x130429c4c3b8686))) (q (q (w 0x3146257843b187b 0x81634a82051571 0x26ba626c5b31899 0x16cc2de89990c0a) (w 0x26346ab867f153e 0x140c36d81d3040a 0x1ea44e780dd0686 0xae40e587ad14b6)) (q (w 0x62c1b887ab14a2 0x30ec1a1850315fe 0x12e43e187cc840b 0x3140b34c5b889e) (w 0x73439540c58186 0x97c36c86a90b92 0xd0c36d818b02d2 0x1a4c25c41678a06)))) (q (q (q (w 0x1f34228809898bb 0x129402487270e8e 0x150c0b387e518ba 0x19940b4825f0862) (w 0x3143ec80290b92 0x1b6c5e287610316 0x1de2024c3430a06 0x59e2e48099839a)) (q (w 0x206c12fc5ad041d 0x1844129825903a6 0x1f34228806d02ce 0x1d042e48429178e) (w 0x42c39387310a86 0x1b643548bc50db6 0xd0c281818b018a 0x1a4c3f284b90052))) (q (q (w 0x94c0e9825e82cf 0x1f0c3e480990c22 0x10a462d84b90fd6 0x42c02580430a86) (w 0x172402481670e46 0x62c06280290d26 0x1aa436d8bc50ec2 0x23c1a185030db2)) (q (w 0x1eb43d8876d0ffa 0xd0c0c583710f52 0x62c58d82051876 0x1261a1850315fe) (w 0x2663098727104d 0x2592062c15d1309 0x31ec438410b83a6 0x1260c583430092))))) (q (q (w 0x59e123823b0cb5 0x154c302859918fd 0x97e3918740840b 0x2672218c6871569) (w 0x20722d6c6870d12 0x25ec00d8011002e 0x1d0639883f48ccb 0xdc41ba833317b1)) (q (w 0x1d86335857a8e8f 0x2ae23e4ca670592 0x7dc308834d1b86 0x206e0e982bc8fd7) (w 0x92e12582410711 0x209e10c8223064d 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,51509734987504993403814789031726825476),(2,9408947486809692717254),(3,8560320698774741164228),(4,1805979735667294212),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,702641815212294172),(22,515044718053547161499015979150),(26,7674566192526900969608),(36,4685909879624235917343),(39,1468220762757849127),(45,6494006103054195196039),(63,386578382675346380550001040468561434411025),(69,72845344589573134576918664),(71,67),(74,389300641935207681905832873525591345864708),(76,2271904729128194831414527776571396),(78,38884340957047103400135936313234882695),(79,62870636662092569238446216),(98,1035946121728147556),(101,129660319644891343849947155),(103,140754200436967),(107,15369650309),(108,2398355985747843219478),(117,968373436358566035),(128,17114521807),(133,1026938368556441637),(144,170434436153382),(152,14020088513050473963580),(154,2150128559605231334346751075393563),(155,1270082716897075218),(159,75564874335441879278280851),(161,27649843304),(170,9408911461862038323366),(174,15369691284),(176,1035950524204638342),(179,8892402627796626940069),(181,24093073512),(182,1441187619047473169),(185,15369650313),(204,1135039063399170237),(210,9445881516150992003248),(220,206716307120231),(221,222108194734179),(222,138554573168781),(223,1148557008569901229),(224,1148557009375518910),(237,14315123789751604518916),(241,98967590576260),(242,1121524965579727063),(243,125355869642884),(244,125356406513796),(252,1396172512689307655),(253,11678310534),(254,15436464295),(255,126455515504774),(258,38387564200851427920691238),(265,25233924209),(266,1148554810352263394),(267,1806001728584532012),(284,128452353101016640017170444),(289,71335183677961894706446501),(293,9445800424966601416864),(295,13577312602188096593959),(296,8783169755489673232325633542225929),(299,170427658133519),(301,227053312294950),(303,1193490186344906756),(304,128452426897000134244352014),(311,549707643026093256057979797638),(325,277330607695589446404865884176),(326,8633945523490613641361),(330,8892384591956164354210),(345,102266662445202),(351,13208413748962578186278),(366,1873550777608962080),(367,130870721258093759498174490),(370,13208413752811003355174),(371,140754200355045),(372,9445818463007429746864),(373,114362498031749),(392,307041168527758110209454997532),(395,9335106447525834768546),(401,1148557009375109293),(404,1135012671898681519),(405,1135012671898681500),(407,3210012724991264808980),(411,11806488233050628382752),(425,20737630312),(427,9408893426020367302818),(436,140204444623079),(438,11474167581912007573536),(451,1157531217173840008),(453,1108007568822427798),(456,132506520838351),(457,13208413748962577801223),(458,887298196832829572),(459,896305396087570564),(460,950348591616016516),(461,124804368744580),(463,178125984538628),(477,1468220762757849094),(478,1468229558850871302),(486,122060220784775),(489,1035945575865442438),(505,1040449725517054102),(506,15053020595190753755202),(508,923326993851793540),(510,9408924972109419520162),(511,932334193106534532),(514,986377388634980484),(515,119860593524899),(517,178126320082948),(525,887303695062114436),(530,1468229559052197894),(536,1148557009912447198),(575,886454532439467931273647128580),(597,122060220711062),(600,123709488226454),(606,127008023134358),(607,15938536370522745880602),(614,633902378359595187678180262094),(643,122407650373614628820762655),(646,8855473082259450224692),(650,2555846082366163931527589801771038),(651,1441221704109490224),(667,1008928926440472734),(678,132506520920197),(682,9408924951217557463185),(684,15436906723),(704,9408961006405741690977),(705,77380144848956314797605031),(706,616568497283720817802066059390),(707,14430011540),(708,9187550532977523703905),(711,1071984270166769830),(713,196819964190821),(726,136905774579814),(755,13429734148748914294828),(756,1612358493171146853),(757,307042076661112988414421516332),(761,3210026231941520678941),(765,586853704768434610782174871684),(766,1080994217999302828),(767,1135039063399170220),(768,1135037413527748780),(777,13503521126143398363182),(778,13503584177088541343790),(779,13503584176538181550126),(790,1144046262788341966),(791,1080995317645164718),(792,1144046262788145326),(793,1144045712428351662),(799,77078319244940828349309135),(818,1008926177124515936),(823,129757943210210),(853,32039854985043497856811012),(858,1148555905367113890),(864,37783433336941040000933917),(879,633902378359608698477062373582),(885,1153061708313116862),(886,7896021713497137275014),(913,1751936540138848260),(914,3481897),(915,1787965337157812228),(916,15503909011),(917,1751958533056086060),(918,1823994134176776196),(919,3318039),(920,1842008532686258180),(921,7748447747163028619411),(922,1878069768117198868),(923,76473745677187069708615876),(924,24764162152),(925,3514653),(926,11843318661460032880688),(927,14093884498192089227295),(928,262470492037476332790507159556),(929,3318025),(930,3350793),(931,14906410421716555104288),(932,1769972931565568044),(934,1697890048424689700),(935,3252503),(937,139647976980532),(938,3350807),(939,3318043),(940,3416349),(941,148568824826192081376132628492),(942,262470492037476332793191841836),(943,3547421),(944,13208364209916566986790),(945,3514655),(946,1121524965579702487),(947,1144031963700273247),(950,3449129),(951,1607842244797448228),(953,3547433),(954,126035017979635242799349786),(955,14352044320389790793794),(956,1783483730447679532),(957,14499618272979467206722),(958,1819512527466643500),(959,1842030525603495980),(960,14942340130748496445506),(961,15385134048311459332122),(962,13134568226422339575813),(964,63475173286816934754680979),(965,3121461),(968,115154169283443240294711316),(969,2548009),(971,3137847),(974,3547447),(975,1878068121400131634),(976,11363649242107861958661),(978,4612235510912603635741),(979,129202415255684),(985,3547457),(986,3187015),(987,77380587593332631719485585),(988,126459139006569),(989,3318085),(991,3252551),(993,3252569),(994,3318087),(996,124833028351989302738337814),(997,3318097),(998,14610298737421724516418),(999,3318105),(1000,4685968444011913281567),(1003,80273342496875),(1004,3383639),(1006,3449175),(1007,4685968447312864460862),(1008,3514711),(1009,17114521759),(1012,1026900988382969956),(1013,572024229797994543),(1014,864771401797632064),(1015,1134987379439861884),(1016,1143994578694602878),(1017,549711270910478344306795102350),(1018,1080944183911415920),(1022,3514721),(1023,963850593599782998),(1025,1035908187637710950),(1027,3416421),(1028,3449189),(1029,3481957),(1031,2941225),(1033,3449191),(1034,3481959),(1037,1387164214124494868),(1038,1008886589873487968),(1040,170428463235091),(1041,307042983687456031321362907180),(1043,864795044384989340),(1044,810728206269186100),(1048,13909353997715502661680),(1049,3481969),(1050,657604719426961424),(1053,1860053722890649650),(1054,126041880375620437686001684),(1055,1072088113765389845125545582621),(1056,1044962121103302792),(1057,4464580475937112850464),(1060,1148541614467727510),(1061,9335106449725394895010),(1065,463926291520061448),(1066,13134568226422339960885),(1068,1927609364018274324),(1069,15385052987364913676341),(1072,7674566190327676371077),(1074,3137857),(1075,38387859353240412604334111),(1079,11806353092076257116189),(1083,563012080190726176),(1084,132506655137927),(1087,1153061706366836926),(1088,1134992872366907445),(1099,5172638446277990141194655717916862),(1103,1062977070777917636),(1104,51177427936563469212387987540404125700),(1114,1108003719121903763),(1118,170434436251698),(1119,711649014467035166),(1130,13134550211474074665013),(1132,8634058124478226407589),(1133,6247244621162532862840330510303238),(1134,118209647952019),(1135,132506520920200),(1137,1117012568181407864),(1138,13208332683066888069164),(1140,257522057164172478927826354196),(1142,108210298332288151586324518),(1144,13208904707843019284576),(1146,1026940575633997924),(1149,1144032512986611838),(1151,170430141087763),(1153,7708197100478707265419444872511524),(1155,711654512695975969),(1159,15369142419),(1170,680116120023908415),(1171,881506399244266231986502672420),(1183,563012082606768181),(1185,1396163717603147807),(1186,8560320698773868544132),(1187,572025877991694367),(1188,8560320690527531335812),(1189,9408893443614701092999),(1191,1396185709312122911),(1192,544992733543440404),(1194,4464580475937247166496),(1196,1116972980930379896),(1198,36573843258872980180303901),(1200,1396163717603172383),(1245,1441187618913255455),(1246,1441187618913247261),(1247,1008923977161056320),(1248,9335169459979681243189),(1249,1720444885033271358),(1250,1720444885033271327),(1251,6383316631413488566420),(1252,572025876515299366),(1253,1148536116574019782),(1254,108210298305266001851498518),(1255,3383607),(1256,1720444885033295903),(1257,3416445),(1258,1715924790650994720),(1259,170428463464495),(1260,421971238626495623837598853285389619216388),(1261,131401304367238),(1262,14093884496544566927422),(1263,1153061708313116883),(1264,170432557203478),(1265,14094708658023879393302),(1266,8302039248048467902494),(1267,170428463489046),(1268,1396163717401845791),(1269,1148539965200285846),(1270,140202162667679),(1271,3383679),(1272,3137917),(1273,83021986971678),(1274,14094073989),(1275,14094344325),(1276,37783433377477285340905520),(1277,38388006967749042185756752),(1278,1157562001754161216),(1279,8633945526239057166495),(1280,13208364209916567396422),(1281,25703686248),(1282,3121473),(1283,1157565308677881920),(1284,1157494381789249600),(1285,12950091770787864870978),(1286,106113677393950),(1287,140204713124072),(1288,140204713124071),(1289,111225640025578959729721392),(1290,7932847631706153353351),(1291,2548021),(1292,279252316505538580),(1293,9335137996365948010692),(1294,14093884498192760496193),(1295,2629941),(1296,1932097572764778528),(1297,1108009217821393055),(1298,1153061709319864508),(1299,122060220391559),(1300,1720444884831944769),(1301,38388006850631808615448607),(1302,8412724170455587283040),(1303,2629943),(1304,9999646748),(1305,169328347742228),(1306,968387732627292295),(1307,136905774579798),(1308,279807698323500495343442247728),(1309,1148536115768320150),(1310,136349442048052),(1311,4464580475937112711197),(1312,968383332164452484),(1313,87971467542664),(1314,810736454149341236),(1315,3088693),(1316,9372026978707803414633),(1317,716158662482231432),(1318,4612235490570833117220),(1319,127557107761288),(1320,3416373),(1321,135254360342663),(1322,127556637982853),(1323,810736450055700532),(1324,88521222914078),(1325,3449209),(1326,3088705),(1327,21542936680),(1328,1080990362527146085),(1329,1013396237888684168),(1330,1013428126947205270),(1331,3383655),(1332,2941285),(1333,1720444882952871998),(1334,13171443699621292458022),(1335,1153061707440586911),(1336,77380144857964063808397509),(1337,11363757328498918924308),(1338,15237506058024618049606),(1339,5071218969409758505846759375388806),(1340,2398355985748044595232),(1341,3121529),(1342,4612235486722340978717),(1343,127557107744904),(1344,1108009767845642418),(1345,87970997764241),(1346,12986944728737794727953),(1347,1085495068646211720),(1348,135254830145686),(1349,9408947493956518133919),(1350,1876115),(1351,4686035980413802266662),(1352,1396185707835703334),(1353,4685765761686709780512),(1354,1121523315238346888),(1355,2531625),(1356,34155880939183128199970854),(1357,31435871632027606571024392),(1358,13577312605488242360385),(1359,127558718603428),(1360,176480005865532),(1361,13540387581146570522690),(1362,11806488217657465503775),(1363,9445881522749001547998),(1364,1855518784765788208),(1365,631419243840446821342454792354),(1366,623994323983129723818510745796),(1367,210565000568892),(1368,623994323983129723818510745733),(1369,169328817643556),(1371,9335097462319832735940),(1372,170428463489062),(1373,2398355985747843350550),(1374,628940642424295230179183345806),(1375,1044949475913769093),(1376,10920940921526195453990),(1377,10920981453922841788454),(1378,1396185707835727910),(1379,4685765761686911189014),(1380,208915733127228),(1381,4686035998005317124127),(1382,93702007797182399720439826),(1383,122060220211335),(1384,19647332235247982129446932),(1385,9445818464106941382829),(1386,5192920853161189796119410466488524),(1387,11879637126),(1388,37783433354935644885319712),(1389,37783433377477282723438624),(1390,14020088513050473668653),(1391,77380661420849021799112919),(1392,1711436586065436741),(1393,238048428572710),(1394,3547445),(1395,4686036011203080994847),(1396,9408965512754617892927),(1397,13134635782615975370820),(1398,8633927506343123763357),(1399,176480005750844),(1400,1661881595122548768),(1401,9482747975546707083364),(1402,1157565308677881968),(1403,1157562001888608368),(1404,10920981453923647135782),(1405,2924841),(1406,846776246755033139),(1407,1720444882952634419),(1408,77078245480485829578571935),(1409,1396163717603049503),(1410,9445881522749001547966),(1411,170427859386390),(1412,127552476291141),(1413,1044961022799061125),(1414,572025876515356704),(1415,208915598377011),(1416,14020912673427993042964),(1417,9372081014208897974367),(1418,76473745654672370307825840),(1419,1134986279256596529),(1420,1396151622169837599),(1421,19647332235247982129479712),(1422,1711436586065731685),(1423,4686035998005518450719),(1424,14020088513050473570349),(1425,936835043887792261),(1426,1441187618913255441),(1427,7084252354570109820981),(1428,2398355979149968146454),(1429,810733703222796349),(1430,98967120617604),(1431,9445818464106941358256),(1432,1044961022799618212),(1433,14093884496544566927454),(1434,9445818464107209957552),(1435,3137895),(1436,1121523316177813670),(1437,3969686470582679748221268326546125840978395172),(1438,3121509),(1439,9076811512392852299974),(1440,1108009218089869510),(1441,127008694296791),(1442,135254360244374),(1443,1144046262788087982),(1444,279807698323500495343442067494),(1445,2576175538829649066685521377902640),(1446,1720444885033213983),(1447,12617996332615759978518),(1448,136904970150000),(1449,1153060609605869629),(1450,1153045213624926303),(1451,14429618309),(1452,9445818456959444705440),(1453,1396185709312000031),(1454,9445818456958974943392),(1455,115458654150789),(1456,207266331443260),(1457,15237906878391454023718),(1458,77078245219249011094184093),(1459,12819161239),(1460,9445872513900143747260),(1461,9445858995404277252220),(1462,9076843046387410083975),(1463,7010483411371250794591),(1464,14094467253),(1465,9445881518900173889726),(1466,8781690634858913120422),(1467,14430011573),(1468,1013430327111630998),(1469,1148541614467629206),(1470,8449626707038779580580),(1471,131956697145449),(1472,1116971880479072305),(1473,1080950779504418839),(1474,1153045214563803169),(1475,38387453479834795660148768),(1476,13208364209916567396390),(1477,1044962121102721159),(1478,117658348609669),(1479,1720444884026613847),(1480,111225861386506744800010288),(1481,131951059542065),(1482,1837524728295251974),(1483,8781650092015765151889),(1484,2576128491667288936085707345477676),(1485,1135039057157390385),(1486,11400574283493642354724),(1487,9076870068535266418886),(1488,7748489604918071411913246125047870),(1489,1080969473349386289),(1490,5172611206758950477435745191829649),(1491,9298194926832661831741),(1492,1950094376940568624),(1493,1715907196317302832),(1494,5192928282312435154891671529078943),(1495,15302172813),(1496,140754200363223),(1497,1148544913002610895),(1498,7563957791725995524232),(1499,229256563884092),(1500,4612172442925298745376),(1501,15385147566807795408932),(1502,1071983720075550886),(1503,262474420603587145679784525828),(1504,9445881522749001416894),(1505,37783433377453643022172205),(1506,1720444883154198590),(1507,123314603042287727034376258),(1508,1139547611433148648),(1509,1441214007528095776),(1510,1657386792460812336),(1511,1153054010859307153),(1512,9150566960191495086200),(1513,7932901679850289528979),(1514,136354743591017),(1515,1139547611097530583),(1516,1819512527936503857),(1517,633902075796053850299794063534),(1518,131957302001836),(1519,846776247694557221),(1520,62871780364728738858016908),(1521,9408947481311798935711),(1522,1612345848116297798),(1523,1612345848116322374),(1524,1720444884026662943),(1525,936862535100989575),(1526,8523395679379461947524),(1527,140202162667727),(1528,9150589481488032718968),(1529,614092616356500735821922615416),(1530,981897982156210240),(1531,170432557203494),(1532,170430141186055),(1533,1144034165945630846),(1534,77077913200374231879385247),(1535,421967749342159461738097653846165642330116),(1536,7637744768020833730696),(1537,14093884496543291498527),(1538,342311506240749574),(1539,1589840493758890006),(1540,169328817643540),(1541,208924121587772),(1542,25502392427),(1543,968387732626989206),(1544,208915598377019),(1545,208915598368797),(1546,9408965508355497582782),(1547,1720545490481061935),(1548,1148557009039663292),(1549,77380661164111953040498845),(1550,307042983687519092713074475052),(1551,170432825614374),(1552,15503966423),(1553,314468809833471633322033012780),(1554,139104327958556),(1555,9408979023553701462238),(1556,1603340298196131876),(1557,139103656787996),(1558,13208337187766832357414),(1559,1396143375564267558),(1560,1116979029250982008),(1561,208915598417979),(1562,127556637491333),(1563,114861087508177387602452557),(1564,13208337187768711176199),(1566,1144037465621381278),(1567,170437120507942),(1568,77380661380308928101482672),(1569,13134568226422474448964),(1570,210015244607582),(1571,1720444884026679390),(1572,1071984270166999255),(1573,9445881516150925017278),(1574,1108016365720871127),(1575,1148550411634622679),(1576,628947897160025245293376422038),(1577,13135104156977221902372),(1578,940942028867007175288410374204),(1579,108312969494662),(1580,10920940886889431367685),(1583,118207567093831),(1584,118203875909655),(1585,1720444884026376251),(1586,9298167939327006572692),(1587,4464607518978239905830),(1588,72845418376549429549342860),(1589,70730204196258027511496836),(1590,15053047628335000698926),(1591,9445881521099734106175),(1593,13134550210374361710597),(1595,981902380337037398),(1596,9408956502805039865976),(1598,1139547058992291960),(1599,314470019275912684102266372134),(1601,129660762420795607546511374),(1602,1860056471401144342),(1603,463926291654377480),(1605,1139547059797999736),(1606,1860056473280430142),(1607,9408911461862038323398),(1608,196819494412367),(1610,14094540948),(1611,1873554626503786566),(1612,122060219670551),(1613,1044962121573073032),(1614,1085494518219407496),(1615,1117025213370474616),(1616,9445872508951535780027),(1617,5192923331761462141452026243301538),(1619,9261373541367982907558),(1621,2941239),(1622,122408425186410819356295234),(1623,9076883579334148350118),(1625,10957834409676634619940),(1626,1148554810352271575),(1627,8228216242957416915008),(1628,1148557009912430780),(1629,111225787599528250737033264),(1630,609136625549340423124380074134),(1631,9076838533990616055943),(1632,1080983771162443888),(1634,279807093712985205292776423456),(1635,14429888645),(1636,208915598770267),(1638,127008492937366),(1639,1044949476047986823),(1640,1044948926292172936),(1641,9076843046387410583686),(1642,797193765671976968),(1643,1085495066833854599),(1644,72544109475047531231707272),(1645,72544109475056877080543368),(1646,127557309087877),(1647,4685896368824548327446),(1648,3800322047248028663830),(1649,3800322039550373519382),(1650,115461875736723),(1651,1333122671218917412),(1652,1049456924033458338),(1653,1616862089576857638),(1654,1148557009912176828),(1655,923346788416626824),(1656,70622499260159227230391534353090650210),(1657,9408924972660920205478),(1658,1720444885033402462),(1661,950362887616233620),(1662,140204444623080),(1663,887312492833161380),(1664,1144046262788169902),(1665,108313976340645),(1666,1396172513696170031),(1667,13208337187768711651407),(1668,140202431144134),(1669,9408947495606859612358),(1670,9408961004756541432034),(1671,14020088513050138124341),(1672,206716307038309),(1673,13221855397),(1674,1153045214564835488),(1675,1153045213557817503),(1676,8707908163813707849908),(1677,77077913385045457242562722),(1678,1720444885033271361),(1679,77380144830940816776732848),(1680,4686035996356855111709),(1681,9408979023553499766974),(1682,111225344855152483302244369),(1683,950348591616041092),(1684,14093884491596093440062),(1685,62870636653085369849487496),(1686,1062977070912282788),(1687,1121526065091354820),(1688,1121527164602982497),(1689,1148557009912316094),(1690,1616862093402554430),(1691,13134590746619634556964),(1692,1153054010859307168),(1694,3088695),(1695,563012082606809141),(1696,9445881516150522241214),(1698,9445881516150320775343),(1699,633902377326325282232486584470),(1700,4464598511778850947140),(1701,114362498449541),(1702,1044962120297414791),(1703,9076870068535266394319),(1704,1148545463832297679),(1706,9445881521099398504670),(1707,15369650324),(1708,711647912471830561),(1709,15503909014),(1710,1053966022494265479),(1711,27918278760),(1712,131955221045360),(1713,940927525594274722597115961394),(1714,23958855784),(1715,14020556910503813685308),(1716,10957861432924002074662),(1717,716158662347915399),(1718,4464580495730872451108),(1719,9445881514500046700703),(1720,9445881516149314142367),(1722,1616862093469294630),(1723,129757943210148),(1724,2924853),(1725,1711436586065240093),(1726,1108003719927685270),(1727,140204444549345),(1728,1044962121103302852),(1729,87421241950353),(1730,1387164214594281522),(1731,1445711009750097970),(1732,1711437685778194461),(1733,17181909223),(1734,17114800369),(1735,1711436586065240109),(1737,16644571189),(1738,140754200477925),(1739,87970997764231),(1740,140754603155688),(1741,135254830145734),(1742,1108007568553951367),(1743,999917328669073543),(1744,1441205211434975263),(1745,136904097587335),(1746,28412044382406501225152534),(1747,16643530805),(1748,881451091441421184915596673085),(1749,1144046262788284590),(1750,131957436235919),(1751,1121528813937500375),(1752,9335137996365948010660),(1753,9076766473646993891463),(1754,123709487833223),(1755,102265185853586),(1756,1400686560898859058),(1757,1396185707835703318),(1758,1396185707835727894),(1759,237503035449404),(1760,136904097587350),(1765,19932323944),(1766,11806208975238779363357),(1767,8892402629997261234352),(1769,169883070341180),(1770,8892344050210917433480),(1773,2941237),(1774,20871848040),(1782,1044962122512236653),(1784,1130538761300140182),(1785,15237506058024618049574),(1786,14093884498193632993367),(1787,238047623168022)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2742718,get4 s2742718 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2742718 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x195a55ac2530c25 0x30ee2e785d108de 0x316e2e785d50d99 0x174c2e785b30cdd) (w 0x31c62d4898918bb 0x162a63ac5af0b19 0x174c2e8858d00c6 0x32066ee82c698f7)) (q (w 0x2772644c1f31571 0x296c34a4c938d42 0x174c2e7866e994b 0x1a845b086948cdf) (w 0x32a62de866e96c3 0x15a2658cdcb0421 0xe9c2b74cc38b7a 0x33de2df866e9997))) (q (q (w 0x33e62e985cf1995 0x7cc69dcdcb0415 0x33e40e589a50b42 0x262465489a104ea) (w 0x350e2f0875c9953 0x32a64c48cf71951 0x1bf637e86870dcd 0x1741d4841b016d)) (q (w 0xfbc1f884df07a6 0x170c0d7847100f6 0x100c112821f053e 0x17542e883790dfa) (w 0x246c185883e853f 0xf5c15f8b711032 0x7cc4a685c5076a 0x1cc07487a699ef)))) (q (q (q (w 0x354e1f4849100f2 0xc2c46a883f1019 0x354c1ce82cd1236 0x22ac26e89a919ee) (w 0xa7c61d846f09be 0x12d44bd85271196 0x1bac33a868f12d6 0x15cc4a685c50dce)) (q (w 0x1bf44d2859d0ab6 0x32a42ea85d106f2 0xd3c165429f870a 0x40c08c88cb03e6) (w 0x20fe0f9820e8dfb 0x239261dc1d30581 0x322415c8347046e 0x299c4e78a510546))) (q (q (w 0x1dac40385610ed2 0x33de2ce855303a6 0x339a3b7c76f0ac1 0x9d46a9c1d319ee) (w 0x32a414f89ad0b3a 0xa7c166891a853f 0x32a625a89a4853f 0xae2337c66f1311)) (q (w 0x74c1518211152e 0x35ce34686e6952f 0x1aea5cac7311729 0x13ac4554d918d42) (w 0x340c2b44dc39352 0x173c10f8d038ad6 0xecc2b74dc58ba6 0x348e3468d229b8f))))) (q (q (q (q (w 0x372618584df1155 0x21445728dd18572 0x26244d481d30d2a 0x25ec62e8c7109ba) (w 0xa8c1e2896b096a 0xb3448d82d3134a 0x37426ebc29f132a 0x21444c48ae503a6)) (q (w 0x31c44bd869518ba 0x269415189a9096a 0xe04169891b18b6 0xa7c4ca82cd070a) (w 0x31c602f81fa8703 0x1a442408595095e 0x8942e8838112d6 0x375c14f89950ba6))) (q (q (w 0x87c2db829c853f 0x7ea1c0c29f044a 0xe0463dc58d18f6 0x37462e982250ba2) (w 0x3ec1b782ed0585 0x214468982d50f66 0x11c403d869507e2 0x89410f829b0b52)) (q (w 0x26b419e867704ea 0x25ec14f89330d1a 0x31744c48381096a 0x26946e8869112d6) (w 0x1c4423a86568703 0xa742da858912f6 0x174410f83810536 0xa7c2e985cf044a)))) (q (q (q (w 0x4340c58cde8703 0x3941cb4cdf89f6 0x37460d3812d01e2 0x375e4f78aff0589) (w 0x376642888450f3a 0x370e17f82fd1b85 0x8dc6838d050eb9 0x199c33186a7081a)) (q (w 0x27745c8864118c6 0x25342e2859f0c0a 0x273c1c0899504ea 0x24cc19e89ef14ce) (w 0x14cc37746a7853e 0x147c3774ddf935a 0xb2a6f0c5d10baa 0x377c46544a38946))) (q (q (w 0x1754198833b067a 0x8dc2b04ddf8ba2 0x1a3c4d64de3846a 0x19ba6efcddf067a) (w 0x1a3c56f466f8b36 0xdba56fc5d10baa 0xb446e24a1f943e 0x354e2ce8d529bcb)) (q (w 0x26246a982d11235 0x9d41c089951bca 0x379e03d83ee9bcb 0x2efe15282a7177d) (w 0x1e740f98c2d1521 0x30b64228a6710a2 0x30b26f4c4b512d5 0x26941c089950b46)))))) (q (q (q (q (q (w 0x37ae14f89331bca 0x1a546f583b51bcd 0x87c14e829b08e6 0xe044ca85a3044a) (w 0x379614f8de5134a 0x174423a86ff0cad 0x3cc5414deb8b9e 0x64448d81031156)) (q (w 0xdcc55c82cb02fe 0xa7c49982751bbe 0x97e12f806c81e7 0x1ecc079c0f31bd1) (w 0x168c34a88510f3a 0x37ac4bd8381132a 0xa6c14e8de5135a 0x7cc14f8225043e))) (q (q (w 0x26926f5c381132a 0x37944d68deb19fa 0xa7c112821f053a 0x1e740f980f29bcb) (w 0x269434a88510f66 0xa6c14e863516a2 0x265414f8225043e 0x3ce6f285970702)) (q (w 0xa726f5c3051155 0x149c3774def8ca6 0x37ba6fcc3311196 0x379414f8225043e) (w 0x149c19d88ca9bdf 0x37ee2e883310dd6 0x22ac42883051751 0x13744d484df0d2a)))) (q (q (q (w 0x24cc6fd859704ea 0x25ec6f78de5053e 0x18d45a840f381e6 0x3cc4d28def853a) (w 0x379414f8225043e 0x89410f8dee81e7 0x12aa6f7cde5053e 0x376434a4dfb8232)) (q (w 0x37fe0f98dd89bfb 0x194c32a854f09e2 0x1a9c0bf897b1342 0x20cc28b8373154a) (w 0x2144422884d0f66 0xe044ca8de504ea 0x269407989ad067a 0x1a5414f89331bde))) (q (q (w 0x37bc4d28de50b2e 0x1a9e2cb86948cab 0x38066f28def134a 0x30b4701cc5f1bb1) (w 0x232c08c81f31c02 0x37942cb833d0caa 0xa7c4998381132a 0x2daa32ac0f3135a)) (q (w 0x173c2ea82ed05fe 0x128e3ce84a296d7 0xcf44288c2d1bb2 0x381634a8e0183e6) (w 0xe044ca8de50b2e 0xa7c4998def134a 0x19544b580f3135a 0x8941b18de081e7))))) (q (q (q (q (w 0xa7e3f1868f0452 0xafa1c0c0631b65 0x1dfc415416b82d6 0x1d726d9c6150cab) (w 0x203c5c44de18c12 0x1a2463d480f9582 0x26542c4897a98f7 0x246c1938c8909ca)) (q (w 0x8a42e8821f05a2 0xa145544de58ba6 0xbb46f28aa9939e 0xb4c499833d1266) (w 0x26a462d8d99135a 0x174407986591342 0x29a44724c5b8b9e 0x31ea534c1d31a6e))) (q (q (w 0x31ee2e982250ba2 0x24fc18482f714d1 0x37144c48a698bb2 0x246c63d89951bcb) (w 0x379448d4def859e 0x31ec4ca82d11bcb 0x3cc32c89a118b6 0x1af262dc5cf0ba2)) (q (w 0x37bc4d04c7b8d42 0x316c38489a90e26 0xa146a989888e13 0x24cc1688dc51236) (w 0x268437889ad0e12 0x25ec2c489950e0a 0x174c2e88c5b0e0e 0x272437c89ac9bdf)))) (q (q (q (w 0x246c6f281f31342 0x17442c4899505a2 0x1c244998c5b0ba6 0x32226f2cdef1352) (w 0xcf464988710f3a 0x1c4449f89a09c0f 0xb4448d82ff18b6 0x37bc4d48de512f6)) (q (w 0x2622384c7091266 0x1c2616887091b8a 0x217c533880919e1 0x316e2a9885710ba) (w 0x13ba5a8cb510e11 0x1d72678c49101ea 0xae26e2c5dd0bb6 0x36144c44de5942e))) (q (q (w 0x294464489950b62 0xdbc3d487ab139e 0xa145b582a31bdf 0xb4c49982d11236) (w 0x26b4373833116a2 0x1a6434d85d10baa 0xcf454d46998e12 0x2d465d581309537)) (q (w 0x2eae649886506dd 0x262464481d31bc9 0xcf42da85bb132a 0x1c2434d8b6b0d32) (w 0x246c15182d31266 0xa146f74de585a2 0x2dac1518de51342 0xb44499891b067a))))))) (q (q (q (q (q (q (w 0x1c2434d869905a6 0x1c2615282b88d33 0x207a5b5c2a90589 0xee415f481f8e56) (w 0x7c43934de583ea 0xa141b74def8ef2 0x382e3508b329c13 0x1a12706ca031385)) (q (w 0x2a2408182c70542 0x383e2e985d50902 0x3846181828106dd 0x274c709c5df0d75) (w 0x1a444ca4e15908e 0x13744d44e0f9c1e 0xbcc7098b989c2f 0x1ecc4a685c506de))) (q (q (w 0x211c4e98add10a2 0x27bc35086d70c1a 0x1a644d28695108a 0x2b7431c86ba95bb) (w 0x1b5c499884713a6 0x1a5442289ef0d42 0x2a256ec699134a 0x3ec096805100f6)) (q (w 0x89455e8403044a 0x7c04c4051833e 0x1e9c15581ed03e2 0x44c08b82c70596) (w 0x253470080510206 0x13c4428879d0d9e 0x2b7435086d7085e 0x27bc68e8b4d1196)))) (q (q (q (w 0x1a644d28695108a 0x14670b8933067a 0xed419e8c2d1c1d 0x24cc68e84f10956) (w 0x21144f7805112d6 0x269434a88510f3a 0x2f0a04cce170d32 0x20ac3bc86130606)) (q (w 0x1bf40f887310e4e 0xaa4350894d0b8a 0xb2c12c82c70556 0x1e9c00f833d0206) (w 0x1e7404c811b022a 0x1b5c68e842f10a2 0x27bc3508933067a 0x269470b8695108a))) (q (q (w 0xb34028896b0d32 0x266074812c80a3 0x269426e8b611351 0x13744d48dc90d32) (w 0x232a028c0511236 0x40c08c82c7069e 0x146028897a8153 0x222c37f84750b05)) (q (w 0x7fc14282831342 0x8940338055041e 0x7fe0f580f30b9e 0x265455583df0b19) (w 0x1ec4458283107e 0x8a447c85d1043e 0x832201c0670ba6 0x137c0f9832d17be))))) (q (q (q (q (w 0x100c33b868d132a 0x8a410f806703fe 0x1a54428877301f6 0x1a644d2893309ba) (w 0x22ac18289bc83ff 0x8a60cf81ab1196 0x8a407d81ff0259 0x269434a88510f66)) (q (w 0x24cc26e89a90d32 0x137c6f586c283ff 0x16dc4c489a10bb2 0x174c2e8858d18ba) (w 0x2c0c6fc82ca8453 0x1754114899503e6 0x2c3a114c1030ba2 0x7cc45582c9060a))) (q (q (w 0x8a4346899509be 0x8940ff810318e2 0x211c4e988510f3a 0x24cc26e89a90d2a) (w 0x1444d68699134a 0x232a0ffc2cd12f6 0x8a6198835d13d2 0x100e0ff869905a9)) (q (w 0x232c0f9810d0591 0x1bac6b98527132a 0x1c0c2e885d50452 0x2cd44d042298546) (w 0x8a44e788450426 0x269407985cf0ba2 0x246c20187030d32 0x1444d6897b03fe)))) (q (q (q (w 0x2b7c381829e83ff 0x1444d681ff12d6 0x373c4d0405192f6 0x3cc2e785d10b56) (w 0x165c4bd8699134a 0x198c2bd405180a2 0x7fe3028b3301e7 0x1c9a114c07b0179)) (q (w 0x1d2c071429f821e 0x9742bd40e38e46 0x1a64654425584aa 0x80415c440380a2) (w 0x1e74572836f1572 0x3d46c145838f66 0x232c455888b0232 0xdc40c581910326))) (q (q (w 0x377c34a88510f66 0x14434c89a51266 0x1cb22e7c40312d6 0x129c2ca46fd83e2) (w 0x7cc34786ef132a 0x31c405482c9135a 0x8942e885d50206 0x5744c440a98ba6)) (q (w 0x214457282b903a6 0xa8c4a8869501ba 0x1a644d282cd1236 0x896201896b0b9e) (w 0x26522e7c3b5057d 0x17440f581f3177a 0x344c57e45d58ba6 0x87c2ea8b77058a)))))) (q (q (q (q (q (w 0x21443ce8ddf01f6 0x894176840312d6 0x1a644d286951236 0xb3411289331b86) (w 0x154c128820c844b 0x355c4c4872383a6 0x74c67c89888e97 0x37407c8a3303c6)) (q (w 0x299c3a5891b043e 0x21142ea877315ca 0x12f44ca869510a2 0x2694112891b0b8a) (w 0x100c4b584810d32 0xb1c19880a8843f 0x87c1518ddd0206 0x89448d840312d6))) (q (q (w 0x5b2054c699134a 0x1740bb421f8326 0x26946f48050844b 0x19bc4ca8c490d32) (w 0x1a644d280a90b2e 0x1df2028c5d10ba6 0x1902054c781039e 0x2f02201c42f084e)) (q (w 0x179435e44278dea 0x174635286bc8b8b 0x83a2e9c63b133d 0x85c3d145d5850a) (w 0xc0c2e24217861e 0x17162db83e6861f 0x1fba337c2a90ef9 0x16f4330469980e6)))) (q (q (q (w 0x1e8e14384548e97 0x1d723d3c2851799 0x3162445c3b703de 0xa410848ab8046) (w 0x16dc67948cb8046 0x67c0d8887491f3 0x171c6c889a69237 0x25363548c029267)) (q (w 0x25ae15181cd13b1 0x1924bdc5f90add 0x8c410549898136 0x18642ab8c8e932b) (w 0x6ec41d49a18b5e 0x9fc13c87788377 0x1c2617b8708934b 0x18ea4d4cdd510f5))) (q (q (w 0xb6c41d47a38f46 0x199c35d42db858a 0x1bd4379897c9077 0x27660cf8894935b) (w 0x24aa555c0430419 0x190a55ec70b0e1a 0xdc5964add881e 0x2f1c56e83f495bf)) (q (w 0x2bf6387898295bb 0x1bd637b86f51255 0x2bf637a8afd1275 0x2cb60e683070581) (w 0x35ca065c1070195 0x186463a4b358c32 0x15fa5dec68d0aae 0x6344214bc383e6))))) (q (q (q (q (w 0x1b4430281ba97bf 0x1b462d785688377 0x832410c1071041 0x17e40f14c03804e) (w 0x1b462ab86d08bf3 0x8aa1abc05106ad 0x14404e422b80a2 0x27fe02889fe813b)) (q (w 0x2bb2558c0511561 0x1445564aed80a2 0x2b560288ad4955b 0xc5a425c0511095) (w 0x1445d6431780a2 0x460288010975b 0x5a146c0510519 0x14400d401780a2))) (q (q (w 0x252e028894a8037 0xa52624c0511945 0x14468d429580a2 0x31760288c6a98b3) (w 0x7923b2c0510ec9 0x1445d241e580a2 0x31ae0288d5c974b 0xb6a028c05111b1)) (q (w 0x2ef447942db8552 0x714477890911fa 0x185c13c864291b3 0x44c3f74c758c76) (w 0x72c13a820a991f 0x32a64d286409947 0x190a679c0111051 0xce43be4cf9850a)))) (q (q (q (w 0x1d741a285149a27 0x6c3f745159846 0x115c63580111847 0x115c5fd4d1b88c6) (w 0x5c4014d5d88c6 0x25f26e1c0110036 0x33ca6e4c7030e02 0x35126e7c01b002e)) (q (w 0x154c2b04d4586c2 0x37a61b0822a9bbf 0xae26f5c2ff0d85 0x186456a4df98cce) (w 0x4400b8c229c1f 0xbbc17d877c9847 0x37e66fc86be9c27 0x5ea70bc5530ac5))) (q (q (w 0x1a341af86eb1b5a 0x351a5d6cbad0456 0xd843754d4786c2 0x386e30186ea9c33) (w 0x22925d6cd471759 0x21ca4ecca5913b2 0x21d26a3c1950336 0x351e6a38895034e)) (q (w 0x207270ec5d90ac9 0x1b9270fc0e501e2 0x38861e9843b087a 0x4400d80170039) (w 0x389620a83ea9c47 0xbee17d81d70571 0x5ea713c6090c81 0x183436b4e298662)))))))) (q (q (q (q (q (q (q (w 0x38b60cf88c49c57 0x38be28d85251b9d 0xe22718c4590c65 0x2d1c2c64e33852a) (w 0x38de0de803e9c6b 0x2562046c08d02c5 0x238a71cc113022e 0x9a40bd4e3b89a6)) (q (w 0x1ad45b24e3d84d6 0x138c4714b658456 0x238a71fc5230a32 0x188c32e4e418a4a) (w 0x391629688e29c87 0x2c72723c3b50949 0x44c4624e4995d6 0x10642ff4e4b8fd2))) (q (q (w 0x32e2726c56d0ad6 0x1632727cced0bfa 0x8bc31e4e518c06 0xb1c33386d69ca7) (w 0x18240fb857a9cab 0x350e2ef8d429caf 0x6a72cc1131051 0x2cea72dc4d309c6)) (q (w 0x1841124b3b8cc6 0x397612c86d6844b 0x397e32184290c79 0x38ea730c27b06e5) (w 0xe8c2b84e3b89c6 0x148c4714e638bde 0x14d47224e658a32 0x13442708dce9c8b)))) (q (q (q (w 0x138608b8c8e89a3 0xfb41f8843307a5 0x5ec6d686ee991f 0x399e339856c9b5b) (w 0x39a608b81130fe1 0xfa25c4cd351711 0x207c2f34e6b887e 0x2b244f88a1c8bcf)) (q (w 0xee41db8740903f 0x39b622986408e83 0x39be0c9828906e5 0x190a738c0a10179) (w 0xa246924e739066 0x344e1998d129ceb 0x34a273bc625154d 0x8d410b4e798686))) (q (q (w 0x299c23f423585ae 0x25ae0e8896a85af 0x2034402877305ad 0xa8c2a981d30ac2) (w 0x6fe0df835685af 0x2f0216dc9cf05b5 0x2f0635686e70882 0x163a73dc4c11b9d)) (q (w 0x17d41ab4e7d8c36 0x39fe168890a8beb 0x8aa740c61b0cbd 0x182c59d40a5814a) (w 0x253436d86d90c1a 0x15a42fc856c9677 0x7042fa86588bf3 0x25622facc590c32))))) (q (q (q (q (w 0x17c2c84e8380e6 0xe8c174805080bf 0x15ac2b486af052a 0x1abe2d4897485d3) (w 0x7242d48db111dd 0xba26d8c5970386 0x17b45b48ca10cf2 0x3a162d4899085d3)) (q (w 0x2362743c5ab1365 0x189c69148d98b56 0x25f42d289748c4f 0x3a262d489149a47) (w 0x265a745c5ab1239 0x27bc0ff4e8d8b56 0x20403f4e8f94ce 0x38d42c8407f82b6))) (q (q (w 0x56e2db85f48103 0x189a2fac3c10b1d 0xd5e425831d06ae 0x25d4174c5bd05d1) (w 0x36c447e462792fa 0x167c4c24db18b56 0x328414a4e359316 0x39f61e08e7c9d23)) (q (w 0x3a0255bc3a3156d 0xd7c1154e8188b2 0x27e148809e9d27 0x353a741c0791d05) (w 0x16746ef4d4f8c36 0x3a5631186569bbf 0x2a4c1b8886515fd 0x64c0364865867a)))) (q (q (q (w 0x19cc68c8b689d2f 0x16ec38285ed0ce2 0x340c11d856a9a33 0x37a61af8de89d33) (w 0x180c74dc1eb0b1d 0x34b62d78d2c9d3b 0xa7274fc62f1609 0x3a8605f80b704ce)) (q (w 0x7b457c87931571 0x360c4494ea38672 0x32243cb8d289d4b 0x3aa64b582b89d4f) (w 0xc9a74fcbc11d3d 0x181c6f042e185c2 0x3aae0e682b89bc3 0xeac096803b0ad9))) (q (q (w 0xcc45d44ead80f2 0x106e01c841a9753 0x398a626c6911899 0x16dc73e4e638b7a) (w 0x23562ce88d49cfb 0x353a757c5ab0f4d 0x8cc4114d4f8b6e 0x2e462cf8b909047)) (q (w 0x32f241fc5a3107d 0x23c12f4cbd8d22 0x2e561c78b9484bf 0x2d92065c2ab0195) (w 0x171c6a14aed95da 0x350e2e38dc496cb 0x37823a0c38f0e81 0x16744074dc58b92)))))) (q (q (q (q (q (w 0xb5e2ce82d6901f 0x316a23fc1d308fd 0xe3c4454c5b8b42 0xe361c68adc871f) (w 0xe32065c47d0195 0x1c1c6c5438d979a 0xe741da83e69117 0x2f363b6820a95bb)) (q (w 0x345a1afc35f1891 0x19ac5714c49833e 0x18146948c7f10e2 0x31fe2df899095c7) (w 0x322268bc3311911 0x1c9423f4de1942e 0x126c2be4eb194ce 0x3ace3ca88110596))) (q (q (w 0x27a21b6c36d1605 0x146c7204eb58f2e 0x286e2de8a1a9c83 0x4275bc07307dd) (w 0x289275cc46308ae 0x18945cb4ebb883a 0xd843f94ebd8a6a 0x1fce2d0820a86c3)) (q (w 0x185a73bc68d1ced 0x4f40bc46178caa 0x39f456b8e80827b 0x1e4c10546558b6e) (w 0x1bf470947938592 0x375a37ecea315f2 0x180c2c94dd7939e 0x7041348bbc9d7f)))) (q (q (q (w 0x3b0603a812c84d3 0x155c2d886251a19 0x3b163028bc29d87 0x3b1e67c88330f31) (w 0x33a764c0f313b9 0x6c6794ecb8e0a 0x252e29185191296 0x25f2679c5a312ed)) (q (w 0x90c6964ecd8b56 0x166c48b42438aae 0x28b44bb4d2d922a 0x23bc2cd88f2945b) (w 0x242430c81549d9f 0x38d20aac1c50392 0x16944774e3594c2 0x167c48b4ed191fa))) (q (q (w 0x45c72c4ed3923a 0x3b5628c8cc09cb3 0x2f262db8bc91201 0x1d723c4c4850f11) (w 0x294441e4ed7971e 0x1cde1d38736907b 0x1bcc4c14ed98aae 0x16a441e4edb8e16)) (q (w 0x3b7e050817a9dbb 0x2a7a770c39f0ac5 0x2f2771c5570b66 0x3b96050817b086a) (w 0x3b9e2fb83ad0add 0x388a645c4d51915 0x3ba627584d509ce 0x3bae17883010ef9))))) (q (q (q (q (w 0x3bb617a83070ef9 0x322a777c2a50575 0x6c1ca4ef19782 0xecc1d68407002e) (w 0xa8c0e68002875b 0xcc44f44003811e 0x3bd62738dce9de7 0x23c0714ef789aa)) (q (w 0xd340f68ab881c7 0x165422280649df3 0x3e440e43cf879e 0x26c05b4efb81d2) (w 0x104421b80169dfb 0x1b6424f81ba8823 0xd1c3548c63058e 0x2fe44f7896b0e5a))) (q (q (w 0x74c49341bb8546 0x249e3bf8c6c893f 0x3bb406f80e10e59 0x287e50f8d8498db) (w 0x206a77fc2a31b09 0x36943ca815114a2 0xf0475b865482a3 0x3c0e0398bea9e03)) (q (w 0x2392782c2d31275 0x227c6ab4f0794ce 0x227e2f683a70b7a 0x19dc4fb81e70585) (w 0xb4c73f4f098cea 0x3c2e07087a09cff 0xb04153c2a71809 0x3c3607487f4980b)))) (q (q (q (w 0x205440d80e108fd 0x1e543cc8a510e4a 0x16bc1214f0f8546 0x15ba788c5ed0487) (w 0x8741b14cff99fe 0xb847274f138432 0x3c567878c889c9f 0x1dcc57288ab1035)) (q (w 0x74c16b8ddf101a 0xb5e0f982a30b3a 0x1c9a78bc5c10d39 0xd1c3bc828b00d6) (w 0x23fc5fc8ef90466 0x3c3c16b8ab9041a 0x7cc67b8d530b3a 0x1c9e0e9808f0546))) (q (q (w 0xa8c16b8b531b09 0x3c6e68c869c9e33 0x3c760e4821511e5 0x3be45198bf918d9) (w 0x16dc7804f1f8546 0x18d4393897708b2 0x1972393c97906ce 0x139c332862308b2)) (q (w 0xc4c425829509aa 0x23ac31385ed11d6 0x390a311c55b0c6a 0x189e189884b052a) (w 0x197446182750be5 0x390e30f887f1ae2 0xdb2780c5191aa9 0x63446181f30676))))))) (q (q (q (q (q (q (w 0x16dc4428d7112ee 0x195c13a829104ca 0x1b2c33284590cba 0xbb418b862109aa) (w 0x139c27588a511d6 0x72c67d8b7086db 0x201c2af8561073a 0x3ec2a981f31d66)) (q (w 0x195402a83ee99f7 0x33ec4bb88f90b6e 0x2c1455383310876 0x28942eb80fb1e12) (w 0x1abc191861f08b2 0x139c26a866512ea 0x25fc166892b06da 0x33ee29a8d4486db))) (q (q (w 0xa0c32e84611109 0xd746b84d4584ea 0x3c8627386649e13 0x3c0c77d4f2389aa) (w 0x21fc33a83a71aae 0x23ac0df8f231782 0x17ca0dfc92b1306 0x101c1cc4f03850a)) (q (w 0x1dcc0f987229e4b 0x3c9e6f08f188e47 0x30641768c051b09 0x23542b0840f0bae) (w 0x2b942a981d31bca 0x299c423880710a2 0x244a207c695108a 0x33ec749436d86da)))) (q (q (q (w 0x30a43914e939ae2 0xa440164f2983a6 0x3bac3a34f2b8432 0x9de13b83728e8f) (w 0x25da796c7470672 0x56c1b6840f881e 0x1abc4ba88eb0d26 0x35c467d835e9e5f)) (q (w 0x804172435f8d5a 0x16dc74042e59bbe 0xdcc4bb827519f7 0x21443d9833d1c02) (w 0x9de1a082769ae3 0x22921a0ce0112ed 0x244c2758f230e4e 0x3cbc4c18975059a))) (q (q (w 0xbf477f4727896a 0xdb4740c4eb114a 0x3c8a1b6c92b12ea 0x2b941b689831ae2) (w 0x24ac357869510a2 0x35c625a86930e4e 0x4b408b86550681 0x230c050807b006a)) (q (w 0x11640c68183110a 0x5fc2758f23114a 0x2b941b689831ae2 0x1c9c495869510a2) (w 0xd0634984b50d5e 0x2ee05d82490059 0x92625a86230681 0x9a44618cf3147d))))) (q (q (q (q (w 0x23ac176831706be 0xd7e69e8c8884d3 0x25dc67986950662 0x9a44898f111c86) (w 0x28942758f23114a 0x92449583410bda 0xa441154269896a 0x351421b874a8523)) (q (w 0x33cc702436d84ea 0x188e4958f1112ee 0x195a32ac0fb113d 0x188a393c59708b2) (w 0x260c12483410caa 0x210a134c4b504d2 0x186c393436d86da 0x16f43db462399e6))) (q (q (w 0x11840508f2b0456 0x6340c188851186 0x17b417e836d02fe 0x244a1b6c8a511d6) (w 0x3c8c311836d0caa 0x9a465084eb09ce 0x17b425a82491256 0x181417242498682)) (q (w 0x299c42388071722 0x9a64268833108a 0xd061ae819d0711 0x388a125c24b0bf9) (w 0x8f414e436d89d6 0xa7629a8e1a847b 0xfc2311c07b07d1 0x7cc747465580f6)))) (q (q (q (w 0xc5c3158e188e4f 0xd5c20789128c57 0x23c2207c8eb0632 0x60c34688c3053a) (w 0x13ac79188a51782 0x1ecc533836f0662 0x210c34a8851108a 0x25d4207892b050a)) (q (w 0x92425a897d1d9a 0xbb4421429d85da 0x21445d4887e881f 0x209c11e86950176) (w 0xa141b382ed1d9a 0x28429a862b12fa 0x6340c188851186 0x13ac2738f23114a))) (q (q (w 0x6fc142840f02fe 0x3b344758983053a 0x8f612484b512fa 0x37c07081f50e61) (w 0x17ac0e68b2d0416 0x2e3c320840d07ea 0x2b943b986051722 0x20cc42289ef10a2)) (q (w 0x340a0fac695109a 0x2ea14ec5570b66 0x28c46181a108b6 0x9d41438885129e) (w 0x108c14e897703ea 0x25d42738f230d96 0x21443ce8ae51dfe 0x212c45289130d2a)))))) (q (q (q (q (q (w 0x1adc18f831d0632 0x3b3447589791282 0xbb412484b512fa 0x1ecc28b40bb847a) (w 0xbb4766869510a2 0x2ec4be892b050a 0x2ee12484b5047a 0x1a344618ef31781)) (q (w 0x377c49589770682 0x127c0e9824105fa 0x6862eb89750bfa 0x180c1988d6f1185) (w 0x257431e836f0306 0x6840df828505fa 0x1e7457288071066 0x2144423884d0f66))) (q (q (w 0x9244be8ecd0d2a 0x3c8c512841d0bae 0x2ec4c184eb114a 0xb3449541a1896a) (w 0x2f8446141bf9226 0x5fc0c68183110a 0x19dc07d82c2847b 0x8f41b983311782)) (q (w 0x6fc1428cf90892 0x214442687b31066 0x904123824d0d2a 0x9244be8ecd0bfa) (w 0x3c8c512841d0bae 0x244c05d84eb114a 0xf0c1f6429d896a 0x159c0f0881d00e6)))) (q (q (q (w 0x3ec5b886830586 0x244c14e83a7151a 0x260c7918a250342 0x244a0d0c4b50176) (w 0x176c153429d859a 0x127c6c2885b0582 0x114423880715ca 0x21443b982111586)) (q (w 0x3c7c022c1d30d2a 0x2b943ce89791282 0xa9e0e9869510a2 0x176c31c82a51dad) (w 0x9fc13c849f1b0a 0x25040e982a71e3e 0x2144572879d12f2 0x21144f78847100e))) (q (q (w 0x1652152c4230d2a 0xa9e33c86710782 0x25d479182a50539 0x684124897d1d9a) (w 0x17e2152c4b51256 0xe9c2d983c114aa 0x345c1c4431d8aae 0x9d41438885035e)) (q (w 0x108c18e897703ea 0x1a54428879d1e46 0x25e44a086b7056a 0x92425a897d1d9a) (w 0x6fc2ad81a10176 0x6fe25a892b054a 0x6fc152c4eb1149 0xbf415241bf896a))))) (q (q (q (q (w 0x6fc1428045081f 0x92425a8ecd12fa 0x934224823c808b 0x175c2fe8cf90482) (w 0x7ac153423d92fa 0x1b5c0e586030416 0x1b3433e869f0586 0xdcc4bb80fb047a)) (q (w 0x25f4142833d0bd2 0x3c8c27588a512ea 0x20cc022891309ce 0x1ecc3b98a6713de) (w 0x1a544288845109a 0x68405d8ecd12ea 0x11625a8249037e 0x108c18e81f512ed))) (q (q (w 0x250435b82b51e46 0xa140d08ecd12f2 0x12d4124897d037e 0x360211ec0450ab6) (w 0x11244bb83a70b66 0x1ce41428cf91722 0x3ec6ab42a78bae 0x3c8c15386cd0cf6)) (q (w 0x2ec766823d1226 0x9244be81bf0342 0x12d41528045096a 0xdc41408d12808b) (w 0x301442d40bb86ea 0x26aa0d0c1d31b0a 0x9f41ba41bf988a 0x974309423d8602)))) (q (q (q (w 0x16cc1f842498daa 0x119c22d8bfa8503 0xc0607c8f0c854f 0x2ec77583391cc1) (w 0xa7e083829e8177 0xc762e385c90ba5 0x39c224fc45b1081 0x12742bc451788b6)) (q (w 0x26c3f8449d8cd2 0x9401385648acf 0x24bc2cd892c8acb 0x17ae00883988ba7) (w 0x24b2309c3d90921 0x3b6a315c9350b4a 0x1146798abd1c0a 0x18e626e84b512ee))) (q (q (w 0x25f457e860511e1 0x11434a884514ce 0x19a631c85a3096a 0x97c396818d0e8d) (w 0x395c47f820b004a 0x13ac45281f3107e 0x299c6f28669050a 0x21143d9879d0ee6)) (q (w 0x25d42a9869510a2 0x25f44bc89410b46 0x2cca334c4b50c72 0x19042858d070cc6) (w 0x21144f78a6703ea 0x181434a884d1066 0xfa421f80bc83eb 0x221403d81af08b6))))))))) (q (q (q (q (q (q (q (q (w 0x244c0fa8275050e 0x1adc4958afd059a 0x7d625a89791282 0x19f61b3869305a9) (w 0x19fc67f81cb1a75 0x19f45b881f30d06 0x1b2445281f5050a 0xe9c2758f230d8e)) (q (w 0x1142d186690ab6 0x137425a863912fa 0x7d426e897683eb 0xbf46e641f5896a) (w 0x43464281428c73 0x43464241438a1e 0x1194008450f8a1e 0x148c76a466988b2))) (q (q (w 0xa8c78f8d848cfb 0x1a54428879d15ca 0x12d44bc894103a6 0x25d427588a5053a) (w 0x24ac0228afd096a 0x3a044ba429d896a 0x60c1884747896a 0x7b41b9836f1bc6)) (q (w 0x2c0c19d866b0552 0x6341b943119286 0x1bbc5cb8331110a 0x3c8c31283c10a6a) (w 0x1d1c18888c3054a 0x1e743d989790d6e 0x211c403885115ca 0x1a3435689750d2a)))) (q (q (q (w 0x260c4d6828503ea 0xc4625a829d008a 0x3c8c03d84731081 0x1d1e2db818d110a) (w 0x11cc05e80a11e45 0xa0c442807b0336 0xa943a3837304ea 0x7d419e850f1186)) (q (w 0x1a5442887b3108a 0xc44367871f096a 0xa741b38693008a 0xa7626e84b50d5e) (w 0x371a152c0c301c5 0x1b1c022431183c2 0x155c1d3856909ba 0x11614e81f50b66))) (q (q (w 0x7d6382870d126d 0xa7640d8c6d1b09 0x1d1e4ce82d71321 0x1d2e17e81911635) (w 0x1ede0c8819310e5 0x64417e8d8706e9 0x216e5358b3a904f 0x21ce35483470db1)) (q (w 0x1be44d38adb133d 0x17362e685c70de2 0x267a44fca7b0d29 0x319a3d3c5970f4e) (w 0x172e2e585c90b46 0xe52478c61b173d 0x317425749ad99ba 0x1194319816694ab))))) (q (q (q (q (w 0x1220b3c21907ee 0x24e457b88d11102 0x25c478188d094d7 0x29ee49c88b115ee) (w 0x1af2561c18b1795 0x7ac16282a916ca 0x180c48a85570b1a 0x4c42888509122e)) (q (w 0x34744ee86d71c56 0x1c44491891d0d42 0x150a4eec33b0df6 0x2d945e385018a02) (w 0x1a8c16281ed0efe 0x1b0c61988770cce 0x273c19d81830f4a 0x1ff43d589d30f52))) (q (q (w 0x2b6e18289bd0f62 0x274449186f9123a 0x27bc4e989dd1226 0x26f43d487ab139e) (w 0x34ba4eec3051232 0xf1448b4afd874e 0x168408c84ab1667 0x13c427c84031222)) (q (w 0x1dfc5b28bc70a86 0x275a59dc919011e 0x199c3518b3b0672 0x1ff435f86c31866) (w 0x1ec44e789d31066 0xdd43d487ab0f5e 0x1be448e828510ee 0xc140c88b0d1246)))) (q (q (q (w 0xb4c48589dd1172 0xb4404786970d36 0x7ec0818e3c93af 0x16340f580630596) (w 0x180c48a85570b16 0x347436b813109e2 0x1eac4e789ef13a6 0x2eac1b789170f52)) (q (w 0x2474350833d050a 0x1bec388819f1246 0x277445c89d71226 0x226c4858921060a) (w 0x1a6c1698697011e 0x7b46f749dd85a2 0xa14550836e9677 0x1a9459d8ab8973f))) (q (q (w 0x23c06f8b9f1753 0x73415d87a9139e 0x294415182b903a2 0x2e7e142836f0f56) (w 0x15ac35085d71a1d 0x22a437d85571166 0x72c5cf88a5114e 0x287c34d82b91816)) (q (w 0x1eac4e98a510546 0xdbc3d489cf1912 0x2dba5cfc881050a 0x2d1c36d827104e6) (w 0x7ac59c858d0c06 0x26e46de8ac50206 0x266c2ab86fb033e 0x2e7c4c7898111a2)))))) (q (q (q (q (q (w 0x287c31a869b0d2e 0x273c64489ef0546 0x2204142836f0f52 0x180c5c34b4793ba) (w 0x7ac6e0858d09e2 0x26e46de8ac50206 0x25c42ab81830df6 0x263c45889811336)) (q (w 0x273c4f4869b0d2e 0x2dbe440836f0f52 0x2e7e45286fb1165 0x4145f0cba90d7d) (w 0x274c3d489cf011e 0xa8c15c81d1039a 0xa141b787ab14a2 0x4ce0998774980b))) (q (q (w 0x37c1658ba91676 0x7445648b9f180a 0xae415d8c0b039a 0x274c6448b4716de) (w 0x1ea43d589cf14a2 0x23c142836f143e 0x1dd64ee82a31102 0x2d1e45287111159)) (q (w 0x273c06f80e117c1 0x2c6c0e686390f52 0x2b4460582a30306 0x1eac4e981830546) (w 0x1c444d846398c72 0xb7c7544b6f9302 0x5340f8879d15ca 0x2b245868a8f10c6)))) (q (q (q (w 0x53635082a301be 0x5360a68dd30575 0x1bec388899f1366 0x5344c142df8546) (w 0xb7c4bc897d0df2 0x23c3ba8b4716de 0x5364ee82a31102 0x1e7457280030571)) (q (w 0x178436142df8546 0x2d1e3968d130eeb 0xb7c43182a317f2 0xce419980df01c2) (w 0x1e545288d6296df 0x258c16f886316de 0x37406f80e10fc6 0xccc19c82a3011e))) (q (q (w 0x25d419d88c312f2 0x1d946d642df9a7e 0x4644f6867b0cfe 0x23c5a34ba98a66) (w 0xaec572886312f2 0x8e25a3c2a305be 0x25da041c5e10106 0x8410481f315fa)) (q (w 0x1b0c09b85d702b2 0x20c68987570d7e 0xcec4bc8b4703a2 0x1e343928d3f12ea) (w 0x2b94431878f0e76 0xa1415182df0576 0x45c0bc40219afe 0x34342b586e118ae))))) (q (q (q (q (w 0x25dc2eb85571a5e 0x23fc09781f30d86 0x2fe401080c10196 0xdd40bf8ba912c6) (w 0x2b944e787ab10c6 0xaec3c3878f14a2 0xa1469f897505be 0x35fc4c088c312fa)) (q (w 0xa8c44086970df2 0x2e7c19d833113ba 0x8634d814d067a 0x16846e28df30f0d) (w 0x72c4ce82b903e6 0xe9c15185711a5e 0x23c35f86630d46 0x17842eb8d3f1322))) (q (q (w 0x288a041c9b30bbe 0x2dbc2b589730cfe 0x2b9415c82bb0396 0x175c04188630f3a) (w 0x26ac19982a3011e 0x34fc4c8833b11a6 0x3702041c33d1366 0x2dbc4b981190a42)) (q (w 0x23c3ce8ae50576 0xcf446989ab0546 0x218c36140c18676 0x1c444d980830182) (w 0x2e7c01089831372 0x1a6c34b814d067a 0x35da010c9dd1102 0xae436181cb0bae)))) (q (q (q (w 0xdd43d58a5113a6 0x20e15188810322 0x32243618ded1151 0x1eac0e589cf13a6) (w 0x62c5618b1b0f52 0x220404188950676 0x18e2041c2850546 0x233445680c18676)) (q (w 0x22040478083026f 0x32240f2899a8107 0xcec4de87a9139e 0x20c45888d114f6) (w 0x1b3c34d89dd1102 0xb4c010853d0e3a 0x53614288268107 0x5664c788b115ee))) (q (q (w 0x173469f8adb1189 0x4dc69f88a70322 0xa8c440808302b2 0x1c7436789dd011e) (w 0x20e16980210a7a 0x64458680c111a5 0x225402488b28183 0x18d437c8a6b0182)) (q (w 0x2204169808f0106 0x263a041c02113ba 0x18f209bc98111be 0x2e220acc5d90b4e) (w 0x7ea104c34d03ee 0x18e2c6858b00c6 0x24a211cc6731559 0x72434242df808a))))))) (q (q (q (q (q (q (w 0x26ec46945cd838e 0x11447346399276 0x15ac1228d028d2f 0x1d5e5ce881a8e77) (w 0x25924ddc51d1a29 0x1652535c96f0b52 0x29ee34884a90cfe 0x284a561c1d310a5)) (q (w 0xa1c56dc84d1066 0x163478004968f 0x12ac25784c70a71 0x11cc14b80be8a73) (w 0x2aee6898aba96df 0x109a055c4430155 0x162a213c68f0a3e 0x2e2634485570b62))) (q (q (w 0x4fa5cec07b10f5 0x3aaa09fc6b10626 0xe6425443138612 0x13c47064b9f872e) (w 0x186436b87f09753 0x1a845a84be18c06 0x359462a4b51867a 0x5e2602cca510ba)) (q (w 0xd940a384070a62 0x86c19687e309aa 0x105c1ca82270442 0x1f8c3f841478232) (w 0x1fa21b2c7ef1592 0x296c34a85a902ba 0x51c192836510ba 0x168c46c414785da)))) (q (q (q (w 0xc964e886950b52 0xc943f78db10d29 0x1ea43d689ef14b6 0xe5419d818b06e2) (w 0x36c41418842864b 0x57c0cd832d106a 0x86c176814702fe 0x22fc3f68395044e)) (q (w 0x1fb43ff82ed064a 0x57e64687a8828f 0x15b2024c2fd0091 0x1a8c5b243258b62) (w 0x7242c843658d4a 0x239c34883c5038a 0x14bc2948dce882f 0xf9c1c089ac91b3))) (q (q (w 0x26b61e286910e52 0x33a622c0451221 0x16ec4a240cf8e22 0x319e2698406928b) (w 0x82a646c7bf0ef1 0x1dcc0e78ddf0466 0x3286423880710a2 0x2dd60e481c516e9)) (q (w 0x241469f8e4d11dd 0x7240e1821b141e 0x33fe2df8cfd11fa 0x34fc47785b11c99) (w 0x7240e1821b0d6e 0x8045594d0791fa 0x21c43d98ae506de 0x6419e89c917c2))))) (q (q (q (q (w 0xbfc3508015001e 0x37845594be191e6 0x20544724d0d867a 0x34343cc827d05de) (w 0xcf40e98c891aa6 0xb4441487ed1212 0x363400c800f002a 0x2f245f089049a1b)) (q (w 0x16d42c68f1d1212 0x7140e489010d12 0x20a43f68d0d11e6 0x3c00a890105a2) (w 0x191c6c54bc98032 0x15ac0e286890b1a 0x2f860e481c30b76 0x242415181f3151d))) (q (q (w 0x17b448282ff19fa 0x7240e185bb0ad6 0x2f244778be11006 0x240416888290fda) (w 0x2f2600c800f002a 0x1e7440a88711d91 0x7cc64485a10f32 0x1fb45f0c605067a)) (q (w 0x3c00a82d11052 0x24045e488fd0032 0x345e17f836e9a1b 0x2be467fccff11dd) (w 0x1fc464487990e4a 0x240416888291a1a 0x3c00c87ed03e6 0x34ee5e488fd002a)))) (q (q (q (w 0x34f634386f11d3d 0x34f44828d3f19fd 0x23f41108d3b0662 0x34343f885731792) (w 0x1fb448082d11052 0x33fe00a800f0032 0x362c2dc86f10101 0x1a2411081c9038a)) (q (w 0x33fc4798d07120a 0x240416888291792 0x5400780190fda 0x1ab424085cc8103) (w 0x319e2718c669793 0x33fe3508a030dad 0xb0a683cb2b1591 0xbfc18288d71462))) (q (q (w 0x34360e181c705da 0x366a289ca0b0a25 0x1ce40ac4a0b8a3e 0x16dc3f488fd050a) (w 0x5400780190b66 0x1764142863c8e73 0x1fd456481548c7b 0x21344e988330c7a)) (q (w 0x3b8c34a87e9108e 0x3c00c87391a1a 0x1fa20aac1c3002a 0x3c00c8ee30b52) (w 0x5540e1863d802a 0x1fb239cc8f302ab 0x54007801902aa 0x27cc51d415591e6)))))) (q (q (q (q (q (w 0x1fc419d8a3b916e 0x6400787ff067a 0x28ec3ff4d3b802a 0x28ee00a8019001e) (w 0x62c1b1842711d5 0x1a5442887b306e6 0x1ffc3f682270442 0x5400c800f008a)) (q (w 0x11469d8a3b02ca 0x5400780190fda 0x1e744f78e5486c7 0x12ac42888450206) (w 0x242431884410d2a 0x23f41428d3b06c6 0x105c1e285970b6e 0x55448280450ffe))) (q (q (w 0x643f682210c06 0x5564798015001e 0x2a8a1b1c3c516e9 0x1af40988ab50bc6) (w 0x1ecc4e987e906de 0x141442888471dc6 0x383434a8d0d0a16 0x1ce447b88e10386)) (q (w 0x241435088f3067a 0x3c00c8015008a 0xd8c47381c30c7a 0x2edc423442791e6) (w 0x23f468685d90426 0x16342d985b70fd2 0x241421387f10d1a 0x5541b188e7008a)))) (q (q (q (w 0x1fb40e481c511e6 0x55600a800f0032 0x37407d8b111051 0x109e00a800f0032) (w 0x4b41418067107d 0x40c6c18195106a 0x7cc4a182c9116e 0x71c10d82c3065a)) (q (w 0x5543f682270386 0x3c00c8015008a 0x359c6c287e88b1b 0x1afc333858d1052) (w 0x1dcc57289d3084e 0x343442888470f3a 0x24140e185970d2a 0x3c00c87ed008a))) (q (q (w 0x36144144427802a 0x343435f86670b1a 0x2b943b9879d0fd2 0x1a5442389d310a2) (w 0x7240e18a9f1d9e 0x24140aa87ed0ae6 0x3c00c8015008a 0x2b9461d458d884e)) (q (w 0x1fa4767869510a2 0x343407d8a9f1052 0x70c213858d01ba 0x24140aa85730392) (w 0x3c00c87ed008a 0x1b0a213c081002a 0x23dc391455d8aba 0x1a544228a6710a2))))) (q (q (q (q (w 0x2f222c6c1550b36 0x165c54f463d8d1e 0x241239cc1c90386 0x175c34f8d0f0d8a) (w 0x24240f98a908d8b 0x120436285cd0d1e 0x211c4e988510f3a 0xa8c47787390d2a)) (q (w 0x163447783a70ade 0x1ffc0aa81c90386 0x5400780190fda 0x137426f832c82ab) (w 0x2dc4161814711d6 0x12040aa88d701f6 0x89c0e181c70436 0x5400780190ffe))) (q (q (w 0x5566168694828f 0x380c34a41c78b46 0x71e0f9833d038e 0x89e0e481c31dcd) (w 0xcb6294852f080d 0x163635686f316d1 0xcb4347838b080d 0x20421381468b9b)) (q (w 0x15cc39c8ece8103 0x14ac2988406828f 0x70c2de8a9e884f 0x1ce63fa86c58392) (w 0x641da8bc30c0a 0x15ba51dc015001e 0x14c421383ad083a 0x70c51d84ab0a56)))) (q (q (q (w 0x51c3f189090392 0x3c04082d312b2 0x72213c0150032 0x6406e80f514e6) (w 0x1fa251dc015001e 0x640ae8a739e52 0x201c0a38015001e 0x140c6ff4a3b9476)) (q (w 0x109c5394aa3869e 0x299c55188b713e6 0x21444238845100e 0x51c31e89090d2a) (w 0x1143ff84dd11d6 0x109e00a800f0032 0x21145728a671475 0x51c34a8851108e))) (q (q (w 0x109c482863d8546 0x51c1af86949477 0x136c22b840686bf 0x101a539c54f099e) (w 0x148c28c8aa389b6 0x2a8a55ac70314e6 0x1452551c51b0a4a 0x382c5908e15171e)) (q (w 0x29cc38b88fd0c0a 0x21144e989ef1546 0x22dc3f58695108e 0x24244a386a106be) (w 0x23ac0a381b3156a 0x241451d88e7096a 0x20447b88e1084e 0x51c1698900828f)))))))) (q (q (q (q (q (q (w 0xb3446b41478102 0x239a0a3c081028e 0x311a1afc63d096a 0x7cc5e1857b0856) (w 0x211453389ef0c1e 0x25642d181470d2a 0x64007808105a6 0xd7c4824427802a)) (q (w 0x2dec2e688eb044e 0x108c1da83b70ffe 0xb2408184270fe2 0x20a415188510f3a) (w 0xb4c4ac81f3059a 0x21145338c9111de 0x6400a800f0102 0x181c39c4227828e))) (q (q (w 0x324447782270afe 0x7cc0a3884514ce 0x20416989590b46 0x1a5400780150032) (w 0x20416989590b46 0x51e00780150032 0x89e381851f0a9d 0x17fc0e481c31661)) (q (w 0x1764739435f8ad6 0x70c10d835e876f 0xc2c49f421b8392 0x109e1a38c6286bf) (w 0x226228ac2d30101 0x18c4185832d09d2 0x20a43f48441127e 0x2ddc77183631842)))) (q (q (q (w 0x12d40a387ff11e6 0x6431a851512b2 0x8840e18015001e 0xcb46d545cd920a) (w 0x23cc1d083631842 0x6425a81470ffe 0x8861108015001e 0x173411085151201)) (q (w 0x110461042218c6a 0x23cc273840706c6 0x1143ff814709aa 0x64110851512b2) (w 0x15e2110c015001e 0xe7a027c57b009e 0x3ac43c6432d8f7a 0x8321b1c2a30f0e))) (q (q (w 0xd3c75345cd99ee 0x1ce628e8d9a8c7b 0x86e2cb821b1da1 0x256245bc2cd0101) (w 0x6400785150b56 0x18d410d48e1802a 0x64007851512b2 0x175c665421b802a)) (q (w 0x274c09886bd11de 0x7240e18695108e 0x86c48289090d42 0x3c28a8959008a) (w 0x2262098c0150032 0x23ac098830b09be 0x241445b88290442 0x3c28a8959008a))))) (q (q (q (q (w 0x101a098c0150032 0x2ad210dc4db099e 0x20411088eb0366 0x3202098c1311133) (w 0x23be08182a3069e 0x120451188bf1512 0x28ee57388be91ef 0x120447b8a2309e2)) (q (w 0x13c42908a3a91ef 0x241434888f69477 0x23ac0a384dd11e6 0x238445b88290442) (w 0x226448481310ffe 0x64007851512b2 0x1a2c2544131802a 0x145608c8a648443))) (q (q (w 0x33fa44cc6911005 0x1fc445bc59f0c0a 0x12a4348868f1006 0xe641cb822112b2) (w 0x88626e87ef0262 0x200c435859f1949 0x1a2c34889c312b2 0x36f45bb882891c3)) (q (w 0x40c68e88710f3a 0x147c3f888e1095e 0x13743f7822109e2 0x4c41cc8397072a) (w 0xe641cb84ae8443 0x13ac3f748f78262 0x1fc42cf860519fe 0x1a4434789591006)))) (q (q (q (w 0x388c4f988f70d16 0x884332818b0322 0x4c41fc83ff080a 0xcf43f842218926) (w 0x882532c68f11ef 0x14cc25948f791ee 0x124c0c588bf13e6 0x29cc505866494e7)) (q (w 0x10141108a6511ee 0xe641fc83ff072e 0xbf441442218262 0x23de2758b77003a) (w 0xe5425781230921 0x1a3c0988399072e 0xa8c17f80d89417 0x2a8e2df8aac94e7))) (q (q (w 0x200a55acd3f11ea 0xe6c2cb859f0b22 0x2e7a590c131072e 0xa141b94b3189e2) (w 0x1fc41108c850f52 0xe5c25781031416 0x2da627881310732 0x23de3d988f706e1)) (q (w 0x200c3f78d2910e2 0x13c45b4869111c2 0x282c3f88221072a 0x23dc42848e18262) (w 0x181467f87ef0372 0x4c411083950b3e 0x238a0dcca0b0fe2 0x1a4440181b90d16)))))) (q (q (q (q (q (w 0xffc1fc88e1173e 0x12ba0dcc131080a 0x6e4532834313e6 0xe641cb8a0b0fe2) (w 0x24920dcc4930262 0x1c9c42242218926 0x2564401859f0d2a 0xe5c257868b0d22)) (q (w 0x13c411081310732 0x4c41cb82210956 0x238626e87ee8443 0x16442c5826d0c61) (w 0x24962d0872691ef 0x1e7440a887103fd 0xb4c5fa41ff8f32 0x10141ff81b913e7))) (q (q (w 0x1652532c13107f2 0x200c301869f14ee 0xe6c69486db0db2 0x29de0988399072e) (w 0xb3c16382a31051 0x40c53b88710f3a 0x2fd41cc8397095e 0xffc34582210372)) (q (w 0x2cc4098840507f2 0x2dda0dcc1310d16 0x200a167c131072a 0x18d42cb859f11ee) (w 0x4c41ff83970736 0x2564367859f1132 0x40c255459f8372 0x1e7436b8667058e)))) (q (q (q (w 0x34a4278839710a2 0x181434a884513de 0x1a4440181310b3e 0x22660dc89590442) (w 0x180c2ca81eb1571 0x34a436d88291006 0x21143ce89ef059e 0xe6c278869510a2)) (q (w 0x25642cf8899072e 0x12a409882210372 0x4c41cc83971132 0x114c31188348373) (w 0x4c41cb83950892 0x1b0c15b8edc8443 0x5743f485d91776 0x388c1b680f50fde))) (q (q (w 0x7ac5908543030a 0x1e744e987fd0592 0x13c44288847109e 0x40c1108533117e) (w 0x1a3c1cb84af0546 0x29944ac8b771052 0x6e43f8851f0cca 0xe6420283f907fe)) (q (w 0x11da110c131072a 0x165c1f383ed00f6 0xe5431a82210d2a 0x6e43f8851f072e) (w 0x256409883f907fe 0x282c3f8422194ca 0x16e466941b98372 0x741858b10856f))))) (q (q (q (q (w 0xb3e6ab80dd01ea 0x17641b6c1d31775 0x274c16787e90b3f 0x84c428884715ca) (w 0xb3e09883990b56 0x238c1698ab50fd9 0x10141cd8635059e 0x4c41fc83ff072a)) (q (w 0x190a167c8e10d6e 0x1d5a41ac453050e 0x1e4458e883b0cc6 0x1fa42ec85a703a6) (w 0xe6c31a86b71546 0xe6424880dd07f2 0x27ca3abc131072a 0x10141ff83f9029a))) (q (q (w 0x16fc2fc48998262 0x74151889911ea 0xe6c3ab87ef09d6 0xb3c33282b5072a) (w 0x4c420283f907fe 0x226625a89588eaf 0x31dc16786650eae 0xfe41ff84050372)) (q (w 0xe545b841b98262 0x6e441481310732 0xade34482b68373 0x28aa167c23b16f9) (w 0x1c5564757830e 0xfaa470c3e7000f 0x91c20a81e30062 0x33d21f5caad0ad2)))) (q (q (q (w 0xdca201c4030c16 0x3e424848f79a26 0x45406b839a93e7 0x19fc33984ad1b3a) (w 0x28ae2ec8d909417 0x6e2532c84713a6 0x6c53bccc10022 0x3bf255ac46318d6)) (q (w 0x34fc4d94b1180e2 0x2f2a590c5c118fe 0x3612598c6c3140a 0x2c3e52889d3161e) (w 0x37e2592c1931649 0x1afa5b4ca5113a6 0x11ac5fd4b758cc6 0x4646e04b7b88be))) (q (q (w 0x2f26168892296fb 0x2f6a478c3cb11e1 0x30ee10c823b048e 0x1dbe0f985530edd) (w 0x1c9418287af1795 0x2f265e489b6988f 0x2522631c1f3160d 0x16ec61d4c81874e)) (q (w 0x6b60d68c009877 0x31fc600cc811aad 0x13ac4594c818ab6 0xbfc17e89b91997) (w 0x1a1b 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,6287809446716622969688732872097796),(2,1148541614467727558),(3,76171182117838041390915780),(4,1805979735667294212),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(16,9482761497892474323009),(22,515044718053547161499015979150),(26,7674566192526900969608),(34,16979533911),(36,4685909879623765975069),(39,886463599641382996314285588558),(40,981897982156251301),(45,6494006103054195196039),(47,74357498236005667501695111),(49,9076870068535266394286),(63,386578382675321619935310031556661039235089),(64,1573027),(65,9482761497892609032257),(69,72845344589573134576918664),(70,56825896815999337094086789),(71,67),(74,389300641935207681905832873525591345864708),(76,87970997756040),(78,4422080338314117699579800034803847),(79,72845455265533977341075592),(82,6862963503626974257287),(84,2150185509078721687468452836917285),(85,1004398385019617423),(93,122113314206249757129834525),(96,42208100424618034110651456514272174109),(98,1035946121728147556),(101,1932092070642745363),(103,136905372786913),(107,15369650309),(108,2398355985747843219478),(113,126112335646474244),(117,968373436358566035),(121,13208422760010325221414),(128,17114521807),(133,1026938368556441637),(144,170434436153382),(152,1335409),(153,1032478867289171909012273487901),(154,2150128559605231334346751075393563),(155,9298244455434923311200),(158,67103463518288104782012566),(159,76471679389624492671361171),(161,4686017987457581588511),(163,1335399),(166,34155881083301065054896157),(168,423328047859794258857536158406868568612886),(170,4686017987458655371329),(172,13577366650333441073200),(173,77380661434357071432130722),(174,15369691284),(175,1445725307562344510),(176,1035950524204638342),(179,76775681921134051743604901),(181,4464580496830585421862),(182,1441187619047473169),(185,15369650313),(204,1135039063399170237),(208,1032535083889495148391741956102),(210,9445881516150992003248),(214,62569032400989367489888392),(220,80273342496881),(221,4605525854735342250266087212942664713304686596),(222,138554573168781),(223,210023767433310),(224,1148557009375518910),(227,64985297399532111115640897),(237,14315123789751604518916),(241,98967590576260),(242,136904701681879),(243,125355869642884),(244,125356406513796),(250,1157564208629350464),(252,1396172512689307655),(253,11678310534),(254,15436464295),(255,93998668456996079970009126),(258,38387564200851427920691238),(260,38387896273771601955954735),(265,25233924209),(266,1148554810352263394),(267,307041168638452088749129302044),(269,15101182115),(271,1441205211435089937),(272,8228216211067687174257),(274,8191250673024489439367),(275,9408852905719489896608),(276,936845490254913678),(277,102266259734690),(282,307041168638461097597651427356),(284,76171440408285519812329668),(286,1441187617906622493),(289,8892393620049025802420),(292,7748786679091591283086777245089855),(293,633897844408075202315341512864),(295,13577312602188096593959),(296,8783169755489673232325633542225929),(298,13208337187768711503919),(299,170427658133519),(301,227053312294950),(303,81073589989720068),(304,128452426897000134244352014),(308,113945944516671206509568101),(311,549707643026093256057979797638),(315,1441221704109383712),(320,1040457421964214408),(325,277330607695589446404865884176),(326,869296994543485073),(328,8892168410377017901201),(330,1085473625552068770),(334,6247244631740855145399419461148678),(335,1787976885251268612),(338,126113435359428612),(339,1144034166146474110),(345,102266662445202),(347,1121523315976487046),(351,13208413748962578186278),(359,1031448572636569773),(363,59380540940341),(365,1860040527677186086),(366,1873550777608962080),(367,1139528366354800704),(368,7084410015749225414812),(370,886472666990885500001584980017),(371,140754200355045),(372,77380587593330981445533858),(373,114362498031749),(381,11363649248705133297709),(384,131951395651696),(391,14020088513049668362285),(392,1062975421308903557),(393,1387177408264028205),(395,1139514621721690274),(398,1657456611449176144),(401,1148557009375109293),(402,9187519006130528878756),(404,1135012671898681519),(405,1135012671898681500),(406,224305472905220),(407,3210012724991264808980),(411,11806488233050628382752),(416,9445881489759759892639),(425,20737630312),(427,9408979015304142626978),(431,563012082606710813),(432,5172564160201938812958670295548046),(433,1391668916484743172),(434,37783470270965980770877486),(436,140204444623079),(438,15385147566807795408949),(448,1108003719927357575),(451,1157531217173840008),(453,1108007568822427798),(454,8276134276314787336632057165553712),(455,2150190460839210870385627984396327),(456,132506520838351),(457,13208413748962577801223),(458,887298196832829572),(459,896305396087570564),(460,950348591616016516),(461,124804368744580),(463,178125984538628),(470,125908712800453),(475,128452980529036716476596272),(477,1468220762757849094),(478,1468229558850871302),(486,122060220784775),(487,609136323133350497794323972231),(489,1035945575865442438),(501,5111761501465225093723290602995877),(505,1040449725517054102),(506,15053020595190753755202),(508,923326993851793540),(510,9408924972109419520162),(511,932334193106534532),(513,945897415875471082712038236208),(514,986377388634980484),(515,119860593524899),(517,178126320082948),(519,9335061360394484817973),(520,1076480171736342663),(523,127558852304982),(525,108313439338637),(530,1468229559052197894),(531,210015244632123),(536,1148557009912447198),(575,108209781791927237704302596),(590,108202919607636519708975187),(591,1044962121035686024),(593,15975308257630592942118),(597,122060220711062),(600,123709488226454),(606,127008023134358),(607,15938536370522745880602),(614,633902378359595187678180262094),(616,1139534414608760884),(624,1134994527406293116),(640,12986944721041146249247),(643,122407650373614628820762655),(646,8855473082259450224692),(647,1860056470931382303),(649,2150173131189928875084353894891550),(650,123709488152735),(651,7637744768021773295752),(667,1008928926440472734),(668,628947897159989211547749826710),(678,132506520920197),(682,9408924951217557463185),(684,15436906723),(686,14020088501502648746021),(690,13134568226422339477509),(691,76772656267749662018011262),(704,9408961006405741690977),(705,15975173135897138208818),(706,616568497283720817802066059390),(707,14430011540),(708,9187550532977523703905),(710,1148557009375502524),(711,1071984270166769830),(713,196819964190821),(719,15385147569556574478389),(726,136905774579814),(738,1085494517749563588),(741,66527634972710),(742,314468205850280742069060534280),(743,13208765039629252206630),(744,1711436585125773371),(745,8486529200182671515712),(746,10920981455572914454536),(755,277331515939669825596911108140),(756,1612358493171146853),(757,65894242622850079749456006),(761,3210026231941520678941),(762,1071984270166843558),(764,76473118411324069168709764),(765,586853704768434610782174871684),(766,1080994217999302828),(767,1135039063399170220),(768,1135037413527748780),(777,115462076792969),(778,13503584177088541343790),(779,311994441502579288907440308268),(785,114362498449553),(787,5192923329041194462796328870584482),(789,8855464081656862548032),(790,1144046262788341966),(791,1080995317645164718),(792,1144046262788145326),(793,1144045712428351662),(796,96723437379937776758652960),(798,4685981958111276474399),(799,77078319244940828349309135),(810,127557309071505),(818,1008926177124515936),(820,132505782591621),(823,1819512526996881452),(830,9408920465212465315952),(843,139102583545977),(844,1134987379641188476),(851,25234841721),(853,32039854985043497856811012),(855,1026943868463816800),(858,1148555905367113890),(864,37783433336941040000933917),(866,16175112355),(872,1085497268072390852),(879,633902378359608698477062373582),(885,1153061708313116862),(886,7896021713497137275014),(890,1157565308946088000),(894,49183728018800916076907640179145195524),(900,1387177408666705956),(913,130879428319479126219857973),(914,3481897),(915,15237582624166152822878),(916,15503909011),(917,1751958533056086060),(918,1823994134176776196),(919,3318039),(920,1842008532686258180),(921,7748447747163028619411),(922,1878069768117198868),(923,9335174032859749720290),(924,1108009217821368518),(925,8707908163813707776141),(926,11843318661460032880688),(927,14093884498192089227295),(928,262474421489161483201370275844),(929,3318025),(930,3350793),(931,9371981942711529603125),(932,1769972931565568044),(933,29318849481636657039179805),(934,1697890048424689700),(935,3252503),(937,139647976980532),(938,3350807),(939,38388006850631808615440401),(940,3416349),(941,148568824826192081376132628492),(942,262470492037476332793191841836),(943,3547421),(944,13208364209916566986790),(945,3514655),(946,136904701657303),(947,1144031963700273247),(950,3449129),(951,3984965150914136899620),(953,3547433),(954,1711436585461317677),(955,14352044320389790793794),(956,1783483730447679532),(957,14499618272979467206722),(958,1819512527466643500),(959,1842030525603495980),(960,14942340130748496445506),(961,15385134048311459332122),(962,13134568226422339575813),(964,6567757048903082606739),(965,3121461),(968,115154169283443240294711316),(969,3837147973703784759318),(971,3137847),(974,3547447),(975,1878068121400131634),(976,11363649242107861958661),(977,61151302975540655438338062543137374257),(978,4612235510912603635741),(979,1657456619904917569),(985,3547457),(986,3187015),(987,702640713217089569),(988,126459139006569),(989,3318085),(991,3252551),(993,3252569),(994,3318087),(996,124833028351989302738337814),(997,3318097),(998,14610298737421724516418),(999,3318105),(1000,4685968444011913281567),(1003,80273342496875),(1004,3383639),(1006,3449175),(1007,4685968447312864460862),(1008,3514711),(1009,17114521759),(1012,1026900988382969956),(1013,572024229797994543),(1014,864771401797632064),(1015,1134987379439861884),(1016,1143994578694602878),(1017,10920981455022017789988),(1018,1080944183911415920),(1022,3514721),(1023,963850593599782998),(1025,1035908187637710950),(1027,3416421),(1028,3449189),(1029,3481957),(1031,4058747622506614882342),(1033,3449191),(1034,3481959),(1037,1387164214124494868),(1038,1008886589873487968),(1039,4686035998007800373308),(1040,170430141284371),(1041,37480832969660160073408558),(1043,30528955906382802507399197),(1044,810728206269186100),(1048,13909353997715502661680),(1049,3481969),(1050,13577312604388730871825),(1053,208915598770227),(1054,15385071003414905135124),(1055,1333132017067753480),(1056,1044962121103302792),(1057,4464580475937112850464),(1060,1148541614467727510),(1061,1139516821281816738),(1065,463926291520061448),(1066,13134568226422339960885),(1068,1927609364018274324),(1069,4259926916113631044250770283098939186424872991),(1072,7674566190327676371077),(1074,4685896368825353682976),(1075,38387859353240412604334111),(1079,11806353092076257116189),(1081,210015244501051),(1083,563012080190726176),(1084,132506655137927),(1087,1153061706366836926),(1088,1134992872366907445),(1093,139104932913377),(1099,5172638446277990141194655717916862),(1100,9150242659781671919703),(1103,25569468520),(1104,51177427936563469212387987540404125700),(1109,1333122666856620037),(1114,1108003719121903763),(1115,4686036011203685048382),(1118,170434436251698),(1119,711649014467035166),(1125,1333122667527708677),(1130,1603338098971279413),(1132,9408843898519966613556),(1133,6247244621162532862840330510303238),(1134,118209647952019),(1135,132506520920200),(1136,76171182117838041390825668),(1137,1117012568181407864),(1138,13208332683066888069164),(1140,257522057164172478927826354196),(1142,108210298332288151586324518),(1143,5571488733940393877535),(1144,74357830281905344760963279),(1146,1026940575633997924),(1147,122113314174702018609119264),(1148,1148550411634393254),(1149,1144032512986611838),(1151,170430141087763),(1153,7708197100478707265419444872511524),(1155,711654512695975969),(1159,15369142419),(1165,123705862897680),(1170,1860056472676524126),(1171,277332120402588641210264829996),(1177,208924121751659),(1183,563012082606768181),(1185,1396163717603147807),(1186,75264524633102766765932676),(1187,572025877991694367),(1188,8560320690527531335812),(1189,9408852910117267865652),(1190,1720444882952609823),(1191,1396185709312122911),(1192,544992733543440404),(1194,4464580475937247166496),(1196,1116972980930379896),(1198,36573843258872980180303901),(1200,1396163717603172383),(1205,6287861445940965769256792995545094),(1213,9335083949869669654692),(1220,59847953106111429574983815),(1226,10920940899535425945636),(1232,1148550411634647238),(1234,1783487581959700529),(1236,596755107654527193536763691024),(1238,70126220901799928511389858),(1245,1153045214095073440),(1246,1441187618913247261),(1247,1008923977161056320),(1248,9335169459979681243189),(1249,1720444885033271358),(1250,1720444885033271327),(1251,6383316631413488566420),(1252,572025876515299366),(1253,1148536116574019782),(1254,108210298305266001851498518),(1255,3383607),(1256,1720444885033295903),(1257,3416445),(1258,1715924790650994720),(1259,9482747918919911505949),(1260,88517128732700),(1261,131401304367238),(1262,1157563659410702388),(1263,1153061708313116883),(1264,170432557203478),(1265,14094708658023879393302),(1266,8302039248048467902494),(1267,170428463489046),(1268,1396163717401845791),(1269,1148539965200285846),(1270,140202162667679),(1271,3383679),(1272,3137917),(1273,14094467205),(1274,14094073989),(1275,14094344325),(1276,37783433377477285340905520),(1277,38388006967749042185756752),(1278,1157562001754161216),(1279,869299742987010207),(1280,13208364209916567396422),(1281,25703686248),(1282,3121473),(1283,1157565308677881920),(1284,1157494381789249600),(1285,125909316911319),(1286,106113677393950),(1287,140204713124072),(1288,140204713124071),(1289,111225640025578959729721392),(1290,7932847631706153353351),(1291,2548021),(1292,279252316505538580),(1293,1139543212245663940),(1294,14093884498192760496193),(1295,30527775301255134706024496),(1296,1932097572764778528),(1297,1108009217821393055),(1298,1153061709319864508),(1299,122060220391559),(1300,1720444884831944769),(1301,1711437685778686053),(1302,8486529217774857560160),(1303,2629943),(1304,9999646748),(1305,169328347742228),(1306,968387732627292295),(1307,136905774579798),(1308,279807698323500495343442247728),(1309,37389060891150720877375522711272366184),(1310,136349442048052),(1311,4464580475937112711197),(1312,968383332164452484),(1313,87971467542664),(1314,810736454149341236),(1315,3088693),(1316,9372026978707803414633),(1317,716158662482231432),(1318,4612235490570833117220),(1319,127557107761288),(1320,3416373),(1321,135254360342663),(1322,609132393718621912318304501892),(1323,810736450055700532),(1324,88521222914078),(1325,3449209),(1326,3088705),(1327,21542936680),(1328,1080990362527146085),(1329,1013396237888684168),(1330,1697926886896574565),(1331,3383655),(1332,563012082741321781),(1333,1117018066275606614),(1334,13171443699621292458022),(1335,1153061707440586911),(1336,77380144857964063808397509),(1337,4611978786491584479254),(1338,15237506058024618049606),(1339,8855419053362740609158),(1340,2398355985748044595232),(1341,8781690632659889864870),(1342,4612235486722340978717),(1343,127557107744904),(1344,1108009767845642418),(1345,87970997764241),(1346,12986944728737794727953),(1347,1085495068646211720),(1348,135254830145686),(1349,9408947493956518133919),(1350,1876115),(1351,4686035980413802266662),(1352,1396185707835703334),(1353,4685765761686709780512),(1354,1121523315238346888),(1355,3837377663882857152520),(1356,34155880939183128199970854),(1357,38387232159438306852208648),(1358,13577312605488242360385),(1359,127558718603428),(1360,176480005865532),(1361,76171514195260165181767876),(1362,11806488217657465503775),(1363,9445881522749001547998),(1364,1400681610881777724),(1365,10920940886890438123527),(1366,76171182117838041390874820),(1367,210565000568892),(1368,76171182117838041390874757),(1369,169328817643556),(1370,1080987620258488526),(1371,1139538264443338957),(1372,170428463489062),(1373,1000287590675154022842518306838),(1374,1157564208629153856),(1375,1044949475913769093),(1376,10920940921526195453990),(1377,463926291520200712),(1378,1396185707835727910),(1379,4685765761686911189014),(1380,208915733127228),(1381,4686035998005317124127),(1382,93702007797182399720439826),(1383,122060220211335),(1384,19647332235247982129446932),(1385,9445818464106941382829),(1386,633901471333153050184327495884),(1387,11879637126),(1388,37783433354935644885319712),(1389,113945723119711875372810288),(1390,127557308047429),(1391,12080947341),(1392,1711436586065436741),(1393,38387564205356127059689510),(1394,3547445),(1395,4686036011203080994847),(1396,9408965512754617892927),(1397,13134635782615975370820),(1398,77075699505508196780597405),(1399,176480005750844),(1400,1661881595122548768),(1401,9482747975546707083364),(1402,1157565308677881968),(1403,1157562001888608368),(1404,10920981453923647135782),(1405,2924841),(1406,136905037242597),(1407,1720444882952634419),(1408,77078245480485829578571935),(1409,1396163717603049503),(1410,9445881522749001547966),(1411,170427859386390),(1412,127552476291141),(1413,1044961022799061125),(1414,572025876515356704),(1415,1878069770868719669),(1416,7674566198024459092103),(1417,9372081014208897974367),(1418,76473745654672370307825840),(1419,1134986279256596529),(1420,1396151622169837599),(1421,19647332235247982129479712),(1422,1711436586065731685),(1423,4686035998005518450719),(1424,76775977073485650749562933),(1425,936835043887792261),(1426,1441205211435073553),(1427,7084252354570109820981),(1428,2398355979149968146454),(1429,810733703222796349),(1430,1387137825308385300),(1431,9445818464106941358256),(1432,4612194984563271237664),(1433,968383333372051508),(1434,9445881521099398504638),(1435,3137895),(1436,1121523316177813670),(1437,32038969451238373051219972),(1438,3121509),(1439,9076811512392852299974),(1440,1108009218089869510),(1441,127008694296791),(1442,135254360244374),(1443,113945723119711875372810257),(1444,279807698323500495343442067494),(1445,2576175538829649066685521377902640),(1446,1720444885033213983),(1447,12617996332615759978518),(1448,38388006967745191277461552),(1449,1153060609605869629),(1450,1153045213624926303),(1451,14429618309),(1452,9445818456959444705440),(1453,1396185709312000031),(1454,9445818456958974943392),(1455,115458654150789),(1456,572025880273813564),(1457,15237906878391454023718),(1458,309519165997544756919495245870),(1459,12819161239),(1460,1878069768117198884),(1461,170428463538214),(1462,9076843046387410083975),(1463,8892109854234201129096),(1464,14094467253),(1465,9445881518900173889726),(1466,208915598696508),(1467,14430011573),(1468,1013430327111630998),(1469,9371959419221404950654),(1470,136904097587359),(1471,131956697145449),(1472,1116971880479072305),(1473,1080950779504418839),(1474,1153045214563803169),(1475,38387453479834795660148768),(1476,1121527164602982598),(1477,1044962121102721159),(1478,117658348609669),(1479,1720444884026613847),(1480,111225861422538290866479152),(1481,131951059542065),(1482,3763487110841554223108),(1483,8781650092015765151889),(1484,2576128491667288936085707345477676),(1485,1135039057157390385),(1486,98965240840208),(1487,74357129229031411410845828),(1488,7748489604918071411913246125047870),(1489,1080969473349386289),(1490,631422264494694302494345109649),(1491,9298194926832661831741),(1492,8227819882754733834302),(1493,314474553079777614144354091056),(1494,5192928280498603478425379494158486),(1495,15302172813),(1496,140754200363223),(1497,1148544913002610895),(1498,7563957791725995524232),(1499,229256563884092),(1500,4612172442925298745376),(1501,15385147566807795408932),(1502,1148550411634647206),(1503,262474420603564631530274086916),(1504,9445881522749001294014),(1505,1612349146718330950),(1506,1720444883154198590),(1507,123314603042287727034376258),(1508,139646433427508),(1509,1441214007528095776),(1510,1896072620949159972),(1511,1153054010859307153),(1512,9150566960191495086200),(1513,7932901679850289528979),(1514,136354743591017),(1515,1139547611097530583),(1516,1819512527936503857),(1517,633902075796053850299794063534),(1518,131957302001836),(1519,36573843258876828470976529),(1520,572019281995767861),(1521,9408947481311798935711),(1522,1612345848116297798),(1523,1612345848116322374),(1524,1720444884026662943),(1525,936862535100989575),(1526,8523395679379461947524),(1527,140202162667727),(1528,9150589481488032718968),(1529,614092616356500735821922615416),(1530,981897982156210240),(1531,170432557203494),(1532,170430141186055),(1533,1144034165945630846),(1534,77077913200374231879385247),(1535,421967749342159461738097653846165642330116),(1536,1044961019712143492),(1537,10920940903933002678277),(1538,37783396461468940560269372),(1539,1589840493758890006),(1540,169328817643540),(1541,208924121587772),(1542,25502392427),(1543,968387732626989206),(1544,208915598377019),(1545,208915598368797),(1546,9408965508355497582782),(1547,1720545490481061935),(1548,1148557009039663292),(1549,77380661164111953040498845),(1550,307042983687519092713074475052),(1551,170432825614374),(1552,15503966423),(1553,1135026966690889852),(1554,139104327958556),(1555,9408979023553701462238),(1556,1603340298196131876),(1557,139103656787996),(1558,13909417045911195402305),(1559,1396143375564267558),(1560,1116979029250982008),(1561,208915598417979),(1562,127556637491333),(1563,114861087508177387602452557),(1564,13208337187768711176199),(1565,633902076091224272377704980645),(1566,1144037465621381278),(1567,170437120507942),(1568,77380661380308928101482672),(1569,13134568226422474448964),(1570,1139528365549494324),(1571,10957928991863664279581),(1572,140752589545631),(1573,9445881516150925017278),(1574,130857387729111),(1575,1148550411634622679),(1576,628947897160025245293376422038),(1577,13135104156977221902372),(1578,940942028867007175288410374204),(1579,108312969494662),(1580,9408924972108614082722),(1581,14056927951404959326309),(1582,8043748802220791185540),(1583,118207567093831),(1584,118203875909655),(1585,170431214952470),(1586,9298167939327006572692),(1587,123708883886237),(1588,72845418376549429549342860),(1589,123709689569415),(1590,262463237855265752723526688774),(1591,9445881521099734106175),(1592,11678310551),(1593,13134550210374361710597),(1594,7464832944337904382841233200513102),(1595,981902380337037398),(1596,9408956502805039865976),(1597,1711437685778645052),(1598,1139547058992291960),(1599,1144051210187161700),(1600,76775977055500940598083710),(1601,129660762420795607546511374),(1602,1860056471401144342),(1603,463926291654377480),(1604,170431215026229),(1605,139104865599608),(1606,1472735356159115308),(1607,8560325195776425787526),(1608,196819494412367),(1609,14093884498193834369086),(1610,14094540948),(1611,1873554626503786566),(1612,122060219670551),(1613,1044962121573073032),(1614,1085494518219407496),(1615,1117025213370474616),(1616,13909313462569875644454),(1617,1333162807554539558),(1618,28253823080),(1619,9261373541367982907558),(1620,980559736458885338502645022778),(1621,2941239),(1622,122408425186410819356295234),(1623,9076883579334148350118),(1624,544992732737994760),(1625,10957834409676634619940),(1626,1148554810352271575),(1627,8228216242957416915008),(1628,1148557009912430780),(1629,111225787599528250737033264),(1630,70126220933327874010955926),(1631,9076838533990616055943),(1632,1080983771162443888),(1633,1085497267938148548),(1634,279807093712985205292776423456),(1635,14429888645),(1636,208915598770267),(1637,139654956302364),(1638,127008492937366),(1639,1044949476047986823),(1640,1044948926292172936),(1641,9076843046387410583686),(1642,797193765671976968),(1643,1085495066833854599),(1644,72544109475047531231707272),(1645,72544109475056877080543368),(1646,127557309087877),(1647,4685909891719199326239),(1648,3800322047248028663830),(1649,3800322039550373519382),(1650,115461875736723),(1651,1333122671218917412),(1652,1049456924033458338),(1653,1616862089576857638),(1654,1148557009912176828),(1655,923346788416626824),(1656,9298167939327006965956),(1657,1035951067718557792),(1658,1720444885033402462),(1659,1337638915230441525),(1660,13577312604388730732609),(1661,1153054011261837488),(1662,140204444623080),(1663,4686036011203483729982),(1664,1144046262788169902),(1665,8707908163813707776172),(1666,1396172513696170031),(1667,14020336229722616733761),(1668,140202431144134),(1669,9408947495606859612358),(1670,1143983578947231797),(1672,206716307038309),(1673,1819512527936544812),(1674,1153045214564835488),(1675,11806479192865823432752),(1676,9335174033410109513908),(1677,1135030815786934396),(1678,1720444885033271361),(1679,77380144830940816776732848),(1680,4686035996356855111709),(1681,8855464099249048592480),(1682,111225344855152483302244369),(1683,950348591616041092),(1684,14093884491596093440062),(1685,62870636653085369849487496),(1686,8486529193585601749044),(1687,1121526065091354820),(1688,1121527164602982497),(1689,1148557009912316094),(1690,1616862093402554430),(1691,13134590746619634556964),(1692,1153054010859307168),(1694,77078356174462170967818414),(1695,563012082606809141),(1696,9445881516150522241214),(1697,279807395833728110513388732462),(1699,88512699531280),(1700,4464598511778850947140),(1701,114362498449541),(1702,1044962120297414791),(1703,1108018014988288207),(1704,1148545463832297679),(1705,572013784303312944),(1706,9445881521099398504670),(1707,15369650324),(1708,711647912471830561),(1709,15503909014),(1710,1144038015041675390),(1711,27918278760),(1712,131955221045360),(1714,23958855784),(1716,10957861432924002074662),(1717,716158662347915399),(1718,4464580495730872451108),(1721,9445881521099197178046),(1722,1616862093469294630),(1724,2924853),(1725,1711436586065240093),(1726,1108003719927685270),(1727,140204444549345),(1729,87421241950353),(1730,1387164214594281522),(1732,1711437685778194461),(1733,17181909223),(1734,17114800369),(1735,1711436586065240109),(1736,208915733127276),(1737,16644571189),(1738,140754200477925),(1739,87970997764231),(1740,140754603155688),(1741,135254830145734),(1742,1108007568553951367),(1743,999917328669073543),(1744,1441205211434975263),(1745,136904097587335),(1746,28412044382406501225152534),(1747,16643530805),(1748,881451091441421184915596673085),(1750,42374213577184149730500987348122329238),(1751,1121528813937500375),(1753,311994743918519647700338982956),(1754,123709487833223),(1755,102265185853586),(1756,1400686560898859058),(1757,1396185707835703318),(1758,1396185707835727894),(1759,237503035449404),(1760,136904097587350),(1761,1035947774888738918),(1762,279808000370424893023302664236),(1764,1157565304919687264),(1765,19932323944),(1767,981897982156111924),(1768,60150036978055297937506438),(1770,8892344050210917433480),(1771,1860056471401119782),(1772,1697926884815781926),(1773,2941237),(1774,20871848040),(1777,13134550210374361653293),(1778,13208413748962578325511),(1779,127557309087889),(1780,1148522919883980959),(1781,1711436585125814325),(1784,1130538761300140182),(1786,14093884498193632993367),(1787,238047623168022),(1789,122060220711071),(1790,4686017987458051325990),(1792,13909417045911195541569),(1794,4686017987458655510593),(1795,4686036006804967137333),(1796,1441214007528112188),(1797,14093884498193834369118),(1798,4686036011203080994878),(1799,5192928284126082183797983338430668),(1800,11806479219254303899693),(1801,14905446628856040955950),(1802,1697925787183620173),(1803,13134550211474074664996),(1805,1153061707239112815),(1806,107599010140684363212816420),(1807,1008892638194090080),(1808,633902378359595182179548192902),(1809,981897982155915292),(1810,8744801638765108428936),(1811,111225344837137533896097839),(1812,8191075032088662097983),(1814,1026944420903944222),(1815,8302039248048468779060),(1816,9372031488361724780718),(1817,633898145016045481903791554720),(1818,1080990369707925609),(1819,623994324093648022934819766405),(1820,1116980128896811128),(1821,1117016416471720056),(1823,9408956494009483894904),(1824,9150598493085333971064),(1826,9408956492908697215096),(1827,12618469214426065682454),(1828,940942028867029695485772079172),(1829,8412395414831426732062),(1831,42374274431840600847302457106709708956),(1832,9076843046387410321519),(1833,111225344864161882049978405),(1835,13208377720715449483311),(1836,810735354235617332),(1837,123708883837075),(1838,14093884496541143916583),(1839,13577312604388730724400),(1841,132506520756388),(1842,9408956494009484279928),(1843,1112516666678870180),(1844,1144001726661034110),(1845,936862535101046920),(1846,111225344864159682556985361),(1847,11806425167262682431505),(1850,111225344855152483302383633),(1851,9445881522747994783951),(1852,115457101755155197461012511),(1853,1004415980292964404),(1854,132506654990502),(1855,16710631476),(1857,136349240860792),(1858,1144039658134380649),(1859,1144046255204147305),(1860,1026919679208005684),(1861,1080962874736451636),(1862,1080990362527146086),(1863,124826276857169123925016614),(1864,633901773564567400001813487778),(1865,77380661380295180246335647),(1866,77380144848956864553672879),(1867,79792683055667943508590596),(1868,8707908163813707776177),(1869,1071984270166769703),(1870,1044962120431427623),(1872,594274090083926924079702048904),(1873,508962287592579119),(1874,9371662144258509357072),(1875,4685981958111276548149),(1878,8560320698771452379269),(1879,1657391190910001217),(1881,125732122626613409284079654),(1882,1724926490199891999),(1883,127557309087879),(1884,123709689569413),(1885,1153061709319610556),(1886,9408879922918536241297),(1887,196828621234277),(1888,720658413684662405),(1889,1148554809681158351),(1890,13208440776058102145094),(1891,11474383779985841848385),(1893,139104932995303),(1895,1035953269560516713),(1897,8855473082259047522356),(1900,9335174032859749736677),(1903,67103020796430335752716433),(1904,881511234799957225466449133572),(1905,15504023716),(1906,512564606734553706001419346056),(1908,16980230172),(1910,14905446626656480772125),(1911,1387141674538803220),(1912,77380661434360920729436280),(1914,1139530566318063668),(1915,139102046814260),(1916,170432825565231),(1917,123155302629472),(1919,169331569164341),(1920,77380661420846272550281435),(1922,139654687866944),(1923,15237474531174938746924),(1924,9445881516149314166943),(1925,11363649242107862032389),(1927,1400676115739484189),(1929,105565935476894),(1930,463926291117547549),(1931,140754200477937),(1932,93096733982840337334050869),(1933,77380587629366378151846068),(1936,1139533865658466400),(1937,139103254986848),(1938,65894242622850078675615876),(1939,77380587633794102684270645),(1940,130879429445379033062481973),(1942,14906410421716554874909)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2742718 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x320616080dd1901 0xad468681e90396 0x1fca687c2d31276 0x30ec4d987f3850a) (w 0x7cc687878d0e4a 0x24ec0e582e7133a 0xad40f181e905a6 0x320615a8c809877)) (q (w 0x294464082fd1995 0xa142d0820b0ed6 0x7cc49d89b30e3a 0x2d407485669903) (w 0x224c03d819b025a 0x2c64592810311a6 0x29444e787ab0592 0x2bdc17f8ab30f0e))) (q (q (w 0x24ec0f98c810c6a 0xe2a2b3c2a30a7a 0xbfc58d4c818a56 0x159c57e899c9997) (w 0x8ec12382451876 0xad40e581e903c6 0x104c23b456785a6 0xfc41e08669054e)) (q (w 0x14f434d83ed191e 0x124424084830016 0x3c644dc4afd81f2 0x31fc590899d06c6) (w 0x7c57e869d1b16 0x3e4248867b0cea 0x159c018803d1276 0x13744c1456785a6)))) (q (q (q (w 0x153a590c56715fb 0x2fec29280211aba 0x67c26d84cf09be 0x1e1c4e7894311a6) (w 0x2c844dc82ff1566 0xb4c49d81cb0546 0x345a61dc5671306 0x33c4d98c7f850a)) (q (w 0x273c3d58c89133a 0x234c3c38a510676 0xbfc2408a231566 0x30ec4dc8973146e) (w 0x24ec2b389831642 0x159e4db81cb05a6 0x2c8601e803b0921 0x159c5e44c3b8902))) (q (q (w 0x165c5438a488acf 0x15344d94a498d2a 0x2da44238a490426 0xf60e58031007a) (w 0x1cc1e386a707d9 0xec1d38a8d0fe2 0x1d4a353c56702ba 0x57406e81cb1466)) (q (w 0x1a9e353885115ca 0x12bc260843b0759 0x2926348848117da 0x1a442c584410951) (w 0x17e02f8cd28b17 0x2f2627484d70021 0x2c862408b2111f5 0x2cfe34883cb167d))))) (q (q (q (q (w 0x12f44ce85531ad9 0x72c0f48b77073a 0x2c8474289910902 0x1a9e61d85670d4e) (w 0xf1c33b80db0fe1 0x130426284ab095a 0x30ee2a988e89643 0x343e06680d302c5)) (q (w 0x1dd2672c48519c9 0xa144214775861a 0x1fc269dc9b31d0e 0x153446f8d4580e6) (w 0x1ec05f4d5d951a 0x9d414188930362 0x35747428baf1086 0x260a5d7cd3b08de))) (q (q (w 0xc145d78d3b896a 0x106a5d7c0451372 0x2ebc4b94245848a 0x260a20dc5670d4e) (w 0x22cc5d7c4b509be 0x159c35389730836 0x1a9c5d789728837 0xdc0484baf8ace)) (q (w 0x28405e80b70476 0x136c2678bfb16f6 0x224c469898300f6 0x22cc0c681830322) (w 0xde20d817f175e 0x159c3538d3b12e5 0x24ec16689228477 0x35744d94037806e)))) (q (q (q (w 0x137c459441b8426 0x21445728ab30616 0x26e40e581e90836 0xf20f4c2b5008a) (w 0x7a426f88b30616 0xdc4b980451372 0xde2b386a70476 0x19c10181210259)) (q (w 0xc140c68374807b 0x1a5458788468243 0x80e0e98c3a83d3 0x27ca11dc5570649) (w 0x130450543258752 0x2a7c731839117f6 0xfc220dc0370b7a 0x26dc34e812b0ca2))) (q (q (w 0x15c420d8973096a 0xe9c339867f0922 0x106e01b85bd153e 0x124441380f51165) (w 0x2fec44984830506 0xfc422c847308ca 0xa8c782841b1322 0x26dc16889230b82)) (q (w 0x135c4594567896a 0x2fec4498283104e 0x106c4c8845908e6 0xb4449182a31e0a) (w 0x3a92353c4b5136e 0x209c06082831cd2 0x135445988811372 0x306151895f09ae)))))) (q (q (q (q (q (w 0x154c46a81f314d9 0x3a4060495f8b3a 0xf041e48bfb0fe2 0xfbc1da895f133a) (w 0xe741d483a10d4e 0x3c1420d89910ace 0x26dc2e082d11246 0x1eac5924567896a)) (q (w 0x26e417f86a796d2 0xa0c41388b309d6 0xa8c2b3807b1126 0x3c14168892303a6) (w 0x106c4c884b5136e 0x30447d8a548acf 0x28dc2488c950752 0x2644484836705aa))) (q (q (w 0x159c4b984810836 0x49c61a40c1856a 0xf142db84bd11f6 0x299c12842d58902) (w 0x2354429880d100a 0x26dc7428587073a 0x74c4d580c11e0a 0x25cc16a899d0aa6)) (q (w 0x30620d89910ace 0x1e341b187251805 0x167406e881b0406 0xb544ce81f30182) (w 0x26440e9856712e6 0x18e2060c2a30836 0xb0c46982ed0316 0x214433b85310f66)))) (q (q (q (w 0x317434a8d7d0956 0x26dc590859d17f6 0xb4447d893b133a 0xe8424782cd05aa) (w 0x3044918cc716ee 0x26442b389730902 0x30601b89090836 0x15b2101c6631b51)) (q (w 0xe9c2df8d570cfe 0x16ec3828f1a84a3 0x106e2e08bd685ab 0x155c2d685851711) (w 0x1e414083d28acf 0x271c0f142818016 0x16b60c3816c8b0b 0x362a31cc6ff1881))) (q (q (w 0x2cac59848fb8df6 0x271e08a84ae92bf 0x27ce1fb840109dd 0x282e62e83bf0021) (w 0x245252ac45b10f5 0x165c34485a71db2 0x104c6e74a6d923e 0x2eaa590c4c1086a)) (q (w 0x1a1c6ca4b7b867a 0x245c1428b7b1246 0x133c6e74b7b85ce 0x136c717854f08ba) (w 0x27745bd891d1713 0x2dee0cf86b71656 0x2e26388819f1711 0x39fc5958aaf1a39))))) (q (q (q (q (w 0x39fc26f8b7a955f 0x2caa5bdc4dd1242 0x20ba5d5cb5109be 0x137c67c8b2b176e) (w 0x2eac4918a6f0892 0x2dec48a85d90b4e 0x39fc14284dd1242 0x373a5bdcb89123a)) (q (w 0x2d6a235c46b08be 0x248c488873f0f2e 0x16ec45c8d7f1b5e 0xb9c48b81f31712) (w 0x2d2c25188709757 0x16841428c9315c6 0x24644868bab123a 0x2444173891703e6))) (q (q (w 0x248c19e869d0d16 0x16fc169890b1afe 0x2eae26e89208947 0x1d8454844a38946) (w 0x204c30281f30b42 0x324c438879d10d6 0x1c1c4908761867a 0x1bec49187151216)) (q (w 0x2ebe2518711123a 0x138c5dbc5571561 0x6f40cc8d0e9807 0x161411d856b0832) (w 0x184601882901a6 0x1a24388805f0246 0x27740d585b10aae 0x128c3838baf122e)))) (q (q (q (w 0x2db41ec8cd281a7 0x1a243888aad1486 0x27740d585b10aae 0x128c3838baf122e) (w 0x17ec697419981a6 0x155c2d881990746 0x4b20cccbaf122e 0x34c0cc80f11616)) (q (w 0x16c42ab89dd0356 0x128c3838baf122e 0x3c403c812c81a7 0x9ce13980ac8333) (w 0x195a251cd350b25 0x16162378ad5083a 0x2c722fdcaef0241 0x27c635089c513e2))) (q (q (w 0x2444521c68b1b35 0x2c2e2e08d7e95df 0x2b645d7c66701b1 0x300e26d8dce95b3) (w 0x248c61dc5190a46 0x137c557892098bb 0x317662e84f109ba 0x22e2649c2830ead)) (q (w 0x2dec44d895f0306 0x137449085d909be 0x247406989151cfe 0x343e08a882896f7) (w 0x2eaa585cb0b16f5 0x22e458589230eae 0x21ec73f82831712 0x1d5e5bd8c5d179e))))))) (q (q (q (q (q (q (w 0x1612585c41b1241 0x27bc36b86030b82 0xa0c35083730f52 0x363449145858d6e) (w 0x1d5c4888b0b0b0a 0x21ec73f81870676 0x2dec5c48bcf1172 0x343a069cc5d01a6)) (q (w 0x137c01045858236 0x242c383853d0eaf 0x20a2069c0d30e2a 0x19fc242805f00c2) (w 0x277626b89dc8e2b 0x1ecc7374b0b89aa 0x150c43d891d1002 0xfbc224845b08b2))) (q (q (w 0x32545858dcf0782 0x49c19d818b0e2a 0x1a24169869d1216 0x22e42c2891109fa) (w 0x16e406989131cb2 0x29fa5bdc9f50e2b 0x162421e8dcf075e 0x2dec33f848300be)) (q (w 0x1a240698913024e 0x301c2a1405f8e2a 0x17e2dc805e875f 0x1e422d8e6b1645) (w 0x81619e82048e2b 0x14d45338ebf0dc9 0x393c1b98f130f52 0x373c0c88bc10662)))) (q (q (q (w 0x13ac27384d51136 0x156c34386ad0de2 0x248c27d820494ff 0x39fc14281f314fe) (w 0x18d4069891305a6 0x350c73a42059242 0x27bc4198bc510e6 0x1ea43d7860d0c16)) (q (w 0x21ec3db8e6f170e 0x337c45c84eb1b06 0x283c49184fb067a 0x242c2d385b9050a) (w 0x81448b805f05a6 0x24840698913121a 0xcf46ba84a2840b 0x7cc73f86050bd2))) (q (q (w 0x2a2e3438a8a94ff 0xaac47f847d1b71 0x310c2058cf888fb 0x20445338807105a) (w 0x11f439683b90afa 0x154c2ec876f03aa 0x1eec2cc81f3050a 0xb245e38ec68773)) (q (w 0xa7c1dc86670d46 0x1de43bf8a8b1222 0x73c0ea86031a26 0x23c2ec876f1692) (w 0x7cc14285990aa6 0x244c53f89231232 0xce4199833101a6 0xb4473f833b1172))))) (q (q (q (q (w 0x33b427583268773 0x14b46e782190446 0x1bc46998bc11a7a 0xcec45c83b91242) (w 0xb4c2b986350662 0x29fc49186871cfe 0x123434243b985a2 0x1ea44e782c50542)) (q (w 0x64434386ad06e6 0x29fc1428a311246 0x156c2b98559040a 0x34c4898e7f1242) (w 0x2d8c1f7440b83e6 0x2a6c1b980670f52 0x373c22c8b1504ea 0x226c301819109aa))) (q (q (w 0x13ec27384eb0fbe 0x24746c685c11246 0x244c73f85530816 0x7cc2ce892101a6) (w 0x248c6c6891c8817 0x39fc205833d0772 0x1bc42df8bb08773 0x14bc6e7440b9242)) (q (w 0x289432284d50862 0x3c4c1708e4f19da 0x1bc45d887e309d6 0x373a170c40b1242) (w 0xddc67684d517de 0xb86240892105c2 0x34cc5e085291de9 0x2484378868705c2)))) (q (q (q (w 0xee42dc891685c3 0x283c48a82e11222 0x1bc43438d951242 0x2fdc25142e19242) (w 0x164c40c879d03e6 0x102e3828f1686ef 0x13ec45c8b7d1221 0x168457187d109e2)) (q (w 0xcf448e850d050a 0x245c0f980d31226 0x24441dc89148863 0x245c218841b05aa) (w 0x242c17089231242 0x157c0958b0885ab 0x15446a1820519f2 0x16245e28873122a))) (q (q (w 0x27bc40388331a62 0x1ebc301860d0c16 0xdcc5c387a90f56 0x29b4275889b0322) (w 0x244c19e890d09f6 0x16e4170892301a6 0x1a4c765891d050a 0x48c02f42059242)) (q (w 0xb5410289111ab6 0x2e7a102c2d31216 0x47e5f6811f023a 0xb562af8afb041d) (w 0xb863ce881311d9 0x373a1dccb5d09a1 0x300a218c45d08d2 0x9a2234c4cf16ba)))))) (q (q (q (q (q (w 0xa1c43d42698bb2 0x1124267864108d6 0x143470584f10a9e 0x20cc42289ef123a) (w 0x245c2d18695109a 0x11ae2498c451242 0x31144908b5519e9 0x27bc32b86030926)) (q (w 0x128e2d18695108a 0x11bc25185d71b21 0x211c4e981b308d6 0x248448b85a30d2a) (w 0x34c48f8493188a 0x1e7c16c838e88d7 0x15a42a885790af6 0x2e4216cc5d70bc2))) (q (q (w 0x1a841d382d90f46 0x1dec3ea8269122a 0x2e3c705850b093a 0x385453389ef1066) (w 0x33fc4238845109a 0x24742868ed30426 0x2484350846b0e2e 0x24644868493188a)) (q (w 0x34c48f853d122e 0xd245b286ba85b3 0xd26350851306a2 0x14521a8c42b1785) (w 0x142445c8bc3076a 0x246448683510692 0x1a8470a89110a7a 0x211c4e985a319fe)))) (q (q (q (w 0x21144f78e0b14ce 0x245c16c891f0426 0x2eac069891d0a1a 0x1c5c0d984688693) (w 0x195c147863286a3 0x24441a88348871f 0x8bc69b42d985b2 0x27c2117c5dd1722)) (q (w 0xd2608c88b90a06 0xd463438b730b11 0x247a215c2a91675 0x363448f446b85a6) (w 0x128e069891e893b 0x1982289c5bb0d39 0xb84435438f871e 0x347a170c6d710e2))) (q (q (w 0x212c748451588ca 0x17bc73d4579851e 0x399c2b88d9d1afa 0x3a42c281e31052) (w 0x18ce240849101f2 0x11a64898a5708d1 0x2f7a322c1cb1961 0x28c232bc89b1656)) (q (w 0x132434247a38296 0x34606680d1095a 0x130c52480d50d09 0x1a4424080d10922) (w 0x1a4447840d18aae 0x1f462f786d081ab 0x2c841f347d5875a 0x10123efcc21078a))))) (q (q (q (q (w 0x168c48b481381f2 0x3a242cb83a70fbe 0x23b600680d08fbf 0x1a1431882230565) (w 0xf4426488d90b2a 0x1a4424083811b3a 0x35c41442b387f6 0x120446b88ed0566)) (q (w 0x16cc2b440d78aae 0x35c6e783ad083a 0x16cc2c540d78aae 0x155c24080d70796) (w 0x3441d6849081af 0x1012068c48101d2 0xeb42c280d1197e 0x1a4424088d70766))) (q (q (w 0x1b442f8863281a3 0x16bc06a80d10b5e 0x23644f540d181ae 0x35e44f8d9081ab) (w 0x22e2139c44504e5 0x120419242b39bf6 0x12ac222c5850703 0x3bdc2198c451642)) (q (w 0x133c22b8dce8993 0x12d4489458b8826 0x1a163808d548c67 0x248c0ae83491229) (w 0x2fbc07a84ab123a 0x373c2778a0b08b2 0x24842098b2111ae 0x28fa1a4c4810a7a)))) (q (q (q (w 0x3a440946d19656 0x235c1e383d50922 0xd2626483490902 0xd2425583250b09) (w 0x2c8425a89110902 0x13262c589128693 0xd3c67f43498692 0x204e04d81768b17)) (q (w 0x133246cc9df1395 0x1a1c37286490b72 0x247c20084c31b32 0x1b5a261cb210692) (w 0x27bc4e14649867a 0x140c1a185430fee 0x27bc50e82048daf 0x1b5c45c47f78fee))) (q (q (w 0x814345838b0232 0x13ec3fb85428daf 0xe2a36bc6d71222 0x226a476c68b0232) (w 0x248c36b819109ae 0x132459084490986 0xd24235890b123e 0x1b5e198821e8987)) (q (w 0x1fdc3d9892310fe 0x373c235890b1002 0x247c20984c90986 0xf8467847f78692) (w 0x248c34389df0d3a 0x64c3fb854309f6 0x11ac4858b210892 0x81435b84c90a7a)))))))) (q (q (q (q (q (q (q (w 0x373c21b8349123e 0x373c52a84130986 0x2c8457784130986 0x373c2198349123e) (w 0x373a1f0c4130986 0xd2448f84131616 0x19fc55144c387c2 0xb1a3fbcd57074e)) (q (w 0x199c34f879d15d2 0x33144fc88390932 0x24542ec85a71cea 0x81435b80f50fee) (w 0x21ec14486870c6a 0x242c590844908b6 0x104c26189f3086e 0x14f423586350e3a))) (q (q (w 0xf8410286b70992 0x130a3fbc349123e 0x64c52a48f188b2 0x130c478891d0fee) (w 0x13241a4846b1216 0x13262198a428987 0x244426489dd1b9d 0x81435b83e10986)) (q (w 0x2c842098349123e 0xe74621891687c3 0xbac1f48585097a 0x130e240887b173a) (w 0xace27885030565 0x114c0c782871989 0x13246b284c28993 0x130e15983490fbe)))) (q (q (q (w 0x37f2264c4531509 0x22e41a787f783e6 0x27765018d2891e3 0x7e24f8c7f7122d) (w 0x161425e41f99872 0x14ac2988dce944b 0x247c3ef8c449493 0x15e252ac6b7040a)) (q (w 0xe4477b45798e1a 0x1adc102891f188a 0x29b608c8d828723 0x164253fca0b0955) (w 0xf142ab85b304da 0x164631686310d22 0x6e4316c07307d1 0x2a341a480f91416))) (q (q (w 0x57427383a709aa 0x81448f8c4511ae 0xe461c8891d0d6e 0x349a318c9e10c91) (w 0x120462249e180f2 0x2a1635b8205123e 0x2a2e08c8a490955 0x2f143068d430985)) (q (w 0x2454486887317d2 0x226c26e89130722 0x81448f8c4509d6 0x22e4501834f0d6e) (w 0x244c52a82b31516 0x108c46b8a0b09ba 0x31146e78bef1246 0x1adc102891f150a))))) (q (q (q (q (w 0x3bda1c8c4e709aa 0x1a3c61344c3877e 0x247c2618c449407 0x244a261c6b7040a) (w 0x187c5014a8589ba 0x2a1426182b29537 0x247477b8a9b1246 0x81448f8c450722)) (q (w 0x2a2c62242b38d6e 0x130c35b8205123e 0x27c2542cef707ee 0x29541a784a90d22) (w 0x3bdc54d89230986 0x247c6228391123a 0x22e415986b7040a 0x29544f842b3950a))) (q (q (w 0x14bc491834f09e2 0x3bdc15985311172 0x1adc102891f188a 0x16dc4d68cae8567) (w 0x311446b82b30d22 0x116435b8205123e 0xace1c8891d1dee 0xe4630f852f1405)) (q (w 0x247c62284810565 0x1b62159c6b7040a 0xf842a742498492 0xfce1e883f28987) (w 0x23c24f8c7df1c19 0x165c491891f1492 0x1a3c34584f10742 0x12bc25583e91d6e)))) (q (q (q (w 0x289408d83e1122e 0x120400583c700e6 0x280e0d484ee91e3 0xacc49087df1751) (w 0xacc4f88920944b 0x133c50583e893e3 0xd2646b83a90692 0x12ac524c4cf1415)) (q (w 0x136c46b83490b0a 0x28944f885031226 0xb644894349869e 0x12ac281890b07be) (w 0x1e42c287f7038e 0x289461089170692 0x2d7a0e3c34f0fbe 0x1e42c242d981f2))) (q (q (w 0xed464a8a8a8693 0x21142a98a670afa 0x3a40f98695122a 0x12f44148917151a) (w 0x120445c88f100f2 0x2d8a1efc7df0692 0x245425788450aa6 0x2a340f9868f0d2a)) (q (w 0x71c41489171246 0xf7c4788079097a 0x71e3ef83490902 0x20a407483d90b0d) (w 0x1a2c16c84af00ae 0xd2424081c7123e 0xb66368889a838f 0x147c1a4c7030985)))))) (q (q (q (q (q (w 0x6bc14c80be87bf 0x3a447882208b0b 0x111424089eb01f2 0x111424080d5192a) (w 0x30cc522889a8443 0x1aec11b87491826 0x20943bd86a30d7e 0x8de48c890d0c2a)) (q (w 0x5fc11b84290a85 0x211c4e98409025a 0x20a211bc84f0ffa 0x1aee07c80e911e2) (w 0x8841598921046e 0x71c50082bf04b2 0x244c36780d50fbe 0xed44f584f11092))) (q (q (w 0x1204222868f095e 0x12bc599884514ce 0x88622284810d1e 0x24541d686bb0921) (w 0x14a43478d7d0442 0x1a54222848113d6 0xacc49042218fbe 0x21144f789c3046f)) (q (w 0xeb61108923069e 0x242c0ce86bb0259 0x22e415989211a3a 0x11140e384f1075a) (w 0x248c34a884513de 0x38a235dc7df0442 0x19ac41482c500ba 0x4b42be80f901d2)))) (q (q (q (w 0xed4485819d03e6 0x63413a89a88afb 0xc14489895506de 0x1a5442887b30f4a) (w 0x226c5188d6a9093 0x13ba424c05d1092 0x32542628139033e 0x19dc07480db025a)) (q (w 0x6545958b0c9353 0x20a407c812d02fe 0x1adc35088491352 0x71c2be8237067a) (w 0x211453388510f3a 0x1f7c11089230d2a 0x12b434889170956 0x15f622284810d76))) (q (q (w 0x244c485871708d1 0x1aee07a8a6288d3 0x11a435d82d91755 0x22e41d685031226) (w 0x11140e386950afa 0xeb611089230fbe 0x292a234c8f1072d 0x2f0a2bec89b1462)) (q (w 0x245c286872718be 0x1114532891501a2 0x211453383ad123a 0x1f7c11089230d2a) (w 0x3a423440d1846e 0x248c06a8c9501f2 0x111434584af11ae 0x356068891f0902))))) (q (q (q (q (w 0x2aba110c57d1879 0x35436782210296 0x37040698d7d09e2 0x34448f82050d16) (w 0x34624081c7088a 0x368c6e080cd072d 0x9643be40d59486 0x88635984cc838f)) (q (w 0x300a1d6c7011895 0xcf410f4445899e 0x2f40d3809088d3 0x274c62a44cd8172) (w 0x46c6cb457d900e 0x2b3406182bc8d77 0xa8c3cc878d1b7a 0x9c1cf4727867a))) (q (q (w 0x1f7e09b89b0873f 0xa1452f833b06e5 0x25c2424c0451362 0x122c54048f18be6) (w 0x3be07782c28917 0x1b1609886c511f9 0x23f23fac1b90fe9 0x17544b649a98262)) (q (w 0x7760ee897a8bab 0x230a4bdcb931745 0x34ba0c3c885030e 0x2db41e483a31c4a) (w 0x27c62ab85b10d12 0x280607480f907fd 0x2072512c2830241 0x123c1f64a45896a)))) (q (q (q (w 0xa040f14a4b8792 0x1fd42db83ec94ab 0xfc2531c397072a 0x37745484a8188ca) (w 0x16c42b34a858cce 0x17b42de856a8acf 0x4c447e81c90386 0x355413286b48263)) (q (w 0x8cc35e41c38c72 0x33d20e4c30306de 0x238a31cc9c304ba 0x2b2235ac4cf09b6) (w 0xcf4182836f140a 0x28162d18e8c91fb 0x3c8a545c7011e11 0x15cc2b34a9b89ba))) (q (q (w 0x23b629588ec8acf 0x4fa113c1b3044d 0x16f428a413f86aa 0x145624489c686ab) (w 0xba20adc6f702b5 0x1a4408f42e98e1a 0x236629788d8823f 0x11fa493c5c9124d)) (q (w 0x26a45d6447f8546 0x189e3868626938f 0x32824d6c1c51359 0x16743b74aa38b3a) (w 0x17ee18285fa8edf 0x1c8a557c59d1e51 0x60403f47238b3a 0x60652881a080ff))))))) (q (q (q (q (q (q (w 0x216a0d0c5a30fed 0x99c05647f79852 0x26c2056c0bf016e 0x6cc69c485b8b56) (w 0x1f42574c71715c7 0x1acc78047d18746 0x16a44c74aef8dfe 0x29c65388ad495f7)) (q (w 0x210a584c45d088d 0x1bfc5374b0b8b46 0x18a468083e6962b 0x18a62dc85890782) (w 0x2072590cc2f0415 0x23a2599c1150236 0x8341b180270046 0xa8c0f98cf71566))) (q (q (w 0x5b2011c1d30aa6 0x65409e416d831a 0xb4410248e98a5a 0x2d7e2678d1a96ab) (w 0x10cc5cd8a4311e1 0x308c458845d08be 0x151420984cf09be 0x2484169893911a2)) (q (w 0x17046d7445f85a2 0x33dc0f98af88a8b 0x16fc2dc898f1336 0x290c26d8a4891e3) (w 0x2b42482c51f120a 0x2c5c2f94a438546 0x29ba58bc8b10362 0x136c6114a6f96be)))) (q (q (q (w 0x153c291851916c7 0x2c5a22fca6f08be 0x234449c845f0356 0x25c45aa8a6f05a6) (w 0x14945b1445f920a 0x67c5af854f0a36 0x263c0b987de8a37 0x11fc2ce88aa82e7)) (q (w 0x3c5c33a81731036 0x266c0f98e791362 0x1c9440a88711b16 0x1e543cc879d14a2) (w 0x14f44b88b1313d2 0x26e41a782d31272 0xa8c28d88d108be 0x26c20b9c2d11242))) (q (q (w 0x26e45d8854511e2 0x2484169893908be 0x27f20b9c17305a2 0x5ce29e81730eae) (w 0x11fa1bbc60506ed 0x299c4e6445f902a 0x146e42888450f3a 0x1d5e34a8a5d043d)) (q (w 0x1f7e25a8cc712e1 0x2dba407c1f3101d 0xa1c12f48f18112 0x1a6212fc20d0416) (w 0x18641a8469980f2 0x14b437443518df2 0x12d44c046e98d66 0x27362db83d2920b))))) (q (q (q (q (w 0x27f65598c6d1465 0x355a52ec7011881 0x308c3f784830076 0xfc41f684590792) (w 0xe9c7718a8d0d32 0x2bec2d1899b0fa2 0xfaa42dc59710b6 0xfae2ab8ee3074e)) (q (w 0x29be08d81150fdd 0x1bb467282450585 0x375405f80590fde 0xbb4448827508ea) (w 0x26044de816d06e6 0x216c25a8a5f1092 0x49409382d1136a 0xcec0c18a6f12e2))) (q (q (w 0x9160a584e111a2 0x5b444881b11505 0x24e442d833b14be 0x191416146ed859a) (w 0x2f2c1768699055e 0xa1465287ad031a 0x19c16689391362 0x216c07d819f025a)) (q (w 0x22c20c6c2d1136a 0x22420c6c18d09be 0x63607d818d1b06 0x3752322c0fb1b05) (w 0x2a1c21f8c490ca6 0x136c1d482eb1846 0x191426784e1024e 0x297c0b6464588ea)))) (q (q (q (w 0x137c4dc88b1067a 0x1914448846f162a 0x26d442d82cd1272 0x38dc188464585a2) (w 0xfc41e085c303c2 0x19fc6118d1b07d2 0xea44fb84db099e 0x49c27082d101f6)) (q (w 0x1bb20c6c645031a 0x50c4dc4245848a 0xa6a0a1c173136a 0xecc300865d04ca) (w 0x1bac4ef8f130922 0x1bfc291861f179e 0x26d442d89390286 0x91422e88d102e6))) (q (q (w 0x136c61180fb1092 0x5cc4da885b099e 0x24e40c688d10306 0x260426f88b1059a) (w 0x40c6ee82ca8287 0x26e40aa83b50956 0x2fbc0f98173136a 0x120459f851d1336)) (q (w 0x234419d814312e2 0xb340c6893910b6 0x136c6118173136a 0x31920a1c981099e) (w 0x121439981410272 0x14f407d812d0d32 0x1f7c270418d8286 0xb444da8143031a)))))) (q (q (q (q (q (w 0x1d5c5418890831b 0x12d44b88cc714de 0x216c0c688d10676 0xb341688939136a) (w 0x1cb20c6c14301f6 0x3cb4082810903aa 0x201c45882cb1c2e 0x211c0d387b30f3a)) (q (w 0x1d5c34a889110a2 0x263c4cd833b03e6 0x2ddc0ae8d5b073a 0x50c07d895b134e) (w 0x12d44b8885b02fe 0x26d416689390286 0x494468818d05a2 0x4940c64245831a))) (q (q (w 0xb4425a89b484cb 0x216c0aa44e18286 0x12ac34883b51336 0x23b42608c81136a) (w 0x12043f18c651372 0x24e413284e112e2 0x6341228195033a 0x50e0a1853d01f6)) (q (w 0x20fa0c6c34f13c5 0x154c6a442458ee6 0x17945dc42658b36 0x2c52270c27d0606) (w 0x184c47c464588de 0x20fc107891703d6 0x30ec574461380ce 0x2444141890b0c66)))) (q (q (q (w 0x372c309463381a2 0x3a45468e890c66 0x1cc5ce8829090a 0x1802309c49d00f2) (w 0x31ea210c24d0842 0x274c40385e51bc6 0x18e627d86388c67 0x1a6625a80d11221)) (q (w 0x1bb626d894b0985 0xa0c58547df8dfe 0xe841f885b7122e 0x2cac069891f0c26) (w 0x148c6228dcf1242 0x247c28f85490a32 0x295c0d5817f01a6 0x152648981b110f6))) (q (q (w 0x1bac2188ad30385 0x1bfc46b861915de 0x34b430988de8387 0x34c48f85970386) (w 0x242c52b83488387 0x9741b743499226 0x11543d988330c82 0x84c32b8851109a)) (q (w 0xd943bb827b0fa6 0x1afc36186a30bbe 0x34c48f890d1232 0x1114211889f1226) (w 0x130c37f891d0296 0x9ee48980d3123e 0x244a218c2890241 0x1aac10146578d32))))) (q (q (q (q (w 0x2c7436181d50d46 0x201c2ec85a71776 0x30dc214820393a6 0x2134419815919f2) (w 0x211c40389d3050a 0x24342d385d90d2a 0x1aae11b86999232 0x362a3bbca650425)) (q (w 0x1f4e35b86350e3a 0x52c518805f1b05 0x226c0c8895e80bf 0x216e1e48cce9093) (w 0x7ac033839d05a9 0x163c1f783e70aa2 0x373c31283c11aa2 0x11242dc84e909ae))) (q (q (w 0x247c11b85d90b4e 0x13f4610891085ab 0x235e0c5854309e2 0x1bbc31284e91b9d) (w 0x64c198854309e2 0x135c02f887b043e 0x1ecc34488d71172 0x190c41b87fd1072)) (q (w 0xb544fc869f050a 0x128c48987d31092 0x8dc1b385d90b4e 0x245c355891f050a) (w 0x274c61b820280bf 0x190c21485a7100e 0x211c426883302b2 0x169c48689190426)))) (q (q (q (w 0x17c485846b0bb2 0xa7c1644203846e 0x75410086a5134a 0x24645dd8b1d1076) (w 0x80c2ec85a7121a 0x211c4e988510f3a 0x11ac06889110426 0x17e11b805f1216)) (q (w 0xe340ac86090efd 0x80e35286a30b4e 0xb562ec82e502b1 0x2e7410085cf07d9) (w 0x1a946e28c370c86 0x24340578b1d0d46 0x15cc34985c30b4e 0x9941ce86350ab6))) (q (q (w 0x176469b81cf13a6 0x299c426883305aa 0x84c4238807108a 0x80611b805f08d6) (w 0x295c1ef805702c1 0x11241a483e707e2 0xa1c69286431226 0x20cc491820110f6)) (q (w 0x9944268269073a 0x11ac34985c30426 0x169c31a855b06ce 0x17c2b982370bb2) (w 0x15c34c890a80af 0x20545f24161846e 0xfa41da805f0aa6 0x112473a8b9d073a))))))))) (q (q (q (q (q (q (q (q (w 0x242c11b85d919f2 0x34c48985a700ae 0x80a100c161123e 0x217c58e86c30606) (w 0xa1402f89190402 0x8dc2ec8cf90896 0x244c2d380571216 0x8060b0891f01a6)) (q (w 0x83c0ea804700d9 0x154c0f9876f17ca 0x217c66483f50e8a 0x2014405877314ce) (w 0x113c1008c43101a 0x246467c8e750896 0xa1402f85a7121a 0x58448f80d31226))) (q (q (w 0x8dc2ec80571216 0x1a7c63782c480db 0xfb458e883b0d36 0x83c30183b500ce) (w 0x7cc2c98be50d0e 0x310c1ce85e91246 0x1dcc40389d314ce 0x20e4417882d0f3a)) (q (w 0xa140b0891f00da 0x17642d380571216 0x15e02f8553046e 0x24742df805f922a) (w 0xbcc15480d880db 0x8065a782c682c3 0x1a72101c2970521 0x15c48e42698e3a)))) (q (q (q (w 0xf1c03d8dd08523 0x21c43d98468852f 0xb96017858685ab 0xfc2036c5c100d9) (w 0xe362df83a707c2 0x4b41da81030401 0x21ec23981a707de 0x1f7444d8a3108d2)) (q (w 0x21ac3d287b30f3a 0x13ec50e833d10e2 0x247424e89230d42 0x34c489805700da) (w 0x2444349846b1216 0x8141c6891501a2 0x91c20a8a5480af 0x8ec6978aad11c2))) (q (q (w 0x8ee16a8a1c8403 0x248c48a86130521 0x1e4414823b121e 0x28c402b8073173a) (w 0x1a4c235890b040a 0x34448880d31226 0xb5619e886e8523 0x2e74343823b1245)) (q (w 0x242c03680570d3a 0x1a4c068891108d6 0x34c489829113ae 0x3c47604057840a) (w 0x248426f8d0680db 0x34402b891f188a 0x3c626f889a81a7 0x247a102c3051591))))) (q (q (q (q (w 0x38ca148c0570cae 0xce4395438d8e1a 0xf862d983ea87bf 0x13421f5c7df0521) (w 0xb644908c450722 0x15240d588b90386 0x15c48f83eb033e 0xee20e1c2910a7a)) (q (w 0x15c48f8c450e16 0x21e441443b98522 0x3a2448b8a8d0a9a 0x247c14886950b46) (w 0x34c148442980ae 0x248c214884713a6 0xb2a069c90b0386 0x7cc2d18c2d1932))) (q (q (w 0x70e428879d067a 0x2d344358a5b0851 0x34426d891113ca 0xee449087170986) (w 0xd9c52b83eb1246 0x34e148853d01a6 0xa4438181b50dd9 0xa4426f82d8836b)) (q (w 0x15c48f8c451242 0x34c29388b91d16 0x15c48f81b51216 0x3a2c48f43b98522) (w 0x9ea1f5c0d300ae 0xfac16c88b90346 0xee426f889b1656 0xa4429e81b51216)))) (q (q (q (w 0x15c48f8c451242 0x1ecc21880f08347 0x2484148869510a2 0x247c069891d188a) (w 0x3c60d1887b00ae 0x3c422285230691 0x248c148853d07d6 0x68e200822081e3)) (q (w 0x17a078c0d101e1 0x1adc069891d07c2 0x17846c8405f846e 0x246406889111732) (w 0xd1c3508e15121a 0x211c4e98cff069a 0x1a5442289ef19ea 0x34c286891d1da6))) (q (q (w 0x15e02b891f01e2 0x4b202fc23700be 0xf0422240d18232 0x248202fc05f0522) (w 0x15e02f82b300ae 0x2c8202fc6a114f9 0x34e0f6879d0ee6 0x1b32078c52316b1)) (q (w 0xb3402b41b58c4e 0x8de1858c088443 0x9ee7318ca306a9 0x18642ab85af00c5) (w 0xc6402b42918d1a 0x7cc54282e08567 0x30c37e42cd867a 0x20f43b682c71196)))))) (q (q (q (q (q (w 0x1ea43d587ad139e 0xa8c19e85a7050a 0x7c42b28e9685b3 0x1c94405820b0422) (w 0xb641b98aa50e4e 0x1d0c0e985a7127a 0xa8c50f8e130e5e 0x3a8c4b4833d050a)) (q (w 0x384c3a18e9685b3 0x3a8c19e82a3143e 0xa1410581f10422 0x1e82108c1d30b4e) (w 0x44658acd142e 0x62c39387250422 0x384c39781d30b4e 0xcf414282a3143e))) (q (q (w 0x350a000cea312d2 0x1ea430589ef178a 0x32b40008373170e 0xbbc70982d90bb6) (w 0x25a41518ea3143e 0x619e8285127a 0x38a0b5c1f302d5 0x36401481050212)) (q (w 0xb6625a898c8423 0xc660b281171c95 0xd2607a80851b06 0x2f921aac43511e9) (w 0x1f545fa43b9966e 0x10a607487f487d7 0xfca222c5d910a9 0xaac21543f38236)))) (q (q (q (w 0x11ae16880568857 0x127633e8d151981 0x27d2251c5290345 0xec4a240ff81fe) (w 0x17041d38d57153e 0x19841388e308987 0x2f6a138c3790cb2 0xde44ff83590be2)) (q (w 0x134630c856686b3 0x1436189878b1b1d 0x2f4a293c30b12a1 0x3b409c8a890cee) (w 0x3fc3fa40ed823a 0x3b62408a2701da 0x18440fb8c1704c1 0x262a0fbc34d04ae))) (q (q (w 0x265c0ae8a050046 0x168c4a842579ab6 0x356c4cb825701ba 0x40c12b42618232) (w 0x22b43ce80f513ce 0x140c4e88d2110e2 0x25b413088cd069e 0x7a2130c9b1096a)) (q (w 0xc040ae898b16fe 0x38d40f445498236 0xf1c180815d1316 0x26c42a48d5b095e) (w 0x25b22a6c4810d1e 0x26cc2a68565896a 0x98616989af04c2 0x92426b84231981))))) (q (q (q (q (w 0x15364a9899f195a 0x358425a810112d9 0x1ae42f1854d1366 0x1dfc391882b1776) (w 0x34c53389ef0efa 0x74c34a8851108a 0xa8c4cf855b16fe 0xc2417b82d3135e)) (q (w 0x98418588ad09d2 0x5742b2454d9362 0x2dfc2a68d5e8b9f 0x26bc07a85cf1316) (w 0x98418588ad05a6 0x18b43fa42619362 0x1fd22a6c729078a 0x173e0cc812d00e6))) (q (q (w 0x4541808b570fe9 0x201c46a46138236 0x38d41ce8695108e 0x265c0ae85871316) (w 0x33020aec6131ab6 0x123c26a83e9086a 0xc0403983c70956 0x25b4273861302ba)) (q (w 0x14a41c5415d808a 0x57413046278d1e 0x33020aec2d3135e 0x1a3c6e484630946) (w 0x95a113c97d044e 0x95e18583010a92 0x282c12b84e31159 0x26c411389b3099e)))) (q (q (q (w 0x13741e283bf078e 0x227a113c97d1352 0xf044cb86bf0b46 0x98626d8cc084af) (w 0x22b418584cf04ae 0x26c44d986a109be 0x133c24e4257808a 0x25b412b8dc909b6)) (q (w 0x89e4be81b3044e 0x127212bc9471361 0x12764be8dc909b6 0x25b446684dd04ad) (w 0x281212bc9bb1892 0x361434a898b07c2 0x218c42e8ae514b6 0x137c456830b0d7e))) (q (q (w 0x26c435089b1056a 0x6cc15182570e1e 0x133c24e89b304c2 0x5744be81b3044e) (w 0x57611082d3135e 0x26c2113c56512f9 0x110c0ba4257808a 0xf1466e426182f2)) (q (w 0x1474223449d8b6e 0xefc39c4549877e 0x195e260854e8c5b 0x33fa33ec2190c01) (w 0x16dc20b46998c06 0x1a6e01783fe882f 0x258a355c04512cd 0x1144b246ed808a))))))) (q (q (q (q (q (q (w 0xecc20e8d2e8dfb 0x1c2e2d885571562 0x4f2387c5ff1a05 0xec4008413d8a5a) (w 0x5ce0b989808763 0x49c1f683a90371 0x356c1e287290236 0xf2c46c41b98b72)) (q (w 0x49c66d47278c4a 0xf1433f84a9095e 0x1dfa395c6890eca 0x34fc44e472f8606) (w 0x24fc4964739914e 0xbb42eb8cb88e87 0x1e860d788608f17 0x176440389d31205))) (q (q (w 0x1f566db81628fa7 0x423eec67f0979 0x196a3efc4e309a6 0x19f656b81fb0cfa) (w 0x201630d83cb0b1d 0x3fc33f8d4f1791 0xfbc3258d0081ff 0x2ce415b826d00aa)) (q (w 0xa140ac426d8aae 0x20de1b38f049053 0x67c4498b251305 0x234c734812d1b06) (w 0x29444e787ab12c2 0x3a415c89730f0e 0xa8c0e98d0d0e52 0xb4449d800d00ae)))) (q (q (q (w 0xdc7718991106e 0x26cc73e8bfa801b 0x34fc0fd84d709d2 0xb4402b83290656) (w 0xe0c364893b1372 0xdc77189910026 0xabc07740139b16 0x260c06789b281df)) (q (w 0x1eac54b8b250b4e 0x36144498a510506 0x264449d8d0d00f6 0xa8c00680671dc6) (w 0xdc00980ef00ae 0x1c43f8400d906e 0x135438e401380ee 0x335c038c2a708e2))) (q (q (w 0x16e46c583c910b6 0x11cc03840cf906e 0x33c53183a907e2 0x346c585b91212) (w 0x30423b4071906e 0x104c2a580cf9306 0xa9e1f883ed0782 0x152c38e8459019d)) (q (w 0x536151814c819f 0x162434082c300ae 0x1b2457b84111166 0x33c35b84d509d6) (w 0x26442a5848f1306 0xe8449d80371dc6 0xea453183c907de 0x362c41b8071054e))))) (q (q (q (q (w 0x1c62dc8909001a 0x124402a802f0fe1 0x18a421b867f0b1e 0x104c067840b08ee) (w 0xf741f1854b1306 0x4c34485b91b16 0x4e41b800d00e2 0xf9c1e480790fe1)) (q (w 0x4c00680710b72 0x4c1d48d448027 0x3872006c00d00e2 0x4e0e9881b1af2) (w 0x176440389d31c91 0x15617f8c08805f 0x47a038c33302c1 0xa439640cf8a66))) (q (q (w 0xaec17d8d13021e 0x2ae416488ff0572 0xa8c047879d15ca 0x47e4e98dea821f) (w 0x2b1408181eb1979 0x46c3fa41619b7a 0xcf419c8616854f 0xb1c21582ca8653)) (q (w 0x222c495432b811e 0xc2c1f0874287bb 0x136c5fa889d0782 0xad449a84cf09be) (w 0x5cc6c587111cfe 0xcf449583dd87ba 0x1b44ed43e3801a 0x464067817b0016)))) (q (q (q (w 0x33e0cc8c0080db 0xeac5db84130501 0x33c093811314c6 0x155c2d882b71c3e) (w 0x45c4748664819f 0x296403680cf13e2 0x3b0c2b380210dc2 0xad417f893f12ea)) (q (w 0x5cc461892b0d9e 0x1b637c897d0de2 0x24ac19d8d8b08d6 0x20419883e311f6) (w 0x28440b940cf85a6 0xda44be89751a7e 0xf8e49582d100ae 0x273c4b081e512c5))) (q (q (w 0x5cc0368d170f52 0xb9c2b38a0f0dc6 0xb4402b83e30b62 0x24ac1b4897d050a) (w 0xb4c06780810d9e 0xf8e17f846a80db 0x10466df82a30b05 0x24ac06782d100ae)) (q (w 0xf8c036800d05a6 0x15a1f1c2d31256 0x103e49582d1081e 0x10ae0818dbd08d5) (w 0xec433285f71a5d 0x10ac1e5838b17da 0x1a24168805702c2 0x1b6a0b0c5b11256)))))) (q (q (q (q (q (w 0x12641c5c1eb1ca2 0xb4402b8ac7158a 0x16c42ab800d0d12 0x13c41c58ac48763) (w 0x258c168816100ae 0x1a242ab85b10762 0x1ea44f789cf001a 0x3b2c4be828506de)) (q (w 0x11aa0b0c92b081e 0x29440b089751dfe 0xa14207836f0f56 0x5cc4958ecb12fa) (w 0xb4c040806d07c6 0xbfc208406d819e 0xa9e1538bec82c3 0xe2e168816100ad))) (q (q (w 0x33c036888b02e6 0xb1c0618b3a819f 0xa8c04786a51572 0x33c47d800c8763) (w 0xb4c03683dd00da 0x34c5fc829c80db 0xa8c047879d15ca 0x1ec66840cf83a6)) (q (w 0x33c40084c910fa 0x2fd449483c109f6 0x227426a84e70372 0x16e4168805709d6) (w 0x24b42d3893100da 0x1a4c6c58a09126a 0x1a2439b429d9272 0x24e414e85b10aae)))) (q (q (q (w 0x1adc3678268853b 0x1b414e86890a7a 0xb4410042698b72 0xe9c100c5570b72) (w 0x2fd21f1cec307bb 0x103e33f84831aa2 0x1df447f88ab0e59 0x20342c780d303d6)) (q (w 0x387400983c10c4a 0x124426b839d17ea 0x3d45fc84e9081e 0xdb444e87950ed6) (w 0x24fc184830b05ee 0x24b42d385d903a6 0xb4402b82a307c6 0x1adc498808f0b72))) (q (q (w 0x9a40068935053a 0x4545f640139252 0x1b84385829d854e 0x379c2338bf4854f) (w 0x1cac33f89cb1a12 0x4c2dc8765078a 0x1b429e8269001a 0x17c274889c8027)) (q (w 0x24e400682a303a6 0x3b2c1b48e7f125a 0x9a61fd83f707d6 0x2a5433f8127095d) (w 0xfae3448765078a 0x2272134c2690025 0x21a44e98d8909ae 0x353c3018bf51bea))))) (q (q (q (q (w 0x24a4134806d0b12 0xda40068ecb1272 0x16d434482d100ae 0x3adc33e440f8026) (w 0x10ae1e08e7d0823 0x2fd42a5c61b08b2 0x74c02f889d09ae 0x9a42078557125a)) (q (w 0xda40068ecb1272 0x16d416880570546 0x192c74d440f8026 0x49c45d8c9d1596) (w 0x12a46c584af196e 0x1a243b283c50cfe 0x3b2c49c826900da 0x15c1518369001a))) (q (q (w 0x4c2da840f05a2 0x49e08c8c0e8027 0x3af2009c2d30025 0x15743e942698782) (w 0x103e4e985d90afa 0x2c422aec3690019 0x193405f45678336 0x1b46988d8b00f6)) (q (w 0x160e1208e988afb 0x1ec16880bf1d42 0x4c1b385570b62 0xc6404c83948b13) (w 0x16e432a807b0752 0xcf40b040998336 0xd9c04080988633 0x15f42c440998026)))) (q (q (q (w 0x159e0cd85670132 0xb4439d86470379 0x6f62d885571b16 0x55a2bec06d1a62) (w 0x1eac0ba8759025e 0x9d411f83751bd2 0x45c04d806f017a 0x3404c807d0336)) (q (w 0x229c0c88305161a 0x2042b3857d0692 0x4c03686b706ce 0x55e5b68b8a8133) (w 0x50429686e302f9 0xe8c50e8051001a 0x91c3c38d2f13de 0x72c0f181130572))) (q (q (w 0x276c77183c1072e 0xa8c17f815719a6 0x1a246c582d100ae 0x155c00983670102) (w 0x1460368d310b62 0x334c1e083ab0501 0x155c2d880510016 0x1e0455d40518d12)) (q (w 0x177c27c84f30932 0xa8c0478b310a86 0x1ff4189817d85fe 0x2c943d587b114a2) (w 0xa8c17f84530693 0xb441b480571316 0x340c98283130e 0x221c03680130476)))))))) (q (q (q (q (q (q (w 0x1572028c09900a2 0x26603680130476 0x15c15182ff0691 0x64c04c898b05a2) (w 0x261c224806d0506 0x116c47a40998026 0xd2645384d709d2 0x1ff46c5817d13ad)) (q (w 0xc141ba88770f62 0x261c224806d0692 0x4c1428099110e 0x159e34f89f882fb) (w 0x4c0be81910691 0x14404c888700da 0xd26296858082fb 0xe2e006833d0715))) (q (q (w 0x118423688f50692 0x264443817d1316 0x266028801300da 0x1b4698864b1b15) (w 0x264698843707ba 0x14635b806d00a2 0x2ce466c81a700b5 0x155c3448b6d0792)) (q (w 0x2e4c1ba405b8b62 0x2f2c46640998f66 0x2c6c5b4833b0f56 0x37ac2eb856b0396) (w 0x2e46ac809910c6 0xadc13983d507b2 0xe8c387858300b6 0x3b0c15182ff0402)))) (q (q (q (w 0xb4438e808300ae 0xd9c29e8d8b037a 0x16c42ab80130d6e 0xe2a02dc06d1a62) (w 0x4c2ab805b042a 0x434539846a80b7 0x16c462833b0316 0x146009806d00a2)) (q (w 0x14f46c583e30e39 0x259400986b706ce 0x3202dc05100da 0x15c02d82150632) (w 0x1444b2855705a2 0x34fc23540518026 0xa8c0e98cca80b7 0x62c04cc2d100ae))) (q (q (w 0x4c028806d0676 0x197c21a8c7682fb 0x16041a48619165e 0x287c00682750df2) (w 0x2304028806d02c2 0xbfc15185b502fa 0xd44006417d8026 0x4c0368331067a)) (q (w 0x5f423541bd8b6a 0x16c4b6417d837a 0x16e028801302fa 0x14207dc0fb00ad) (w 0x4c16880571a7e 0x81c3dd8ee082fb 0x344c00f85e30cc6 0x1afc0c88827047a))))) (q (q (q (q (w 0xb1c16487f51bd6 0x40c08b8113115a 0xa8c1348d831ac2 0x1e1c4e781d3133e) (w 0x2b94431878d1016 0x29443d58b25111a 0x2d2100c2ff1dfe 0x209c3ad827500fa)) (q (w 0xc04456809b0322 0x80406e812b01ea 0x287400681d30546 0x66c02d878713de) (w 0x29443d58b25111a 0xbfc03680511dfe 0x5f400982d100ae 0xcec0c58a7280fb))) (q (q (w 0x11ac69f88cd1706 0x1b4009805b00fa 0x28742ae405180a2 0xbfc1b887a913de) (w 0x1440de82d100ae 0x14602d801300da 0x6f400981610ab9 0x1f4466405b88d6)) (q (w 0x5f4028818b00b6 0x2312028c01300da 0xb4402b8d3f03ca 0x1f60098051119a) (w 0x362c33f8be30e39 0x14f43448765078a 0x1adc009836700da 0x1afa03ec07d00a2)))) (q (q (q (w 0x332c01488770762 0x1ea44e782a315a2 0xdc43d589d31816 0x62c19d86b705fe) (w 0x1b4009807d00ae 0x1f743b240b585a2 0xb9c153871c82c3 0xd9c040853d1a62)) (q (w 0x14403680130d6e 0x14404c898a80a3 0x1f419d818b016a 0x14602d801300da) (w 0x14402dcaf31b15 0x283c153407d8d9e 0x1f42d88d3105ce 0xd9c040806d06d2))) (q (q (w 0x283c1f1407d8026 0x16c36784d10b62 0x16e367805100fa 0x1c7203ec7371845) (w 0x10f403e8ab70fa2 0x155c69882e704da 0xd9c036853d0d12 0x1f62dc80510026)) (q (w 0x163c1e084e711e9 0x2e1c432860303d6 0x13ac453819105fa 0x1b4006833d09f6) (w 0x3b2c4c5828500ae 0x1f40098051131e 0x26602d85b905a2 0x19fc6f383550951)))))) (w 0x1d941e283eb0e56 0x263c765809912ca 0x14f434485b900fa 0x16e02d805100da))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,529876724378334599685931016245),(1,6287809446716622969688732872097796),(2,1148541614467727558),(3,76171182117838041390915780),(4,1805979735667294212),(6,139654688727166),(8,119860593524869),(9,16711999552),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(16,9482761497892474323009),(17,4685941425715099959349),(22,515044718053547161499015979150),(23,15385147569556574478404),(26,7674566192526900969608),(27,17047003262),(30,11437701983007517483017),(34,16979533911),(36,4685909879623765975069),(39,886463599641382996314285588558),(40,16711999613),(42,1387177409069359124),(43,1474612),(45,136904701591652),(47,4686035973816061296669),(49,9076870068535266394286),(54,16711999584),(56,562985691508899862),(63,47189743978921096183509524786616369169),(64,1573027),(65,9482761497892609032257),(69,72845344589573134576918664),(70,56825896815999337094086789),(71,67),(74,389300641935207681905832873525591345864708),(78,4422080338314117699579800034803847),(79,72845455265533977341075592),(82,6862963503626974257287),(84,2150185509078721687468452836917285),(85,1004398385019617423),(86,515045321926098099812703469702),(93,122113314206249757129834525),(96,139654150996065),(98,1035946121728147556),(101,1932092070642745363),(103,130870131151457127009525789),(104,968361891486400648),(105,1950115816611897380),(106,9187478466033005797508),(107,572025880273846376),(108,2398355985747843219478),(113,126112335646474244),(117,968373436358566035),(118,1080985970789310621),(119,103366241058963),(120,9445881516150522241184),(121,13208422760010325221414),(125,1220660),(127,1108018014987722885),(128,17114521807),(133,1026938368556441637),(135,1072088114281993257530836820006),(143,1878069771338522677),(144,11806479192864883712017),(147,118211393142943),(152,16980418723),(153,1032478867289171909012273487901),(154,2150128559605231334346751075393563),(155,9298244455434923311200),(158,77077101530108795473338518),(159,9334921798841399500947),(161,16912916604),(163,1335399),(166,4169419077551399542813),(168,423328047859794258857536158406868568612886),(170,4686017987458655371329),(171,9076843046387410665607),(172,13577366650333441073200),(173,9408979020804250935458),(174,16107708528),(175,1445725307562344510),(176,136904701567126),(179,76775681921134051743604901),(181,544992736429514822),(182,1441187619047448593),(185,138555176222816),(192,126034354072497770883096582),(195,8264852992934283845665),(198,14094708658023879139350),(204,87971467542661),(208,572023680042516542),(209,77380661402831324217852123),(210,9445881516150992003248),(214,62569032400989367489888392),(218,5192923331761462150471321870934178),(220,136904701567089),(221,4605525854735342250266087212942664713304686596),(222,136905372786751),(223,210023767433310),(224,1148557009375518910),(225,113949449821391273751011393),(227,14905469169393964777511),(228,114859759342613973703311405),(237,14315123789751604518916),(238,9335083949869669720237),(241,98967590576260),(243,125355869642884),(244,4612231011163682865205),(250,1157564208629350464),(251,128462463042712374295805999),(252,108210298305266003730644999),(253,11678310534),(254,15436464295),(255,93998668456996079970009126),(257,1085469776657268881),(258,1711437685778292765),(260,38387896273771601955954735),(264,1318510146937962099988247880106005),(265,25233924209),(267,307041168638452088749129302044),(269,15101182115),(271,1441205211435089937),(272,1581108),(274,8191250673024489439367),(275,1080987070233518192),(276,936845490254913678),(277,102266259734690),(279,911231467998003576728762228781),(282,307041168638461097597651427356),(283,1387177408263856148),(284,76171440408285519812329668),(285,4686035998007800373265),(286,1441187617906622493),(289,8892393620049025802420),(290,1950125166017511432),(292,945896811412547764048678862926),(293,633897844408075202315341512864),(295,13577312602188096593959),(296,136904566931604),(298,13208337187768711503919),(299,1080932088410931287),(301,227053312294950),(303,732894659248443159924311113732),(304,7637807818416556556438),(306,544994935452770372),(308,1148544912465322129),(311,549707643026093256057979797638),(312,633902075796053850299794202815),(315,1441221704109383712),(317,89469956469941716254523430),(320,69218899316263053487014021),(325,277330607695589446404865884176),(326,869296994543485073),(328,1148550411634647214),(330,1085473625552068770),(331,7932996257091933094033),(334,8855477608954727776388),(335,1787976885251268612),(338,126113435359428612),(345,139101174472756),(351,13208413748962578186278),(358,4686017990757257633857),(359,1031448572636569773),(362,11806488217657465602077),(363,59380540940341),(364,1117018058625130583),(365,1860040527677186086),(366,1873550777608962080),(367,1139528366354800704),(368,38387896273771601955635238),(370,118210654445701),(372,9335137994714264338594),(373,114362498031749),(381,11363649248705133297709),(391,14020088513049668362285),(392,1062975421308903557),(393,1387177408264028205),(395,1139514621721690274),(396,69827377504309),(398,1657456611449176144),(401,1148557009375109293),(402,1720453),(404,274854729019061316246774956076),(405,11437458741348236705796),(406,224305472905220),(407,3210012724991264808980),(411,11806488233050628382752),(416,9445881489759759892639),(425,20737630312),(427,9408979015304142626978),(428,42540448193913860576834153861061296287),(431,563012082606710813),(432,5172564160201938812958670295548046),(433,1391668916484743172),(434,37783470270965980770877486),(438,15385147566807795408949),(443,572019281996062782),(448,1761413),(451,1157531217173840008),(454,626470504780333200254396809376),(455,5192925804921273141655915116216513),(456,1148557009375387855),(457,13208413748962577801223),(458,887298196832829572),(459,896305396087570564),(460,950348591616016516),(461,124804368744580),(463,178125984538633),(470,9408924972110560370878),(471,38386973864497125548883990),(475,128452980529036716476596272),(476,1724935838800560198),(477,1468220762757849094),(478,1468229558850871302),(486,122060220784775),(487,609136323133350497794323972231),(489,1035945575865442438),(495,14352044306644888666156),(496,9298240004069145493684),(505,127008023134343),(506,15053020595190753755202),(508,923326993851793540),(510,9408924972109419520162),(511,932334193106534532),(513,945897415875471082712038236208),(514,986377388634980484),(515,119860593524899),(517,139104933036273),(519,15385147569556574478396),(520,5111763979158803083382923770511527),(523,132506654629974),(525,139104932995287),(528,138554371768461),(530,1468229559052197894),(531,210015244632123),(532,131951395651716),(533,5111763979158803096904718037409996),(536,11806479219254303629329),(546,107599010140684363212816437),(559,15681065584774447800324),(564,1441221706257014801),(565,2039860),(574,549493036447744019),(575,13209201878897367883780),(581,1108009767845380243),(590,1085494518219407493),(591,1044962121035686024),(593,77380661402831324217827543),(597,122060220711062),(600,123709488226454),(606,127008023134358),(607,15938536370522745880602),(609,9187564042126802698420),(612,12987016787982039621649),(614,515044718053547153251739172996),(624,563005483120959520),(640,12986944721041146249247),(643,122407650373614628820762655),(646,563017027187785773),(647,1860056470931382303),(649,1153058410315260133),(650,135254360244371),(651,7637744768021773295752),(653,13909313462567795212310),(659,4612231011160461385748),(667,1008928926440472734),(668,628947897159989211547749826710),(674,136905372737751),(676,8781663607213365256334),(677,76171219011327288455848140),(678,8855477605105967595652),(682,9408924951217557463185),(684,15436906723),(690,1080981566434181217),(691,75864707375802546601459760),(700,9335137994714264248482),(706,8892267498363100954760),(707,14430011540),(709,4686036011203483729951),(710,1148557009375502524),(711,1071984270166769830),(712,9372026984762030350542),(713,196819964190821),(719,15385147569556574478389),(726,1441187619047464977),(738,1085494517749563588),(741,66527634972710),(742,314468205850280742069060534280),(743,8855157817642694377618),(744,1711436585125773371),(745,8486529200182671515712),(746,732933046701796885683060916232),(755,277331515939669825596911108140),(756,1612358493171146853),(757,65894242622850079749456006),(761,3210026231941520678941),(762,1071984270166843558),(764,76473118411324069168709764),(765,4612172442924493283345),(766,1080994217999302828),(767,1135039063399170220),(768,1135037413527748780),(777,131955824975984),(778,13503584177088541343790),(779,311994441502579288907440308268),(785,114362498449553),(787,140202431144086),(789,8855464081656862548032),(790,135255031472335),(791,1080995317645164718),(792,115463853326540416284606486),(793,126035202730826948493983789),(796,14093884498192760496175),(798,4685981958111276474399),(799,77078319244940828349309135),(802,140203907621023),(804,1720444884832075841),(810,127557309071505),(811,1153045214363517088),(818,1008926177124515936),(820,132505782591621),(823,1819512526996881452),(834,9408965510005369061569),(843,139102583545977),(844,8818115693113439486014),(845,7637681711578803675270),(851,37782510824074426047561745),(853,1139537163924217958),(855,1026943868463816800),(858,136354543026296),(861,118208238616711),(864,37783433336941040000933917),(866,1876131),(872,445705566861932880662764970013),(875,1441256890629103633),(879,633902378359608698477062373582),(884,9445881518898898518175),(885,1153061708313116862),(886,1139533865389334624),(890,1157565308946088000),(894,1139536064412590180),(900,1387177408666705956),(906,932352885542494341),(913,15976492714780099649589),(914,3481897),(915,1153061707843297487),(916,15503909011),(918,1823994134176776196),(919,123617277219031559224901678),(920,1842008532686258180),(921,7748447747163028619411),(922,1878069768117198868),(923,9335174032859749720290),(924,68915855970388436356341788),(926,11843318661460032880688),(927,14093884498192089227295),(928,262474421489161483201370275844),(930,3350793),(931,9371981942711529603125),(932,1769972931565568044),(933,29318849481636657039179805),(934,1697890048424689700),(935,3252503),(937,139647976980532),(938,3350807),(939,4464580493529634553873),(942,262470492037476332793191841836),(943,3547421),(944,572025879736934465),(945,3514655),(947,1144031963700273247),(950,3449129),(951,486445391383232548),(953,3547433),(954,1711436585461194781),(955,572025880273887333),(956,1783483730447679532),(957,14499618272979467206722),(958,1819512527466643500),(959,1842030525603495980),(960,14942340130748496445506),(961,15385134048311459332122),(962,13134568226422339575813),(964,6567757048903082606739),(965,1148557009911390269),(968,115154169283443240294711316),(969,3837147973703784759318),(971,3137847),(974,3547447),(975,1878068121400131634),(976,7674714809115379597445),(977,10537312308),(978,4612235510912603635741),(979,1657456619904917569),(985,3547457),(986,3187015),(987,702640713217089569),(988,126459139006569),(991,3252551),(993,3252569),(994,3318087),(996,124833028351989302738337814),(997,3318097),(998,14610298737421724516418),(999,3318105),(1002,465521675725584822268471689356),(1003,80273342496875),(1004,3383639),(1007,123708883837061),(1008,3514711),(1009,17114521759),(1012,1026900988382969956),(1013,572024229797994543),(1014,864771401797632064),(1015,1134987379439861884),(1016,1143994578694602878),(1017,10920981455023158640676),(1018,131951194325124),(1019,520010609877152226476819235011253307211807),(1022,3514721),(1023,963850593599782998),(1025,1035908187637710950),(1026,8892375605649576943782),(1027,3416421),(1028,3449189),(1029,3481957),(1031,495452590638014512),(1033,67101286662872519467475079),(1034,3481959),(1037,1387164214124494868),(1038,1008886589873487968),(1039,4686035998007800373308),(1040,170430141284371),(1041,37480832969660160073408558),(1043,30528955906382802507399197),(1044,13577366650333441073217),(1048,13909353997715502661680),(1049,3481969),(1050,13577312604388730871825),(1053,208915598770227),(1055,1333132017067753480),(1056,1044962121103302792),(1057,4464580475937112850464),(1061,1139516821281816738),(1065,463926291520061448),(1068,1927609364018274324),(1074,4685896368825353682976),(1075,38387859353240412604334111),(1081,210015244501051),(1084,132506655137927),(1087,1153061706366836926),(1088,1134992872366907445),(1099,5172638446277990141194655717916862),(1100,9150242659781671919703),(1104,51177427936563469212387987540404125700),(1109,1333122666856620037),(1114,1108003719121903763),(1115,4686036011203685048382),(1118,170434436251698),(1119,711649014467035166),(1130,1603338098971279413),(1133,6247244621162532862840330510303238),(1134,118209647952019),(1135,132506520920200),(1137,1117012568181407864),(1138,13208332683066888069164),(1140,9408825870374541697174),(1142,136903896260767),(1143,5571488733940393877535),(1144,8892109854235006476424),(1146,1026940575633997924),(1147,122113314174702018609119264),(1148,1148550411634393254),(1150,572025876515258397),(1151,170430141087763),(1154,1135030259722166359),(1155,711654512695975969),(1165,123705862897680),(1170,1860056472676524126),(1171,33854018585804027250196524),(1177,208924121751659),(1183,563012082606768181),(1185,1396163717603147807),(1186,75264524633102766765932676),(1187,572025877991694367),(1188,8560320690527531335812),(1190,1720444882952609823),(1191,1396185709312122911),(1192,544992733543440404),(1194,4464580475937247166496),(1196,1116972980930379896),(1198,36573843258872980180303901),(1199,54407417829821393318453280),(1205,6287861445940965769256792995545094),(1213,131954281414705),(1220,59847953106111429574983815),(1226,10920940899535425945636),(1232,1148550411634647238),(1236,1966243),(1238,8560329699926749085863),(1245,1153045214095073440),(1246,1441187618913247261),(1247,1008923977161056320),(1248,9335169459979681243189),(1249,1720444885033271358),(1250,1720444885033271327),(1251,633902377990552182424838856854),(1252,572025876515299366),(1253,1148536116574019782),(1254,8892380099902751432838),(1255,3383607),(1256,1720444885033295903),(1257,3416445),(1258,1715924790650994720),(1260,88517128732700),(1262,38387859393794253418905662),(1263,1153061708313116883),(1264,116009349562505),(1267,170428463489046),(1268,1396163717401845791),(1269,1148539965200285846),(1270,140202162667679),(1271,3383679),(1273,138553499181212),(1274,14094073989),(1277,38388006967749042185756752),(1278,762603103169222970812085280774),(1279,869299742987010207),(1280,113810326331526),(1281,9298167939326604222625),(1282,131956831363177),(1283,1157565308677881920),(1284,1157494381789249600),(1285,981902929958592674),(1286,106113677393950),(1287,140204713124072),(1289,111225640025578959729721392),(1290,7932847631706153353351),(1292,279252316505538580),(1293,1139543212245663940),(1296,1932097572764778528),(1297,1108009217821393055),(1298,1441220604597608465),(1299,122060220391559),(1300,1720444884831944769),(1301,1711437685778686053),(1302,8486529217774857560160),(1303,2629943),(1305,169328347742228),(1306,968387732627292295),(1307,136905774579798),(1308,279807698323500495343442247728),(1309,37389060891150720877375522711272366184),(1310,136349442048052),(1311,4464580475937112711197),(1312,968383332164452484),(1313,2398355985748044546068),(1314,8264798944243613638743),(1315,3088693),(1316,1013428127350186146),(1317,1044962117143298183),(1318,4612235490570833117220),(1319,127557107761288),(1320,3416373),(1321,135254360342663),(1326,77077913376038258994585776),(1328,1080990362527146085),(1329,8523125425466923597956),(1330,1697926886896574565),(1331,3383655),(1332,563012082741321781),(1333,1117018066275606614),(1334,118208171507857),(1335,1135025313731870844),(1336,633901471333153050184327495877),(1338,15237506058024618049606),(1339,8855419053362740609158),(1340,2398355985748044595232),(1341,8781690632659889864870),(1343,8191336271656999207062),(1344,1085495067304034440),(1345,87970997764241),(1347,1085495068646211720),(1349,1148550410023739551),(1350,1876115),(1351,4686035980413802266662),(1352,1396185707835703334),(1353,4685765761686709780512),(1355,3837377663882857152520),(1356,34155880939183128199970854),(1357,16980230240),(1358,13577312605488242360385),(1360,176480005865532),(1361,1697913691145871398),(1363,9445881522749001547998),(1364,1400681610881777724),(1365,10920940886890438123527),(1366,76171182117838041390874820),(1367,15976492852219053121589),(1369,169328817643556),(1370,1080987620258488526),(1371,1139538264443338957),(1372,170428463489062),(1373,1000287590675154022842518306838),(1374,1157564208629153856),(1375,1044949475913769093),(1376,10920940921526195453990),(1377,463926291520200712),(1378,1396185707835727910),(1380,208915733127228),(1381,4686035998005317124127),(1383,122060220211335),(1384,19647332235247982129446932),(1386,633901471333153050184327495884),(1388,37782916652445147639054358),(1389,113945723119711875372810288),(1390,127557308047429),(1391,12080947341),(1392,1711436586065436741),(1393,1153054010859307201),(1394,3547445),(1395,4686036011203080994847),(1396,132506252460225),(1397,13134635782615975370820),(1398,77075699505508196780597405),(1400,1661881595122548768),(1401,9482747975546707083364),(1402,1157565308677881968),(1404,10920981453923647135782),(1406,139654956302432),(1407,1720444882952634419),(1408,77078245480485829578571935),(1409,1396163717603049503),(1410,9445881522749001547966),(1411,170427859386390),(1412,72846562295392469364818062),(1414,572025876515356704),(1415,1878069770868719669),(1420,1396151622169837599),(1421,19647332235247982129479712),(1422,1711436586065731685),(1423,4686035998005518450719),(1425,936835043887792261),(1426,1441205211435073553),(1427,7084252354570109820981),(1428,2398355979149968146454),(1430,1387137825308385300),(1431,9445818464106941358256),(1432,4612194984563271237664),(1433,1008924524165496928),(1434,9445881521099398504638),(1437,32038969451238373051219972),(1438,3121509),(1439,1040455223410835663),(1440,1108009218089869510),(1441,127008694296791),(1442,135254360244374),(1443,113945723119711875372810257),(1444,279807698323500495343442067494),(1445,2576175538829649066685521377902640),(1448,38388006967745191277461552),(1449,1153060609605869629),(1450,16711122996),(1452,9445818456959444705440),(1453,1396185709312000031),(1454,9445818456958974943392),(1456,572025880273813564),(1458,309519165997544756919495245870),(1459,12819161239),(1460,1878069768117198884),(1461,170428463538214),(1464,14094467253),(1466,208915598696508),(1467,14430011573),(1468,1013430327111630998),(1471,131956697145449),(1472,1116971880479072305),(1474,1153045214563803169),(1475,38387453479834795660148768),(1478,117658348609669),(1482,3763487110841554223108),(1483,8781650092015765151889),(1484,2576128491667288936085707345477676),(1488,7748489604918071411913246125047870),(1490,631422264494694302494345109649),(1491,9298194926832661831741),(1495,4538191810197216034838),(1497,1148544913002610895),(1498,7563957791725995524232),(1501,15385147566807795408932),(1502,1148550411634647206),(1503,262474420603564631530274086916),(1504,9445881522749001294014),(1505,1612349146718330950),(1506,1720444883154198590),(1507,123314603042287727034376258),(1508,13825712261),(1509,1441214007528095776),(1510,1896072620949159972),(1511,1153054010859307153),(1512,9150566960191495086200),(1513,7932901679850289528979),(1514,136354743591017),(1515,1139547611097530583),(1516,1819512527936503857),(1518,131957302001836),(1520,572019281995767861),(1522,1612345848116297798),(1523,1612345848116322374),(1524,1720444884026662943),(1525,936862535100989575),(1526,8523395679379461947524),(1527,140202162667727),(1528,9150589481488032718968),(1529,614092616356500735821922615416),(1530,981897982156210240),(1532,170430141186055),(1533,1144034165945630846),(1534,77077913200374231879385247),(1535,421967749342159461738097653846165642330116),(1536,1044961019712143492),(1538,37783396461468940560269372),(1540,169328817643540),(1541,208924121587772),(1542,25502392427),(1544,208915598377019),(1545,208915598368797),(1546,9408965508355497582782),(1548,1148557009039663292),(1549,77380661164111953040498845),(1550,307042983687519092713074475052),(1551,170432825614374),(1552,15503966423),(1553,1135026966690889852),(1554,139104327958556),(1557,139103656787996),(1558,13909417045911195402305),(1560,1116979029250982008),(1562,127556637491333),(1563,114861087508177387602452557),(1564,13208337187768711176199),(1566,1144037465621381278),(1567,170437120507942),(1569,13134568226422474448964),(1571,10957928991863664279581),(1572,140752589545631),(1574,130857387729111),(1575,1148550411634622679),(1576,628947897160025245293376422038),(1577,13135104156977221902372),(1579,108312969494662),(1580,9408924972108614082722),(1581,14056927951404959326309),(1584,118203875909655),(1585,170431214952470),(1586,9298167939327006572692),(1587,123708883886237),(1588,72845418376549429549342860),(1589,123709689569415),(1590,262463237855265752723526688774),(1592,11678310551),(1593,13134550210374361710597),(1594,7464832944337904382841233200513102),(1595,981902380337037398),(1596,9408956502805039865976),(1598,1139547058992291960),(1599,11806479219254303899701),(1600,1108005919286091926),(1601,129660762420795607546511374),(1602,1860056471401144342),(1603,463926291654377480),(1604,170431215026229),(1605,139104865599608),(1606,1472735356159115308),(1607,8560325195776425787526),(1608,196819494412367),(1609,4686035992508765560849),(1610,14094540948),(1611,1873554626503786566),(1613,1044962121573073032),(1614,1085494518219407496),(1615,1117025213370474616),(1619,9261373541367982907558),(1620,980559736458885338502645022778),(1621,2941239),(1622,122408425186410819356295234),(1624,544992732737994760),(1625,10957834409676634619940),(1626,1148554810352271575),(1627,8228216242957416915008),(1629,111225787599528250737033264),(1633,1085497267938148548),(1634,279807093712985205292776423456),(1637,37781330218939061262123040),(1638,127008492937366),(1642,797193765671976968),(1644,72544109475047531231707272),(1646,127557309087877),(1648,3800322047248028663830),(1649,3800322039550373519382),(1650,13154820243),(1651,1333122671218917412),(1652,1049456924033458338),(1653,1616862089576857638),(1654,1148557009912176828),(1655,923346788416626824),(1657,1035951067718557792),(1659,1337638915230441525),(1660,13577312604388730732609),(1661,1153054011261837488),(1662,140204444623080),(1663,4686036011203483729982),(1666,1396172513696170031),(1668,140202431144134),(1669,9408947495606859612358),(1672,206716307038309),(1673,1819512527936544812),(1676,9335174033410109513908),(1678,1720444885033271361),(1681,8855464099249048592480),(1682,111225344855152483302244369),(1685,62870636653085369849487496),(1689,1148557009912316094),(1692,1153054010859307168),(1694,77078356174462170967818414),(1695,563012082606809141),(1696,9445881516150522241214),(1697,279807395833728110513388732462),(1699,88512699531280),(1701,114362498449541),(1702,1044962120297414791),(1703,1108018014988288207),(1704,1148545463832297679),(1705,572013784303312944),(1707,15369650324),(1708,711647912471830561),(1709,15503909014),(1711,27918278760),(1716,10957861432924002074662),(1717,716158662347915399),(1721,9445881521099197178046),(1725,1711436586065240093),(1726,1108003719927685270),(1729,87421241950353),(1730,1387164214594281522),(1732,1711437685778194461),(1733,17181909223),(1734,17114800369),(1737,16644571189),(1738,140754200477925),(1741,135254830145734),(1742,1108007568553951367),(1743,999917328669073543),(1744,1441205211434975263),(1746,28412044382406501225152534),(1747,16643530805),(1750,42374213577184149730500987348122329238),(1753,311994743918519647700338982956),(1754,123709487833223),(1757,1396185707835703318),(1761,1035947774888738918),(1771,1860056471401119782),(1772,1697926884815781926),(1773,2941237),(1777,13134550210374361653293),(1778,13208413748962578325511),(1779,127557309087889),(1780,1148522919883980959),(1781,1711436585125814325),(1784,1130538761300140182),(1787,238047623168022),(1789,122060220711071),(1790,4686017987458051325990),(1792,13909417045911195541569),(1794,4686017987458655510593),(1795,4686036006804967137333),(1796,1441214007528112188),(1798,4686036011203080994878),(1799,5192928284126082183797983338430668),(1800,11806479219254303899693),(1802,1697925787183620173),(1803,13134550211474074664996),(1805,1153061707239112815),(1806,107599010140684363212816420),(1807,1008892638194090080),(1808,633902378359595182179548192902),(1809,981897982155915292),(1811,111225344837137533896097839),(1814,1026944420903944222),(1818,1080990369707925609),(1820,1116980128896811128),(1821,1117016416471720056),(1823,9408956494009483894904),(1824,9150598493085333971064),(1826,9408956492908697215096),(1827,12618469214426065682454),(1833,111225344864161882049978405),(1835,13208377720715449483311),(1837,123708883837075),(1838,14093884496541143916583),(1839,13577312604388730724400),(1841,132506520756388),(1842,9408956494009484279928),(1843,1112516666678870180),(1844,1144001726661034110),(1846,111225344864159682556985361),(1847,11806425167262682431505),(1851,9445881522747994783951),(1854,132506654990502),(1857,136349240860792),(1863,124826276857169123925016614),(1865,77380661380295180246335647),(1866,77380144848956864553672879),(1867,79792683055667943508590596),(1870,1044962120431427623),(1875,4685981958111276548149),(1878,8560320698771452379269),(1879,1657391190910001217),(1881,125732122626613409284079654),(1882,1724926490199891999),(1883,127557309087879),(1884,123709689569413),(1885,1153061709319610556),(1890,13208440776058102145094),(1895,1035953269560516713),(1903,67103020796430335752716433),(1905,15504023716),(1906,512564606734553706001419346056),(1908,16980230172),(1910,14905446626656480772125),(1911,1387141674538803220),(1912,77380661434360920729436280),(1916,170432825565231),(1917,123155302629472),(1919,169331569164341),(1922,139654687866944),(1923,15237474531174938746924),(1925,11363649242107862032389),(1927,1400676115739484189),(1929,105565935476894),(1930,463926291117547549),(1932,93096733982840337334050869),(1936,1139533865658466400),(1938,65894242622850078675615876),(1939,77380587633794102684270645),(1942,14906410421716554874909)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2742718 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16c02884d5131d 0x1cdc2618aac80fb 0xb441fd83a70906 0x16c42ab805b0d12) (w 0x113c054405b80fa 0x350c33186430ac2 0x20cc5e28a2910e6 0x183430589ef100e)) (q (w 0x1ea43d587af0b92 0xa140478373170e 0x13ac451407d867a 0x6000896c8133) (w 0x1edc03d849f1dd1 0x13ac2dc801300da 0x1b42d3814d00fa 0x362c378800d00b6))) (q (q (w 0x2a616880570026 0x2a40e9874b1849 0xcf4205806d09f6 0x4c6c586f1001a) (w 0x1a2416880570546 0x6e430940a980b6 0x15c054800102c2 0x102c378800d05a2)) (q (w 0x1a2402d801300da 0x152c61140019b16 0x1d2c45884d709d2 0x156c009806d037a) (w 0x15c0e982a30b72 0x144000805b0286 0xe746598af8801b 0x15442c7849103d6)))) (q (q (q (w 0x35441e086250cfe 0x3d426b84e91846 0x1c742d3814d1162 0x15c0e9800d1362) (w 0x14f46c580010286 0x144009836700da 0xe5a000c5b900b6 0x3372006c7df1cb6)) (q (w 0x31ac2f540139d72 0x3c92028c46308ae 0xc14451405b8022 0x8fc048406d9252) (w 0x29da048c0bd016e 0x16a054c01b002e 0x1304054405b802e 0x13b405440b599da))) (q (q (w 0x139c05440b789b2 0x5f6393816189aa 0x2b420dcc7911455 0x1fca0dec2a3067a) (w 0xccc1ef41e583e6 0x323c0058c008403 0x424889e105a2 0x81e54683a70b7e)) (q (w 0x323a10ac68b1681 0x1a3c0d1423f8752 0x89611283d284db 0x2a9a139c68b0c59) (w 0x1a3c29789cb087a 0x12045f78bc8854f 0xb4629a8ede856f 0x2b9a173c3bf024d))))) (q (q (q (q (w 0x47425543018a06 0xd461df8a348693 0x15821aacb430025 0x18c21b4c5dd1ca6) (w 0x2144422879d13de 0xabc02b438b867a 0xec602289a6855f 0x15a1eac11b1ab5)) (q (w 0xb0c02b43218642 0x3f607e80568587 0x15a073c0e700ad 0xad419340f781ee) (w 0xab61568056864f 0x15a18ac31500ad 0xad40f141e183c2 0xf765b8805683c7))) (q (q (w 0x15a1efcb7700ad 0x3ac02b4317862e 0xc8e191805681d7 0x15a1f1cce900ad) (w 0x1ccc02b43eb91ba 0x113e15a894887f7 0x15a231cba500ad 0xad42fc446d95da)) (q (w 0x134615a8d188987 0x15a121c2b50485 0xad44a243118622 0x152e672805689b3) (w 0x257a2aec2b515bd 0x77402b456b856a 0x15f615a86d083bb 0xf820a1c14300ad)))) (q (q (q (w 0x3bc02b42b5856a 0x3be0e582c280af 0x259a1f0c5a31c19 0x181402745818522) (w 0x27bc20145838aa6 0x100e4268833108a 0x4441a2834b0ef9 0x26004872d0ea2)) (q (w 0x16843028d690419 0x163e1828b308b13 0x1eaa2d8c431111d 0x2ad22dacbcb0e6a) (w 0xc54161445788ae 0x13140a242ad855a 0x115c5a1826c828b 0x9b628f854f1a72))) (q (q (w 0x3a3a18ac9bb1c75 0xbcc39745b989f6 0xf146a5854c8bd7 0x17e62998dfa8a9b) (w 0x189453d8b670ddd 0x1a44254867b0956 0x104c471460b878a 0x27546c446298982)) (q (w 0x3b3c1d08a488c5b 0x237c64d8a8707de 0x12aa318c46f0b2e 0x160a323c3c70236) (w 0x21143bd8a670f82 0x99434a85c70bb6 0x992325c5110a12 0x5a326c9b90bb2)))))) (q (q (q (q (q (w 0x19f61e384b116f2 0x35a344c3bb17c9 0x26144cb85d91c6a 0x35e4cd8999133a) (w 0x19364c8864d1365 0x133c00d81150961 0xda464646d189b6 0x20244198583084e)) (q (w 0x217442f8a6713de 0x1664515820910ae 0xda635086050aa6 0x355c1f48acf1401) (w 0x26d41b4898d074e 0x124c4d189af136e 0x40421189a90902 0xfa4567869a86d3))) (q (q (w 0x12041d38d570b07 0x123e24785828b33 0x160e4c7858b1189 0x17642c5c15d1269) (w 0x1a6e34a82650716 0x26c41a7864b13b9 0x19342c1869b11a2 0x40424983691c6a)) (q (w 0xe744d48599011e 0x180c06b84810922 0x1fd46da80590a92 0x166424784910752) (w 0x12c428e8b3f0206 0x115c50582730202 0x137424089a90152 0x35e36884db099e)))) (q (q (q (w 0x18c42a4834f0d31 0x36d40298059118e 0x123c24883a91006 0x266c4cc899d11e6) (w 0x151423786d109ba 0x2cfc258810101ae 0x16624083bf0a3a 0x120424789f507fd)) (q (w 0x1641e68147077e 0x35c23786d10a3a 0x1afc18583de80b3 0x1a8434a884713a6) (w 0x141f38bfb0b2e 0x308c7118397072a 0x1ad400b821b0022 0x35c237854500b2))) (q (q (w 0x133c26d84df0da2 0x2f92002c48109ba 0x16653382c50cd6 0x35e42888450f3a) (w 0xc2c34a8b69108d 0x9ce5238efe8437 0x1a3c35985290dc9 0xefe002892a86d3)) (q (w 0x123e26d84cf17e9 0x35a2a2c0791869 0x386c5e140d783e6 0x211406b8a670662) (w 0x87418d87d48a93 0x7c408482c88637 0xe8c2f78cc28213 0xa8c17e80d88b07))))) (q (q (q (q (w 0x228c07a820681b3 0x2a4a2ccc8e70322 0x1664000896703e6 0x81c06e85b48bdf) (w 0x3634507896d12e2 0x239c2cc85ef12e6 0x78a2ccc5bf0546 0x124401d8247848e)) (q (w 0x19cc33a8e670ad2 0xbf404c89708077 0xcf41bb409985fe 0x17be0f989c886ef) (w 0x33f4382897312e2 0x24a434e800112ce 0x884494463185a6 0x193616989288c97))) (q (q (w 0xbfc45184e512e1 0x28dc6ca469985fa 0x83401388d48d37 0xd8c392880b0da3) (w 0x7cc34c8eff0f1a 0x44b3810b0b3a 0x25bc235896f12ca 0x25ba34cc96f0c9a)) (q (w 0x33ac07946e185a6 0x1b8e19e82e10cce 0x1e64170881501e5 0xcf4562860505c3) (w 0xbfc547869a8e17 0x11ac15184dd12e2 0x24a4000896703e6 0x25cc3b0896c8d37)))) (q (q (q (w 0x1c1c37d871112e2 0x259c37089290d36 0x1a664b786990002 0x1ea2316c1850c59) (w 0x1b8449484691bae 0x259c0f9869912c6 0x11aa34dc96f0002 0x69c49488a30092)) (q (w 0xd3c34d8883035e 0x1a644b1850312de 0x259419d8f268093 0x1b844948d9516aa) (w 0x1ab451b800112ce 0x25c402489730de2 0x36344b7404992de 0x1c1e17f8a788d37))) (q (q (w 0x259c0f9833b08d6 0x1b84494896f0002 0x2592024c04902fe 0x29442358eff0b32) (w 0x25bc03681210f56 0x654451869912c6 0x24a40cd88830506 0x48602488c1033a)) (q (w 0x28dc4b286f11b29 0xa0c549882712e6 0x259c0f982fd0546 0x258c4b7846b0002) (w 0x654451817f0d32 0x674494819b1106 0x4844b880491182 0x25946ca896e8093))))))) (q (q (q (q (q (q (w 0x44b3880f0243 0x25bc4b986f1146e 0x4822ccc96d050a 0x180c58283311e4e) (w 0x28dc00089670b32 0x25bc4b986f10d5a 0x11fa090c9730d36 0xa8c40d88d50056)) (q (w 0x16ec268869c8057 0x2054382802b12ca 0x25b452888070e4a 0x2b1438587950f32) (w 0x44b381f30242 0xccc472412192de 0x273c5338ab908ff 0xb5c77f85e50f0e))) (q (q (w 0x259c4b2859983e6 0x25c417f896f0002 0x1be428946e18242 0x25c418c8a3712e6) (w 0x144e4b786e10242 0x1dac2ea803d03c9 0x259c0f980490f2a 0x1b864b6896f0002)) (q (w 0x1afc54e860706c9 0x2f2c19c85411bd6 0x274c41987a918fe 0xbfc3ca8799139e) (w 0x299c5ba81f88df3 0xf45ff85d50ed2 0x2acc18980dd0052 0x25a452889d31812)))) (q (q (q (w 0xa8c0f982ff0092 0x25c4289896d0df2 0x259c34c89630242 0xf649e896f0002) (w 0x31c3c08365097d 0x2b9430385df0192 0x2a7432180091a26 0x9402181cd1812)) (q (w 0x79406e853f0a82 0x20bc3708bcb0baa 0xb2401e87ab0ed6 0xa1437c8ab91a0a) (w 0x7cc151851312da 0x44b3893d12d2 0xbfc34c896312de 0x25c201ec12112e2))) (q (q (w 0x18c44b984d10632 0x16744b689650d36 0x259c01e85970b42 0x25bc235896f0002) (w 0x1260c888a2807b 0x31e0f982e11911 0xf64b7803d0c99 0x168c535858112d9)) (q (w 0x228a064c6930b56 0x48606e80f5046e 0x17fa0fcc2af0f11 0xaac08842e18d96) (w 0x35c54882cb009a 0x249c3a781f30b46 0xcf4428879d0ef2 0xbb43a6869486cb))))) (q (q (q (q (w 0x2ef45fe810b14d6 0xb144b381eb18b2 0x12fe34988e71912 0x16bc34a827312c9) (w 0x31dc1768b2f0b2e 0x316430c852d17fa 0xd7438088e7075a 0x9ec63b42739516)) (q (w 0x2402685490a5a 0xae445580c3039a 0x24f44b482ed12a2 0xa8c25f8a8b0e02) (w 0x25940f9879d160e 0x2b9442388070056 0x211453388510ee6 0x9cc4b385a30d2a))) (q (q (w 0x9ee0ce803d0442 0x31dc11b813d1145 0x72c0048e630186 0x82c189806b00d2) (w 0x220c13a8971107e 0x9ec2aa8bfd0b1a 0x2c1c015810312ca 0x2b944038a67097e)) (q (w 0x211c422879d0ee6 0x7cc2d1869510a2 0x24f44b4827312ce 0xa8c1ae803d1516) (w 0x22061c19d0442 0x254415c88ab039a 0x1ac004413d8546 0x25c441f88830626)))) (q (q (q (w 0xe242c682750532 0x4144b2813d05da 0x322458381090056 0x1dcc572880714ce) (w 0x214442388450f3a 0x25a40f985a30d2a 0x9ce1518701127a 0x1af408585d70485)) (q (w 0x211c57289d30572 0x31da121c2ed10a2 0x165c52e8b2f10fe 0x1a7c35982430d2a) (w 0x7046b9838912e2 0x9cc4b38c590c32 0x90e151870111ce 0x1e142eb85b70cb1))) (q (q (w 0x42c40d89fd01c6 0x7b430c829112ca 0xb1c1628967020a 0x2b944038c890212) (w 0x1a5442888470f3a 0xcc41bc835b0192 0x25a411082a30486 0x30c4608701127a)) (q (w 0x42c4fe40e3807a 0xd6c162829103da 0xa8c49e89690662 0x25c434f8d7a8487) (w 0x42412181c11ae6 0x211c3ce8ae513a6 0x1c04151869510a2 0x30c46082210c32)))))) (q (q (q (q (q (w 0x38c0d488a3007a 0x74400441c19252 0xd2c08289fd039a 0x2b946448b070212) (w 0xa8c34a88510f3a 0x7044b381f30442 0x30c460893d12d2 0x24a407181a91146)) (q (w 0x1acc63b40c3807a 0x18841e08d73165e 0x259c4d0835b051e 0x165c2d18a6b0192) (w 0x1a4c49487010186 0x355a061c96d007a 0xeec76240c981ea 0x3b8c3e2842312ce))) (q (q (w 0x1040e58eed02c2 0x1ffc15e8c0912e2 0xc9445180dd0242 0xa8c4b480c91aae) (w 0x32a2071c635151a 0xeec1f487bf0892 0x2c1c27f83b5009a 0x7cc49284270afe)) (q (w 0x4864f78a670c0a 0xfc420983c118ed 0x4844b385b307da 0x3be4071848313c2) (w 0x2b943ce88e712d2 0x20cc4228a6710a2 0x2a341d38695109a 0x4861c38d9281c7)))) (q (q (q (w 0x4845c6835d1b25 0x15bc126803e8383 0x704377403f83be 0x364a0efce210383) (w 0x137438c424393fe 0xa1c5a542738e3e 0x25bc4cc888f136a 0x27f4454427b9346)) (q (w 0x2c1c06981f103e6 0xa3e572879d0546 0x137c4b384b512ed 0x24cc583828f03e6) (w 0x2144423879d13a6 0xa3e240808f0d2a 0x40c09681b31405 0xdc3d0827b051e))) (q (q (w 0x17fc2b781cb0aba 0x19fc01f8483011e 0x38c4b9428f8902 0x97a071c0450dda) (w 0x1da447f8bf90006 0x16e40ff834d068e 0x7cc15184fb018e 0x26644db897f0c0a)) (q (w 0x137407189a312de 0xed42cb815d051e 0x19ec24081df003e 0xf0c50083970cea) (w 0xfa421e843b087e 0x16fc2de85b307ee 0xe9c54689e107e2 0xfc42df8d930d8a))))) (q (q (q (q (w 0x1b1454689e1074e 0x26604c892881c7 0x78418882e10585 0x28041cb803f01c6) (w 0x19fc34183f70786 0x27841f885bd07d2 0x38e1d38a8d0d8a 0x24dc4578c4703c9)) (q (w 0x2f2a0efc999135e 0x26fc11381e5174e 0x1a5442887b30ee6 0x5fc11081cb03be) (w 0x107409681430ade 0x3ec26d84e909ce 0x16f42df85970cfe 0xf4c030848300b6))) (q (q (w 0xfc42d9848101c6 0x1b144f083a707d2 0x299c5e141df951a 0x9ec3028695108a) (w 0xdec29b86eb006e 0x23c0908d93033a 0x486246812d0902 0x22a44cd821b1331)) (q (w 0x369c0e5858b0242 0x864167862f0172 0x136c20e856f03c6 0x16fc2cb84e909ce) (w 0x18414083b50b7a 0x16cc24083d300ba 0x27841d383e907e2 0x16c0ef841f0d8a)))) (q (q (q (w 0x19fc546848301c6 0x38e0c885b48173 0x2162090c41309dd 0x233c0c284fd1442) (w 0x38a0efc30b1c72 0x14409040e38616 0x1b1454684830172 0x2da43ca8c6283c3)) (q (w 0x24dc0d485cf0206 0x7cc3c942278d4e 0x6a42e781030546 0xa1c11382ff126e) (w 0xdfc18d4227935e 0x1bbc6b5827b8e42 0xfc4db83990dca 0x175c2ff824d13f6))) (q (q (w 0x266411381cb0ade 0x10d44d7888f056a 0x25fc21b845b0866 0x81c02d8c9f136a) (w 0xe9c0f080f509d2 0x278433f867b0cea 0x1b1405c80510892 0x7862408a8d0906)) (q (w 0x104c113c4330021 0x7842cb83ed089e 0x1b144f08483074e 0x25ca0f0c0b9151a) (w 0x90c27984f50dde 0x1ae45b28b8d0f06 0x82c321812f049e 0x6a414385cf02c6)))))))) (q (q (q (q (q (q (q (w 0xbfc2c582ed011e 0x1b9401b412f96d2 0x1c844bd8a130c0a 0x90e2c58693125e) (w 0x2224126c10318c5 0x90c0d4812f0b9e 0x2da4419870905fe 0x21343ce877315ca)) (q (w 0x1a4c34a8851108e 0x4be2ae81cb0b2e 0x2efc2bb86b90f3d 0x82c18486430c82) (w 0x21343b98b691066 0xa1c1098851108e 0x25dc4be8979110a 0x7c2cb808f025e))) (q (q (w 0x24144b8412f8396 0x17fc2b7812f0487 0x11e433d8675007e 0x484246844913c2) (w 0x10dc21186c500a2 0x19fc556843508b6 0x116421982b5074e 0x2a34241841300b6)) (q (w 0xfe0f084810172 0x15bc3ae81cb0e11 0x17842ef860909ee 0x190c32085430bae) (w 0x259c46082870312 0x2144572808f096a 0x2134419884f0ffa 0x1a5442389d3181a)))) (q (q (q (w 0x162c17f8b24825f 0x1a5442887b3025e 0x4bc25a8882825f 0x1b9413d86ee825f) (w 0x15bc01b855d03c6 0x190c32085d70c0a 0xa1c109884d1066 0x4bc4bb897d110a)) (q (w 0xfc1cc8d6b0486 0x10d455682b50b2e 0x116421b845b0866 0x104c090805b0846) (w 0x19ec33a83a7091a 0x11244f084810cfe 0x120c36280b900a2 0xfe0f08693151a))) (q (q (w 0xaec46d866b1cad 0x21145728a67165a 0x25e4109830b10a2 0x4be4bb897d114a) (w 0x7443358e571141 0x78616082bb039a 0x1cd2121c2791c4d 0x2adc113424f8616)) (q (w 0x89e33f83ed089e 0x190437b8605006d 0x21344ae88331252 0x220c34a818f050e) (w 0x1aac376896d1146 0xd3c063427b808a 0x282471c8605119e 0x3222140c367070e))))) (q (q (q (q (w 0x1bbc3d48331139e 0x24dc13989c1164a 0x19d44d786b70502 0x2bc432042738cf6) (w 0x26da140c60509f6 0xa1c13982810382 0x266444788af031e 0x9ec01e897f135e)) (q (w 0x19fc2b784810cea 0x70633d84eb091a 0x22bc0c782870501 0x25fc4d78999111e) (w 0x2d1c34a4273807a 0x1aac4b688830c0a 0x2a9c01b8273008a 0x19d42b784eb0382))) (q (q (w 0x20c20e0c4810cfe 0x25b44418695050e 0x7cc2dc427b808a 0x1bbc36b8a08851f) (w 0x1ecc14789b7154e 0xa1c3218839105a 0x25fc4d78999111e 0x7042eb827b007a)) (q (w 0x58421b845b086a 0x165c2df85bd0b66 0xe9c01f86b7044e 0x2784240867b0cea) (w 0x1b1405c80510892 0x2ca201fca8d0906 0x233c0e0c1f3021a 0x1bbc50483311bd2)))) (q (q (q (w 0x9cc0c789b7154e 0x1adc0ee84eb115e 0xa1c4cc897f007a 0x26da0eec9af111e) (w 0x1c840c986e50502 0x11240ee8221126e 0xa1c4cc897f007a 0x2b6a0eec9af111e)) (q (w 0x260c4bd86950c0a 0x88425a897712fa 0x181416642278892 0x192c4b3896d12e6) (w 0x7cc5e64227844e 0x15bc4bd87ad0396 0x1bb43638883043e 0xd9c39080450d56))) (q (q (w 0x1141108720843f 0x1bbc198821f0c96 0x16cc0ee82270dca 0x10cc21a83ed0b2e) (w 0x16c22c843708b6 0xfc07d8413040e 0x12044f080b900a2 0x19d433d867f0906)) (q (w 0xfe54683a70d8a 0x190460c860512e5 0x78414382ed0132 0x9ec4b688830bae) (w 0x11dc4f980450d56 0x2b942248413063a 0x20cc4228a6710a2 0x25c2028c695109a)))))) (q (q (q (q (q (w 0x260204cc8a3049e 0x58404c84b5025e 0x1441f483c30173 0x14634a88470082) (w 0x136c6358beb0151 0x1fd403983a7099e 0x4be01f8325151a 0xd20eec45b17d5)) (q (w 0x2e201ac3e900ba 0x14434a884703ba 0x1cc02080dd011e 0x2e62d98d4c80a3) (w 0xfa40b084c10241 0x46c1e383510956 0x281402841dd80e6 0x2e46ab83dd03ba))) (q (q (w 0x2a343fa812f00e6 0xe9c01f80c9064a 0x26dc3b3862c80a3 0x25fc45789b5119e) (w 0xb720d1cd950346 0x233c127818509fa 0x7864bf88af136a 0x24bc2d0824f192d)) (q (w 0x20c2c5889d1272 0x5dc0d181e105a6 0x154401e80dd0252 0x2ab411c84c1098a) (w 0x18402e81610152 0xf741da83db0866 0x77403980b91aae 0xc9454687f5025e)))) (q (q (q (w 0x112402883a70192 0x78202ec03f0826 0x77c49b81af1026 0x18a44da84c501c6) (w 0x11240b084770152 0x22bc4d7897f0826 0x7f4111836080c3 0xbf460c893682ef)) (q (w 0x20cc121807f05da 0x20043fd85d70ebe 0x268c27e8543198a 0x19203fc18f050e) (w 0x1fc4678e3902ee 0x10e44478273136e 0x108c22d843513e6 0x266445780610802))) (q (q (w 0x165c2df897f135e 0x23c224805d07da 0x2e46ab80dd07ba 0x774028803d00e6) (w 0xc9454687f5025e 0x1761d3803f0192 0x63c16484990a85 0x223c3ca87f908a6)) (q (w 0xd412782a303e6 0x18603980dd033a 0x114c44781af0069 0x38c49b806103c2) (w 0x26644578161136a 0x16fc1e1897f135e 0xf402e83f107d2 0x4bc05c81dd00a2))))) (q (q (q (q (w 0xf7454687f500e6 0x37419280c9074e 0xe5a01ac03f1aae 0x1461f883e700e6) (w 0x2a344ac839b09b1 0xfc19283a707ba 0x7cc58f405d806a 0x22ec49c892f1256)) (q (w 0x15c411280370106 0xec34e86510252 0x3241ee82d31b1a 0x130405c846f1aae) (w 0x104c00b84d5098a 0x2a34192805108b2 0xfb41e3803f0d8a 0xe9c01a85bd00e6))) (q (q (w 0x4a411281e0806f 0xf1c01b803d01ba 0xfb426084c509aa 0x17403980170172) (w 0x11246ab80c907ba 0x14422c846f0826 0x2a3401f83250b7a 0xde01a86c5074e)) (q (w 0x259c04c85a31abd 0x149c452403b896a 0xf1c01d8cf3026e 0x5c05c83ed09aa) (w 0x374064855b00e6 0x116423784131aae 0x2a3419285bd00a2 0xf7401b80350d8a)))) (q (q (q (w 0x13ba01bc3a7007e 0xdc202839b0986 0x16f4028841308de 0xf740648325006a) (w 0xe9c3628a8d007e 0x1214241805a806b 0x1b2474a8316806f 0xfe1be82708077)) (q (w 0x3502028cbf101d9 0x214634405b8dfe 0x140c4a6405d88c6 0x1fe153816080c3) (w 0x20e284851107e9 0x26655c804b13cd 0x13a032c0a700c9 0x13e3e088250c2a))) (q (q (w 0x29e47180011b85 0xcb205cc4d711c5 0x158401385db0e62 0x6bc11440278ac6) (w 0x38e5ee86cc8193 0x273c4f78e5d1571 0x1a4c01e40ed869a 0x2a427683268253)) (q (w 0x1ba410c8223016a 0x469e8bc11a66 0x230205ac6f10d0e 0x58408485490a6a) (w 0xb2406f813d009a 0xa8c60481f31912 0x18d437b893d12d2 0x1e741b380c30b56))))))) (q (q (q (q (q (q (w 0xbb44288ae50ee6 0xd5c355831f1146 0x30c2d5869511ce 0x424460404d86ce) (w 0x90406989fd0682 0x25a401a85fd0216 0x13ac45186f7127a 0x1e741518c19083a)) (q (w 0x13434a885115ca 0xd9c06185ab0c6a 0x1bbc29a8c76809b 0x3444355410b9602) (w 0x4f633483e8826f 0x5de20c841507d1 0x68e44a8ae71165 0x1fd20a3c14711e5))) (q (q (w 0x2f920eeca63082e 0x46c4ac41df9956 0x34ac23641e1822a 0x25d204fc09f08c6) (w 0xd44c64207806a 0x88e01a8990843f 0x2602112c5f10cb9 0x135400b42278a4e)) (q (w 0x208c560422989ce 0x124c39481dc8473 0x12cc638859483bb 0x1a144ef835b0cf2) (w 0x186429783cb075a 0x1992127c7010d1a 0x18641b4824f07fa 0x314a127c8eb0e02)))) (q (q (q (w 0x201c357806303a6 0x175c11089e70f2a 0x18642ad85b70cb2 0x23ac62c87010d1a) (w 0xd6c000897f0662 0x258c1ae88c3021a 0xa444ba4063849e 0x1992031c35b00c6)) (q (w 0x31645978a5d10fe 0x18c37386b311d6 0x16dc38086190d1a 0x260c011820680c7) (w 0x18744bb82b305da 0x187467988eb1096 0x378a127c8eb1096 0x293c33242718cd6))) (q (q (w 0x19fc26389e11a9e 0x1a22139c5b711d6 0x199213dc5531922 0x282a140c5310a56) (w 0x1e6a147c4e709aa 0x13f44f4810d1906 0x131420980108523 0xe140b181ad017e)) (q (w 0x249a05fc0850706 0xace32481ad885e 0xa9215ac66715fe 0x62c44a40298052) (w 0x35640c342a58322 0xb0602288a2830f 0xa3e240828f0951 0x2a2167c0051305))))) (q (q (q (q (w 0x206a16ec5290a5e 0x124415180dd06a6 0x1fa42d483950732 0xc46239862285c3) (w 0x88218bc6c50729 0x16a434a8851019e 0x137c169801d12b2 0x1ffc3eb83170fd2)) (q (w 0xc5e1ca8081000a 0xe543fa8417028d 0x20416988988637 0xc6c18b881d072a) (w 0x1fd42db8146862f 0x201426a84068637 0x51c16989590d2e 0xc6c27381c50fea))) (q (q (w 0xb840a3c0810fde 0x286c11082d312b2 0x1fbc18b839b0fea 0x3043f188be838b) (w 0x29443d582d5137a 0xa8c06e82fd0576 0x13ac40e8587003a 0x1fbc18b87f509ba)) (q (w 0x1fc2170c1c50fda 0x3ba40f98f0f158a 0x136420587e90d0e 0x1ffc02288e3014e) (w 0xc5c1cd87f505c2 0x51c1fc840507fe 0xf740e287ed0fde 0x29e0a38399062e)))) (q (q (q (w 0x4fa0a3c46f08ad 0x14c46cf413f8562 0xa062908280838b 0x128a098c13105d1) (w 0x319c00642b18d1e 0xb86297860a801b 0xa72174c0010dbd 0x172430b429d9352)) (q (w 0xc762e385e68637 0x225a121c5a10485 0x1844104431f8002 0xc9e0a5857c8413) (w 0xf72194c5c90651 0x16740114037806e 0xb362d182cc8047 0x1720dac70d0369))) (q (q (w 0x1b2c01d405d801e 0xe0e880028077 0x2aea004c08f0011 0x28ec053432d8546) (w 0xd4615483648683 0x91e2b482470ad9 0xd4496435388d6 0xd6e3468d0a86af)) (q (w 0x1a446a781191879 0x200c6108c4f097a 0x21144038a67155e 0x1fa434a8851108e) (w 0xe6c3fa8035000a 0x1fa21b0c7ff0902 0xd841b2c5a9006a 0x137c10d801c86c3)))))) (q (q (q (q (q (w 0x1fa40e98365014e 0x761b08a45006a 0x2041fc83ff006d 0x7618b801d0442) (w 0xde1a0851f0fe1 0x91c17f85990fd1 0xe6c18b80a708d6 0xb4c3f680011006)) (q (w 0x1fd42e0801d12b2 0x23200ec01d12b2 0x5bc6f481710642 0x106c494408181fa) (w 0x2362c582d31272 0x29e00082d3125d 0x10041fb890114fd 0x32245178da081fb))) (q (q (w 0x14020b7c33b050a 0x2c11f41718896 0xc5e074801c847f 0x10dc0ab8cdd0039) (w 0x31342d985570b22 0x356a0abc3c50d22 0xc864be85ab11de 0xeac4ba85a911dd)) (q (w 0x1e422c83ed0a72 0x1a440b286cf093a 0xd0619085b7078a 0x2ccc25e827317d9) (w 0xf1439483210682 0x25da139c8eb0d22 0xd3c27882730342 0x1f14020827a8643)))) (q (q (q (w 0x152c3be8a67003a 0xd1c1a686c1108a 0x38343508695044e 0x258c4bc868f1306) (w 0x721a0c5531302 0xd045a288b500a6 0x104c27483e9114a 0x124426080dd0cca)) (q (w 0xd44ba89630902 0x135c332434189e2 0x404332436189d2 0x44c00e436589ae) (w 0xbfc0f44369822e 0x167c42341e98b52 0x16a4031869512fa 0x84a1bdc1e91256))) (q (q (w 0xdfe2d4859f108e 0x2b944038a670055 0x214442388450ee6 0xdec4bb85a90d2a) (w 0x1bb44c0803512ea 0xe1e27483650707 0xb2c16d82551b65 0x164c551849b092a)) (q (w 0x1e742a981f317ca 0x9564228a6710a2 0x230c089813907f5 0x3adc33f8b03003a) (w 0x16dc1ad80ff03d6 0x25dc1e0868d11f2 0x1a54428879d04aa 0x25d436789790b52))))) (q (q (q (q (w 0xd942118963006a 0x116431a80f509d2 0xe1c110892b06c2 0xb0c34183dc81ff) (w 0x2eec01781cb073a 0x211c20782ed0bb2 0x3fc4be8d230d2a 0xd943768981070e)) (q (w 0xd407a897509d2 0x8640f1856e81ff 0xd862e181fd0746 0x119c0f182190155) (w 0x5dc1d183e90ade 0x7cc28d86948157 0xf1408189770b46 0xd966848627076a))) (q (q (w 0x31fa1c3c33b1485 0xe5619d8b19145e 0x34fc1cbcd8d12f9 0xe6e6f88dac8733) (w 0x3fc1d3c46b12fd 0xb4c69f892a87a7 0x3fc4bf83d3072e 0xb2424d8be4872f)) (q (w 0xf4e0f989cf14ce 0x5ca1cbc397040d 0x3fc4bf839709d6 0x1e0414f832c81ff) (w 0x1b0c35185df0f9a 0xa196c2ff0d7e 0x2aa458143978666 0x24aa1edc1f30676)))) (q (q (q (w 0xb4c507869d0042 0x1bd41538a9a8043 0x120418582fd1302 0x5f637a817c854f) (w 0x31941d98b330c4d 0x260449f89750b0e 0x24ac031897d02fa 0xfcc77d88a5054e)) (q (w 0xc9c4c040638902 0x1f8c46188a500c6 0x16a408083651e42 0xd44ba800112fe) (w 0x1bb41bd898082fb 0x25d4000897f02fa 0x19c429417d806a 0x25d41f383ef073a))) (q (q (w 0xf4c3c343b392ee 0x16742a982a31dfe 0x86343802087a7 0x3fc010838312fd) (w 0x107466a86608707 0xecc1f883b500ce 0x25f4495870108ca 0xe844c0837f03d2)) (q (w 0x4041b2866509ce 0x25dc010897f0706 0xd44ba81d302fa 0x299c13d402181fe) (w 0x3bfc78781090f0e 0x12dc3f287b50546 0x81c4bb84930b2e 0x3fc45282a70042))))))))) (q (q (q (q (q (q (q (q (w 0x18a0bec7e31186 0x22944c0817d064e 0x230c010859701fe 0x40454d40218fc6) (w 0x25da010c02100c7 0xc2c4ba837b07a6 0x258c3768981006a 0x8607f88a50042)) (q (w 0x23fc682839703c9 0x273c392817d858a 0x7cc15187870f1a 0xd41cc8974854f) (w 0x844bf82d31256 0xcc45548c88864f 0x258c2f988c3016a 0x25dc17e897d050a))) (q (q (w 0x1fa05ac92b0002 0x363405a807f8902 0xb4c19381730de2 0x3fc452802112fe) (w 0x31941f18d088043 0x324412a40b58902 0x299c4be85b712ee 0x1a544238845081e)) (q (w 0x260401a830512ea 0x1b3c4bc89630dda 0x3fc235897f114a 0x165c01082211256) (w 0x23ac03180b484ab 0x3fc01080fb04aa 0x19941e28d0880c7 0x319205ac4811766)))) (q (q (q (w 0x338a12ac48106ca 0x35f44be8103050a 0x25dc12a8a9b0722 0x32544618183016a) (w 0x229434784810fc6 0x25fc110892b01f6 0x2f9c4bb40b588d6 0x16a434a884514ce)) (q (w 0xc7a12ac46b12fe 0x1acc260836f0662 0x127c32d866504ea 0x30142eb82550c32) (w 0xfbc1ce83a1076a 0x221403d847307e2 0x1ecc2078a2512fa 0x16a434a8851108e))) (q (q (w 0x260401a830512ea 0x25fc03180b50dda 0x84110892b08d6 0x2f92010c0ff114a) (w 0x2b94533886316ea 0x30fc60a40638f0e 0x2f0c5f286030cd6 0x2d60f989cf14ce)) (q (w 0x2d1207fc67b0649 0xd02029c3c700a6 0x109c3a442558742 0x20cc30281f7045e) (w 0x12f408c88c283ef 0x27bc0fb897704e6 0x2114426879d100e 0xa8c34a8851108e))))) (q (q (q (q (w 0xd425b89750fce 0x124c11089790902 0x25fc4be85ab1306 0x7de010892b05a6) (w 0xb9c14084e704a9 0xc8451689771186 0x844c180351ab6 0xb4c4bf82210926)) (q (w 0xf1c255800b1256 0x3204334400b8236 0x230c00e8cdd0232 0x1ca41e286910b6e) (w 0x884010898304e6 0x7dc49582d312fe 0x2834068422f8016 0xd3c0d040d19186))) (q (q (w 0xb4c4bf80211306 0x13c411789771256 0x6862a28b330956 0x19c4ba839d1585) (w 0x1194527858307ce 0x19cc0d088c30502 0x2ccc40e84ab0a2a 0x24ac11081f70a8a)) (q (w 0x68611789770016 0x28643cc88ab08bd 0x3bec068834f1912 0x74c67b820d00ce) (w 0x165c2de81f312ea 0x8840fb80211306 0x8bc4bb800b1256 0x77e0ef8c8884ab)))) (q (q (q (w 0x81c110859b0aa6 0x25dc49582d312fe 0x9540d083b5045e 0x24ac123822084e7) (w 0x1e412a81a107b2 0x59e0b381e2848f 0x19cc6408a0b1cc6 0x8844758079048e)) (q (w 0x9540d0822f03ee 0x9cc1a788c30232 0x68649580211306 0x17b42bc824f0cb1) (w 0x22941138abd0262 0x68406880dd1c3e 0x2c0fb822111d6 0x9cc1a785a304aa))) (q (q (w 0x8bc4bb80211306 0x68649582d312fe 0x3bec106806701a1 0x6844ba81d319ee) (w 0x9cc1a785a303e6 0x260c005822f12ee 0xb4c4bf82210042 0x39f4332400b9256)) (q (w 0x13a4391897709ae 0x83418581eb114a 0x21143b98b0f14ce 0x25f434a8851108e) (w 0x19c1bf85a903a6 0x1bb44c0822112f2 0x25fc005803512ea 0x2f22068c92b05a6)))))) (q (q (q (q (q (w 0x25f445289771cfa 0xdfc067802b03d6 0x44c08b8b07003a 0x25d44bc812d0206) (w 0xb4c4bf8221006a 0x44e57287730f3a 0x37407a82271149 0x21144038a670226)) (q (w 0x34434a8851108e 0x258c4a38a0d1186 0x260c00586ed1302 0x884169897f0042) (w 0xd44ba85a91256 0x2e49582d312fe 0x69c1a185ad1109 0x844c188a513b2))) (q (q (w 0x16f454040d18016 0x1ca40ab41138746 0x68601a86ae82af 0xcf41c58e9d0595) (w 0x19920f1c8510f3a 0x12f42558487086a 0x293c1f781e30206 0xf1400580211306)) (q (w 0x4b46c980f683c7 0x36ec138832a81ef 0xdcc0bf80f70206 0x16dc4be82851c12) (w 0x1a4c1b3897903c6 0x21443ce87b3067a 0x68434a8847100e 0x260c005803512ea)))) (q (q (q (w 0x376207bc01f0042 0x78e0f981c309e2 0x1a5419e80f712ee 0x844c1800b0342) (w 0x79c10e814481ef 0xbb4442819b0586 0x3444aa814b02da 0x39c157812d02fe)) (q (w 0x2ccc42887b307d6 0x68434a833d01ee 0x844c1800b006a 0x7ac1e7853881cf) (w 0xfcc1e88a910cfe 0x9ec4bb82b50d22 0x1f1414288850336 0xdcc0b6823d05e2))) (q (q (w 0x3444aa8f2d04ee 0x124c19e897902fe 0x299c428879d0f66 0x68434a884513de) (w 0x260c005803512ea 0x10407b8b330042 0x10407d812c8083 0x3dc59980e7103a)) (q (w 0x2c34983671b26 0x178c570855e8083 0x19ac15482591732 0x274c6dd82cb0392) (w 0x12643d9879d100e 0x383467f8851108e 0x16a4350833d0d2a 0x258c376898101a3))))) (q (q (q (q (w 0x250401a89750082 0x2c010898312f2 0xd41bb89748083 0x2c010898312fa) (w 0x1044bf800112ee 0xcf4793897481cf 0x1a7423580350ce2 0x260c07385c10e0a)) (q (w 0x44bb800b0042 0x39e020897f1302 0x7cc4e48041074d 0x44bb800b01ce) (w 0x844c1804112fe 0xce01982e48083 0x2d141ec8efb0b0d 0x1a2c029881d023a))) (q (q (w 0x3142073c0410066 0x12042c380d5019a 0xf645a240cd8d16 0x39c0668b330d16) (w 0x1a2c0198053103a 0xce020802111d6 0x1ca4428824512ed 0x221440e86950506)) (q (w 0x1ec03c89750b52 0x104033800b006a 0x102019c03312fe 0x11aa019c03300e6) (w 0xa0c01089831aa6 0x2c020807b110a 0x1144bf800112ee 0x14e103803312c6)))) (q (q (q (w 0x125c24d8c850ed1 0x7cc2ce8c87041e 0xa0c03d8884819b 0x25fc0008977019a) (w 0x81c029898101a2 0x844c189791282 0x258c02080670016 0x29400e400b8066)) (q (w 0x5e40bd81390276 0x56412c8ac08067 0xbdc777404184f2 0x2f646898b6a80a7) (w 0x1a414540a584fa 0x37c59d8ac1041a 0x34c18382f513fa 0x1dcc77f81d31036))) (q (q (w 0x3361518ae51e16 0x21444228a670e45 0xd2c3b9823881a3 0x2f940ef8819068a) (w 0x12bc61183b50812 0x7cc2a9868f0c4e 0x3c3c45840d585ae 0x40c5378b07056e)) (q (w 0x40424081f301aa 0xa6a06ac7e311a2 0x5c00e40e784ce 0x133c008c0110036) (w 0x5400e401789b6 0x3222007c019001e 0x266c4688015869e 0x149400840199372))))))) (q (q (q (q (q (q (w 0x138c008401b899e 0x3de0d98b5d09a6 0x5a080c4cf028d 0x4042a7411d8a46) (w 0x148c28c80108203 0x42080c4db0202 0x5b64dd8657083a 0x2b5400d84410a75)) (q (w 0x68626d854f0cae 0x39b20efc08b0021 0xb4400841f78512 0x24a20cdc19b11d2) (w 0xed405a404d809a 0x1a3c25684ab0cf6 0x1a3c08c839a816b 0x65e0cb853306ba))) (q (q (w 0x81e38181b304d9 0x38240bf83311b59 0x1dc05f42279796 0x34241d280a880ef) (w 0xf14170854d053a 0x2fe2168a9c8153 0x2b9415180d313f9 0x28ca069c69510a2)) (q (w 0x41400481d11156 0x1dcc6448c6303e6 0x1e74151810915ca 0x109405f83bc845f) (w 0x8e661b8454817f 0x2fc2528e150a0d 0x7c42f5877d0f8e 0x199c33681ed03e6)))) (q (q (q (w 0x1e7408689431606 0x20cc42287d910a2 0x76a05fc2f3109a 0x10c00441db8402) (w 0x10e15183128013 0xb12100c2f71821 0x88449642459076 0x93e17f8a4c848f)) (q (w 0x77a052c0a511ed 0xa3a02ec05d00ea 0x26a434784e705ba 0x77e26a801080eb) (w 0x12b408a83250039 0x95634784811b3a 0x23444588881147d 0x3e400e42599272))) (q (q (w 0x22e0d3808a84cf 0x1204136c0fb1929 0x14a4274801084e3 0x72139c2550a5e) (w 0x16a412c427b94a6 0x13a42738035131e 0x14bc29480110a66 0x25ec421425984aa)) (q (w 0x1a4c2e181210caa 0xe8412c86b70a3e 0x14a400884e9006a 0x1532140c2550a5e) (w 0x24d2144c3a10826 0x9641408357127e 0x14bc29480110512 0xbfc593428184aa))))) (q (q (q (q (w 0x211c18e811e851f 0x1a5419f833504fa 0x7a446289551086 0x18d401a84090a66) (w 0x44274828f0502 0x96412a852f0a52 0x7a61e285c4823f 0xd5c44e81d30435)) (q (w 0x14a400884e9023e 0x47e12c82550a5e 0x2dfc3dc846503d1 0x441d08035023e) (w 0x47e12a852f0a52 0xa244cd80d10d29 0x139c01a898f134e 0x95429785290022))) (q (q (w 0xff406a899a81a3 0xd44c780d10c6a 0x14a4008811f09ce 0x34600782550a5e) (w 0x1ff432a84c9110d 0x229c34a884f0242 0xe8428f84f1127e 0x4414485c309d2)) (q (w 0xd412a852f0a52 0xdfc45340d58d26 0xd427480d50616 0x14a400884e702ba) (w 0x8ba06ac2550a5e 0x23144c281218086 0x21445728b0f1816 0x7a634a884713a6)))) (q (q (q (w 0xbdc45388e51151 0x299c0f483090616 0x13a41fe8695108a 0x124c06880d5006a) (w 0x4408f84e70a66 0x3c12a852f0a52 0xd41fe87b881a3 0x4406885ab02ba)) (q (w 0x47c12a852f0a52 0x61445d40d1801e 0xc5a06ac2a5113a 0x129c056812d010e) (w 0x1ec23383e9078e 0x14cc1d084e9120e 0x95429785290022 0x120413680d102fe))) (q (q (w 0x95429785290022 0x8612a851f0042 0xaf2043c4610021 0xca068c2bb046a) (w 0x3c04280891bd2 0x22612989268067 0x332a08fc2fd0379 0xa8c1c3833b0422)) (q (w 0x2a0a0dec18b05fe 0x98c0fe41e9834e 0x86e01a898e8423 0xdc211ac00512e9) (w 0x7cc1ca415f82be 0x9561a1815e84a7 0x28e212cc93f1319 0x15c42b685d70aa2)))))) (q (q (q (q (q (w 0x33741f883b50062 0xed453a40318756 0x190410a8551105a 0xc42248147000e) (w 0x18f2003c5bf0756 0x132c47140318a06 0x3de38b80f6842b 0x9b627484d70021)) (q (w 0xa0617b83090ef1 0x150a144c3911915 0x3204008428f889a 0x74c2ec81b88537) (w 0x8ae007822a8373 0xffa146c00f0519 0x3c1fe429d801e 0xa560078294854b))) (q (q (w 0x282a154c00f18b1 0x3c23142b5801e 0x56e007815a856f 0x278215dc00f1bd1) (w 0x3c1c642dd801e 0x80e007820285cb 0xd6214bc00f052d 0x3c0da42f1801e)) (q (w 0xee007803a836b 0x27a189c00f1481 0x3c749409f801e 0x3e0078080862f) (w 0x2064c68bd50371 0x206a0dcc3c506a9 0xa8c2f4831d9bb6 0x318c555825e8643)))) (q (q (q (w 0x3840f98f0f19ee 0x26640e9832101be 0x2f544db81e1097a 0xd403a8325131a) (w 0x97e45789af0902 0x13c42818dfb119d 0xc9e151881a8643 0x26bc457835f043d)) (q (w 0x3f212fc25f136a 0x1f0c3bc40fd8a5e 0xd3c17388ce8657 0x26347878c891916) (w 0x26644db88af006a 0xc2c011821e866b 0x26644578335136a 0x20444724335936e))) (q (q (w 0x32240848181068a 0x167418585e30bca 0x233c4da82d71e1e 0xd43f18289131a) (w 0xcd4151825f115e 0x1e40b341819332 0x44e2de81131cc6 0x12f464f82dd1939)) (q (w 0x1ca434881191902 0x1204192895882cf 0x6060c0872907aa 0x342433f8c9f1359) (w 0x60212fc35b11f2 0x6f4467433589d6 0x52c27587e3136a 0x13a402841bd8302))))) (q (q (q (q (w 0x26dc0c08031119e 0xb9c63e4031935e 0xcfe27589b480a3 0x602018c03112fd) (w 0xd8450a4341867e 0x5dc257867f0156 0x4ac189864719b2 0x65c34780e51862)) (q (w 0x238c0c081a90332 0x266401880fd0c4e 0x1dc42788a208157 0x19c244820f13d6) (w 0x114c055812d0b9e 0x16840578189050e 0x65c46781a9135e 0x25fc018818103e6))) (q (q (w 0xa5c67740ab9332 0xe8c055888f00f6 0x60407e862711c6 0x2d92055c9990062) (w 0x5c4121854309ee 0x62414384531a4a 0xac45e840af8b42 0x21403b8715015a)) (q (w 0x1ff410080af111e 0x1e643cd89d31066 0x30c403c83ab0f2a 0x40c08d81e118c6) (w 0x255c534898d0156 0x65c46781a9135e 0x25fc0c089370682 0xc40de89990062)))) (q (q (q (w 0x602018c97f1332 0x16742e640ab81ea 0x2fc42c1898d03a6 0x4e45e9826f0d02) (w 0x1aec096895900ce 0xb9c0cc80ab1b06 0xd0456588cf0232 0x6a4018897f136e)) (q (w 0x60449b81f30546 0x369c0c082731332 0x7cc19d87068063 0xc600280308157) (w 0x238a056c503075d 0x13a408184d71afa 0xd3c438879d058e 0x26d2057c48113a2))) (q (q (w 0x55c06e8081016e 0xb9c2fc85cf136e 0xc41e287290232 0x2060c081a9135e) (w 0x1e7440388710fed 0x26da05bc2c70f2a 0x25fc0188691015e 0x20446781810546)) (q (w 0x238a040c335136a 0xb84057cd0909d2 0xc41e281810102 0x3f60c5807c8103) (w 0x34fc4da8051119e 0x55c190898d17aa 0xc41e28181136e 0x25fc0408937135e)))))))) (q (q (q (q (q (w 0xb841e280ae80a3 0x1460c0803100a2 0x2c740e98b3d1c39 0x55c350898d17aa) (w 0x137410389b5136e 0x51c2a6839d135e 0x20601880511686 0x6ac18a84e50e31)) (q (w 0x20604080510302 0x51c040851f0151 0x14601880511686 0x39f43ce88bd0a71) (w 0x2b2c4e881eb10e2 0xcfc1a783c50d22 0x233c0c089b70546 0x25fc018805102ce))) (q (q (w 0x16dc1e2825e8103 0x21e400989588153 0x16dc05480811686 0xc439483c500a2) (w 0xc60e2829c8027 0xb52028c34f0159 0x62c055408185fa 0x2b618e85928157)) (q (w 0x2b2004c0090419 0x11c455f40ad8546 0x16841d5800712f6 0x144be40078b7e) (w 0xfc4233897a815f 0x16243b980670416 0x15c42bd81cb1032 0x168455b85f70aa2)))) (q (q (q (w 0xd4a095c3a30c0a 0x1c740038a230cfe 0x23b400883a30256 0x31c1a788bb05ce) (w 0x1a2c6ca85bf03e6 0xb4c49d86050b42 0x22ea003c0a70b16 0x25ec1a780dd14da)) (q (w 0x168440780c7015a 0x1c496858b0c0a 0x1e16980a71276 0xb4c503807f1271) (w 0x1c01a892d14d2 0x1e169858b014e 0x30aa03fc50301f9 0x1419e89770e96))) (q (q (w 0x266c0e9899d0546 0x44cb80071a7e 0x3c1a056c001130a 0x2a64063c76905de) (w 0x7cc4c885dd15f2 0x3f61518be10e8e 0xd40038001015a 0x30944d840ad8026)) (q (w 0xa8c19e83190e96 0x262c057800703a6 0xd400980ad1366 0x34fc03a899a815b) (w 0x2be0008997130a 0x89c57c82ff15e5 0xba405a87a90ed2 0xb9c4f685330cf6))))) (q (q (q (q (w 0x1b3c34580010232 0x2d605781f30b42 0xb5c54c878b11a1 0x5bc05a88c51a7e) (w 0x1c05782a303e6 0x2a643c58172816b 0x7cc1518d3f05ae 0x1c05a80af046a)) (q (w 0x204435288e4816b 0x2c3c12785e50257 0xb5c03a89b105fe 0x262c0e980070546) (w 0xd405680af016a 0x24b2003c013000e 0x1c9440a85bb0056 0x1e645eb8a51100e))) (q (q (w 0x2b2c16289390f2a 0x24bc15181f3069e 0xc644cd40758002 0x205c6568a20815b) (w 0x23943be80b10166 0x33dc17b828b041a 0x74c2ce80231aa6 0x442048113125a)) (q (w 0x143445d82e711da 0xa8c03a81f30fd6 0x24c4000892f011e 0x234169893b0d42) (w 0x29ba03ac4930c6a 0x379c1f882970756 0x2244458807b08e6 0xac2348081131e)))) (w 0x201c39288150f52 0x1e543cc89cf14a2 0x266c4dc81f3158a 0x11b)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2040039),(1,767554864101150264854581649426),(2,1843415),(3,131955824721973),(4,402911936814918834384687463706033595236356),(5,1835104),(6,1013423179211972742),(7,77076068372827429485453364),(8,14631420108),(9,136353871233077),(10,1396185710385864735),(11,1843406),(12,93701123101156766030725173),(13,123710025072799),(14,9798992004),(16,17114521721),(17,572013784303370293),(19,59152937982236026147140782602445725702),(20,166648580919173126),(21,108211996324561212201017397),(22,515044718053547161499015979150),(23,15385147569556574478404),(24,968387730009636996),(25,631416521322206814367288270989),(26,229),(27,557140423225622190197937479784),(29,76473450466218299956371508),(30,14362280022),(31,76775681939149551442600127),(32,911213334036886347251347529775),(33,169333179719725),(34,16979533911),(36,7895909078421643730977),(38,77078356016770753403289653),(39,65139433208093728730550049936216014894),(40,4685909887868693897238),(41,1387177408666705940),(42,1387177409069359124),(43,103365100068916),(44,124833028324967153003905062),(45,1148550411231813822),(46,42374030966153729269544127122904227892),(47,4686035973816061296669),(48,1720444883153936415),(49,11400650844687441641532),(50,62569216823395208158838919),(54,7896071240446439505981),(56,562985691508899862),(58,76775977109563374156906549),(59,77680605074114638337155205),(62,314470925970268387325136871456),(63,38387564205355027749412895),(64,11806488217657465544733),(65,123315119551120690450546719),(67,1085487370991141009),(68,33854018585804027250221100),(69,8892253978219175354504),(70,42208100630148424305204265867245264949),(71,67),(72,515044717463179285298995593348),(74,389300641935207681905832873525591345864708),(76,170428463489031),(78,4422080338314117699579800034803847),(79,5172611198900157805622016743637044),(82,1000352277245615175449973145632),(83,16710942784),(84,9408956502806114263160),(85,4612149942519683522591),(86,9298194910889743228981),(91,172882219850897892456000448168290838372374),(92,1117005970977038456),(93,122113314206249757129834525),(95,513166580796384102149531629239238985613343),(96,139654150996065),(97,1148535560240545856),(98,1035946121728147556),(99,89766542590564700975964204),(100,936854837177491598),(101,1932092070642745363),(102,8782560688990344816205592470659101),(103,130870131151457127009525789),(104,51177793118972747380072065183894437908),(105,299613529878501848245185257478),(106,864778000343506977),(107,1697914241036107838),(108,2398355981898344538134),(113,77380587633869427754631340),(115,864788446778097807),(117,968361341596360756),(118,1860056473280094255),(119,846774596413063205),(120,9445881516150522241184),(121,13208422760010325221414),(123,1085491219684401309),(125,1220660),(126,76775276074685703347773493),(127,2056325),(128,140754602959008),(132,170427658002439),(133,5172633493308538168605261826351190),(135,1072088114281993257530836820006),(137,9372031483413855313973),(142,17114603743),(143,4685765757837211050004),(144,8783045967228216128950277669036063),(147,118211393142943),(148,16711860310),(149,125732897479939247351177260),(151,16108003553),(152,1139543212245393596),(153,1032478867289171909012273487901),(154,2150128559605231334346751075393563),(155,13873091080593507033189),(158,8892312537111576248453),(159,1139516821147476115),(161,16912449588),(162,102265185861787),(163,15101280465),(166,4169419077551399542813),(168,423328047859794258857536158406868568612886),(170,4686017987458655371329),(171,1144046262251462871),(172,13577366650333441073200),(173,1148557009375518913),(174,16107708528),(175,38387896201692564689485856),(176,16980508878),(181,544992736429514822),(182,9445800442560465469600),(185,138555176222816),(190,51513588709714660182604869862009749542),(195,1008893187613794337),(198,14094708658023879139350),(204,87971467542661),(205,77076548127786034296701073),(208,42540448221151261597989143113425879200),(209,628921298282795124979390988316),(210,9445881516150992003248),(214,33854018585813373099032620),(218,76473782548159416604680385),(220,1044962122244219013),(221,4605525854735342250266087212942664713304686596),(223,210023767433310),(224,31133049881313590571696159),(225,113949449821391273751011393),(226,118211392823431),(227,14905469169393964777511),(228,114859759342613973703311405),(237,262473513872351468957003456516),(238,1040449720550473860),(239,16980230348),(241,113949191170654174865530942),(242,1333127619021381668),(243,125355869642884),(244,86321730322577),(250,1157564208629350464),(251,111225344864159682557124625),(252,5866771763054439981108),(253,11678310534),(254,15436464295),(255,93998668456996079970009126),(257,132503634845841),(258,1711437685778292765),(260,4686022491058282995759),(264,15436488871),(265,25233924209),(266,9150589476540230361208),(267,307041168638452088749129302044),(269,16912449636),(271,16643981412),(272,1581108),(273,17046683748),(274,77380144857962414540718253),(276,16980230279),(277,12483674284),(279,1072088114392745791111534313503),(283,1387177408263856148),(284,63145551169535893126617946154640982032),(285,4686035998007800373265),(286,1441187617906622493),(287,1044961571749560453),(290,14020921680630469083174),(291,125351036977204),(292,945896811412547764048678862926),(293,633897844408075202315341512864),(294,170434436587573),(295,4612235493319612186660),(296,136904566931604),(297,4612194981814492110879),(298,38387896201692564555038751),(299,1080932088410931287),(300,74961813094420552090091573),(301,227053312294950),(304,7637807818416556556438),(306,544994935452770372),(307,10000416902),(308,1148544912465322129),(310,1687709),(312,14430085172),(313,17114521757),(315,1441221704109383712),(317,1108003719927185540),(320,14610384314609596538926),(324,9408979024653212901496),(325,277330607695589446404865884176),(326,106115355779217),(327,12986944728737727643665),(328,29319661138375899051450382),(330,132504104681649),(333,9076766471448373223574),(335,1787976885251268612),(338,1148550411634450625),(339,93393689006828953293824053),(340,1148550411634352305),(342,842263300809064500),(343,12013690932),(345,63473212966840619965446293860947181612),(346,119861197504711),(347,77077913128300693647663156),(349,140200551743647),(351,13208413748962578186278),(352,1139528363938881564),(353,846774597487591476),(358,572023680512352321),(359,139652406165600),(360,77076658808251026444042385),(363,59380540940341),(364,1117018058625130583),(365,1860040527677186086),(366,14161166473),(367,1139528366354800704),(370,76473450290568017609179296),(371,14430101663),(373,114362498031749),(376,5192925804921125558695575422492831),(381,11363649248705133297709),(384,4686036011203081019423),(391,14020088513049668362285),(392,132504440307857),(395,9445881516149313994911),(396,69827377504309),(397,38085258954455229361668140),(399,631425591586592153365460287678),(401,1148557009375043636),(402,1720453),(403,169331569106964),(404,33551454981413505637761068),(405,1553800149451784236),(406,4237311747681774457428585265339751652412194820),(407,3210012724991264808980),(411,11806488233050628382752),(420,999917328065093779),(424,34438048591644783738028951815928719345884145745950),(427,12885721152),(431,563012082606710813),(433,1391668916484743172),(436,10671546500),(438,15385147566807795408949),(443,572019281996062785),(447,563016481458921525),(448,1761413),(455,5192925804921273141655915116216513),(457,13208413748962577801223),(463,178125984538633),(470,9408924972110560370878),(472,68177841971287),(475,128452980529036716476596272),(476,1724935838800560198),(477,1468220762757849094),(479,118210385674304),(486,122060220784775),(489,463926292795326517),(490,15503908999),(493,4169428079253096202271),(494,14094467124),(495,14430011444),(496,4686036011203013886014),(501,118207835955252),(505,127008023134343),(513,113945944534685604750417968),(519,15385147569556574478396),(520,5111763979158803083382923770511527),(525,139104932995287),(528,138554371768461),(530,1468229559052197894),(532,131951395651716),(533,5111763979158803096904718037409996),(536,11806479219254303629329),(546,107599010140684363212816437),(564,1441221706257014801),(565,2039860),(574,549493036447744019),(575,108202661339687796024451116),(581,1108009767845380243),(583,123708884123712),(590,1085494518219407493),(597,122060220711062),(600,123709488226454),(606,127008023134358),(612,12987016787982039621649),(614,515044718053547153251739172996),(624,563005483120959520),(647,1860056470931382303),(650,135254360244371),(651,7637744768021773295752),(678,1080990918592037060),(684,15436906723),(690,1080981566434181217),(691,75864707375802546601459760),(693,47152719159955101084721184),(706,8892267498363100954760),(707,14430011540),(709,16107044928),(711,4612194984563271008285),(713,196819964190821),(719,15385147569556574478389),(728,792356583856684792104324964381),(730,37783101119884784753180692),(741,66527634972710),(743,8855157817642694377618),(744,1711436585125773371),(745,8486529200182671515712),(756,1612358493171146853),(757,15089999660526313381934),(759,572025879065534517),(761,3210026231941520678941),(762,1071984270166843558),(765,4612172442924493283345),(768,1135037413527748780),(777,131955824975984),(778,13503584177088541343790),(789,8855464081656862548032),(793,126035202730826948493983789),(796,14093884498192760496175),(799,77078319244940828349309135),(802,140203907621023),(805,117653516058676),(810,127557309071505),(823,1819512526996881452),(830,1013428127349784711),(853,1139537163924217958),(858,136354543026296),(861,118208238616711),(872,7221270710839123410200206422343685),(881,4685968447862754254886),(894,1139536064412590180),(899,4611978786491584528416),(900,1387177408666705956),(914,3481897),(916,15503909011),(918,1823994134176776196),(924,68915855970388436356341788),(926,11843318661460032880688),(927,14093884498192089227295),(928,262474421489161483201370275844),(930,3350793),(931,9371981942711529603125),(932,1769972931565568044),(933,29318849481636657039179805),(937,139647976980532),(938,3350807),(939,4464580493529634553873),(942,262470492037476332793191841836),(945,3514655),(947,1144031963700273247),(950,3449129),(951,486445391383232548),(953,3547433),(954,1711436585461194781),(955,572025880273887333),(958,1819512527466643500),(959,1842030525603495980),(960,14942340130748496445506),(965,1148557009911390269),(971,3137847),(974,3547447),(977,10537312308),(978,4612235510912603635741),(979,1657456619904917569),(985,3547457),(988,126459139006569),(994,3318087),(996,124833028351989302738337814),(997,3318097),(999,3318105),(1004,3383639),(1008,3514711),(1009,17114521759),(1018,131951194325124),(1022,3514721),(1027,3416421),(1029,3481957),(1034,3481959),(1037,1387164214124494868),(1039,4686035998007800373308),(1040,170430141284371),(1043,30528955906382802507399197),(1044,13577366650333441073217),(1049,3481969),(1050,13577312604388730871825),(1055,1333132017067753480),(1056,1044962121103302792),(1057,4464580475937112850464),(1074,4685896368825353682976),(1075,38387859353240412604334111),(1081,210015244501051),(1084,132506655137927),(1115,4686036011203685048382),(1130,1603338098971279413),(1137,1117012568181407864),(1138,13208332683066888069164),(1142,136903896260767),(1144,8892109854235006476424),(1146,1026940575633997924),(1150,572025876515258397),(1151,170430141087763),(1165,123705862897680),(1170,1860056472676524126),(1171,33854018585804027250196524),(1183,563012082606768181),(1185,1396163717603147807),(1187,572025877991694367),(1191,1396185709312122911),(1194,4464580475937247166496),(1196,1116972980930379896),(1205,6287861445940965769256792995545094),(1220,59847953106111429574983815),(1226,10920940899535425945636),(1247,1008923977161056320),(1249,1720444885033271358),(1250,1720444885033271327),(1251,633902377990552182424838856854),(1254,8892380099902751432838),(1255,3383607),(1256,1720444885033295903),(1257,3416445),(1263,1153061708313116883),(1267,170428463489046),(1268,1396163717401845791),(1271,3383679),(1273,138553499181212),(1283,1157565308677881920),(1284,1157494381789249600),(1286,106113677393950),(1287,140204713124072),(1290,7932847631706153353351),(1298,1441220604597608465),(1299,122060220391559),(1301,1711437685778686053),(1310,136349442048052),(1311,4464580475937112711197),(1317,1044962117143298183),(1319,127557107761288),(1320,3416373),(1328,1080990362527146085),(1330,1697926886896574565),(1331,3383655),(1332,563012082741321781),(1334,118208171507857),(1336,633901471333153050184327495877),(1349,1148550410023739551),(1352,1396185707835703334),(1355,3837377663882857152520),(1356,34155880939183128199970854),(1360,176480005865532),(1361,1697913691145871398),(1367,15976492852219053121589),(1369,169328817643556),(1372,170428463489062),(1376,10920940921526195453990),(1380,208915733127228),(1388,37782916652445147639054358),(1390,127557308047429),(1392,1711436586065436741),(1393,1153054010859307201),(1394,3547445),(1395,4686036011203080994847),(1396,132506252460225),(1397,13134635782615975370820),(1402,1157565308677881968),(1406,139654956302432),(1407,1720444882952634419),(1409,1396163717603049503),(1411,170427859386390),(1412,72846562295392469364818062),(1414,572025876515356704),(1415,1878069770868719669),(1421,19647332235247982129479712),(1425,936835043887792261),(1426,1441205211435073553),(1428,2398355979149968146454),(1434,9445881521099398504638),(1441,127008694296791),(1444,279807698323500495343442067494),(1448,38388006967745191277461552),(1449,1153060609605869629),(1452,9445818456959444705440),(1453,1396185709312000031),(1456,572025880273813564),(1458,309519165997544756919495245870),(1471,131956697145449),(1472,1116971880479072305),(1474,1153045214563803169),(1478,117658348609669),(1482,3763487110841554223108),(1483,8781650092015765151889),(1488,7748489604918071411913246125047870),(1495,4538191810197216034838),(1498,7563957791725995524232),(1505,1612349146718330950),(1506,1720444883154198590),(1507,123314603042287727034376258),(1509,1441214007528095776),(1511,1153054010859307153),(1514,136354743591017),(1522,1612345848116297798),(1523,1612345848116322374),(1524,1720444884026662943),(1528,9150589481488032718968),(1529,614092616356500735821922615416),(1532,170430141186055),(1535,421967749342159461738097653846165642330116),(1542,25502392427),(1545,208915598368797),(1548,1148557009039663292),(1549,77380661164111953040498845),(1550,307042983687519092713074475052),(1551,170432825614374),(1552,15503966423),(1557,139103656787996),(1558,13909417045911195402305),(1564,13208337187768711176199),(1566,1144037465621381278),(1569,13134568226422474448964),(1572,140752589545631),(1576,628947897160025245293376422038),(1579,108312969494662),(1581,14056927951404959326309),(1584,118203875909655),(1585,170431214952470),(1586,9298167939327006572692),(1590,262463237855265752723526688774),(1593,13134550210374361710597),(1594,7464832944337904382841233200513102),(1595,981902380337037398),(1596,9408956502805039865976),(1604,170431215026229),(1605,139104865599608),(1608,196819494412367),(1609,4686035992508765560849),(1615,1117025213370474616),(1619,9261373541367982907558),(1621,2941239),(1622,122408425186410819356295234),(1624,544992732737994760),(1626,1148554810352271575),(1627,8228216242957416915008),(1629,111225787599528250737033264),(1638,127008492937366),(1646,127557309087877),(1648,3800322047248028663830),(1651,1333122671218917412),(1659,1337638915230441525),(1660,13577312604388730732609),(1661,1153054011261837488),(1663,4686036011203483729982),(1673,1819512527936544812),(1678,1720444885033271361),(1692,1153054010859307168),(1695,563012082606809141),(1699,88512699531280),(1703,1108018014988288207),(1705,572013784303312944),(1709,15503909014),(1725,1711436586065240093),(1726,1108003719927685270),(1729,87421241950353),(1730,1387164214594281522),(1732,1711437685778194461),(1734,17114800369),(1737,16644571189),(1738,140754200477925),(1741,135254830145734),(1744,1441205211434975263),(1746,28412044382406501225152534),(1747,16643530805),(1757,1396185707835703318),(1778,13208413748962578325511),(1787,238047623168022),(1790,4686017987458051325990),(1792,13909417045911195541569),(1794,4686017987458655510593),(1795,4686036006804967137333),(1796,1441214007528112188),(1798,4686036011203080994878),(1799,5192928284126082183797983338430668),(1800,11806479219254303899693),(1803,13134550211474074664996),(1814,1026944420903944222),(1820,1116980128896811128),(1823,9408956494009483894904),(1824,9150598493085333971064),(1826,9408956492908697215096),(1827,12618469214426065682454),(1839,13577312604388730724400),(1842,9408956494009484279928),(1844,1144001726661034110),(1847,11806425167262682431505),(1851,9445881522747994783951),(1854,132506654990502),(1857,136349240860792),(1867,79792683055667943508590596),(1875,4685981958111276548149),(1878,8560320698771452379269),(1879,1657391190910001217),(1881,125732122626613409284079654),(1882,1724926490199891999),(1883,127557309087879),(1885,1153061709319610556),(1906,512564606734553706001419346056),(1912,77380661434360920729436280),(1916,170432825565231),(1919,169331569164341),(1922,139654687866944),(1925,11363649242107862032389),(1927,1400676115739484189),(1929,105565935476894),(1930,463926291117547549),(1932,93096733982840337334050869),(1939,77380587633794102684270645)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2742718 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x74c587812b049d 0x44c3a389910bca 0x234c17388ed0022 0xbfc18c899d0156) (w 0x106c00082a3011a 0xefa03ac0750b82 0xc64167408d85a6 0x1d4046841b02e6)) (q (w 0x4c00385c1196a 0x1dac4178040800f 0x10639e83748027 0x11bc01a81010341) (w 0x110c35a40758e2e 0x1961e18064811b 0x24617580a10121 0x13241e08449111e))) (q (q (w 0x67464584e70a86 0x2a5a055c4eb115e 0x169c033807b1702 0x116c04840af931a) (w 0x139c0c783c1111e 0x67445780ab1916 0x13ec1a788cf09d6 0x28243468ef08123)) (q (w 0xcc40578091136e 0x1ff463182c71332 0x3bfc3c3878f139e 0x26bc4b789370546) (w 0x1c4da8035131a 0x7ac73e8c8a8123 0x1e1c4cc89cf0592 0x26341518eff0046)))) (q (q (q (w 0x391c09e40b1806a 0xc941d484790906 0x318c787821e8167 0x13ac0ad88af1332) (w 0x26d404880b1136e 0xd412c4091926e 0x2d604880b1935e 0xd741528e450759)) (q (w 0x22bc27480b88257 0xa8c09589b700be 0x1a346538b3480bf 0x27444db87010c32) (w 0xcc473e805f119e 0x16dc16482c703d6 0x1e1c4cc89cf13de 0x74c1518eff07a6))) (q (q (w 0x1c4b78035131a 0x17e49b8091016a 0x13ac457818f0155 0x5d423382148123) (w 0xcc405e8ee502f6 0x7ac5608ab904ea 0x244447809b1312 0x13ec2f489990792)) (q (w 0x2f544c6819d12de 0x8a2048c007006a 0xa1c56081eb00ca 0x223c168822880cb) (w 0x2444db835d00ca 0x4b407480f90fea 0x40c4d78bd5015e 0x17c08688cf033a))))) (q (q (q (q (w 0x1e1c53389cf12de 0x1e3c3fe878d0e4a 0x26d401a898d1dfe 0x72032c937000e) (w 0x4b407480f91496 0xa5467d409b8b6e 0x1cc4ac813f1916 0x26e0ce809b00f2)) (q (w 0x7cc2ce86d106c5 0x1940fa809b1332 0x3bfc3c687251016 0x26d401a898d03a6) (w 0x24dc08688cf0206 0x196003896f00be 0x26e1498385138d 0xa057c0b100c9))) (q (q (w 0x27bc0768ab310e6 0x218c42b879d15ca 0x268c27d86a10d7e 0x18a058c00712de) (w 0x2392031ceff0b3a 0x20442f284a105b6 0xb5c2a980630f0e 0x18e0f98eff161e)) (q (w 0x26dc0958999043e 0x43446781070162 0x194057800712de 0x3be202fc05f126e) (w 0x92a032c6390f2e 0x282460c8ebb006a 0x2be4db8937136a 0x2f5465d859f105d)))) (q (q (q (w 0x114c1438035131a 0x2ed205ac88f0163 0x6740cd80330136 0xa32019c07b06ba) (w 0x21460d81630276 0xcc0918e3900ee 0xc2c45780b5033a 0x233c0ce835d015e)) (q (w 0x13c427d84fd136e 0xbb449b800712de 0x10a2019c9af00be 0x7c71c8d830122) (w 0x3be45fc877d0e5a 0x1e3c4e787250196 0x54c40d87870f1a 0x1ec40c82a3029e))) (q (q (w 0x33c40084c9111e 0xbd418389370b4e 0x22bc01a898d00be 0x25bc01989b509d6) (w 0x255c4d189af000e 0x1324447807b0156 0x23944cc88010066 0x169c4d180cf1032)) (q (w 0xd44c68307135e 0x22bc17a893712de 0x17c00389b509d6 0x26dc1ae80ae803f) (w 0x67402f82ed003e 0x2c8c71c401f926e 0x238c6c180a108b6 0x13a405884d7111e)))))) (q (q (q (q (q (w 0xc2c45789af01ea 0x14200fc05f003e 0xd3c05b4051821a 0x2f540e982a3021a) (w 0x25bc4d78957136e 0x263400f88cf0066 0x223a03bc007006a 0x132421a84430192)) (q (w 0x33c4cc88011cee 0x175c1208bd505ae 0x30644578c8b01c6 0x1dc27586ad0dee) (w 0x268c4da8035131a 0x26bc02f82ed126e 0x216019800712de 0x1b3c63a842304d9))) (q (q (w 0x109423d84a48123 0x1f1c4158091178e 0x20bc00981090efe 0x29a42cf87950fb6) (w 0xd44c68bd50bb2 0xcc4d789a312ae 0xc2c457830905ee 0xa8c03b805f010a)) (q (w 0x25bc00f88cf021a 0x25c09a4013800e 0x1446d2829108a2 0x223c086834f060e) (w 0x6a40d788cf115e 0x268c4ab817f033a 0x17c6458423126e 0x25bc4db84fb136a)))) (q (q (q (w 0x266200fc2a3000e 0x6d46a9864f1082 0x4fc35882751d06 0x4c44c682e50712) (w 0x2662019cc8b08b2 0xcc41bc8cfb1e2a 0x4c44c68c8b0066 0x6140a882c68067)) (q (w 0xcc467810d069e 0x26d4098898d03ea 0x4c49b805f05da 0x1c4b789b709f6) (w 0x13ac457801f0546 0xb5c4cc401f936a 0x7c60c815b0bae 0x24dc4da8131131a))) (q (q (w 0x7e009805f05da 0xce4728cab18c5 0x39f443881eb1bed 0x18d401989990492) (w 0xfa028c4230546 0x10842488d4f07ca 0x58c13086770d02 0x3a0c09c848501b6)) (q (w 0x238c0288103025a 0x3d4274898d09ae 0x24dc4db81a9006a 0x22bc35b801305da) (w 0x20ac35084fb0616 0x25bc4db80650efe 0xbdc4d18309000e 0x274201fc05f003e))))) (q (q (q (q (w 0xfc467834f1d6a 0x26dc00f800712de 0x146545826c807f 0x16dc15481a504d9) (w 0x233c08680331332 0x25bc01a898d00a2 0x22bc01f80070e02 0x7c18582f70612)) (q (w 0x4e49b805f0026 0x7e19e82a31635 0x27bc39681c70db5 0x75c06f804b0d52) (w 0x3640af87a903b2 0x2043a5811f10ca 0xcf4151819105fa 0x12e0748266807f))) (q (q (w 0x1e92028ce830259 0x1e043ae8d130d4a 0x4e6d3801280bf 0xbac4f989cd0ca9) (w 0x40203bc4730752 0x18942fa40858e06 0x894046802c8123 0x223c301829908ea)) (q (w 0x10c04a86dd131a 0x29443b188711dfe 0x1e543cd879d01c2 0x4341a789e9065e) (w 0xc2c2788e41119e 0x136c4da8ae30d42 0x255c0d984dd0e2e 0x25fc003896f1346)))) (q (q (q (w 0x812016c8af0026 0x13743ca89b513a6 0x22bc01689371b76 0x236151801312fe) (w 0x1bfc26d8e65179d 0x4bc4c64095911e 0x26bc009897f06be 0x25fc45784dd136a)) (q (w 0x137c4bf40978026 0x25e04b809b8026 0x2ba449b8aa11449 0x28426d8e408143) (w 0x13744da830b0d42 0x223c4db801312fe 0x25fa055c8af012e 0x24da057c01309ba))) (q (q (w 0x2bc4da8c93005a 0x25bc4db80ab119e 0x137c04b888f000e 0x3902016c01312fe) (w 0x11c45748585083e 0xb404b8d9300f6 0x232016c01312fe 0x26dc01688cf021a)) (q (w 0x26c04b800712de 0x24dc0d98084805b 0x25fc003896f0be6 0x24dc141802d0026) (w 0x22bc32288cf0366 0x4c4bf8097005a 0xb404b86ff0202 0x25c04a801312fe))))))) (q (q (q (q (q (q (w 0x236009897f005a 0x2340d58e3f1a71 0x25fc01680970dfe 0x31b415e40138026) (w 0x1c01e402d8572 0xd407e893a811b 0x13ec4ce89b305a6 0xfc4c240958002)) (q (w 0x264c4ce80a7006a 0x25e0098001011e 0x3f204dc2d31261 0xc01640ab806a) (w 0xd341a38bf911fe 0x249475381ff0f0e 0x23c04d8f050007 0x2ac0f985a10546))) (q (q (w 0x4c04a80970002 0x9444c540ab811a 0x47c01f81cb01ba 0x162c4d982fd003e) (w 0x23c04a80ab133e 0x24e200fc013011a 0x7cc001403f85a6 0x3c1427d85a10546)) (q (w 0x644053858b0136 0x4c046808f003e 0x7e169892c8007 0x203439280270419) (w 0x33c3c688ff17f2 0x154c78c81d31e1e 0x283c2cb81f3003e 0x26c01f8d950d5a)))) (q (q (q (w 0x1a1c053858b140e 0x7cc0be40278546 0x283c6ca87a7130a 0xa8c34380010de2) (w 0x273c3b688330436 0x2f2c3d487ad0f5e 0x25617e8013029a 0x2064199827d11c9)) (q (w 0x262c0678f27104e 0x1ab45078d950b2e 0x265c4cf89b115ea 0x41518027012a) (w 0x25604780130d0e 0xc04a8191004d 0xe0468013011e 0x7a013c0351309))) (q (q (w 0x4c2c58035127e 0x2f92055c30b012b 0x401385a10e82 0x198c35185df0b8e) (w 0x1eac53389d30d7e 0x2f2c06f80e10f52 0xc2c2da856b1a7e 0x18c2708032815f)) (q (w 0x18e0f987070666 0x265c03180351315 0xc18580ab015e 0x18e0098001011a) (w 0xc2c03181910129 0x1e2c54c40038006 0x229c0f980fd05ae 0x445488b1006a))))) (q (q (q (q (w 0xa8c00982d3113a 0x18c01a873880c7 0x18e456801305a6 0x24d2001c00b0006) (w 0x13740b9408d85a6 0xc009853d012b 0x2642055c0ab015f 0x38b408040b19c0e)) (q (w 0x9c05882530df6 0x2c600980011a7e 0x1794644881908fd 0x7cc16b8f0f021e) (w 0x265c4cf896d1316 0x4003812f0162 0x2bc18580030026 0x4a001c0630156))) (q (q (w 0x13ac49c406385a6 0xa031c00300c6 0xbec06340ab89d6 0xa8c15381e51b0a) (w 0x266c4d3821b03a6 0x4c09480010156 0x26c2031c063000e 0x18e001806309d6)) (q (w 0x218c3ce8bf917fd 0x15455981d1065a 0xa8c0f982a70086 0x7a02ac28505fe) (w 0x4c0538a69006a 0x108c02a401f80c6 0x13a426b89870022 0x9c0478003006a)))) (q (q (q (w 0x4031801f1a7e 0x7e003803d0026 0x1ec0d3824d0259 0x1eac3ca8b25111a) (w 0x3d401a898b161e 0x7c4cb808d05fe 0xc00980010016 0xb4c45d401f80c6)) (q (w 0xc26f801e80ab 0x1c1438989388007 0x6c5ac8010803f 0x8a031c4db099e) (w 0x1a7416b867116a6 0x7c01f83570b82 0xc16980a71e0a 0x25c615401f8026))) (q (q (w 0xfe00980011336 0xa2c019806b053d 0x8cc10682f70502 0x8c0e9859d05ae) (w 0x7cc6a98cf700ca 0x26c0538f0506ae 0xb4c003803d011e 0x8e00980030c6a)) (q (w 0x4c00080ad1339 0x20343b586d08067 0x3bfc0878b0f06c6 0x26ac11181d30b3a) (w 0xce01981f30bde 0x1c01e802305fe 0x67c03140658d6e 0x8c00f40638e22)))))) (q (q (q (q (q (w 0x20540158356803f 0x1e6452888070e4a 0x7cc02a8b5b0f2a 0xb4c053803d00c6) (w 0x2c00180131e0a 0xc6c68007003e 0x13ac453401f8026 0xac04080350436)) (q (w 0x201c39288150f52 0x1e543cc89cf14a2 0xf427d803f1912 0x30400f833d000e) (w 0x2a011c0650006 0x8e0098023012a 0x1adc00380330079 0x363400f802305fe))) (q (q (w 0x3222001c0030026 0x266a003c2a301a2 0xb0445840138d56 0x8e26e8970803f) (w 0x25ca015c0451371 0x844b340338186 0x844b8403f933a 0x8446940559372)) (q (w 0x8449440639182 0x844c140659276 0x844d5406b92c6 0x264014408192d2) (w 0xa8c1a38709058e 0x23627381de8053 0x2bf2011c02312c5 0x15602a80230042)))) (q (q (q (w 0x2592009c0c50025 0x26ca04ac9910042 0x25a204bc96d0042 0x114011409b8762) (w 0x2b601082ce8157 0x18440f780f30da9 0x22cc01088a2815f 0x2b842f18c428163)) (q (w 0x2de26f88a6816b 0x14c40e283490039 0x135404683a9056a 0x1d205cc4810922) (w 0x31845e14075941a 0x2b8a05ec92518c6 0x6e38b84db0036 0xa6a061c4b50005))) (q (q (w 0x2a062c11905ce 0x1a4c6c940c7896a 0x10d461e40c98006 0xf1461083a907d2) (w 0x1aa417a81328197 0xb1c069810512d6 0x23c151834f0212 0x1a54428879d108e)) (q (w 0xe0400e40d18006 0x1ca400e40d9822a 0x6e40ee407980f2 0x16a401340db80f2) (w 0x5446140278b46 0x56001806b12ee 0x3240d480f50d75 0x231406888a680d7))))) (q (q (q (q (w 0x38e2c3839d11aa 0x1e744e880d1000d 0x21144f7885115ca 0x38c06e8aaf118a) (w 0x211c40380c906ce 0x124c428879d002a 0x27bc0578035037e 0x8434a884514ce)) (q (w 0xf1c08d84ab09e2 0x252003c06b0006 0x21442498007155e 0x21145338847100e) (w 0x1e01a80030d2a 0x2674068806b1151 0x13c40df8007118e 0x27bc1e3811b0956))) (q (q (w 0xc0108695108a 0x2abc1a788c4800f 0x201c428879d1912 0xd44228a67108e) (w 0x2f2035c0030d2a 0x211453388510f3a 0x2be30280030d2a 0x7cc0e689951565)) (q (w 0x1ac4d58063045e 0x214457287730926 0x1ae00180210d2a 0x4b411880671961) (w 0x7455980e5042e 0x4140d4819912d6 0x63445480990206 0x2744068834f1df2)))) (q (q (q (w 0x26744c9850300c2 0x54003806b118e 0x3241b38493011e 0x27bc4288ae50f3a) (w 0xc0108695108a 0x1e4065801c800f 0x1c00ac72907aa 0x68a003c0030042)) (q (w 0x3dc57484f11af6 0x8434a884713a6 0x18606480070006 0x12ac258867d0019) (w 0x279c278810309c6 0x3441a789c51152 0x27bc05788c71326 0x1a84030815d108a))) (q (q (w 0x1a54428879d0032 0x1c26e80030042 0x4844ce400d8192 0x6400689ab00c6) (w 0x2144572879d0926 0x137400180210d2a 0x127401b400d800e 0x3240018ae910f2)) (q (w 0x665a181470e52 0x12f4278867f1741 0x279c0f58103199a 0xde1e286911572) (w 0xd3c462844511a1 0x55c2a6839d006e 0x21443ce801902ba 0x21144f78847100e)))))))) (q (q (q (q (q (q (q (w 0x137400180210d2a 0x345a181470192 0xe742224037800e 0x5740ab854d012a) (w 0x51c01b80550032 0x1c29e800d1686 0x124c34a8847100e 0x1e06480030042)) (q (w 0x8400a8003004e 0x21e406d400d8006 0x11bc28e816d071e 0x340d98ae90e2e) (w 0x1c2cb85ab02ba 0x1e06480030042 0x4440d84e70435 0x289c35d852b01ba))) (q (q (w 0x1c17380c9033a 0x2abc4c7400d8546 0x211c40388511336 0x2e200ac84514ce) (w 0x34025801509ce 0xd44288ae5000e 0x22a455788a6801b 0xd4136800d1b12)) (q (w 0x201c428800705ce 0x2114533884713a6 0x5e41be82f0801b 0x3ab4513801d0282) (w 0x31400886730a56 0xc01081130b7a 0xb9c064819d0232 0x3434a4015800e)))) (q (q (q (w 0xb9c046400d8006 0x2abc01a80948033 0x2144249800d133a 0x21145338847100e) (w 0x356c00180210d2a 0x1ee2006c0070232 0xc2d5815d002a 0xb7452740158192)) (q (w 0x1ca41e284bd018a 0x4642cb80150d22 0x2252003c00d000e 0xf2c093400d819a) (w 0x25c40268972802b 0xd437e40278186 0x7c40048b06806f 0xb418380df0132))) (q (q (w 0x74c77f83271e16 0xd427586fd1146 0x1e740038003011e 0x25c41518ae50ee6) (w 0x21443ce8ef90186 0xc003809b0d2a 0xd9c0018007004e 0x137c00f40098192)) (q (w 0x86a013c003000e 0x2c04d8027019e 0x214400380230156 0x2600480030d2a) (w 0x9e003803512c9 0x922014c02900a5 0x135c6568c770846 0x2abc1bf836d0bc6))))) (q (q (q (q (w 0x23c01a84e912ca 0x21144f78a67100e 0x20943be88a30d42 0x274c6c480290e92) (w 0x25a43ce8ef9108e 0x21445728043000e 0x2592014c0030d2a 0xb600380350b3e)) (q (w 0x211c00380290066 0xa6001869506ce 0xa2019c0351189 0x137c45140298186) (w 0xd40168965019a 0x1a544238851011e 0xa400583670006 0x32016c00712d2))) (q (q (w 0x57400d803309be 0xc34a8851011e 0x253c014800b06ce 0xb434a88510f3a) (w 0x6c4cf400d8006 0xa4005800d1192 0x1a54428879d129e 0x2da006c003005a)) (q (w 0x3840dd401b806a 0x23c11b80d301be 0xc5fc8ae5108a 0x6c428879d0546) (w 0x303400588470b3e 0x1a5442389d3001a 0x3601680290006 0x1c5c571811d0445)))) (q (q (q (w 0x214459402d82ba 0x23c01680cd09be 0x6cc1b3869510a2 0x32400680290016) (w 0x5a016c0030012 0x267c381801781e2 0x2c0d9802d1356 0x24064800d0052)) (q (w 0x6cc0428222805b 0x211c016859f001a 0x324014800b0d2a 0x5a004c0090006) (w 0xda006c1b10dfe 0xc00485a9000e 0x242d48026802f 0xa606180278006))) (q (q (w 0xd5a016c6ff1c1d 0x88c18c894700ea 0x1ee423784db005a 0x86c2cb803516fe) (w 0xc00485a9002e 0x1c014800b004e 0x1e27881c28007 0x49c01985031bf9)) (q (w 0xcf40f98155076a 0x50c04680fb0026 0x145400e40098006 0x4e34883f30796) (w 0x12200bc00308d5 0xa1419e837309d6 0x9e022896d05be 0x3ba014c00303f1)))))) (q (q (q (q (q (w 0x7b4548820b0542 0xbb41798089124e 0x1dcc4e98b610392 0x211c70087b30f3a) (w 0x1a8467f869510a2 0x882016c003067a 0x22c04340338006 0xa400e806f013e)) (q (w 0x3ec15b805d06d2 0xde00184d7032a 0xcec70880bf1c11 0x10e42887b3011e) (w 0x19ba024c9cf00b1 0x13616582c703da 0x3472029c00512d9 0x1a8413b83370566))) (q (q (w 0x166116804c80ab 0x95202ecb6519f1 0xc413640618a06 0x1f22018c00301d6) (w 0x1c706406b939e 0x1e19e85a30d2a 0x78a037c5a319cd 0x1d543e34075867a)) (q (w 0xaac61c83bb0222 0x2a44165860f0aea 0x1e740f982cd185a 0x211419e8a6710a2) (w 0x1ea4333825a80f3 0x64418287a506e2 0x65407585ce810b 0x21e00181190f46)))) (q (q (q (w 0x199c07986d30589 0x22e001864a8113 0x98c58485470cbd 0xf0473e81fb04d6) (w 0x26630d845d10f2 0x1e8a04dc0030585 0xc157409f8006 0x2be0018a3c8157)) (q (w 0xf7a05bc00307b9 0xc19140b98006 0x2fe00183ea817b 0x3ea061c0030ea5) (w 0xc0a140c58006 0x15e00180568193 0xea065c0030559 0xc007403b8006))) (q (q (w 0x3360018246801f 0x9c2067c00303b5 0x7cc02440038006 0xbcc18181ac8093) (w 0x3465b08e0d19fe 0x1b641658c6101ad 0x1e740f9808913de 0x2264228a6710a2)) (q (w 0x22da069c2a10135 0x5cc4da40d7867a 0x9fc13c877c81b7 0x196032893681bb) (w 0x7f410882190139 0x1aec0398a15036e 0xb8c0f38056813b 0xd405f8145043a))))) (q (q (q (q (w 0xf34221809c80af 0x116402b801d0236 0x27600180c50702 0xf844d1832b0971) (w 0xbcc43887b304ee 0x140c03089c30606 0x186350818b0676 0x1860308007119d)) (q (w 0x174c1a780890d29 0x18401a89371176 0x231c2d4830080c3 0xd403089851332) (w 0x2260c38b0c80c3 0x22449b8ae71175 0x5242cb816305da 0x10d40658b2314e2))) (q (q (w 0xe409284f10886 0x35f428a8d9b18ae 0xfcc009861b0796 0x32438d80610d22) (w 0x1b3c27584d704da 0xd405c80c50902 0x2741c080128073 0x4e04684d50902)) (q (w 0x319403084c11841 0x31401c80130192 0x1d434a40138902 0x184c6ad899714c2) (w 0x4c4c58935135e 0x16a47064013806a 0x23201cc03512ca 0x7ac0f989671cfa)))) (q (q (q (w 0x259419e85a91bfa 0xcf401c80c9006a 0x24a401e896d0ece 0x4e00586cf0026) (w 0xe0425e80311151 0x1c018c1190902 0xcf406486a10f4a 0x29b444740078032)) (q (w 0x167402487a908d2 0x33342558999076a 0x314001811917e2 0xd4003898d067a) (w 0xfc41d48368800f 0x1ec2db84731b06 0x11a44418039818a 0x214403c87b312ce))) (q (q (w 0x25b40b285a90d2a 0x1c01a803d12ca 0x16a40b5892e800f 0x32dc2558ccd076a) (w 0x24dc49480030232 0x4c01a8007125a 0x46c06c40078016 0x231c06a88668027)) (q (w 0x24064837709d6 0xd41428bd500c2 0x1a446288ccc8013 0x1c36780090902) (w 0x1e9406b80308013 0xcf400c80c90d42 0xc400980088063 0x4645f94009800e))))))) (q (q (q (q (q (q (w 0x2664348807f119e 0x12040018bd506ee 0x1c0048035131a 0x9c51589708007) (w 0x274c01a89650c6a 0x1a5442887b3108e 0x25bc01a89650b4a 0xe00580070006)) (q (w 0x1b642a1863715d5 0x3542818be9069e 0x2601a892d1176 0x2400a85e9125d) (w 0x1ff406484eb011a 0x201c0178a6713de 0x24b44238845109e 0x1a5401a80b9073a))) (q (q (w 0x24dc31a862b1256 0x1c0018929006a 0x1b8a001c0170066 0xd416c400783e6) (w 0x4e4df89368013 0x2bfa00ac0450191 0xb2c548849b0772 0x150a013c1f3067a)) (q (w 0x3074457840d0322 0x385c62181cf09d6 0xed44478311073a 0x21c45f28469178a) (w 0x1e7440a87fd0f52 0x9c3cc879b139e 0x1c759860f100e 0x13ec0f985530b3a)))) (q (q (q (w 0xcf402289af131a 0x8640f34027806a 0x3adc01d81fb0136 0x39f41e08459005f) (w 0x19d433b8325011a 0x33740174031806a 0xf046a784590d02 0xd4018808d1cfa)) (q (w 0x9c4cc802f8b6e 0xc02280af135e 0x23c0648045126e 0x11449c40278006) (w 0x39f44cc4031926e 0x40c16581eb03e6 0x69c03d879d025a 0x347419e888f10e2))) (q (q (w 0x13a400884fb0476 0x207a01dc0af09ae 0x26bc01d88af060a 0x124c0098003096a) (w 0x4e00b80270006 0x4a013c257135d 0x64403e40138066 0x11427585a7115e)) (q (w 0x13ec01880c90012 0x263a01dc0130006 0x18601a898d0dfa 0xeda03ac5c3047d) (w 0xa1403e886d0a82 0x13ec25a89371a3a 0xc004803517aa 0xcc00b80130076))))) (q (q (q (q (w 0x2600280038016 0x3812009c03512ca 0x26447a403b8b46 0xd426785b709b6) (w 0x3344c5803b130a 0x4e01a80130006 0xd400980171319 0xee2cd80b48027)) (q (w 0x383404185eb1591 0x211c4e98cff0b92 0x1445140798d2a 0x2a4403c835080fb) (w 0x23c0f982090076 0x383467f842f0b92 0x201c428879d067a 0x1a5442389d3061e))) (q (q (w 0x1e600986a10b52 0x2a440e5809f01a5 0xc140f6820b00fa 0x2d84068836b05da) (w 0x27bc187807900aa 0x1ecc3ce877313a6 0x1a544288847108a 0x137406486a10b52)) (q (w 0x1560098003067a 0xf203cc4dd0191 0x22a02ac0550012 0x5402ac0550012) (w 0x3474285802c80fb 0x16a434a884513de 0x314016c0550026 0xe7c70b407f80fa)))) (q (q (q (w 0x1ef439681d5041a 0x11f460f877f0efa 0xec0f986330b96 0x1e742a98de50412) (w 0x274c40388510ee6 0x1a544228a67108e 0x1a8402a80130b52 0xee019889c8027)) (q (w 0x136c2db80990021 0x20e01984cf125e 0x20a044c0331261 0x23c03e80030026) (w 0x1374001401380fe 0x1343e784ba80fb 0x1ea442b879d0392 0x1cfc287810d10e2))) (q (q (w 0x1a8402a80030a7a 0x1ec28b404d867a 0x23f40508275111e 0x390400888af060a) (w 0xcc49b84db09be 0xc0cf84cf0d42 0x3244d1804d119e 0x4c019893700fa)) (q (w 0xcc49b4013802e 0x3140168026809b 0x162c0098055135e 0x1a009c0170026) (w 0x322003c0130c0a 0x1ddc01e402d80fa 0x4c016800912ca 0x1c4c24009806a)))))) (q (q (q (q (q (w 0x316c5154007806a 0x2202ac5d90c0a 0x2e1402e4015802a 0x20cc704837305e6) (w 0x183427885050f66 0x3834428884d0806 0x16ac109828519fe 0x1c640048003067a)) (q (w 0x1adc009863506ce 0x23c3678693002a 0x52004c035019a 0x84c004801314ca) (w 0x168400340098026 0x263400089850026 0x22ba003c0350012 0x36c5a8830509be))) (q (q (w 0x1c004853d00fa 0x5c00982850006 0x1e004804d0007 0xc0668055014d) (w 0xd40038013005a 0x26bc14489b68007 0x1332003c003007a 0xc5c04640098146)) (q (w 0x13a009c6f3017a 0x2ac24540158006 0xb6025801d18ca 0x12e2f2830315b1) (w 0x1e9200ac7490029 0x24ea027c305175e 0xbe42e840558066 0x260c06089b280bb)))) (q (q (q (w 0x84030407d8006 0x18601a8017131a 0x1e2498021000d 0x1f1416583930775) (w 0x29419d8be71922 0x23043d9879d14ce 0x64442888451546 0x25a405881370026)) (q (w 0x15cc032896f12da 0x1fe00181f30b3a 0x322c22c80b30999 0x5a4049807b008a) (w 0xa0c3b187e1111e 0x13f4670879b04ea 0x233c19d8b03021a 0x2f400984e70322))) (q (q (w 0x1140138031115e 0x2c01981f300fe 0xba009c0c9000e 0x25b44b3802f818a) (w 0x9c01789988063 0x1c0098031008a 0x1f403080c909d6 0x12d404a4007802e)) (q (w 0x4e0018035131a 0x5619c83330029 0x1d5c08181e91105 0x7cc55180150596) (w 0x1e742d489690aa6 0x564228a6710a2 0x10aa013c3c10821 0x187c00a803f0b6e))))) (q (q (q (q (w 0x13a4008842308b2 0x25bc2d4869509ae 0x9cc04f86b700ca 0x21d200ac003006a) (w 0x1cc03d801d0052 0x351c04f8199025a 0x1a4396401d8296 0x83c47f81d5005f)) (q (w 0x20643b4879d0416 0x209430a859300d6 0xce42708d130e92 0x7cc2ce8b2900e2) (w 0xc600182831346 0x233c0ca802900a1 0xa604f8103021a 0x22018c1930061))) (q (q (w 0x79c065822b0406 0xdc478812d171a 0xc444781a700f6 0x327c00884230052) (w 0x12d402684d709d2 0x54139809f011e 0x242004c0350026 0x16dc64f8011004e)) (q (w 0x266426b84e90c32 0x1adc00a8009096a 0x26ba004c0350026 0x2613980090aca) (w 0xe402f8c91007d 0x1afc44185e30d46 0xce414188c10d86 0x1ecc4e98a67047a)))) (q (q (q (w 0x6444aa8843147e 0x1b44288847108a 0x25c04086950162 0x5600180210b52) (w 0x31e41c085590059 0x25bc05484810d1e 0x1adc0478015135e 0x19403e800b0026)) (q (w 0x1da00ac003006a 0x9e6c18369022e 0xb619880590575 0xc619c81ed0109) (w 0x1a8c3ae84f9051d 0x1ff42f18c130d7e 0x1eac3d885fb13a6 0x13841828a250506))) (q (q (w 0x43402740378322 0x233a027c1910676 0xdc447804f004e 0x1344d788af0062) (w 0x23c06284b51346 0x124c00580130d6e 0x1f40038009002a 0x9ea003c0330016)) (q (w 0x9cc1c087e300ae 0xcec0e040098902 0x1e00b80068027 0x39a428b8653047d) (w 0x360c624807b0072 0x2894469891b1126 0x137c4598305147e 0x16a434a88510f66))))))))) (q (q (q (q (q (q (w 0x444b989b70056 0x133c00280171276 0x26cc061803309b6 0xd400180071322) (w 0x16a451f88c0802b 0x25403688a30c8a 0x14f4011805300ca 0x843498033000e)) (q (w 0x111a011c003006a 0x18041eb865d01ce 0x18fc4ef8f13016e 0x34322805b0c3e) (w 0x148c0a380330dfe 0xd426784db0022 0x9a403a8368801b 0x2894446807b1b06))) (q (q (w 0x28fc42888cd0f66 0x2dfc4568695060a 0x114064800d126a 0xcc26d80110046) (w 0x1c26f84cf018a 0xd400a80210d26 0x26bc26e800c8047 0x540038023002e)) (q (w 0x360018054800f 0x22cc06484311125 0x18d4043801914da 0x12d44b940158006) (w 0x21443d980c3002a 0x264400385a70d2a 0x368401a800311a6 0xa1434a88510f66)))) (q (q (q (w 0xc00389910b4e 0x5c4db4015806a 0xc4c180150033 0x1d1474b80a4802b) (w 0x11c1dd87c70f8a 0x20fc5f38c91004a 0x2040f9806f1546 0x21443b9879d0f66)) (q (w 0x25434a884514ce 0x42a011c0350006 0x1ab40fb860309ce 0x220c1348160804f) (w 0x6441b98331004e 0x18d406484eb003e 0x1a3401085ab050a 0x220c1348010803f))) (q (q (w 0x1b441a84d709d2 0xfc00f840f0bb2 0x20cc6d080630046 0x2144423884d0f66) (w 0xa141b380950d2a 0xd400180210b56 0x8e11f8368803f 0x14d407f800f063d)) (q (w 0x3e00e826d06d2 0x1c00584b5003d 0x1a3c004401d802a 0x4e0c580128013) (w 0x7941078025005d 0x1e743b980bb11fe 0x7e0f982850f66 0x20645f384970991))))) (q (q (q (q (w 0x7e0c8801f1002 0x31403d80231b05 0x8c00f888e8047 0x4c46784eb115e) (w 0xa1431a89990b86 0xd44c689a317aa 0x2e541ce8c72803f 0x19b433f84a5016e)) (q (w 0x250c41085950cd6 0x1f6440381eb03e2 0x1ea43d58b29139e 0x43427e8da10676) (w 0xb2013c5730316 0x132424c84f30f02 0x20cc3fe88350bb6 0x1ea43d787b1139e))) (q (q (w 0x1bbc45783311cde 0x9a429a84eb111e 0xf043128027119e 0x322c211801f0d1a) (w 0x268c5ea82850d5a 0xb2200fc035131a 0xa43ce809b0542 0x104457883905da)) (q (w 0x114c0c98037106a 0x18240e58023111e 0x4c5a4876f119e 0x26642e1855303e6) (w 0x2f5406282850c6a 0xd44c685d91346 0x20a472f831a8027 0x12c594883303da)))) (q (q (q (w 0x368419d80710f5e 0x1764142818b021a 0x114c2b340278006 0x3914312800f0dca) (w 0xa1426b84e90022 0xd9c31a872117aa 0x233c346898d0bb2 0x6442c7400f806a)) (q (w 0x15cc013800f115e 0x7c06485d90026 0xf40058bd5131a 0x240478017006a) (w 0x2600a8007003a 0x169c2d080011309 0x234a000c03517aa 0x10c00887191892))) (q (q (w 0x133c26d802b008a 0x18d44d589730d2a 0x1a4c1b380070002 0xc004853d015a) (w 0x137c036840e8017 0xc01a8001012a 0x6c3ba80ce801f 0xfbc1da82bf0092)) (q (w 0x20fc0f28067004a 0x170c142800103e6 0x1dcc34986350ae6 0x299c42389d310a2) (w 0x21344198eaf108a 0xd426781470426 0x2400384dd0192 0x23145cb88868027)))))) (q (q (q (q (w 0x10c1e086250862 0x1ecc0008985114e 0x91200ac03510a2 0xbcc194831b03da) (w 0x103c2ec88290606 0x442118523002a 0x426784db09be 0x211c4e988510f3a)) (q (w 0x3abc001884d1066 0x211c426800f1066 0x137406483670426 0x2429e80ad000e) (w 0x2e001800b0026 0x16c2007c0030031 0x103c46787ab0046 0x22bc2e1830507b6))) (q (q (w 0x18d400b84df131a 0xd42b980050002 0x2c002803d00f2 0x233a002c0070012) (w 0x10c40c1888f04d2 0xc1420787ab1796 0x263445789990022 0x133c00b84db09be)) (q (w 0x1e400280350002 0x24003800b001e 0x84063808a800b 0x26002804d001a) (w 0x9945f385c315b9 0x211453386350ae6 0x2e01a80010d2a 0xc6c3e582390c75)))) (q (q (w 0x413c828701ba 0x34a007c0030bb2 0x97410582c50396 0x3c0ac831b03da) (w 0xbb418684230016 0x133c207848f028e 0x14f40448033018a 0x201c42887730f3a)) (q (w 0xec02e884d1066 0x1a5442389d309be 0x1c2ec80010012 0x22c02280c9019a) (w 0x14026800d0042 0xb80350006 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  intro h20 h27 h28 h44 h58 h59 h64 h76 h92 h100 h106 h110 h122
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2742718 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3764,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u20 Z990 20),(R u101 Z1895 101),Z2804⟩,⟨⟨Z262,Z3905,Z262,Z262⟩,Z1197,(R u121 (R u106 Z2093 106) 121),(R u121 Z2943 121)⟩,⟨⟨(R u106 Z505 106),Z4012,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1514,Z2391,Z3299⟩,⟨⟨Z779,Z4139,Z779,Z779⟩,(R u92 Z1643 92),(R Z2620 u59 59),Z3531⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3816,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1065 85),(R u101 Z1941 101),Z2841⟩,⟨⟨Z335,Z3948,Z335,Z335⟩,Z1235,Z2185,(R u57 Z3106 57)⟩,⟨⟨(R Z564 u91 91),Z4048,(R Z564 u91 91),(R Z564 u91 91)⟩,Z1543,Z2415,Z3316⟩,⟨⟨Z811,Z4155,Z811,Z811⟩,(R u106 (R u100 Z1749 100) 106),(R u20 Z2654 20),Z3596⟩⟩,⟨⟨⟨Z88,Z3841,Z88,Z88⟩,(R u85 Z1106 85),(R u101 Z1998 101),(R Z2884 u64 64)⟩,⟨⟨Z406,Z3971,Z406,Z406⟩,(R (R Z1314 u28 28) u58 58),(R u110 (R u101 Z2304 101) 110),(R (R Z3183 u46 46) u58 58)⟩,⟨⟨Z657,Z4085,Z657,Z657⟩,Z1562,(R u44 Z2453 44),Z3351⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1797 100),(R u100 Z2690 100),Z3644⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3878,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1154,Z2047,Z2911⟩,⟨⟨Z476,Z3991,Z476,Z476⟩,(R u85 Z1475 85),(R u110 Z2369 110),Z3245⟩,⟨⟨(R u110 Z715 110),Z4102,(R u110 Z715 110),(R u110 Z715 110)⟩,Z1599,(R Z2563 u58 58),Z3460⟩,⟨Z929,(R u100 Z1856 100),Z2768,Z3722⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3778,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R u20 Z1010 20) u28 28),Z1905,Z2813⟩,⟨⟨Z287,Z3911,Z287,Z287⟩,Z1202,(R u121 Z2106 121),(R u121 Z3027 121)⟩,⟨⟨(R u27 Z529 27),Z4016,(R u27 Z529 27),(R u27 Z529 27)⟩,Z1518,Z2398,Z3303⟩,⟨⟨Z786,Z4143,Z786,Z786⟩,Z1656,Z2639,Z3564⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3823,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1073 85),(R u37 Z1961 37),Z2851⟩,⟨⟨(R Z349 u69 69),Z3954,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u57 (R u27 Z1248 27) 57),(R Z2217 u108 108),(R u57 Z3118 57)⟩,⟨⟨(R u92 (R u76 Z603 76) 92),Z4069,(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,Z1548,Z2420,Z3322⟩,⟨⟨(R u76 Z815 76),Z4159,(R u76 Z815 76),(R u76 Z815 76)⟩,(R u106 (R u100 Z1753 100) 106),(R u20 Z2662 20),Z3614⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3860,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1110 85),Z2011,Z2891⟩,⟨⟨(R u1 Z421 1),Z3975,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),(R u101 Z2316 101),(R u110 Z3200 110)⟩,⟨⟨(R Z670 u69 69),Z4089,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1569,Z2470,Z3408⟩,⟨(R u85 (R u65 Z875 65) 85),(R u100 Z1801 100),(R u37 (R u21 Z2716 21) 37),Z3661⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3882,(R u20 Z147 20),(R u20 Z147 20)⟩,(R u85 Z1166 85),Z2051,(R u57 Z2926 57)⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z3999,(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,(R u85 Z1493 85),(R u110 (R u106 Z2373 106) 110),Z3260⟩,⟨⟨Z749,Z4127,Z749,Z749⟩,Z1608,(R Z2588 u122 122),Z3508⟩,⟨(R Z933 u84 84),(R (R u100 Z1866 100) u108 108),Z2777,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3786,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R u20 Z1015 20) u28 28),(R u101 Z1932 101),Z2824⟩,⟨⟨(R Z298 u69 69),Z3916,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1218,(R (R (R u106 Z2167 106) u108 108) u122 122),(R u121 Z3039 121)⟩,⟨⟨(R Z534 u12 12),Z4040,(R Z534 u12 12),(R Z534 u12 12)⟩,Z1525,Z2402,Z3307⟩,⟨⟨Z793,Z4147,Z793,Z793⟩,(R u37 (R u1 Z1677 1) 37),Z2644,Z3570⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3828,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1078 21),(R u37 Z1974 37),Z2856⟩,⟨⟨Z370,Z3959,Z370,Z370⟩,(R u121 Z1280 121),(R Z2221 u108 108),(R u121 Z3138 121)⟩,⟨⟨Z619,Z4073,Z619,Z619⟩,Z1553,Z2426,Z3327⟩,⟨⟨(R u76 Z821 76),Z4163,(R u76 Z821 76),(R u76 Z821 76)⟩,Z1757,Z2675,Z3618⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3864,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1131 21),Z2026,Z2899⟩,⟨⟨(R u65 Z440 65),Z3979,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u92 (R u76 Z1436 76) 92),(R u110 Z2358 110),Z3225⟩,⟨⟨Z677,Z4094,Z677,Z677⟩,Z1573,Z2488,Z3427⟩,⟨(R u20 Z897 20),Z1811,(R u101 (R u85 Z2742 85) 101),Z3670⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3886,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1170 85),(R u100 Z2055 100),(R u121 Z2935 121)⟩,⟨⟨(R u76 Z496 76),Z4003,(R u76 Z496 76),(R u76 Z496 76)⟩,Z1503,Z2382,Z3291⟩,⟨⟨Z762,Z4131,Z762,Z762⟩,(R (R Z1629 u28 28) u64 64),(R Z2593 u122 122),Z3514⟩,⟨(R u27 (R u20 Z944 20) 27),(R (R u100 Z1870 100) u108 108),Z2792,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3792,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1060 85),(R u101 Z1937 101),Z2837⟩,⟨⟨(R Z323 u5 5),Z3942,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1228,(R u44 Z2177 44),(R u92 Z3087 92)⟩,⟨⟨(R u76 Z545 76),Z4044,(R u76 Z545 76),(R u76 Z545 76)⟩,Z1539,Z2411,Z3312⟩,⟨⟨Z807,Z4151,Z807,Z807⟩,(R u101 (R u65 Z1703 65) 101),Z2648,Z3577⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3832,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1102,(R u101 Z1988 101),Z2863⟩,⟨⟨Z402,Z3964,Z402,Z402⟩,(R (R Z1310 u28 28) u58 58),(R u44 (R (R (R Z2247 u12 12) u36 36) u42 42) 44),Z3167⟩,⟨⟨Z645,Z4077,Z645,Z645⟩,(R u27 Z1558 27),Z2432,Z3335⟩,⟨⟨Z830,Z4167,Z830,Z830⟩,Z1785,(R u100 Z2681 100),Z3637⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3874,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1142 21),(R u100 Z2043 100),Z2907⟩,⟨⟨(R u65 Z450 65),Z3987,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u21 Z1458 21),(R u110 Z2365 110),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R Z696 u46 46),Z4098,(R Z696 u46 46),(R Z696 u46 46)⟩,Z1587,Z2537,Z3452⟩,⟨Z903,(R u100 Z1848 100),Z2764,Z3716⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3899,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,(R u20 Z1189 20),Z2064,(R u121 Z2939 121)⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z4008,(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,Z1510,Z2387,Z3295⟩,⟨⟨Z773,Z4135,Z773,Z773⟩,(R u92 Z1637 92),(R Z2615 u59 59),Z3521⟩,⟨(R u27 Z956 27),(R u101 Z1890 101),Z2797,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3773,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u20 Z992 20),(R u101 Z1896 101),Z2806⟩,⟨⟨Z264,Z3908,Z264,Z264⟩,(R u20 Z1199 20),(R u121 (R u106 Z2096 106) 121),(R u121 Z2944 121)⟩,⟨⟨Z512,Z4013,Z512,Z512⟩,Z1515,Z2392,Z3300⟩,⟨⟨Z780,Z4140,Z780,Z780⟩,(R u92 Z1645 92),Z2627,Z3540⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3817,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1066 85),Z1958,Z2842⟩,⟨⟨Z336,Z3951,Z336,Z336⟩,(R u57 (R u27 Z1239 27) 57),Z2188,(R u57 Z3111 57)⟩,⟨⟨(R u92 (R u76 Z594 76) 92),Z4049,(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,Z1544,Z2416,Z3317⟩,⟨⟨Z812,Z4156,Z812,Z812⟩,(R u100 Z1750 100),(R u20 Z2656 20),Z3602⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3854,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1107 85),(R u101 Z1999 101),(R Z2885 u64 64)⟩,⟨⟨(R u1 Z408 1),Z3972,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1339 u122 122),(R u110 (R u101 Z2310 101) 110),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R Z666 u69 69),Z4086,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1563,(R (R Z2459 u46 46) u64 64),Z3357⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1798 100),(R Z2695 u84 84),Z3645⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3879,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1156 85),(R u100 Z2048 100),(R u57 Z2923 57)⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z3992,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,(R u85 Z1481 85),(R u110 Z2370 110),Z3246⟩,⟨⟨Z718,Z4124,Z718,Z718⟩,(R Z1600 u91 91),(R Z2565 u58 58),Z3465⟩,⟨(R Z930 u84 84),(R u100 Z1857 100),Z2770,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3780,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R u20 Z1011 20) u28 28),(R u37 Z1906 37),Z2814⟩,⟨⟨Z288,Z3913,Z288,Z288⟩,Z1206,(R u121 Z2109 121),(R u121 Z3028 121)⟩,⟨⟨Z530,Z4035,Z530,Z530⟩,Z1519,Z2399,Z3304⟩,⟨⟨Z787,Z4144,Z787,Z787⟩,Z1659,Z2641,Z3566⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3825,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1969 37),Z2852⟩,⟨⟨(R Z350 u69 69),Z3956,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u57 (R u27 Z1251 27) 57),(R Z2218 u108 108),(R u57 Z3124 57)⟩,⟨⟨(R u92 (R u76 Z605 76) 92),Z4070,(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,Z1549,Z2421,Z3323⟩,⟨⟨(R u76 Z816 76),Z4160,(R u76 Z816 76),(R u76 Z816 76)⟩,(R u100 Z1754 100),(R u20 Z2665 20),Z3615⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3861,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1111 85),Z2019,Z2893⟩,⟨⟨Z429,Z3976,Z429,Z429⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),(R u101 Z2317 101),(R u110 Z3204 110)⟩,⟨⟨Z671,Z4090,Z671,Z671⟩,(R u27 Z1570 27),(R u110 Z2475 110),Z3412⟩,⟨Z883,Z1808,(R u37 (R u21 Z2719 21) 37),Z3663⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3883,(R u20 Z153 20),(R u20 Z153 20)⟩,(R u85 Z1167 85),Z2052,(R u57 Z2927 57)⟩,⟨⟨Z491,Z4000,Z491,Z491⟩,Z1496,(R u110 (R u106 Z2374 106) 110),Z3261⟩,⟨⟨Z753,Z4128,Z753,Z753⟩,Z1620,(R Z2589 u122 122),Z3509⟩,⟨Z936,(R u100 Z1867 100),Z2778,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3787,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1049 21),(R u110 (R u101 Z1933 101) 110),Z2829⟩,⟨⟨Z300,Z3917,Z300,Z300⟩,Z1222,Z2170,Z3052⟩,⟨⟨(R u76 Z539 76),Z4041,(R u76 Z539 76),(R u76 Z539 76)⟩,Z1530,Z2404,Z3308⟩,⟨⟨Z797,Z4148,Z797,Z797⟩,(R u37 (R u1 Z1678 1) 37),Z2645,Z3572⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3829,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1080 21),(R u101 Z1985 101),Z2858⟩,⟨⟨Z372,Z3960,Z372,Z372⟩,(R Z1282 u91 91),Z2222,(R u121 Z3143 121)⟩,⟨⟨Z621,Z4074,Z621,Z621⟩,(R u27 Z1554 27),Z2427,Z3328⟩,⟨⟨(R u76 Z822 76),Z4164,(R u76 Z822 76),(R u76 Z822 76)⟩,(R u106 Z1758 106),(R u100 Z2676 100),Z3619⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3866,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1133 21),Z2031,Z2903⟩,⟨⟨(R u65 Z443 65),Z3980,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u92 (R u76 Z1439 76) 92),(R u110 Z2359 110),Z3226⟩,⟨⟨Z683,Z4095,Z683,Z683⟩,Z1577,(R u57 Z2490 57),Z3428⟩,⟨(R u20 Z898 20),Z1817,(R u101 (R u85 Z2745 85) 101),Z3689⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z3896,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,(R u85 Z1171 85),(R u100 Z2056 100),(R u121 Z2936 121)⟩,⟨⟨(R u76 Z497 76),Z4004,(R u76 Z497 76),(R u76 Z497 76)⟩,Z1504,Z2383,Z3292⟩,⟨⟨Z763,Z4132,Z763,Z763⟩,(R (R Z1631 u28 28) u64 64),Z2594,Z3515⟩,⟨(R u27 (R u20 Z945 20) 27),(R u37 Z1874 37),Z2793,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3793,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1061 85),(R u101 Z1938 101),Z2838⟩,⟨⟨Z331,Z3944,Z331,Z331⟩,(R Z1229 u84 84),(R u44 Z2179 44),(R u92 Z3096 92)⟩,⟨⟨(R u76 Z547 76),Z4045,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1540,Z2412,Z3313⟩,⟨⟨(R u76 Z808 76),Z4152,(R u76 Z808 76),(R u76 Z808 76)⟩,(R u101 (R u65 Z1704 65) 101),Z2649,Z3578⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3833,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1103 85),(R u101 Z1995 101),(R Z2880 u64 64)⟩,⟨⟨Z403,Z3966,Z403,Z403⟩,(R (R Z1311 u28 28) u58 58),(R u44 (R (R (R Z2249 u12 12) u36 36) u42 42) 44),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨Z647,Z4078,Z647,Z647⟩,(R u27 Z1559 27),Z2434,Z3337⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1787 u36 36),Z2684,Z3639⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3875,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1143 21),(R u100 Z2044 100),Z2908⟩,⟨⟨Z455,Z3988,Z455,Z455⟩,(R u21 Z1462 21),(R u110 (R u106 Z2366 106) 110),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z697 u46 46),Z4099,(R Z697 u46 46),(R Z697 u46 46)⟩,Z1588,Z2541,Z3454⟩,⟨Z908,(R u100 Z1850 100),Z2765,Z3718⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3901,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,Z1191,(R u57 Z2076 57),(R u121 Z2940 121)⟩,⟨⟨(R u106 (R u76 Z501 76) 106),Z4009,(R u106 (R u76 Z501 76) 106),(R u106 (R u76 Z501 76) 106)⟩,Z1511,Z2388,Z3296⟩,⟨⟨Z775,Z4136,Z775,Z775⟩,(R u92 Z1638 92),(R Z2616 u59 59),Z3522⟩,⟨(R (R Z983 u84 84) u91 91),(R u101 Z1891 101),Z2798,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3775,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u20 Z993 20),(R u101 Z1898 101),Z2811⟩,⟨⟨Z284,Z3909,Z284,Z284⟩,(R u20 Z1200 20),(R u121 (R u106 Z2100 106) 121),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u27 Z524 27),Z4014,(R u27 Z524 27),(R u27 Z524 27)⟩,Z1516,Z2394,Z3301⟩,⟨⟨Z781,Z4141,Z781,Z781⟩,(R u92 Z1650 92),Z2630,Z3545⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3820,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1068 85),(R u37 Z1959 37),Z2849⟩,⟨⟨Z343,Z3952,Z343,Z343⟩,(R u57 Z1242 57),(R Z2196 u59 59),(R u57 Z3112 57)⟩,⟨⟨(R u92 (R u76 Z597 76) 92),Z4065,(R u92 (R u76 Z597 76) 92),(R u92 (R u76 Z597 76) 92)⟩,Z1545,Z2417,Z3318⟩,⟨⟨Z813,Z4157,Z813,Z813⟩,(R u100 Z1751 100),Z2658,Z3606⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3858,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1108 85),(R u101 Z2000 101),Z2886⟩,⟨⟨(R u1 Z411 1),Z3973,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),(R u110 (R u101 Z2311 101) 110),(R u110 Z3192 110)⟩,⟨⟨(R Z668 u69 69),Z4087,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u27 Z1565 27),(R u110 Z2463 110),Z3359⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z1799 100),Z2700,Z3649⟩⟩,⟨⟨⟨Z139,Z3880,Z139,Z139⟩,(R u85 Z1157 85),(R u100 Z2049 100),(R u57 Z2924 57)⟩,⟨⟨(R u76 Z486 76),Z3997,(R u76 Z486 76),(R u76 Z486 76)⟩,(R u85 Z1487 85),(R u110 Z2371 110),Z3258⟩,⟨⟨Z724,Z4125,Z724,Z724⟩,(R Z1601 u91 91),(R Z2567 u58 58),Z3467⟩,⟨(R Z931 u84 84),(R u100 Z1860 100),Z2771,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3783,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R u20 Z1013 20) u28 28),(R u37 Z1908 37),Z2815⟩,⟨⟨Z290,Z3914,Z290,Z290⟩,Z1216,(R u110 (R u106 Z2150 106) 110),(R u121 Z3036 121)⟩,⟨⟨(R u27 Z531 27),Z4036,(R u27 Z531 27),(R u27 Z531 27)⟩,Z1520,Z2400,Z3305⟩,⟨⟨Z791,Z4145,Z791,Z791⟩,(R u37 (R u1 Z1666 1) 37),Z2642,Z3568⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3826,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1076,(R u37 Z1970 37),Z2853⟩,⟨⟨(R Z352 u69 69),Z3957,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u121 Z1268 121),(R Z2219 u108 108),(R u121 Z3132 121)⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4071,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,Z1550,Z2424,Z3325⟩,⟨⟨Z817,Z4161,Z817,Z817⟩,(R u106 Z1755 106),(R Z2668 u36 36),Z3616⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3862,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1112 85),Z2020,Z2894⟩,⟨⟨(R u65 Z434 65),Z3977,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u92 (R u76 Z1432 76) 92),(R u101 Z2320 101),(R Z3206 u122 122)⟩,⟨⟨Z672,Z4092,Z672,Z672⟩,(R u27 Z1571 27),(R u110 Z2476 110),Z3417⟩,⟨(R u20 Z894 20),Z1809,(R u37 (R u21 Z2720 21) 37),Z3665⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3884,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R u85 Z1168 85),Z2053,(R u57 Z2928 57)⟩,⟨⟨(R u106 Z492 106),Z4001,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1500,(R u110 Z2375 110),Z3262⟩,⟨⟨Z754,Z4129,Z754,Z754⟩,(R Z1627 u28 28),(R Z2591 u122 122),Z3510⟩,⟨(R u27 (R u20 Z941 20) 27),(R (R u100 Z1868 100) u108 108),Z2790,Z3730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3789,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1053 21),(R u101 Z1934 101),Z2830⟩,⟨⟨Z305,Z3940,Z305,Z305⟩,Z1223,(R u44 Z2172 44),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R u76 Z542 76),Z4042,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1532,Z2406,Z3309⟩,⟨⟨(R u76 Z804 76),Z4149,(R u76 Z804 76),(R u76 Z804 76)⟩,(R u101 (R u65 Z1692 65) 101),Z2646,Z3574⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3830,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1081 21),(R u101 Z1986 101),Z2859⟩,⟨⟨Z400,Z3961,Z400,Z400⟩,Z1288,(R u44 Z2229 44),(R u121 Z3144 121)⟩,⟨⟨Z622,Z4075,Z622,Z622⟩,Z1556,Z2428,Z3331⟩,⟨⟨Z823,Z4165,Z823,Z823⟩,Z1765,Z2678,Z3620⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3868,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1140 21),(R Z2033 u36 36),Z2904⟩,⟨⟨(R u65 Z446 65),Z3983,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u92 (R (R Z1442 u84 84) u91 91) 92),(R u110 (R u106 Z2361 106) 110),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R Z694 u46 46),Z4096,(R Z694 u46 46),(R Z694 u46 46)⟩,Z1582,Z2511,Z3430⟩,⟨(R u20 Z899 20),(R u100 Z1845 100),(R u101 (R u85 Z2746 85) 101),Z3690⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3897,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1182,Z2057,(R u121 Z2937 121)⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z4006,(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,Z1506,Z2385,Z3293⟩,⟨⟨Z771,Z4133,Z771,Z771⟩,(R (R Z1632 u28 28) u64 64),Z2606,Z3517⟩,⟨(R u20 Z946 20),(R u37 (R Z1888 u5 5) 37),Z2794,Z3756⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3797,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1062 85),(R u110 (R u101 Z1939 101) 110),Z2839⟩,⟨⟨Z333,Z3946,Z333,Z333⟩,(R Z1230 u84 84),Z2181,(R (R Z3099 u108 108) u122 122)⟩,⟨⟨Z551,Z4046,Z551,Z551⟩,Z1541,Z2413,Z3314⟩,⟨⟨(R u76 Z809 76),Z4153,(R u76 Z809 76),(R u76 Z809 76)⟩,Z1712,(R u20 Z2651 20),Z3579⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3835,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1104 85),(R u101 Z1996 101),(R Z2881 u64 64)⟩,⟨⟨Z404,Z3967,Z404,Z404⟩,(R (R Z1312 u28 28) u58 58),(R u37 Z2296 37),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z648,Z4083,Z648,Z648⟩,(R u27 Z1560 27),Z2435,Z3339⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1788 u36 36),(R u100 Z2685 100),Z3641⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3876,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1144 21),Z2045,Z2909⟩,⟨⟨Z459,Z3989,Z459,Z459⟩,(R u21 Z1467 21),(R u110 (R u106 Z2367 106) 110),(R Z3237 u59 59)⟩,⟨⟨(R u110 Z701 110),Z4100,(R u110 Z701 110),(R u110 Z701 110)⟩,Z1589,Z2560,Z3456⟩,⟨Z927,(R u100 Z1851 100),Z2766,Z3719⟩⟩,⟨⟨⟨Z247,Z3903,Z247,Z247⟩,(R u20 Z1193 20),(R u57 Z2080 57),(R u121 Z2941 121)⟩,⟨⟨Z502,Z4010,Z502,Z502⟩,Z1512,Z2389,Z3297⟩,⟨⟨Z776,Z4137,Z776,Z776⟩,(R u92 Z1639 92),(R Z2618 u59 59),Z3524⟩,⟨(R (R Z984 u84 84) u91 91),(R u101 Z1892 101),Z2802,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3776,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u20 Z996 20),(R u101 (R Z1904 u69 69) 101),Z2812⟩,⟨⟨Z286,Z3910,Z286,Z286⟩,(R u20 Z1201 20),(R u121 Z2102 121),(R u121 Z3026 121)⟩,⟨⟨(R u27 Z528 27),Z4015,(R u27 Z528 27),(R u27 Z528 27)⟩,Z1517,Z2395,Z3302⟩,⟨⟨Z785,Z4142,Z785,Z785⟩,(R u92 Z1651 92),Z2636,Z3563⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3821,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1069 85),(R u37 Z1960 37),Z2850⟩,⟨⟨Z344,Z3953,Z344,Z344⟩,(R u57 Z1245 57),Z2214,(R u57 Z3117 57)⟩,⟨⟨(R u92 (R u76 Z599 76) 92),Z4066,(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,Z1547,Z2418,Z3321⟩,⟨⟨(R u76 Z814 76),Z4158,(R u76 Z814 76),(R u76 Z814 76)⟩,(R u106 (R u100 Z1752 100) 106),(R u20 Z2660 20),Z3613⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3859,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1109 85),Z2009,Z2887⟩,⟨⟨(R u1 Z417 1),Z3974,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),(R u101 Z2313 101),(R u110 Z3198 110)⟩,⟨⟨(R Z669 u69 69),Z4088,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u27 Z1566 27),(R u110 Z2464 110),Z3385⟩,⟨(R u85 (R u65 Z873 65) 85),(R u100 Z1800 100),(R u37 (R u21 Z2710 21) 37),Z3651⟩⟩,⟨⟨⟨Z141,Z3881,Z141,Z141⟩,(R u85 Z1158 85),(R u100 Z2050 100),(R u57 Z2925 57)⟩,⟨⟨(R u76 Z488 76),Z3998,(R u76 Z488 76),(R u76 Z488 76)⟩,(R u85 Z1490 85),(R u110 (R u106 Z2372 106) 110),Z3259⟩,⟨⟨Z747,Z4126,Z747,Z747⟩,Z1606,Z2580,Z3488⟩,⟨(R Z932 u84 84),(R (R u100 Z1865 100) u108 108),Z2776,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3784,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R u20 Z1014 20) u28 28),(R u37 Z1911 37),Z2823⟩,⟨⟨(R Z297 u69 69),Z3915,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1217,(R u110 (R u106 Z2161 106) 110),(R u121 Z3037 121)⟩,⟨⟨(R u27 Z532 27),Z4037,(R u27 Z532 27),(R u27 Z532 27)⟩,Z1524,Z2401,Z3306⟩,⟨⟨Z792,Z4146,Z792,Z792⟩,(R u37 (R u1 Z1672 1) 37),Z2643,Z3569⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3827,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1077 21),(R u37 Z1972 37),Z2855⟩,⟨⟨Z353,Z3958,Z353,Z353⟩,(R u121 Z1271 121),(R Z2220 u108 108),(R u121 Z3137 121)⟩,⟨⟨Z618,Z4072,Z618,Z618⟩,Z1552,Z2425,Z3326⟩,⟨⟨(R u76 Z820 76),Z4162,(R u76 Z820 76),(R u76 Z820 76)⟩,(R u106 Z1756 106),Z2674,Z3617⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3863,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1130 21),Z2025,Z2898⟩,⟨⟨(R u65 Z437 65),Z3978,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u92 Z1433 92),(R u110 (R u106 Z2356 106) 110),Z3211⟩,⟨⟨Z674,Z4093,Z674,Z674⟩,(R u27 Z1572 27),(R Z2486 u108 108),Z3425⟩,⟨(R u20 Z896 20),Z1810,(R u101 (R u85 Z2736 85) 101),Z3668⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3885,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1169 85),(R u100 Z2054 100),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u106 Z495 106),Z4002,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1501,(R u110 Z2379 110),Z3263⟩,⟨⟨Z756,Z4130,Z756,Z756⟩,(R (R Z1628 u28 28) u64 64),(R Z2592 u122 122),Z3512⟩,⟨(R u20 Z943 20),(R (R u100 Z1869 100) u108 108),Z2791,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3791,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u110 (R u101 Z1936 101) 110),Z2832⟩,⟨⟨Z308,Z3941,Z308,Z308⟩,Z1224,(R u44 Z2175 44),(R u92 Z3085 92)⟩,⟨⟨(R u76 Z543 76),Z4043,(R u76 Z543 76),(R u76 Z543 76)⟩,Z1533,Z2409,Z3310⟩,⟨⟨Z806,Z4150,Z806,Z806⟩,(R u101 (R u65 Z1698 65) 101),Z2647,Z3575⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3831,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1085 21),(R u101 Z1987 101),Z2862⟩,⟨⟨Z401,Z3962,Z401,Z401⟩,Z1305,(R u44 (R (R (R Z2245 u12 12) u36 36) u42 42) 44),Z3158⟩,⟨⟨(R Z644 u5 5),Z4076,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1557,Z2430,Z3333⟩,⟨⟨Z827,Z4166,Z827,Z827⟩,Z1782,(R u100 Z2679 100),Z3635⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3873,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1141 21),(R u100 Z2042 100),Z2906⟩,⟨⟨(R u65 Z449 65),Z3984,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u21 Z1449 21),(R u110 (R u106 Z2362 106) 110),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R Z695 u46 46),Z4097,(R Z695 u46 46),(R Z695 u46 46)⟩,Z1583,(R u121 Z2516 121),Z3447⟩,⟨Z901,(R u100 Z1847 100),Z2753,Z3694⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3898,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u20 Z1187 20),Z2061,(R u121 Z2938 121)⟩,⟨⟨(R u76 Z499 76),Z4007,(R u76 Z499 76),(R u76 Z499 76)⟩,Z1507,Z2386,Z3294⟩,⟨⟨Z772,Z4134,Z772,Z772⟩,(R u92 Z1633 92),Z2607,Z3519⟩,⟨(R u27 Z954 27),(R u101 Z1889 101),Z2796,Z3758⟩⟩⟩,⟨⟨⟨⟨Z35,Z3810,Z35,Z35⟩,(R u85 Z1064 85),(R u110 (R u101 Z1940 101) 110),Z2840⟩,⟨⟨Z334,Z3947,Z334,Z334⟩,(R Z1231 u84 84),Z2183,Z3105⟩,⟨⟨Z556,Z4047,Z556,Z556⟩,Z1542,Z2414,Z3315⟩,⟨⟨(R u76 Z810 76),Z4154,(R u76 Z810 76),(R u76 Z810 76)⟩,(R (R Z1734 u36 36) u42 42),Z2652,Z3591⟩⟩,⟨⟨⟨Z87,Z3840,Z87,Z87⟩,(R u85 Z1105 85),(R u101 Z1997 101),(R Z2883 u64 64)⟩,⟨⟨Z405,Z3968,Z405,Z405⟩,(R Z1313 u58 58),(R Z2299 u46 46),(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨Z656,Z4084,Z656,Z656⟩,Z1561,(R u44 Z2442 44),Z3341⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1796 100),(R u100 Z2687 100),Z3642⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3877,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1145 21),Z2046,Z2910⟩,⟨⟨Z465,Z3990,Z465,Z465⟩,Z1470,(R u110 (R u106 Z2368 106) 110),Z3239⟩,⟨⟨(R u110 Z713 110),Z4101,(R u110 Z713 110),(R u110 Z713 110)⟩,Z1595,(R Z2562 u58 58),Z3458⟩,⟨Z928,(R u100 Z1854 100),Z2767,Z3721⟩⟩,⟨⟨⟨Z261,Z3904,Z261,Z261⟩,(R u20 Z1195 20),(R u57 Z2083 57),(R u121 Z2942 121)⟩,⟨⟨(R u106 Z503 106),Z4011,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1513,Z2390,Z3298⟩,⟨⟨Z777,Z4138,Z777,Z777⟩,Z1642,(R Z2619 u59 59),Z3525⟩,⟨(R Z985 u84 84),(R u101 Z1894 101),Z2803,Z3763⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
