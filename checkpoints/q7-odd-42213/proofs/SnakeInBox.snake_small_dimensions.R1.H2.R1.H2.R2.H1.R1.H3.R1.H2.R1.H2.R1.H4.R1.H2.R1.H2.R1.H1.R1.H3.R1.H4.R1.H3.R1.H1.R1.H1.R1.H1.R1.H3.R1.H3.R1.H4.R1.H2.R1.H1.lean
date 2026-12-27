import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s2695527 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 92369177608216) (lf 57349) (lf 57349)) (lf 55528894308389) (lf 1728707) (lf 132507192058063)) (node (node (lf 84122371432581) (lf 1335403) (lf 84122371432581) (lf 84122371432581)) (lf 1417379) (lf 12322920481182758518798) (lf 1153060609606910140)) (node (node (lf 12147925139) (lf 126458199326806) (lf 12147925139) (lf 12147925139)) (lf 132503030800529) (lf 2039961) (lf 3309863)) (node (lf 102814874558611) (lf 4094124059) (lf 1062977070777794724) (lf 3342685))) (node (node (node (lf 872488965) (lf 10940022812) (lf 872488965) (lf 872488965)) (lf 8412526037914533249156) (lf 6912794631) (lf 132507192107185)) (node (node (lf 112710479093893) (lf 11275165736) (lf 112710479093893) (lf 112710479093893)) (lf 12684992677) (lf 6510223437) (lf 141303889133792)) (node (node (lf 17044108140551) (lf 131956697071716) (lf 17044108140551) (lf 17044108140551)) (lf 103916265447603) (lf 68725987057693) (lf 3375413)) (node (lf 103914386186389) (lf 4094074909) (lf 1071984270166769830) (lf 3285391))) (node (node (node (lf 1006706695) (lf 98966650126366) (lf 1006706695) (lf 1006706695)) (lf 127005338443943) (lf 180325276221448) (lf 1859763)) (node (node (lf 10035389090457605734408) (lf 138550545711156) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 7449600047) (lf 1080978823360118928) (lf 3383707)) (node (node (lf 87421443301511) (lf 138555109113976) (lf 87421443301511) (lf 87421443301511)) (lf 170428463505446) (lf 9298167940976811278492) (lf 3506497)) (node (lf 105014032031895) (lf 1564735) (lf 1925227) (lf 3187075))) (node (node (node (lf 13356032135) (lf 12214255651) (lf 13356032135) (lf 13356032135)) (lf 1333091880732491784) (lf 7315628109) (lf 16980598971)) (node (node (lf 12013723795) (lf 15301640259) (lf 12013723795) (lf 12013723795)) (lf 7583703087) (lf 1761367) (lf 3473689)) (node (lf 153933305790484) (lf 101717107974297) (lf 15101304993) (lf 3195211)) (node (lf 123705863938201) (lf 105015642808479) (lf 139104127590605) (lf 100065222246416)))) (node (node (node (node (lf 9518817198302440767492) (lf 13087473688) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88255274414894044026257412) (lf 6778560517) (lf 1080995317913600174)) (node (node (lf 684626317392527492) (lf 16643981347) (lf 684626317392527492) (lf 684626317392527492)) (lf 1532079) (lf 14027448463) (lf 3129454)) (node (node (lf 99516071190661) (lf 136353804124246) (lf 99516071190661) (lf 99516071190661)) (lf 1080961229026295952) (lf 190221686366234) (lf 3457321)) (node (lf 981886983818403986) (lf 12685107355) (lf 196819964190758) (lf 3440993))) (node (node (node (lf 4630683653) (lf 13087506460) (lf 4630683653) (lf 4630683653)) (lf 56628003282983) (lf 127008023109831) (lf 132507057660081)) (node (node (lf 9961593105864873598982) (lf 138549740404776) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 15906349229) (lf 6510223377) (lf 3219847)) (node (node (lf 47830433718279) (lf 15772467302) (lf 47830433718279) (lf 47830433718279)) (lf 103916265447589) (lf 14832853149) (lf 3522869)) (node (lf 8117414157133615939732) (lf 8389107741) (lf 128108608659625) (lf 3441009))) (node (node (node (lf 1543626759) (lf 117658348077086) (lf 1543626759) (lf 1543626759)) (lf 100617059360903) (lf 1695949) (lf 991333)) (node (node (lf 7674566190327676371080) (lf 123157516910646) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16040468655) (lf 14698602707) (lf 3326223)) (node (lf 118207768879239) (lf 101717107957927) (lf 122609976598687) (lf 3227973)) (node (lf 8191075032088930599054) (lf 4228309039) (lf 1958123) (lf 3383707))) (node (node (node (lf 1677795335) (lf 1335363) (lf 1677795335) (lf 1677795335)) (lf 101716705222823) (lf 14832738501) (lf 8389369917)) (node (node (lf 15944596496403) (lf 876611) (lf 15944596496403) (lf 15944596496403)) (lf 7583703085) (lf 188022327394326) (lf 3375389)) (node (lf 10805780631) (lf 136901614297241) (lf 15504023779) (lf 3342667)) (node (lf 1335331) (lf 105015575691422) (lf 8855504637150434525356) (lf 123154966773776)))) (node (node (node (node (lf 1597573) (lf 126454038577176) (lf 1597573) (lf 1597573)) (lf 99517145063557) (lf 125907840311429) (lf 62129856716849)) (node (node (lf 1155085) (lf 98967321215016) (lf 1155085) (lf 1155085)) (lf 1053944579064430754) (lf 16040845519) (lf 25636487230)) (node (node (lf 10537312389) (lf 15033262176) (lf 10537312389) (lf 10537312389)) (lf 12148170899) (lf 16846119067) (lf 3195179)) (node (lf 51131384569883) (lf 12550824091) (lf 131407277777095) (lf 3539297))) (node (node (node (lf 11074084997) (lf 126454307012636) (lf 11074084997) (lf 11074084997)) (lf 30239724199943) (lf 1035945575865442498) (lf 8892402629997261095088)) (node (node (lf 113810124972175) (lf 117659824472116) (lf 113810124972175) (lf 113810124972175)) (lf 3288719399) (lf 132506252353743) (lf 3293443)) (node (node (lf 47830836371463) (lf 16107044971) (lf 47830836371463) (lf 47830836371463)) (lf 846777897163571364) (lf 15101304989) (lf 3506487)) (node (lf 1302559) (lf 139100906021021) (lf 136905372803301) (lf 3539313))) (node (node (node (lf 4765048839) (lf 15771877406) (lf 4765048839) (lf 4765048839)) (lf 6715398561535624495238) (lf 1794255) (lf 827445)) (node (node (lf 7674638256168252833928) (lf 15772074038) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819226767) (lf 1728709) (lf 3277077)) (node (lf 118209782145171) (lf 105015642841255) (lf 193520556802128) (lf 3227975)) (node (lf 8191210140077751713934) (lf 516143) (lf 68727060930661) (lf 3539327))) (node (node (node (lf 2751537157) (lf 15033172003) (lf 2751537157) (lf 2751537157)) (lf 8560118009301034123428) (lf 15906480269) (lf 139105067180253)) (node (node (lf 29138736029701) (lf 16107044931) (lf 29138736029701) (lf 29138736029701)) (lf 7583703057) (lf 999917328870719638) (lf 3359007)) (node (lf 6789122479188201341064) (lf 136901614182553) (lf 130307766132933) (lf 3424599)) (node (lf 1368227) (lf 175926021685296) (lf 7584211047) (lf 15771762704)))) (node (node (node (node (lf 1335443) (lf 136349643374616) (lf 1335443) (lf 1335443)) (lf 125905692565637) (lf 5839118407) (lf 1657386792661942320)) (node (node (lf 95118293082253) (lf 117659019165736) (lf 95118293082253) (lf 95118293082253)) (lf 4094009381) (lf 1712209) (lf 141303956250849)) (node (node (lf 1237015) (lf 138553498501216) (lf 1237015) (lf 1237015)) (lf 6863008549520194945170) (lf 53332555816989) (lf 3326251)) (node (lf 10478020865789331144716) (lf 4094124085) (lf 131407143297191) (lf 3506535))) (node (node (node (lf 11074183301) (lf 138548935098396) (lf 11074183301) (lf 11074183301)) (lf 88859811084653856798556166) (lf 180325276237892) (lf 2056419)) (node (node (lf 113811198828687) (lf 12080472116) (lf 113811198828687) (lf 113811198828687)) (lf 4228243495) (lf 123709085556881) (lf 3449251)) (node (node (lf 84023517546408279781031942) (lf 16912449643) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 846777897163456660) (lf 16980353229) (lf 3375425)) (node (lf 88521357582479) (lf 139100905906333) (lf 1080992019110461608) (lf 3449251))) (node (node (node (lf 11208351879) (lf 11274616867) (lf 11208351879) (lf 11208351879)) (lf 10920688686960707141640) (lf 1679437) (lf 17249018041)) (node (node (lf 1812127763) (lf 14362001475) (lf 1812127763) (lf 1812127763)) (lf 1450033) (lf 1810581) (lf 3293463)) (node (lf 118209782145159) (lf 828762948696850582) (lf 17248821471) (lf 3457353)) (node (lf 88521357598865) (lf 4228309039) (lf 132507057823949) (lf 9663963152))) (node (node (node (lf 2751668233) (lf 15435874339) (lf 2751668233) (lf 2751668233)) (lf 8560118009301034107016) (lf 7449747535) (lf 141304224653501)) (node (node (lf 99516071190675) (lf 16912449603) (lf 99516071190675) (lf 99516071190675)) (lf 132503030849681) (lf 16711950551) (lf 3309861)) (node (lf 10404369013426501148690) (lf 1116994424628641944) (lf 1062977070778040516) (lf 3359067)) (node (lf 29140078370853) (lf 565315) (lf 7449927759) (lf 85772107743256))))) (node (node (node (node (node (lf 286725) (lf 98966247473176) (lf 286725) (lf 286725)) (lf 55528088969221) (lf 1859779) (lf 132507192058031)) (node (node (lf 92918464454789) (lf 1925283) (lf 92918464454789) (lf 92918464454789)) (lf 1532077) (lf 14027448519) (lf 1153060609606779068)) (node (node (lf 86321931657349) (lf 14362173526) (lf 86321931657349) (lf 86321931657349)) (lf 797232803100295312) (lf 136354475983000) (lf 3326247)) (node (lf 120407194820755) (lf 4228341787) (lf 1892455) (lf 3318163))) (node (node (node (lf 1409359877) (lf 92369446043676) (lf 1409359877) (lf 1409359877)) (lf 8412526040113556504708) (lf 56630687948871) (lf 141303419363505)) (node (node (lf 112711552966797) (lf 15771959336) (lf 112711552966797) (lf 112711552966797)) (lf 11611185293) (lf 7583965261) (lf 3162371)) (node (node (lf 30238650343447) (lf 136354743648356) (lf 30238650343447) (lf 30238650343447)) (lf 101716973740181) (lf 12839492372788972978204) (lf 3391797)) (node (lf 103914386186381) (lf 8389107765) (lf 1071983720075411622) (lf 3309935))) (node (node (node (lf 1543577607) (lf 100066161770526) (lf 1543577607) (lf 1543577607)) (lf 100616656707719) (lf 647245) (lf 1728691)) (node (node (lf 97316510998665) (lf 12214362166) (lf 97316510998665) (lf 97316510998665)) (lf 11879702695) (lf 1761491) (lf 3293453)) (node (lf 100615985504407) (lf 170428463505430) (lf 123710025195679) (lf 3522881)) (node (lf 122606218076311) (lf 4228341815) (lf 893035) (lf 3219847))) (node (node (node (lf 7305658333200028598407) (lf 12215148598) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 97318121824421) (lf 14027432133) (lf 16846119099)) (node (node (lf 14161207443) (lf 15302418532) (lf 14161207443) (lf 14161207443)) (lf 3288703017) (lf 22951944262) (lf 3490073)) (node (lf 1261021641035644936) (lf 136901614297269) (lf 17248821457) (lf 3244363)) (node (lf 123705863938193) (lf 105015844192430) (lf 139104127590573) (lf 9664225296)))) (node (node (node (node (lf 1106053) (lf 117657945423896) (lf 1106053) (lf 1106053)) (lf 99517413531813) (lf 11953940561512599404548) (lf 1076488969238724782)) (node (node (lf 756688309476966532) (lf 16644333688) (lf 756688309476966532) (lf 756688309476966532)) (lf 1925295) (lf 14966972615) (lf 25636487230)) (node (node (lf 10268876933) (lf 138552827412566) (lf 10268876933) (lf 10268876933)) (lf 1080961228892078224) (lf 16846135515) (lf 3506473)) (node (lf 981886983952621714) (lf 16845873339) (lf 196819494158374) (lf 3473761))) (node (node (node (lf 4630814725) (lf 117658213859356) (lf 4630814725) (lf 4630814725)) (lf 30239321546759) (lf 118211393151111) (lf 141303419314353)) (node (node (lf 87420906365063) (lf 100067638165556) (lf 87420906365063) (lf 87420906365063)) (lf 15906218125) (lf 7583965201) (lf 3227907)) (node (node (lf 47832447000599) (lf 131956831289446) (lf 47832447000599) (lf 47832447000599)) (lf 103916265447573) (lf 139103053766813) (lf 3359031)) (node (lf 8117414157133615939724) (lf 95509714816837451367415836) (lf 136905372803303) (lf 3457393))) (node (node (node (lf 2617368583) (lf 123155906297886) (lf 2617368583) (lf 2617368583)) (lf 127005875364007) (lf 1679555) (lf 991285)) (node (node (lf 7674638247921714299016) (lf 125356540198966) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12819226791) (lf 14430134419) (lf 3440913)) (node (lf 118209782161559) (lf 105015777091751) (lf 1008928926708973774) (lf 3293509)) (node (lf 8191210140627843104918) (lf 4228309023) (lf 1925347) (lf 3441023))) (node (node (node (lf 2751537159) (lf 1597603) (lf 2751537159) (lf 2751537159)) (lf 128104984289447) (lf 15906480325) (lf 68726792364093)) (node (node (lf 29138736029715) (lf 1925187) (lf 29138736029715) (lf 29138736029715)) (lf 3288670225) (lf 14967038103) (lf 3391773)) (node (lf 10268893321) (lf 101716973658265) (lf 8634112179769926238370) (lf 3359055)) (node (lf 303139) (lf 175926021685296) (lf 9298240007368015970476) (lf 125353990062096)))) (node (node (node (node (lf 1204359) (lf 10201423896) (lf 1204359) (lf 1204359)) (lf 125906229469349) (lf 15369543813) (lf 1657386792662171728)) (node (node (lf 9887797121270329483268) (lf 100066832859176) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1417261) (lf 14966972559) (lf 141304224751857)) (node (node (lf 12147990677) (lf 15772418144) (lf 12147990677) (lf 12147990677)) (lf 12550856883) (lf 9224371956933029675162) (lf 3244331)) (node (lf 33537050976269) (lf 16845856923) (lf 131407277777063) (lf 3359079))) (node (node (node (lf 13221568645) (lf 15771861020) (lf 13221568645) (lf 13221568645)) (lf 56628540203047) (lf 963883583311200390) (lf 9445818464107209818288)) (node (node (lf 113811198713999) (lf 123157382692916) (lf 113811198713999) (lf 113811198713999)) (lf 4228259887) (lf 123709085573265) (lf 3318163)) (node (node (lf 47832447049751) (lf 16108052592) (lf 47832447049751) (lf 47832447049751)) (lf 846777897163571348) (lf 139103322218701) (lf 3522871)) (node (lf 1288063580369010710) (lf 103915996946589) (lf 132506789388457) (lf 3252619))) (node (node (node (lf 10134560903) (lf 131951999451166) (lf 10134560903) (lf 10134560903)) (lf 8486285992611741450374) (lf 1925327) (lf 2039929)) (node (node (lf 1204243) (lf 131953610063926) (lf 1204243) (lf 1204243)) (lf 16040583343) (lf 1728661) (lf 3326229)) (node (lf 100615985488007) (lf 105015642742935) (lf 23623114844) (lf 3293511)) (node (lf 88521357631641) (lf 516127) (lf 62129722662989) (lf 83572547584016))) (node (node (node (lf 22541666230281) (lf 15033720928) (lf 22541666230281) (lf 22541666230281)) (lf 8560081976655523119240) (lf 8707854109071898083468) (lf 139105067180221)) (node (node (lf 10182728842672787832836) (lf 16107724912) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 91882494582086001678942224) (lf 1843415) (lf 3490079)) (node (lf 1269787) (lf 833265998702641304) (lf 130307766132901) (lf 3473751)) (node (lf 1466531) (lf 21475344432) (lf 62129856897071) (lf 131951059927056)))) (node (node (node (node (lf 1597587) (lf 138548666662936) (lf 1597587) (lf 1597587)) (lf 125906229436549) (lf 6912860231) (lf 1657386792527724592)) (node (node (lf 112710479126669) (lf 123156577386536) (lf 112710479126669) (lf 112710479126669)) (lf 11879686309) (lf 6510223439) (lf 141304157634800)) (node (node (lf 17044108140563) (lf 126459138850916) (lf 17044108140563) (lf 17044108140563)) (lf 1482805) (lf 68725718605853) (lf 3178801)) (node (lf 10478164998020038606868) (lf 4094124061) (lf 1071984270166999238) (lf 3539303))) (node (node (node (lf 13221798021) (lf 10603487262) (lf 13221798021) (lf 13221798021)) (lf 88859811120685952352403462) (lf 1477224662940811272) (lf 2056403)) (node (node (lf 927837191354310790) (lf 15772057652) (lf 927837191354310790) (lf 927837191354310790)) (lf 3154436111) (lf 132505178579089) (lf 3482023)) (node (node (lf 87421443301523) (lf 16913358972) (lf 87421443301523) (lf 87421443301523)) (lf 1499191) (lf 14832738461) (lf 3408193)) (node (lf 105014166282391) (lf 851282596235411612) (lf 1117020816129425576) (lf 3473785))) (node (node (node (lf 13355835527) (lf 11275624488) (lf 13355835527) (lf 13355835527)) (lf 1333091880732508196) (lf 5436448837) (lf 16712016057)) (node (node (lf 10134659219) (lf 14362894422) (lf 10134659219) (lf 10134659219)) (lf 3288719401) (lf 1613973) (lf 3375385)) (node (lf 7895918115861830975622) (lf 855785096552431766) (lf 15101321377) (lf 3490121)) (node (lf 123705863954585) (lf 4228309023) (lf 132507057823917) (lf 10939924496))) (node (node (node (lf 84122371432583) (lf 15436374118) (lf 84122371432583) (lf 84122371432583)) (lf 385069) (lf 5436465167) (lf 141304224522429)) (node (node (lf 10268876947) (lf 16913031292) (lf 10268876947) (lf 10268876947)) (lf 97318390276241) (lf 16711868569) (lf 3326245)) (node (lf 87421711769747) (lf 1116994424494424216) (lf 1062977070778040484) (lf 3178845)) (node (lf 24741763391493) (lf 581699) (lf 7449927727) (lf 86871619387416))))) (node (node (node (node (node (lf 155655) (lf 100065759117336) (lf 155655) (lf 155655)) (lf 55528894341157) (lf 1613893) (lf 132507191861423)) (node (node (lf 92919001325701) (lf 16107044899) (lf 92919001325701) (lf 92919001325701)) (lf 1925293) (lf 14966989007) (lf 1139548160517701820)) (node (node (lf 99516339658901) (lf 15772336214) (lf 99516339658901) (lf 99516339658901)) (lf 1080961229026328744) (lf 1794139) (lf 3375401)) (node (lf 120409073901723) (lf 12819341499) (lf 61029808136231) (lf 3375457))) (node (node (node (lf 4630585349) (lf 98966515908636) (lf 4630585349) (lf 4630585349)) (lf 1368103) (lf 56630687883271) (lf 132507057856721)) (node (node (lf 918828892453707908) (lf 131952670539816) (lf 918828892453707908) (lf 918828892453707908)) (lf 15906218149) (lf 62128917192781) (lf 3187075)) (node (node (lf 47830836387863) (lf 138553766936676) (lf 47830836387863) (lf 47830836387863)) (lf 103915996995749) (lf 15101305051) (lf 3424565)) (node (lf 6936696433977169445004) (lf 4094009373) (lf 132506789404901) (lf 3342703))) (node (node (node (lf 2617319431) (lf 10603749406) (lf 2617319431) (lf 2617319431)) (lf 127005875314855) (lf 745551) (lf 137454121795762)) (node (node (lf 97317584773257) (lf 13087719478) (lf 97317584773257) (lf 97317584773257)) (lf 12819243183) (lf 1794259) (lf 3211535)) (node (lf 118208171548823) (lf 170427993604118) (lf 123710025097375) (lf 3547567)) (node (lf 122606218043535) (lf 4228341791) (lf 909419) (lf 3416479))) (node (node (node (lf 1122313) (lf 548899) (lf 1122313) (lf 1122313)) (lf 101716168335525) (lf 15906513101) (lf 1135045110511911098)) (node (node (lf 7748434236364146507923) (lf 15435874371) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 62125695672361) (lf 22951944214) (lf 3522841)) (node (lf 153933305790472) (lf 101717107875993) (lf 17248821409) (lf 3260747)) (node (lf 1008894837821505688) (lf 105015844192414) (lf 130307497500845) (lf 13087408144)))) (node (node (node (node (lf 1204357) (lf 123155503644696) (lf 1204357) (lf 1204357)) (lf 95119098552453) (lf 15369609413) (lf 1974385)) (node (node (lf 756688309946753158) (lf 16912449571) (lf 756688309946753158) (lf 756688309946753158)) (lf 1532067) (lf 16040714439) (lf 3129406)) (node (node (lf 12147957909) (lf 125359358771296) (lf 12147957909) (lf 12147957909)) (lf 12282405043) (lf 16846151899) (lf 3522857)) (node (lf 1286173) (lf 12819325083) (lf 1612349146650951718) (lf 3490145))) (node (node (node (lf 9463472261) (lf 123155772080156) (lf 9463472261) (lf 9463472261)) (lf 56628540153895) (lf 127007486173319) (lf 9445818464107210014928)) (node (node (lf 96216999387271) (lf 12080144436) (lf 96216999387271) (lf 96216999387271)) (lf 8707709976289488437388) (lf 62128917192721) (lf 3252619)) (node (node (lf 47830836371475) (lf 136354877866086) (lf 47830836371475) (lf 47830836371475)) (lf 101716973625493) (lf 15101305037) (lf 3424567)) (node (lf 8117414155484147122316) (lf 103916399665309) (lf 132506789404841) (lf 3482023))) (node (node (node (lf 2617434119) (lf 125354929586206) (lf 2617434119) (lf 2617434119)) (lf 127005338427527) (lf 1794253) (lf 1024101)) (node (node (lf 7674638256168252850316) (lf 126456051843126) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11745419407) (lf 14698569875) (lf 3522833)) (node (lf 100615985488019) (lf 105015777091735) (lf 1008928926708908190) (lf 3342661)) (node (lf 8191210140627843104910) (lf 516151) (lf 2056427) (lf 3473791))) (node (node (node (lf 22541666164741) (lf 14362001443) (lf 22541666164741) (lf 22541666164741)) (lf 128105521225897) (lf 13758931085) (lf 141304224768237)) (node (node (lf 15944596496389) (lf 1597547) (lf 15944596496389) (lf 15944596496389)) (lf 7583703081) (lf 14430036119) (lf 3440925)) (node (lf 12416458905) (lf 136901614280873) (lf 1876069) (lf 3178833)) (node (lf 319523) (lf 175926021685296) (lf 9298226494919463764140) (lf 126453501706256)))) (node (node (node (node (lf 1335431) (lf 15771828248) (lf 1335431) (lf 1335431)) (lf 125905424130181) (lf 1026932878448541828) (lf 1657386792662171696)) (node (node (lf 86321394720901) (lf 11274838056) (lf 86321394720901) (lf 86321394720901)) (lf 3288703013) (lf 16040714383) (lf 141304224751841)) (node (node (lf 12147925125) (lf 131956428636256) (lf 12147925125) (lf 12147925125)) (lf 12282388627) (lf 1810525) (lf 3260715)) (node (lf 51131384569877) (lf 9224227824150620029082) (lf 128108608413863) (lf 3424615))) (node (node (node (lf 11074117765) (lf 131951865233436) (lf 11074117765) (lf 11074117765)) (lf 56628540137479) (lf 1035941177349128326) (lf 9445818464106941382832)) (node (node (lf 96217938911367) (lf 125356405981236) (lf 96217938911367) (lf 96217938911367)) (lf 3288719375) (lf 132505178595473) (lf 3326211)) (node (node (lf 47832446984199) (lf 16643981419) (lf 47832446984199) (lf 47832446984199)) (lf 828761849185206420) (lf 123709890863261) (lf 3277117)) (node (lf 1288063580369010702) (lf 139100905971885) (lf 136904835899561) (lf 3375481))) (node (node (node (lf 11208302727) (lf 136350046027806) (lf 11208302727) (lf 11208302727)) (lf 8486322024707295297670) (lf 1794243) (lf 3080313)) (node (node (lf 1543675923) (lf 136351656640566) (lf 1543675923) (lf 1543675923)) (lf 16040452239) (lf 14161584277) (lf 3211543)) (node (lf 118208171532423) (lf 855785096552530086) (lf 23623114832) (lf 3375433)) (node (lf 88521357631633) (lf 4228341815) (lf 62129722662957) (lf 85771570872336))) (node (node (node (lf 1677860873) (lf 15301640227) (lf 1677860873) (lf 1677860873)) (lf 8560118005452542083208) (lf 1695823) (lf 139105067049149)) (node (node (lf 10182836931262867980292) (lf 16643981379) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 97318524493969) (lf 2040023) (lf 3522847)) (node (lf 50029725442067) (lf 1116994424628740264) (lf 128108474179749) (lf 3490135)) (node (lf 1859747) (lf 21475328048) (lf 7584211023) (lf 136349106503696)))) (node (node (node (node (lf 873787397950718084) (lf 86871887822876) (lf 873787397950718084) (lf 873787397950718084)) (lf 6641602578041397330052) (lf 6912925767) (lf 141303419363565)) (node (node (lf 112711552868493) (lf 125355600674856) (lf 112711552868493) (lf 112711552868493)) (lf 12685025453) (lf 7583965263) (lf 141304157634784)) (node (node (lf 30238247673875) (lf 15301697636) (lf 30238247673875) (lf 30238247673875)) (lf 33538661720085) (lf 68725987057741) (lf 3211569)) (node (lf 10478164998020038557708) (lf 8389107771) (lf 1071984270166999206) (lf 3211631))) (node (node (node (lf 7231862348606289805445) (lf 10940039198) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 100617059377319) (lf 180324605132808) (lf 2056371)) (node (node (lf 1187857) (lf 131953475846196) (lf 1187857) (lf 1187857)) (lf 7449468967) (lf 132506252353681) (lf 3514795)) (node (node (lf 100615582834835) (lf 136355548954736) (lf 100615582834835) (lf 100615582834835)) (lf 34638307581975) (lf 16980353181) (lf 3440961)) (node (lf 122606352326807) (lf 1135011022429913260) (lf 1117024664621465768) (lf 3506553))) (node (node (node (lf 11208417415) (lf 12080021539) (lf 11208417415) (lf 11208417415)) (lf 1333088032240467976) (lf 6241787981) (lf 140754200363192)) (node (node (lf 10403094675) (lf 15033172035) (lf 10403094675) (lf 10403094675)) (lf 62125695688745) (lf 14832672917) (lf 3408153)) (node (lf 1253401) (lf 855784546461073558) (lf 141302345490641) (lf 3539273)) (node (lf 123705863954577) (lf 4228243487) (lf 139104396091597) (lf 92368640737296))) (node (node (node (lf 92918464454791) (lf 876579) (lf 92918464454791) (lf 92918464454791)) (lf 10994736881380318609442) (lf 7449731143) (lf 139104127525053)) (node (node (lf 99516339626131) (lf 123159664394326) (lf 99516339626131) (lf 99516339626131)) (lf 132503030833321) (lf 2040033) (lf 3211559)) (node (lf 102815008792731) (lf 1531963) (lf 1044961022799544484) (lf 3277149)) (node (lf 55528357437477) (lf 1614019) (lf 7449731119) (lf 10200834072))))) (node (node (node (node (node (lf 286739) (lf 10201096216) (lf 286739) (lf 286739)) (lf 55528894275589) (lf 6778626117) (lf 131407143362735)) (node (node (lf 92919001391241) (lf 16107462768) (lf 92919001391241) (lf 92919001391241)) (lf 1433763) (lf 16040730831) (lf 1153060608667254972)) (node (node (lf 10537345173) (lf 131955757547606) (lf 10537345173) (lf 10537345173)) (lf 1080961229026328720) (lf 6241869851) (lf 3424553)) (node (lf 981886983952629915) (lf 12685107379) (lf 196819964190790) (lf 3408225))) (node (node (node (lf 2483200005) (lf 100066027552796) (lf 2483200005) (lf 2483200005)) (lf 30239724216359) (lf 98531217821735768159698950) (lf 132507057856689)) (node (node (lf 9961593105863934074886) (lf 136350717116456) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12684992653) (lf 7584096337) (lf 3195139)) (node (node (lf 30238247673863) (lf 15435915366) (lf 30238247673863) (lf 30238247673863)) (lf 103915996995733) (lf 16980353243) (lf 3506485)) (node (lf 8117288054694580748428) (lf 8389107757) (lf 136904835916005) (lf 3375473))) (node (node (node (lf 4764803079) (lf 13087522846) (lf 4764803079) (lf 4764803079)) (lf 127004935774343) (lf 12175328519692063703106) (lf 1024121)) (node (node (lf 6493974569610265067656) (lf 117659958689846) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879702671) (lf 1728659) (lf 3293455)) (node (lf 100615582834823) (lf 1396149973036613654) (lf 122610245099679) (lf 3178821)) (node (lf 7010483411371519295630) (lf 516155) (lf 1941739) (lf 3359103))) (node (node (node (lf 22541666164743) (lf 1597475) (lf 22541666164743) (lf 22541666164743)) (lf 128104447402149) (lf 14027432077) (lf 2072701)) (node (node (lf 1220629) (lf 15436636262) (lf 1220629) (lf 1220629)) (lf 3288702993) (lf 188022327394326) (lf 3326235)) (node (lf 153933305774088) (lf 136901614297257) (lf 9445746397716005126304) (lf 3293515)) (node (lf 1008894837687255184) (lf 105015844126878) (lf 139104127393965) (lf 117657408552976)))) (node (node (node (node (lf 1335429) (lf 125354526933016) (lf 1335429) (lf 1335429)) (lf 125905692598437) (lf 13758931077) (lf 62129856946225)) (node (node (lf 756688309946753156) (lf 16912769148) (lf 756688309946753156) (lf 756688309946753156)) (lf 1925307) (lf 13893165199) (lf 25636487230)) (node (node (lf 99516339626117) (lf 126458870415456) (lf 99516339626117) (lf 99516339626117)) (lf 12550840499) (lf 14967070875) (lf 3162411)) (node (lf 33537051025429) (lf 16845889723) (lf 128108608643271) (lf 3514795))) (node (node (node (lf 10000343173) (lf 125354795368476) (lf 10000343173) (lf 10000343173)) (lf 56627600613383) (lf 127008023044231) (lf 9445818464107210014896)) (node (node (lf 96217938927759) (lf 13087703092) (lf 96217938927759) (lf 96217938927759)) (lf 1433647) (lf 101553901350691461298487312) (lf 3260675)) (node (node (lf 47832446984211) (lf 138553901154406) (lf 47832446984211) (lf 47832446984211)) (lf 103915996881045) (lf 16980386013) (lf 3473719)) (node (lf 8117414157133615890572) (lf 139100906021045) (lf 136904835915945) (lf 3506545))) (node (node (node (lf 4764917767) (lf 126454441230366) (lf 4764917767) (lf 4764917767)) (lf 127005875298439) (lf 1695939) (lf 1024053)) (node (node (lf 7674638256168252850312) (lf 12214689846) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16040452263) (lf 1810643) (lf 3178773)) (node (lf 118208171532435) (lf 101717107859607) (lf 1843297) (lf 3211591)) (node (lf 8191210140627843072142) (lf 4228243487) (lf 1941613) (lf 3506559))) (node (node (node (lf 1677795333) (lf 14362632278) (lf 1677795333) (lf 1677795333)) (lf 6789194545579406164104) (lf 15906611405) (lf 141304224768189)) (node (node (lf 29139004497941) (lf 1925315) (lf 29139004497941) (lf 29139004497941)) (lf 62125695639569) (lf 122609976533143) (lf 3522845)) (node (lf 12416393353) (lf 136901614280857) (lf 59930162274341) (lf 3359063)) (node (lf 1351843) (lf 21475344444) (lf 1957999) (lf 9664552976)))) (node (node (node (node (lf 1597575) (lf 131951596797976) (lf 1597575) (lf 1597575)) (lf 125906229502117) (lf 1630279) (lf 13577312605488510795824)) (node (node (lf 112709673787525) (lf 13087604776) (lf 112709673787525) (lf 112709673787525)) (lf 4094042157) (lf 8781650092566125265038) (lf 141304224686305)) (node (node (lf 6641530511650192507012) (lf 136354475212896) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12550824083) (lf 68725987057755) (lf 3309867)) (node (lf 51131384569869) (lf 1548349) (lf 127008828350631) (lf 3457383))) (node (node (node (lf 13221601413) (lf 136349911810076) (lf 13221601413) (lf 13221601413)) (lf 88858040197222780681601030) (lf 5436399625) (lf 9445818463007429755056)) (node (node (lf 113810124955783) (lf 126455917625396) (lf 113810124955783) (lf 113810124955783)) (lf 7449485359) (lf 132506252353741) (lf 3350935)) (node (node (lf 84022336846697872777953286) (lf 16644923512) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 846776247694688404) (lf 139103322218653) (lf 3350935)) (node (lf 1288063580368977934) (lf 139100905971869) (lf 136905372803241) (lf 3424633))) (node (node (node (lf 13355786375) (lf 138549069316126) (lf 13355786375) (lf 13355786375)) (lf 1384489) (lf 1053962173398220994) (lf 17249018089)) (node (node (lf 1812111379) (lf 138550679928886) (lf 1812111379) (lf 1812111379)) (lf 8781505959783715618958) (lf 1810629) (lf 3277079)) (node (lf 118209782210711) (lf 855785096552530070) (lf 193520556802128) (lf 3424585)) (node (lf 123705863954589) (lf 4228341791) (lf 139104396091621) (lf 86871082516496))) (node (node (node (lf 2751602697) (lf 15302156388) (lf 2751602697) (lf 2751602697)) (lf 8560118009301034123400) (lf 5436465223) (lf 141304224653533)) (node (node (lf 86321931657363) (lf 16644595832) (lf 86321931657363) (lf 86321931657363)) (lf 132503030849705) (lf 1761433) (lf 3178789)) (node (lf 10404369013426366930962) (lf 1116994424628740248) (lf 130307497435301) (lf 3539287)) (node (lf 1351717) (lf 1597507) (lf 7584210991) (lf 138548129792016)))) (node (node (node (node (lf 1089541) (lf 10469269532) (lf 1089541) (lf 1089541)) (lf 8412490009117514285188) (lf 5839052807) (lf 132507192107217)) (node (node (lf 95118293049477) (lf 126455112319016) (lf 95118293049477) (lf 95118293049477)) (lf 15906250925) (lf 62128917192783) (lf 141304157569248)) (node (node (lf 47830433718291) (lf 15772450916) (lf 47830433718291) (lf 47830433718291)) (lf 1387141674136010772) (lf 53332555702301) (lf 3244337)) (node (lf 88521223397525) (lf 4094074925) (lf 1044962122311188646) (lf 3244399))) (node (node (node (lf 1105927) (lf 92369580261406) (lf 1105927) (lf 1105927)) (lf 96218610196615) (lf 180325276237832) (lf 1859795)) (node (node (lf 10035244958226898321416) (lf 136351522422836) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 4228243471) (lf 1080987069898670284) (lf 3547567)) (node (node (lf 118207768879251) (lf 138554572243056) (lf 118207768879251) (lf 118207768879251)) (lf 1396149973036613654) (lf 139103053652125) (lf 3473729)) (node (lf 87421577519247) (lf 1135011022429847708) (lf 1117024664621449384) (lf 3539321))) (node (node (node (lf 13355901063) (lf 12080930868) (lf 13355901063) (lf 13355901063)) (lf 1333091880732508168) (lf 6241755205) (lf 16980599003)) (node (node (lf 10403111059) (lf 15033983072) (lf 10403111059) (lf 10403111059)) (lf 3288719377) (lf 120960373522580) (lf 3424537)) (node (lf 13745439023113) (lf 101717107974313) (lf 15101305041) (lf 3162443)) (node (lf 88521223381137) (lf 105015911309471) (lf 139104396091565) (lf 98965710602256))) (node (node (node (lf 92919001325703) (lf 1925155) (lf 92919001325703) (lf 92919001325703)) (lf 1433773) (lf 5302181903) (lf 1153060609606910172)) (node (node (lf 10537312403) (lf 125358687682646) (lf 10537312403) (lf 10537312403)) (lf 132503030833297) (lf 1843353) (lf 3227943)) (node (lf 120407194837147) (lf 4228358203) (lf 1062975421309026468) (lf 3293533)) (node (lf 29139809902597) (lf 1630403) (lf 110620845065368920025317422) (lf 10939990040))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x138a4a1c3cb07dd 0x14f441b4945883a 0x251e1cb83a10d0a 0x1b7c4a4c7b90f11) (w 0xd5a4a6c5531297 0x84419c494f861a 0xf6c3464951821e 0x73c02f849692a7)) (q (w 0xb14164818b0a8a 0x1dbc27449558512 0x59436d89578d82 0x256e3e4876e92b3) (w 0x1e5c2c5495d8eaa 0x13a44afc7730d76 0x258e3e4872a92c3 0x5841a189658db6))) (q (q (w 0x11b423481ac92cf 0x25ae320859c92d3 0x1a2a4b6c12b02c1 0x256c36d496f8be2) (w 0x5944b9c4e512e3 0x1ae43e5868c92eb 0x150c22b49778ee2 0x4cc1a149798a8a)) (q (w 0x25f63e487c692f7 0x25fe09d81410039 0x13924c0c13309cd 0x6224c1c13312ee) (w 0x22d24c2c3150626 0x261e45e88c10bae 0x1e1c375c7c50dd5 0x26263e2873a8f0f)))) (q (q (q (w 0x1f1c4c5c7c90f09 0x229a4c7c555131b 0x1c924c8c36b06de 0x1eb43b947258f72) (w 0x175c2bc49938f2e 0x262e4c5876e932b 0x9142cf499789c6 0x266e3c7878c9333)) (q (w 0x267e2aa899d8e82 0x262439149a187e2 0x1f3a1f5c31f07d6 0xdc445f49898d7a) (w 0xa424c8c9911122 0x7bc1058213123e 0x26961e6868c9347 0x4da4d3c7c90e71))) (q (q (w 0x258c39c41378daa 0x26a61f983410dab 0xa424d5c1d3038d 0x74c0e449ad8416) (w 0x26c60868890935f 0x22fa4d9c7c90f4d 0x175c34349b5821a 0x1ace35986d8936f)) (q (w 0x1d9a36cc7850aa9 0x9f422387170f06 0x26ee12183589373 0x4044dec3110665) (w 0x2706080801c937f 0x1c624e1c47f09c5 0x1a0a38cc27d0d6e 0x198414849c5876e))))) (q (q (q (q (w 0x27261e083f2938f 0x15544e5c99d07e5 0x22441b288aa939b 0xdac1b08892939f) (w 0xa6c14849cf939e 0x274e3e2872293a3 0x23de44588f70039 0x14fc4eac5dd0d0d)) (q (w 0x27660bd801c93af 0xcca4edc2450b41 0x277e08989dd876e 0x1f1a4f0c23d06b5) (w 0x27961f989e3934e 0x212a4f3c36d0cb9 0x9d20f0c1e103a6 0x1eda4f4c1ef03e2))) (q (q (w 0x27ae39e87b78f72 0x18b24f6c7c90f25 0x1c5c13e49ef8bae 0x26ce4d987c68e2f) (w 0x18da4f8c24704ed 0x25ba4f9c5df05fa 0x211c00e49f593c6 0x52409f8847907a)) (q (w 0x25fc424413f828a 0x4fe09f886f11b6 0xfba0a4c30d13b9 0x4544e0497f8daa) (w 0x17b4318869e9383 0x27de16c83f493bb 0x203a19fc6d5067d 0xd8c40246d58c9a)))) (q (q (q (w 0xdbc45549f99006 0x206a4fcc9f906d2 0xf344d449fb8c9e 0x27fe1e6834093fb) (w 0xd02500c73907dd 0x203a501c3cd12fe 0x1ee439e4a058af6 0x28261fa8a078e0e)) (q (w 0x122c287c50f0a95 0x1912505c1cf038e 0x19444074a0d8cc6 0x1af43ba84e2941f) (w 0x28461e683410e62 0x1f2c509c7b90ee1 0xfd250bc4e3142b 0x73c0ea87f90742))) (q (q (w 0x286e1e983f29433 0x138a50cca190ff6 0x1ce450ec6c10ede 0xb6414f83031432) (w 0x281250fc6350c5a 0x186c0fb82010b9e 0x1aec38387ab04b6 0x1aee39e873f0d72)) (q (w 0x1e24502c7b90ead 0x1554511c43f1443 0x1f4c513c077144b 0x129c17686bb1432) (w 0xd2c4008a1f102e 0x20141a783670496 0x1aee1128a1113f2 0x1f2c396c7b90e59)))))) (q (q (q (q (q (w 0x1aea50cc68d0682 0x1dc3e946bb8cb2 0x1c4c3d986aa943f 0xa942f54a298012) (w 0xa42515c5790afa 0x19ec26f4a2d876a 0x28be19a83390c86 0x105c1228a111009)) (q (w 0xe410e4a31844a 0x203c2bc857d0bc6 0xffc4e088030ca2 0x28d63dc87069467) (w 0x186c12d8a378f52 0x15e42be85cf03ee 0x28ee50e87049473 0x7dc1008a2f1005))) (q (q (w 0x28be51c825b101e 0xccc516c3af1459 0x28cc51d8a2e9473 0x18411281f1082e) (w 0x183434f85970b2a 0x28be40082ed0a9e 0x28ce21c8a1d0ea9 0x129c5188a2f080a)) (q (w 0x120c24586bb0cba 0x165c1ff8433091e 0x165420b80610b32 0x154a517c4f51016) (w 0x1d842238a318a2e 0xf442ff879d0d52 0x1e243e5868d0d12 0x138a354c8071026)))) (q (q (q (w 0x1aa451dc6b90ee2 0x7544c24a3d8942 0x26161ab81cf03a2 0x1aa42a8c51d0aa1) (w 0x206c20b8a3b0f12 0x10cc23a8417147a 0x206c405806107fe 0x160c51788170d26)) (q (w 0x120c24586bb0cba 0x202c1ff8433091e 0x1842cc859709ea 0xcd2354c595082e) (w 0x1cac1a246bb935a 0x104c51549ad8d82 0x28be18683349457 0x9e251dc73907e5))) (q (q (w 0x14ac2894a3d8106 0xc3c1484a3f82fe 0x290e1e683f29483 0x1912522c5e10af5) (w 0xcca523c3170cc2 0xee41484a49872e 0x26343464a4b8762 0x293e1e98a4d8aaa)) (q (w 0x73c0e4838d07c5 0x1ad635b86b494a3 0xa4235bc31101c9 0xcd419983df0542) (w 0x72529c30d129e 0xc4c3224a5581fa 0x15f252cc66314af 0x1e3c3ba42198432))))) (q (q (q (q (w 0x26f607e89bc94b7 0xd5c52ec3c10d19 0x2986189829094bf 0xfba531c4a70aa9) (w 0x299e2a98a65933a 0x155a534c9970aa5 0xa7c3164a6b894e 0x262c2a94a6d8c6a)) (q (w 0x29c632788b094df 0x1dd435e87310689 0xbb41f94a7389d2 0xb0c134825094eb) (w 0x9441b18a7094ef 0x29c60f8863504d2 0xdb445883a31405 0x8940f888c704a2))) (q (q (w 0xe8c504825e94f3 0x2264458807905da 0x241c53c824506c6 0x97a504c22514e2) (w 0x1af43858a7185da 0x1af6253843f0eb6 0x22644838a7980f2 0x90453ec63514f7)) (q (w 0x10cc2418a090586 0x184112841707fe 0x2892504c5950b32 0x105c2538a7f80f2) (w 0x29ce0958a729503 0x234a541ca811125 0x120c31a8a859422 0x2a1e20b83ff0866)))) (q (q (q (w 0xb0c5438a111505 0x8940f8841704a2 0x265c2aa4a8380c2 0x105c544c4a7150f) (w 0x2a3609289589517 0x5f43f98a6d0521 0x27dc31a4a8f83aa 0x209441a83a313ef)) (q (w 0x154c2548521151e 0x287439c87850aaa 0x114c241848b03a2 0x282c20b83ff0866) (w 0x1e45464a918a9e 0x2a5644888411527 0x123c5484a978c9e 0xd8c5458433152e))) (q (q (w 0x2a0c125834b069e 0x1840f8841707fe 0x2a462ca85991412 0x1c2c3adc78f0eb5) (w 0x284432788aa952f 0x2824548824506da 0x1b92504c225082e 0x2a460b386e58d7e)) (q (w 0x282635484f51411 0x197254cc11902c9 0x22504c5951412 0x59a356c6ad0d56) (w 0x29e44904a9b929a 0x5f40e54a9d913a 0x2a860398164953f 0x10f2551c4c91419))))))) (q (q (q (q (q (q (w 0x1c643d24aa580f2 0x2aa608c8160954f 0x18c2555c0e71491 0x29841ab4aad8932) (w 0xcc2557c1f10496 0x25243834ab1861a 0x252618688ba8e0f 0x1cca386c6bf0e19)) (q (w 0xc4400e47338d7e 0x254619989511567 0x10fa55ac2410521 0x1afc3944ab7894e) (w 0x28a6514827c8e53 0x155a55cc363145d 0x129c21c4abb9442 0x1c4e389827c957b))) (q (q (w 0xa4255fc763088d 0x2544560c3b3075a 0x844559495186da 0x1aea559c3390666) (w 0x1aee2e6863d0716 0x2b0e25380791149 0x1e2c3d5c7ad0f55 0x9443308a56958b)) (q (w 0x29b416182690522 0x144a563c1f10c6a 0x1f1436e4ac982fe 0x1afc3d847238e46) (w 0xcca35fc7430c36 0xc404547c58072 0x2b3615083329597 0x2b3e360872b13fd)))) (q (q (q (w 0x1b843acc7ad0eb1 0x2b3c3c24ad182ce 0x2540d74acf8aaa 0x2b561b18ab095a7) (w 0x1f7256bc73d07e5 0x2ada56cc07900ea 0x155a55bc07915a2 0x2b6e0b38ad19296)) (q (w 0x15ea56ec363129d 0x25940b24adf8bc6 0x1a8c0044965868e 0x29e445446a38d4a) (w 0x2b8653988d68d4b 0x2b54199803914a9 0x295618683631582 0x1b84384c7ad0e11))) (q (q (w 0x1dd44c4868895c7 0x262608c84e88eeb 0x29560f8824b14a9 0x25460f8895104a1) (w 0x115a572c12702c9 0x1ee436f4ae782fe 0x584574c73d0dbf 0x19454c4aeb87e6)) (q (w 0x2bbe1e5834695db 0x210a53bc1f114ed 0xffc2194843824a 0x120c2148a7c95e3) (w 0x13d45784a7d882e 0x1841128a7d15e7 0x2bd635485950b32 0x2bd4541c4e11505))))) (q (q (q (q (w 0x166416182410496 0xeea57ac5950d52 0x19fc52583890552 0x2bde32284cf0d06) (w 0xb042ff83c7154d 0x20d2553c6890d1a 0x155407784a9151e 0x1b0436d878502ce)) (q (w 0xa441498aa70f8e 0x73c0e88af70cc2 0x229403c8a8d10a6 0x18d44988885117a) (w 0x11d424784830916 0x105c1ff843308a6 0xd8c27085970b06 0x9441a58349069e))) (q (q (w 0x197403081f115ea 0x1f1e35485990b2a 0x59a547c78514c5 0x2bee0788af980de) (w 0x20d23e3ca8b0f8d 0x194454e4afd81de 0xc1445e829b15be 0x2bfe328884c953b)) (q (w 0x2c0654a8079151a 0x2c021f5c0ef07d5 0x175c31d8af703a2 0x89454e862d158e) (w 0x9441a58349069e 0x1ce41fa4a9d83e2 0x1a0c3b783970d82 0x2b1c31d84cf09c6)))) (q (q (q (w 0x120c2458a9d114a 0xffc2198453091e 0xb6403084e1082e 0x269e4d3876e953b) (w 0x165c54e4b0187ea 0x2bd412883630d52 0x165432e806103e2 0x1f1e54587c70b32)) (q (w 0xffc31a84830865 0x105c53988d2953b 0x9a454584e1153a 0x18411287c7048a) (w 0x165432e86a90b32 0x231c2538ace8f8f 0x9143e3822509ea 0x13d454e89069607))) (q (q (w 0x166403082691606 0x9a63e385950cba 0x212441583d307d5 0x7441cb8a4b0402) (w 0x175c57b868311fe 0x2b1c316863b099e 0x29f453c82d9120e 0x22c424784830916)) (q (w 0x13d444c8af1120a 0xd8c1a7834b0692 0x2bd43e3826904a2 0x18411281f1082e) (w 0x197435485970b32 0x105c27142698b2a 0x1f1e0ca855287d7 0xf7c557811912b1)))))) (q (q (q (q (q (w 0x2a7612581f10522 0x292c04c81d5035d 0x12a428a88350fe6 0x15542a980e701de) (w 0x287436d878502ce 0x1e45468853153a 0x29ec54588a5117a 0x196427a843308a6)) (q (w 0x8940f8841707fe 0x1aa4134869300c2 0x1dda545c24b048a 0x2a7627180ef1522) (w 0x2b1e4688a111209 0x232a308c6110aa9 0x2a244694af58ca2 0x241a544c417118e))) (q (q (w 0x2a245088acf094e 0x89454584f5082e 0x1bda544c2690d26 0x28b45594a8b8f82) (w 0x2b3e0f8824106da 0x105c1258a811509 0xc3451c4a81844a 0x2a0451cc1f104a2)) (q (w 0x2bcc2148a7b0cb2 0x27043498225082e 0x2a241ff81f100c2 0x2a0612b86a904d2) (w 0x105c5408a791265 0x9a434986a9044a 0x10a45438a7a94f3 0x105c4528af3094e)))) (q (q (q (w 0x2b1a540c061044a 0x2a041228acf09ea 0x1a4c54489c114f2 0x7c420b83ff04d2) (w 0x9a63548061044a 0xc4426f80330039 0xa7419a82790c86 0xce4e08ab30416)) (q (w 0x191410884c70039 0xcc52089c1066a 0x114422989510a82 0x1aec27a84330892) (w 0x914120836d1566 0x1844e085970b2a 0x29a2019c3ff03e2 0x295441186bb8a42))) (q (q (w 0x7c420b83ff04a2 0x26924a8c8a300c2 0x1ae63b886b90f96 0x4ac20b877189d2) (w 0x154a520c8991126 0x92c5204a558f0a 0x1aa427a889912a2 0x9a42a780331152)) (q (w 0x1144134866492a3 0x290603083ff0866 0x29ea53cc4130af9 0x17b4318869f1506) (w 0x1914263801d14f2 0x105c19083291482 0x165c2cc8595044a 0x9a401981f10d52))))) (q (q (q (q (w 0xb0c144827f0a9e 0x10cc24184490496 0xc86030828b07fe 0xc4400e8a7913b9) (w 0x11244e0854f066a 0x19741ff84330906 0x7410d89dc9483 0x112432284c713bb)) (q (w 0x19741ff84330906 0xb0c1908a41064a 0x9a42a7827f0516 0x1842ca85990b2e) (w 0x1e40b2432183e2 0x9a433283209483 0xffc21984510512 0xc8627a80610516))) (q (q (w 0x89432c8a8314f9 0xffc21985990b2a 0x277253dc6a900c2 0x197419983390622) (w 0x27042cc859514f6 0x153c134803303e2 0xc8412582c304fe 0x13d421984830892)) (q (w 0xc86030828b07fe 0xfd44eecae902c9 0x18c416c807914f7 0x46400e821b0bda) (w 0x191456e869f098e 0x120c148838b070a 0xe5c219844908a6 0x197419982a109ea)))) (q (q (q (w 0x9441b1830d1572 0x270401989510642 0x1840f8854f07fe 0x1aa42cb85990b2a) (w 0xe2c1df403384d2 0x3c40b343218552 0x2706100825c92a3 0x6a253ec64f11ad)) (q (w 0x1845784a8182f6 0x2a1604c80cc9507 0x242a544c26914f9 0x105c32784f514e6) (w 0x2a2413486a9044a 0x6a404a89d894e7 0x276626d84d7035e 0x2a26274898b0aa9))) (q (q (w 0x289a559c2ff0199 0x105c4c287f70952 0x270410c8924930b 0x743b786c10e0a) (w 0x191426384d109c6 0xd441ef86650522 0x7c420b83ff130a 0x242c49d8061044a)) (q (w 0x215c4ac81190cb2 0x123c2458079151a 0x165c2ca841708a2 0x91445486a90496) (w 0x10cc134890b14e6 0x193c27a806107fe 0xd4603c89c08433 0x10ce26383150c89)))))))) (q (q (q (q (q (q (q (w 0x3922cbc51714d1 0x1dbe07f86c182f6 0x744c2c4c7062a 0x1ecc3558009003e) (w 0x147441284470ec6 0x4a42cb8a690a42 0x22ac4ac8119023e 0x224454a80791422)) (q (w 0x230442e88ad1172 0x7c411282191162 0x1aa403083ff082e 0x10a423a803304d2) (w 0x22c450888aa8433 0x89410c824514e6 0x8662148033082e 0x2b82352c3670d49))) (q (q (w 0x20e2355c90b044a 0x215c0e781d5153a 0x18d45368a8d0606 0x1a94454893f00f2) (w 0xd9c125834b069e 0x1974460890b0d56 0x123c21482191412 0x105c112848b0906)) (q (w 0x9a435485990b2a 0x2a443c840338066 0x2bca134c0e70433 0x22d2019c0610066) (w 0x1404019434b8c9a 0x1a964ce85568067 0x12fa354c0810191 0x1aae06780c708ce)))) (q (q (q (w 0x1cac3b1c7c90e09 0x282634986348e57 0x6a24c1c3db1305 0xf4c3464a2782fe) (w 0xe4c1c8864494db 0xe4e1c483bc8723 0x1e343c7874107e9 0xbac1fa43bd8aae)) (q (w 0x29ce15083be8f1b 0x197219fc33f07e5 0x123c5734a9186c6 0xffc4bc81cf0396) (w 0x2a5651b825e92f3 0x59a563c3a907e9 0x1e412f8acf95c6 0x2b9e03c825e95c3))) (q (q (w 0x10fa57bc41d09d1 0x2bc0674b038956 0x2c1e2f88688960b 0x1f2a584c9b30c31) (w 0xa0c1f34b0b8f72 0x15a42cf4b0d84fe 0x2c0ad4b0f8b4e 0xe141df4b11801a)) (q (w 0xc343e28ad49627 0x824545870e8f8b 0x54447b4a8b84fa 0xc3c10f8330962b) (w 0x1841ac4b178506 0x12343044b1980be 0x17e42fd89b89637 0x2c7e2b4859c963b))))) (q (q (q (q (w 0x1862590c7b90f51 0x1f2c3484b238f4e 0x1e52348c7950f72 0x1eb43cb4b0b9616) (w 0x1d8e3b187928f2f 0x17bc3c9c4170b45 0x89408c83588f5b 0xccc1c28a72964b)) (q (w 0x2c843ab4a73866a 0x12ac220861b0eaf 0x2bc16b4b2180ee 0x2ca61258354964f) (w 0x162a595c95b0f69 0x5f41ca4b2d882e 0x285650a84e4965f 0x2cc601780310671))) (q (q (w 0x1a02599c17d0351 0x10744834b358bae 0x274616289d0966f 0xcc259cc0570b3d) (w 0x12ac2204b3b8c82 0x2cfe3208334967b 0x167a35ac6b50011 0x11025a0c5690b4a)) (q (w 0x93c1ac4b4380ee 0x2d1e05781ce968b 0xefa5a4c38507cd 0x86c19a4b4b8512) (w 0x2d3e1678354969b 0xc344a782cb06b1 0x2d4e4f1868e96a3 0x2d225aac5f107e2)))) (q (q (q (w 0xcd25a4c94f16a2 0xf041ad4acd959a 0x17c430a4b57844a 0xbb417587f296b3) (w 0x1d0e3a2874296b7 0xd525aec7d107e2 0xb340e74b5f8782 0x6ba5b0c3e106b6)) (q (w 0x10742c54b63806a 0x2d9e50a8a6c96cb 0xccc5a88a531691 0x1741aa4b69861a) (w 0x17c4348858c96d7 0x1ee43ca4b6d883a 0x1ee62b4859a8f2b 0xfca37ac7450de9))) (q (q (w 0xf4c4f24b6f93d6 0x18e42bf49e594da 0xa8c10f4b718cfe 0xc62151c1ef006a) (w 0x1734332431983e6 0x182e2e4860a8ccb 0x10d2218c3ff0861 0x100c2b5443587fe)) (q (w 0x10561fe84148ad7 0x952128c1f104a1 0x7c4129425583e2 0x18262e4860884a7) (w 0x17aa2f4c5c70bd1 0x171c2f645eb8b8e 0x87e0f7821e8bdb 0x88210ec1ef0439)))))) (q (q (q (q (q (w 0x7bc111422183de 0xc8633983208447 0x2c6a4e8c1ef13a1 0x7b411b4b1b8b92) (w 0x8ee0f6823a846f 0x102a11cc1ed0471 0xfec213440b87f2 0x17fe2e285fe884f)) (q (w 0x1f12104c1eb0411 0x49457b47c586c6 0x2dd60998aee96e7 0x2c5a4bcc1d712f1) (w 0xbbc5904b17851a 0x2c762e28b1c9643 0x294a4aac2c712a9 0xff44ec4a5396a2))) (q (q (w 0x1ac6358800893b3 0x22353c6a70011 0x1c3c13e40098d5e 0x1c3e388827c8d5f) (w 0x111a13ec71504f9 0x1d8422347118ebe 0x1d7e3b284468e2b 0x111a3b0c767088d)) (q (w 0x1dac24044478ed2 0x14263bc85088903 0x1202378c7c90de1 0x1f2428444818f92) (w 0x1b8e3c786e28a13 0x1bba379c78f0de5 0x1d1436646ef8e8a 0x1abe3e086ae8d9b)))) (q (q (q (w 0x1a9a388c7c10e21 0x1f0c38746a78f86 0x1c563e187148e1f 0x1d2237fc7b30dfd) (w 0x1ecc3a847458f66 0x263d080088e93 0x1d7a13ec7a104f9 0x1e0c36147518f42)) (q (w 0x1b1e3c186c68d87 0x1d4a3a5c7830e95 0x1e0c3bf47538f06 0x1ac63c186b08ebf) (w 0x1b223b0c7830ec1 0x1cdc37d46c98e6e 0x1b9e39b86e68df7 0x1b4a381c7370e05))) (q (q (w 0x23bc00e46d38e6e 0x113e227801c8e6f 0x72200c4010039 0x219c00e43fd87fa) (w 0x1d9e476801c8ecb 0x721fbc3f70039 0x100c00e43ff87fe 0x112e225801c8807)) (q (w 0x7222ac4550039 0x238c00e4769912e 0x1de647d801c8ed7 0x723bfc8f30039) (w 0x231400e478391b6 0x1e86473801c8f1f 0x723d9c8090039 0x22bc00e47c191be))))) (q (q (q (q (w 0x1f263f2801c8f87 0x115a00ec8290039 0x21ac22b401b8036 0x4600884568fcb) (w 0x1f9200bc01708ad 0x220c39b44579106 0x15ae0fa856a8e6f 0x1d9a3b2c1e90ec9)) (q (w 0x21a41fb47679102 0x100e0fa840287ef 0x1daa3b4c85b0ed1 0x223c3bc476b90ee) (w 0x1dfe443877e8ef3 0x1e3a3c1c86f0f05 0x21ec3d0478f90c6 0x1ece3ff87b28f43))) (q (q (w 0x1f0a3e0c8730f81 0x1f6c3e447c390be 0x76410801c8f93 0x25523edcaaf06b5) (w 0x7544ec47e58026 0x2b34018821e9013 0x6c47b4829866a 0x219e49b8011002e)) (q (w 0x21ae0a3813d11ed 0xd0a441c3cb12f5 0x22be3e888978e66 0x18dc33082fd0775) (w 0x16cc2eb86870cfe 0xc3c2ed83be918b 0x2cfc19c83350af6 0x1a0a46dc5b30426)))) (q (q (q (w 0xc1a46fc5e90552 0x107445b48e3858a 0x22f42f888b691cf 0x23be108833491db) (w 0x237c33f48f3861a 0x191c324892491bf 0x255632588b491f7 0x28dc30d497b8c92)) (q (w 0x2abe29e868693b3 0x2dde1a1812310a9 0x137a5bcc5150aa5 0x17bc3454b7b880a) (w 0xfd25bec6390b46 0xb440634b7f872e 0xe41984b81858a 0x2c5e58b830f1707))) (q (q (w 0x11025c2c2a3035d 0x2aec2204b87894e 0x2e2615285e89577 0x271a5c5c64d1215) (w 0x271e3438683053e 0x28a6114822f1451 0x173c5c6c5ef0c29 0xe4152821e971f)) (q (w 0x1a0c31e83310666 0x2c5c1994b918d0e 0x4743564b17861e 0x127c25284469727) (w 0x2e5631e8684893f 0x59a5cbc5d30c25 0xcf412f4b9981da 0xbb41fa433d82ca))))))) (q (q (q (q (q (q (w 0x170c2e286149737 0x7b40f5825a973b 0x151c2648a3e973f 0x53c0724a3f8cbe) (w 0x5ec1888ba18996 0x1b9419e4ba381fa 0x1e442aa433d8e1a 0x4e400486d6974b)) (q (w 0x154a5d4c04d174f 0x4741a14bab931a 0x2ebe38487ba975b 0x2ec607381f7066d) (w 0x1cd25d9c6610d05 0x98213ec3ab04fa 0x28d436f81671762 0x6bc15183368757))) (q (q (w 0x1b4239ac53d0226 0x14642a940098012 0x2ed623680a48da3 0x97c07480ed1751) (w 0x1c34372816702ca 0x2ede01d84149753 0xf6c3474bb988d6 0x2ef632488e09777)) (q (w 0x219a5dfc64911fd 0x286a5e0c5490a8e 0x2f0e2aa87910e86 0x161a5e2c0e90d61) (w 0x15bc30d4bc78be2 0x129c220856f84c2 0x1d0c1fa4bc980f2 0x31a5e5c6550f7e)))) (q (q (q (w 0x1a325e6c0ab0132 0x4840b243d787ae 0x49c5c94bcf80ce 0x2f4609183429727) (w 0x2f4e3e886f50365 0x10525eac97d0d19 0x6bc26f846d006e 0xea441b4bd78226)) (q (w 0x53c0aa88f697b3 0x2c560ac8b1497b7 0x1a2a5eec64d1245 0x59a5efc2b3056e) (w 0xc341bc4be181ce 0x9725f1c339066e 0x1b940338165009a 0x17fc3444be58e1a))) (q (q (w 0x2fa6357871a97cf 0x2c9a3b6c7110ed9 0xfe45524b2787c2 0xf0c38b4beb87f6) (w 0x5640a8877897db 0x7b40f5825c97df 0x2600480f497e3 0x162a5f9c1f717c5)) (q (w 0xac42c44bf5809e 0x1e40b34bf7856e 0x2fd25fdc00917f3 0x1b943df4bf5809a) (w 0x1c7e356871e97fb 0x2afa5ffc07904b9 0x3a42914c018936 0x2afc3a886ad0efa))))) (q (q (q (q (w 0xcdc31e86829807 0x301e2e28688980b 0x1952604c3c70d19 0x130c26f4bfd97fa) (w 0xfbc1c081b49817 0x2f3c3568713078a 0x2f3e1cb83ee878b 0x10fa606c3c5174d)) (q (w 0x11e43444c0f80f2 0xf1c1f74c118aaa 0x305606a80089827 0x111c1e2847b0aa9) (w 0xff21e2c6b5174e 0x12a42204c178076 0x6c42a684f09833 0x1124226822d0272))) (q (q (w 0x9c213841504ba 0x305436b8749003e 0x2afc08c804f01aa 0x105c0b281670ea2) (w 0x1e4220843d0936 0x1c343ad8c0b080a 0x1ef426181130dca 0x148432a882f0f7e)) (q (w 0xc6c2a7851d0a2e 0x19244708875123a 0x29b4426401f8a2a 0x95c1db873503aa) (w 0x1cd6125835c8daf 0xf1260dc1010ed5 0x1e40b380d501da 0xf164708875123a)))) (q (q (q (w 0x10fc37b849b0e21 0x19c0278be50412 0x147c52083c50002 0x266c36b882f0a32) (w 0x1b9437a897d0eb6 0x1efc3da87bd0e86 0xb6c17186550fd6 0x238448e831b05d6)) (q (w 0x2f5a1e2c8cb061a 0x1b5e26183b703aa 0x6543588bed07dd 0x20bc03c816701da) (w 0x474093884d0dae 0x1d0c3728a410246 0xb8c32a87eb0f7e 0x21d448e82eb05b6))) (q (q (w 0xf161e2851511c2 0x19c5f28bb102cd 0x19c5724bb18dca 0x7c1e2892495cb) (w 0x464520401f8c92 0x2f96013825c878b 0x154a36bc53d0dad 0x2fb632a87bd1336)) (q (w 0x1014605401f803e 0x80c0368260983b 0x59c0268c14983f 0x30865cf825f02ca) (w 0x1952611c1150ef1 0x982612c7090f76 0x1ef2613c16715c6 0x93c1ae4c298eb6)))))) (q (q (q (q (q (w 0x9840738bf29857 0x44c26f4c2d82ce 0x2e145f14c2f8986 0x305e0f78c16970b) (w 0x2f2a4f5c9eb0ca9 0x307c6104c31872e 0x30ce0ab835c9843 0x574372870d1859)) (q (w 0x2c5c1484c2d84ae 0x2c425a80cc962f 0x18042148496986b 0x30de2a480b1096a) (w 0x30e608c822506b9 0x89412d82991515 0x55c616835d00da 0xf44465884d061a))) (q (q (w 0xf041bf83cd07a6 0x1efc3a1870d07e6 0xc6c5e58655072e 0x192443a891d003e) (w 0x2a2e3d285fe803f 0x304a61dc94b02c9 0xb8c38b4c13873a 0xedc5f14c3d85b6)) (q (w 0x92c2ce4c3f8226 0x7c5df4c418c06 0x4400b8782803f 0x1102621c9050036) (w 0x1ce2510c5551442 0x281c12f4c4597aa 0x89c1e48c4787e6 0x312e5d589a49893)))) (q (q (q (w 0x2f72626c98d1349 0x1d0c1f74c4f803e 0x1d0c5bf8c2c98a3 0x288e5118556985b) (w 0xf1c1e883a50e2d 0xfba629c3f307ea 0x315e1cd8c55988a 0x26e43bd83c70a46)) (q (w 0x89412e4c598e22 0x2c34386835d18b7 0xec21e821f0eba 0x30bc19b840503ee) (w 0x20dc36b83b70226 0x117424d8c590a32 0x95c2788417144a 0x250447a89351112))) (q (q (w 0xb8c16d8515061a 0x317626182eb0fea 0xfbc0c8838104f9 0xf4c378873d0366) (w 0x59442a86db0dbe 0x24d4444811902ae 0x1b945f08c0a8703 0x15545108791080a)) (q (w 0xcdc2248bb698bf 0xedc0898c2f0a9a 0x141428c88370dae 0x317c22e849b18b2) (w 0x24d4444854f18ba 0x1454186894111ea 0xb8c1c082eb0fea 0xe0618d807905b6))))) (q (q (q (q (w 0x307c12f804d1805 0x1b7c51a816502ce 0x1dec2918c530e7a 0x1c4603c87110ec2) (w 0x21541d583d315ad 0x146441b86d7076e 0x23d449a88890e22 0x1fd403c89231282)) (q (w 0x155422e84a90936 0x1e41c08c2d0f22 0x11fc0534381861a 0x13c3538c0d0d8a) (w 0x1d0c55d8a230812 0x5940b380d50dea 0x1e42a987910dca 0x1b1660489b88757))) (q (q (w 0xa8c0d681730a11 0x6b61db853d066e 0x28b4125858b1259 0x2e9c1128bb1009e) (w 0x222c1e083d306ba 0xc3447a89371112 0x59c06a811911aa 0x1c4603c86e502ca)) (q (w 0x1c441f7818f0a11 0x59c4f6874301da 0x20da0c7c0790dca 0x1284362818f035a) (w 0xb8c07383ab0936 0x25f40b382eb05b6 0x1e443c286e5185a 0x235418683810aa6)))) (q (q (q (w 0x23d449a888904ae 0x248c62789411212 0x2c5a0c7c01f00f2 0x1cf41f741ad945a) (w 0xb6c62c43818dbe 0x1ccc5bb43ab85c6 0x1a3441b87d10dae 0xbac3fa83ab0a32)) (q (w 0x250447a89351112 0x1f4434643ab879a 0x117424d83ab185a 0xf3403c851518be) (w 0x1b5e4be89a48757 0x24240c783ab1895 0x59a00fc01f189e 0x25f4347418f95d2))) (q (q (w 0x1c465a983f28757 0x14fe29f852b10cd 0xfca3bdc6610d09 0x1d642204b17988a) (w 0x102421e4b538dc2 0x2ec6116825c96ef 0x219a5dbc9630685 0x1c241304c0d8cbe)) (q (w 0x30b62f78688983f 0x312e0db86c9014d 0x167c2cd82cf0521 0x1a0c2ef86390cc2) (w 0x7540644c4f8d0e 0x114405884b50a82 0x3166330868098a7 0x87a5d5cbab0d19))))))))) (q (q (q (q (q (q (q (q (w 0x31761b18ab10f8a 0x2772630c6030b41 0x2b8c12e4c638232 0x319e27a801e98cb) (w 0x3172634c4050879 0x2d2656e8b49161a 0x1052635c017182d 0xf341a14c6d8022)) (q (w 0x31c6399834098df 0x2862624c2db1891 0x1f1c5fd4c73879a 0x266c1f78bad02ce) (w 0x1f3c3a187330dca 0xf34204868d0fa2 0x26e4368827c8f8f 0xa443e7837d1336))) (q (q (w 0x177c2f786030d1e 0xa5c16c86370c6a 0x16825fdc3ef07e6 0x59263ac6010852) (w 0xeac3c24c6598ca 0x31de3e8868e8757 0x59263cc99d0aa5 0x2a641ac4ae395c6)) (q (w 0x311c39e82250dbe 0x1eac5e44c7b87e6 0x1cf439f8a35140a 0xcf619e83f29793) (w 0x6cc1f781910aa5 0x1b7c378873d0f12 0x1d0c19e41918db6 0xcf617685550f22)))) (q (q (q (w 0xcc2378c5210aa5 0x109a63ec1f303de 0x105c278474f8e9e 0x59c4a5855498ff) (w 0x44c08a801c9903 0x32165db87389907 0x1daa643c10107fd 0x4046414c898c9a)) (q (w 0x322e36b86da9907 0x167c2cd82cf04a1 0x323e326893a991b 0x15aa56bc6df15ad) (w 0x1b5c51d456b8b96 0x8b46234a3b879a 0x2e0e5c183329923 0xfca649c64d127d))) (q (q (w 0x142c33249f593ea 0x325e372879a992b 0x154c4c6c98d0d11 0x326e04d81ae9933) (w 0x3325c5cb8b11fd 0x2ca264ec2f9015e 0x2b041994c9f87c2 0x193447f4ca18226)) (q (w 0x31145fd4ca398ce 0x288424c849b0942 0x8b411589010f8e 0x21b4437890518e6) (w 0x3124485890311b2 0x231c1e688ff00f2 0x328c48586931522 0x1f1e633801f0636))))) (q (q (q (q (w 0xf4c08c819102c9 0x1e412b88491692 0x64600f836318ce 0x1b841aa870918b5) (w 0x7dc0d6816507c2 0x294c55c8acd0232 0x6b61b1830d04ae 0x2e440a98b511459)) (q (w 0x40408a84d90f06 0x277c4158191035a 0xd8c651890b0d26 0x7c12b88c7061a) (w 0x319c03c886f120a 0x6441168c728323 0x7c3e385ab1202 0x2ea4610401f98ce))) (q (q (w 0xf4c5d286e50e1a 0xbb45e483f3079a 0x1e400f8907094e 0x23fc46c886d0636) (w 0x2ac063401f98ce 0x6b61e987108323 0xa8e1518643066d 0x21223e3c4dd066d)) (q (w 0x121c30449df8246 0x2f2603a8c189753 0x2fee44e835f1195 0x59260cc49b0aa9) (w 0x2fdc1f94c2180d2 0x48c1e5834297ef 0x316e23584149893 0x319e09183cb036d)))) (q (q (q (w 0x9ca5f4cbe905e5 0x8cc1a04c7380ca 0x8d41a24ca38792 0x1c5c38986b11726) (w 0x11e423b8586994b 0x10e2653c55508f3 0xfe421c4ca9882e 0xb40664cab87f6)) (q (w 0xb9c1fa4cad819e 0x122c2778af085cf 0x37c0c544ef80be 0x32be1c786648317) (w 0x8e2658c4a90aa9 0xb40524cb3826a 0xd6a65ac0cd019e 0xa241f44cb78232))) (q (q (w 0x1a5c33f43e587ca 0x32e62eb867e87d3 0x2bc265dc7ab0c25 0x173c2c04cbd8906) (w 0x2ce602a8b38997f 0x154c4c5c98b09c9 0x330e20e8a689983 0x186a662c95b1289)) (q (w 0xf4c4b74cc7895a 0x186456285569993 0xec2ba821e9997 0x333e59f857c999b) (w 0xcd4668cacd043d 0x33562f1868499a7 0x224266bc4c509bd 0x85c2bd4cd98c96)))))) (q (q (q (q (q (w 0x16ac32e4cdb8bb6 0x166c019859c99bb 0x33862b4857a99bf 0x111a671c95b09c9) (w 0x16c432e46d38da6 0x40c040817099cb 0x169c2b4857899cf 0x31a675c5cf19d3)) (q (w 0x33b612880af0586 0x1da25a7c2d3169d 0x1da2677c14d02a6 0x2c3a678c1150202) (w 0x2dac56e4cf3849e 0x1a4c6724b6b861a 0x33de112835a99eb 0x33e62d3856919bd))) (q (q (w 0x1ad267dc5a70cb9 0x111c272811f0252 0x10644e1848099fb 0x161a240c95b0bea) (w 0x32ea4c9c4e91326 0x8944b049c38b9e 0x32ee1ab83550232 0x2cf24d9c9b30c25)) (q (w 0xb0c1294b3d80ea 0x3406297868699ff 0x6f60de81c3034d 0x139a0e1c5171981) (w 0x15a43224d038256 0xccc1888c169a0b 0x3bc0b04d078672 0x341e68384de9a13)))) (q (q (q (w 0x340a685c3cb07e5 0x17bc67c4d0d8d72 0x340c44b87769a1f 0xb540e748978256) (w 0xfe41fd8abc9a23 0x344e32a87bd0eb6 0xfba68ac64b1159 0x1a141cb8d17879a)) (q (w 0x346e2eb8bbc9a33 0x19523dbc7b70ca9 0x12f42b34b2b9656 0x344c4784d1d8d2e) (w 0x348605c81ce9a3f 0x348e1b582130671 0x34961fd897709c5 0x2362693c8c3079a))) (q (q (w 0xfda694cd2709ee 0x10f2695c01b0022 0x872696c3f907f6 0x30a432a4d2f854a) (w 0x1e4696cd2d1853 0x34ce2bb84de9a63 0x348269ac41309bd 0x14f43424d218a8a)) (q (w 0x1ed44ad8d029a6f 0x13cc44b88d89a73 0x201c46183fb079a 0x13d446c48979a52) (w 0x349646183cd1a4a 0x34a6273897102c1 0x18c269dc3cb1755 0x140447a4d3d8c06))))) (q (q (q (q (w 0x350664283ee9a7f 0x1a2a6a1c2eb07e5 0xf344b74d45879a 0x1bce37987309a8f) (w 0x48c62483cb0366 0x352e0aa84f09a93 0x31ba6a6c5d70af5 0xca42bd4d4f8e66)) (q (w 0x354e03a81649aa3 0x220a6aac22d1421 0x18d26abc7770e66 0x17bc3f188f10602) (w 0x161c24c84a9094e 0x35661fc83fb0872 0x19526adc42b09e1 0x1edc3e54d5d8f6a))) (q (q (w 0x34aa6b0c9a51abf 0x175c62c4d2b802e 0x34ae4758d2a98b3 0x15f26b1c2ab0bd5) (w 0xf341f64d658ad2 0x35a60958c6e9acf 0x1cf26b5c2a90bd5 0xbb430c4d6d940a)) (q (w 0x185e3d586169adf 0x31da6b8c9ed0b15 0x263c3474c778e66 0x35d626d83349ae7) (w 0x35de25d809b01a1 0x35e62d98d311129 0xf346bdc9eb07dd 0x35ea6bfc3971afb)))) (q (q (q (w 0x21945f44d81872e 0x34c447a48e991d2 0x19ec19b4be99a4a 0x346447284dd1ab2) (w 0x160431c86410ad2 0x2fa444a82130af6 0x23e447085d71af2 0x1d0c3ad86470c92)) (q (w 0x23d446187bf0f7a 0x27b444b88dd1a4a 0x357469288f50caa 0x23d468a8d2511ea) (w 0x225c46e8d1f1a4a 0x201a44bcd2511ea 0x18ba44bc89709ee 0x95c2dd48c38c0a))) (q (q (w 0x34561d08a0097d3 0x225e693889711b1 0x15e2614cc290879 0x9d268cc57d1a5e) (w 0x27241ae4d1f848a 0x349634b89b69393 0x23641fd8b2b09c5 0x349e69f84f71657)) (q (w 0x982697c6930cb9 0x9141ac4d3f85d6 0x361608683349b07 0xcd26c3c5ab1a5d) (w 0x8ea6c4c21301f2 0x34c44034d8b8dfe 0xd7c1994d8d9a4e 0x296c3e78a6c9b1f))))))) (q (q (q (q (q (q (w 0x10ca6c8c12509ce 0x305c1488d2b0cc6 0x15ec2bc820f081a 0x364e44b88eb10d2) (w 0x17641488a591a55 0x10bc3018d930bb6 0x15a45a0859d0852 0x16b426188eb10d2)) (q (w 0x22545de8897048a 0x296669388071a62 0x35643188d1b0d39 0x126432488e11af2) (w 0x161c65583010bde 0x1d44f6875b0fc6 0x195469687b50f7a 0x23c444a8a5911ca))) (q (q (w 0x13cc46e8d131a62 0x349c403865307f6 0x84c5174a599656 0x136c2be4b2b86be) (w 0x14d404d81a6977b 0x32ae16486088a6b 0x344e109830f0661 0x292c30182f70c5d)) (q (w 0xbdc13b4d1b8d0e 0xec10e4d2b8482 0x34c62bc82a11a5b 0x26dc33f86390af6) (w 0x8da6acc6930bae 0x35e62c3858b057a 0xcd26c9c5691331 0x365618683630226)))) (q (q (q (w 0x1dee1488a4b0ef5 0x4400b801b0f65 0x40435b4d97902a 0x33541484d99898e) (w 0x33561f083df145a 0x258c6cdc12b0685 0x367e1c282909b3b 0x28b45258afd1179)) (q (w 0x9ca57ec933110e 0x3686041820d05f6 0x364a2f2c5e50afd 0x1d8c5cf4d938b52) (w 0x221420e82ed0b16 0x7b42d385b110f2 0x284620e8a10973f 0x368e43f81e916d1))) (q (q (w 0x29b26d2c64f10b9 0x36a639c8da792fa 0x32ea4b0c41d12c1 0x221420e8b6d0782) (w 0x7b42d785b710f2 0x39c08c8da296db 0x1b8c65dc16702ca 0x216403c825d0e16)) (q (w 0xc340f581ed16da 0xd8c65d4b6d86c6 0x1b843848bf09977 0x3d25f8c0791976) (w 0x1f3c0b08c110da6 0x256c52d86e50f0a 0x139428e85210eee 0x219400380031982))))) (q (q (q (q (w 0xc6c44681c310fa 0x21e412283548007 0x25f43468b070782 0x221425385550f0a) (w 0x2db45f88d2f10b2 0x207a003c363061a 0x1d0c1f783a91942 0x2d441e0868d0fa2)) (q (w 0x2234001811915ba 0xc3443f81e9000e 0xe040b0400386c6 0x13d4001886c800f) (w 0x2a32001c4fd10e2 0x288a07ac079083a 0x14043fe4381894e 0x7b45ff40038006))) (q (q (w 0x45447741eb83d6 0x207e0ac89ba8da7 0x219600186471111 0x16cc43ec64910e9) (w 0x1f62477c0031112 0xb64178826f00fa 0x28b43b28bcb047e 0x2cac1988101072e)) (q (w 0x1b4c32488750426 0x2224186887f03d2 0xd7c432888d0006 0x2da23ecc8ef110a) (w 0xfbc1e9883b0286 0xe5c32a87bf0e86 0x21fc0f4810d0666 0xd840018889061a)))) (q (q (q (w 0x7aa432c7fd03d3 0x21fe32a87bf0e1a 0x222443287d910b2 0x2cac43e47d98006) (w 0x21f6369876490cb 0xc341ac82430202 0xbc13a48ef86be 0x2d9c41d49bb8422)) (q (w 0x1d940ac815310da 0xd7c3ec83531376 0x21f21a9c0db0232 0x36c1a9835500ba) (w 0xd4e1af830d11de 0x21923b2c12516cd 0xd4e001888906a6 0x5823ecc24b163d))) (q (q (w 0x21fc3fe483b97fa 0x2164001888903d2 0x1cac4ff400386a6 0xd4e321833483d3) (w 0x21b2432c12b0689 0x85c56f486d89ea 0x21fe12b837890fb 0x2862477c4990aa9)) (q (w 0xf34001886103da 0x1622001c00310c2 0x7b443246918d22 0x2c1c687887883db) (w 0x129c30c48658d12 0x1cc452d84e490f3 0x9720f6c12b03da 0x12a42ab4b1f975e)))))) (q (q (q (q (q (w 0x2db61208c6096cf 0x2bc25f8c11909e1 0x32ee2ce8bff891a 0x26626d1c0031b49) (w 0x105c4c44da59976 0x11c415585e89313 0x36b626b8ce89b57 0x21d20f5c1eb10b1)) (q (w 0x22146ac8daf8ca2 0x15542a984a70a2a 0xd9c0f5870b1336 0x14043fe81ed10c2) (w 0x2234001885d0cba 0x7ae27e88711b46 0x21720f6c63b09bd 0x21d23fec0030ca2))) (q (q (w 0x1a4c44287fd10ca 0x21c46d1888d03d6 0x15543c2897d09fa 0x7ac3498885094e) (w 0x13f44388da3111a 0x218635c84e483d7 0x16d46d748658256 0x21c60f5800310ba)) (q (w 0x21d20f5cb9f03d5 0x21c442c81eb0ffa 0x1ff617a8b0483d7 0x148a42cc3d307dd) (w 0xc4c597487188ba 0x2216325888890eb 0x7ae001885d03d6 0x21b2444c11909c9)))) (q (q (q (w 0x121c30541eb83d6 0x18da436c62f0c6e 0x1102446c5dd096e 0x17bc5564b9f80ca) (w 0x36be5858b069b47 0xc42e81eb1109 0x7ae69388068007 0x2daa403c4711ac5)) (q (w 0xd7c479485d86c6 0x23ce5f581ea910b 0x14d25b5c5ad1a55 0xdac6c4453583c6) (w 0x2db62d68b6c97d7 0x314a3f2c4510fc9 0xd8c5a44c538892 0x346e2d68d1a9693))) (q (q (w 0x236046800b011d 0x23e184827f0615 0x3562184c31117d5 0x1274240430b8b62) (w 0x11a423681aa8903 0xc0768bc497d7 0x301431d8d32978b 0xedc29e86830d0e)) (q (w 0x6c6354d278226 0x18ec5dc84de98d7 0xedc4e28c050d0e 0x287a5dcc53d0226) (w 0x36ac0d74a1f80f2 0x9726acc6871a57 0x19726b1c22f00ce 0xbfc31b4d8986ce))))) (q (q (q (q (w 0x14ac4e24dab8bbe 0x16dc69749c58cbe 0x36ce23586869b63 0x36d65c884d90665) (w 0x139a4b8c9711a05 0x3622273c41d023e 0x25cc0b04db78b6e 0xbcc474871e9b73)) (q (w 0x10742c3471f8006 0x177c1da868691d3 0x36f608f84e49b77 0x36fe03f824304e9) (w 0xd12643c115190d 0xa541044dc1825e 0x4346688d849b87 0x371609984e499a3))) (q (q (w 0x1a126e3c5ef05ad 0x263c5834dc98a6e 0x363e1868d8e931f 0x32161e68c8507d9) (w 0x6a416882a71b3d 0x26be0e589af034e 0x42584cb090d1d 0x137a6cfc4b90966)) (q (w 0x4940b24dcb8c7e 0x155422e85529b9b 0x2a9e0018aa69b9f 0x28a258ec0031639) (w 0xc3514a298006 0x1a9e00186a68d47 0x1ab235ac0030d69 0xc35846ad8006)))) (q (q (q (w 0x1c5e00187168d63 0x1c4a38cc0030e31 0xc35747138006 0x1c3e001870e8d5f) (w 0x1b125d3c003174d 0xc4dc46c58006 0x30f60018c3c9373 0x300a13ec00304f9)) (q (w 0xc0044c038006 0x30560018c148013 0x32925c9c0031725 0xc67e4ca58006) (w 0x206427b89088007 0x13d4280880a99fb 0x88a67eccfd1ba3 0x140440b4dd3961a))) (q (q (w 0x375e3498db69bab 0x21c43a8c7510ef9 0x6cc02481b48efb 0x35406b81b28093) (w 0x17fc356879e90e3 0x2514271847d083e 0x4c609884e488fb 0x16723cfc96b06b1)) (q (w 0x37662b482450b52 0x2262556c2d91559 0x1fda6edc8ff0402 0x182c3184ddd8952) (w 0x378662887d09bbf 0x1a426f1c3d314da 0x5c3e046918be2 0x3796489801b0022)))))))) (q (q (q (q (q (q (q (w 0xfbc1fa83c31879 0x11a62348db29bcf 0x36ce13b803104e1 0x6ba6f4c63d0cfd) (w 0x2ad2155c2ab0552 0x37ae2d08ab583e2 0x4da6f6c36116a1 0x4946dc41378d4e)) (q (w 0x9fc14483ba9bdf 0x37ce1af8ab09be3 0x37d6123842f0b3d 0x29826fbc2b70bfd) (w 0xd9c1ad8357047a 0x4241b08b4c94c3 0x37ee1af86d29bf3 0x1e4a6fec11509bd))) (q (q (w 0x9142d14793844a 0x171c2e686809bff 0x303c3c98ae69c03 0x2bc2701c5cb0b92) (w 0x134c3224e0580ae 0x381e2d4857a89a7 0x38262ce80610b35 0x168a705c5cb0b92)) (q (w 0x17241278e0d9632 0x10bc6a54e0f8b96 0x4f40a387369a97 0x23441168aee9c23) (w 0x4640a2814b10a2 0x384e116825e95df 0x172c2e684c30c89 0x25241aa4e15861a)))) (q (q (q (w 0x97c13082250402 0x168c4c4835c9293 0x20ce69b88329c2f 0x173433f4e199276) (w 0x34b42bc4e1b8b8e 0x171c1428e1d8af6 0x40c0b84e1f8b96 0x388e09784e49c43)) (q (w 0x3e607c81090e6d 0x244c34c84bd0c59 0x172c2e385c919be 0x3896323893a8e6f) (w 0x97c03c84f71029 0x389e32a87bf0e1a 0xb64713845315e1 0xc1439b89371146))) (q (q (w 0x382c11282850606 0x17242e5859d0516 0x172c2e4859a8607 0x389e70f891e8e6f) (w 0x1cda714c64b1175 0x2dbc32a43038606 0x309661282608e6f 0x3346186836119a1)) (q (w 0x247a715c5310acd 0x38be49b8e2d8c92 0xc0c718c5ab0b4a 0xc0e1458285060a) (w 0xc0c2d785a91c5d 0x247c4d1857a9c5f 0x172c2e3828f0516 0x192c32488bb051f))))) (q (q (q (q (w 0x24dc719c3031347 0x244c2e48e2f19be 0x16a47164e2f8b96 0x2bc2719c3031c66) (w 0x16bc705859b09f2 0x114c2e48e33126e 0xc0e71783030b96 0x37fa229c649126d)) (q (w 0x24ca6ffc5cb0b92 0x24a43f8830112de 0x255a717c97d0606 0xc0c4948e33883a) (w 0xe841d18e189c6b 0x38662e385cd072e 0x244a71bc30d06a9 0x55c1ad4e3989fa))) (q (q (w 0xe641cf87189c77 0x13a470c8b009c7b 0xd6c18681191176 0x1ce2580c2d906aa) (w 0x2c041e083f3198a 0x107451d88d106ce 0x24a416c84f5120a 0x268e4d189370606)) (q (w 0x247a71fc64f1275 0x22ec70f8e418ca2 0x311a721c3631c3f 0x28444824e4580f2) (w 0xf34722881509f6 0xb6472188d1045a 0x13ee45183031252 0x2412508c6511175)))) (q (q (q (w 0xf0458b4e4389ea 0x28ec20e88d11602 0xc0c49482d91c86 0x27fa27dc9a309f6) (w 0x1efc3998b01845a 0x39262fd87129c8f 0x8bc06a8027174d 0x97c130816502ce)) (q (w 0x387a709c0791c26 0xc347144e1f861a 0x39361e0835d1c97 0xd641b08e191175) (w 0x2bbc72683ed1c3e 0x286c2708e13102a 0xb64372870d0e86 0x19543df873311d6))) (q (q (w 0x13ec49b89a31146 0x2342475c3031252 0x1efc39988eb1602 0xc0c49488a30caa) (w 0x23ae27d89371346 0x256c47589451209 0x13ec49b86550f6a 0xd7227dc3031252)) (q (w 0x2842475c3c10232 0xc142d8891f06c6 0x268e27d828b050a 0x23441ac830d1421) (w 0xc0c494841d1aaa 0x50c520881495df 0x1d0c3728a1b10a2 0x2bbc08c84e90eee)))))) (q (q (q (q (q (w 0x10746aa88d105b2 0x16c448f83031252 0x13ec1458285060a 0x355446889a31146) (w 0x228c1818929083a 0x25f44b749a39c86 0x244c43c87a715df 0x24cc2f882d909f2)) (q (w 0x24a427d89a30b6e 0x38ec4684b018606 0xf041e983cd10a2 0x13ec4d1826d1602) (w 0x1a542978e1a9603 0x185448985d11276 0x23a44f687a710f2 0x17c42da891f05b2))) (q (q (w 0x13ec4d185b71266 0x24124d1c3031252 0x1cda4d1c9a31602 0x268c49b83cd05b2) (w 0x384e03c82609603 0x23443258e151175 0x268c49b8b011c2b 0xd541e087369603)) (q (w 0x386e4d1893705b2 0x389270fc11915ed 0xf041f683971c02 0x24a416c8e1f06ba) (w 0x9b4182862b0606 0x1efc3a1828b050a 0x386c32a87b512b6 0x24dc27d8b01120a)))) (q (q (q (w 0xf0465b462b9346 0x195471787b49c37 0xa2c18380bd060a 0xa164d18937050a) (w 0xc1e31588d1079a 0x13ec70fc5b31c59 0xc1e18389a3126e 0x228c716ce470ca9)) (q (w 0x24a431588d1060e 0xc1e4d189370606 0x19547238e4b11a1 0x24dc18189291146) (w 0x387c183c3071346 0x18ae4d1893709f6 0xf3471a8cb711a1 0x1ed431582850782))) (q (q (w 0x24144d189370caa 0x13ec183826d1602 0x191418688d084db 0x1d0c45d83f3079a) (w 0x19545e587bf1c32 0xb642e585cd0986 0x9ac131857a850b 0x9ae13685cb0b8e)) (q (w 0x107413682251ae1 0x24146ae83031252 0x18421a4285850a 0xc342698ab8860f) (w 0x172c14585cd04aa 0xa1449b82630606 0xb644fe425584da 0x95412188d1044a))))) (q (q (q (q (w 0xc741fa425584da 0x22ec1358e4084c7 0x140440a425584aa 0x1e6c3868ae704d7) (w 0xb6427a890516ca 0x95445182251252 0xa1449b830304da 0x389c5488a1084ab)) (q (w 0x942136ca9106ce 0x24ca142c59d1c16 0x172412a862f14d6 0x14bc48943038b8e) (w 0x1d044cd830309a7 0x1454700839707de 0xf342e685c70cfe 0xc0e49d826d11a2))) (q (q (w 0x172c14585c90509 0xa2e4bf8d9a850b 0xdb427dc64f1175 0xbb4722462b8606) (w 0x8b427d836f102a 0x18ac45182851252 0x9b44688303079a 0x172412a862f1266)) (q (w 0x2854344426d8b8e 0x9b432e42858256 0xc0e086833284db 0x24a41b7c4a7131d) (w 0x24cc2e585c919be 0x9b434a89130d26 0x18ae45d8e3f09f7 0x1c0245dc4fb191d)))) (q (q (q (w 0x268e6bc897f8d62 0x18c403c84991441 0x172427e89130d3e 0x13ec13682550b8e) (w 0x228c2028501102a 0x22ec48f828f0af2 0x23a2136c5cb0b8e 0x9b431544fb93da)) (q (w 0x1dc42c28a1884db 0x18ae09583cd050a 0x25123b8c1f7063d 0x1a2445dc7cb1426) (w 0x266c53584d293fb 0x17c428a88e90f32 0x171c2e6867f1c86 0x16dc49985af1252))) (q (q (w 0x16d448f8c8f04da 0x9b4451865704da 0x18cc24c8a8689a7 0x107412a85c70b92) (w 0x24cc2d58929120a 0x284627a8e3904da 0x247c5088693191d 0x284613689330b62)) (q (w 0x252250acc7907e9 0x27341e08ba50e1a 0x129c1768a3b11a2 0x1c345d2494980f2) (w 0x11043ab8878950f 0x15fc49484050be2 0x7dc4a4891f0b4e 0x171c03c8a8704c2))))))) (q (q (q (q (q (q (w 0x134c176826d0b96 0x26e2269ca11094e 0x9aa2e9c5d50ba6 0x2ba46e6426b89a6) (w 0x63c1fa44d387e6 0x9ae1358e38831f 0x4ac3abc8af1349 0x107450b8b069293)) (q (w 0x9b432d826a9423 0x9b61e68c9084d7 0x285e1fa8a0704c1 0xfd2543c21914d5) (w 0x323e2538b01933e 0x872648c05b0869 0x191c49b4cb78072 0x17e43444d7184d6))) (q (q (w 0x38060148c149b37 0x382e0fe82e304c1 0x1dba257c76d095d 0x1db62638315029a) (w 0xfbc1cb839b1065 0x1dbe2e385cd078e 0x1284220845f0aad 0x108435981389067)) (q (w 0xfbc21e8c3d079a 0xe5c202885907ea 0x154c28a868509be 0x251448284c30ede) (w 0x1d0c2e385c10b9a 0x35407387b512b6 0x1efc372816502ce 0x19543de875b1336)))) (q (q (q (w 0x9ac49b88a300f2 0x24ec34b8913102a 0x24a209cc9331ae2 0x4e649981391c62) (w 0x266c09c88ef0c61 0x1a5c48986550f7a 0x24cc12a85c70b92 0x35c449d826b126e)) (q (w 0xc740c9827c8273 0x3041bf829907a2 0xfd41f9816704c2 0x1d0c372870d0d9a) (w 0x24dc2e086550f7e 0x1fc450f82eb04d6 0x12644518d71097a 0x171c2e481390c66))) (q (q (w 0x64e40a893304aa 0x266c2ab85150cfd 0x64c48986550f7a 0x173409c86330932) (w 0x24cc12a85c70b92 0x35c449d826b126e 0x64e13584528273 0x247c2d9828f1c51)) (q (w 0x1c7212ac26b126e 0xbcc03780690d4e 0x24cc0c9825484fb 0xf1c34541398272) (w 0x173429786848327 0x244c1fa83970b8e 0x24dc32a87bf0e86 0x4e445182ed04d6))))) (q (q (q (q (w 0x95613589371c4a 0xa3e0b3806d0d61 0x24a218ec0790881 0x1c3430c85f11c06) (w 0x1eac3de875b0f7e 0x4e440a86550f76 0x4e4253826b126e 0x4e4451825505da)) (q (w 0x114e176861a84ab 0x127a2e0c2ed07d9 0x127e2a985550a2e 0x171e08f81290d69) (w 0x138c49484171bfd 0x95409cc139160e 0x19543da897d12b6 0xf34468826b126e))) (q (q (w 0x24dc1e68e148b9b 0x256c09c46b384d6 0x1ed46ce88d112fa 0x24dc40a82550caa) (w 0x1ed209cc5cd04d6 0x173632a825597aa 0x2414359826b126e 0x2bc209cc1390d67)) (q (w 0xba41f6471d80be 0x266c531476f874e 0x1c5a482c7bd102b 0x1141a2491f85c2) (w 0x1c3c37e493b8256 0xf1c38b4d718472 0x13fc09c4dff87a2 0x50c1b0894e9c07)))) (q (q (q (w 0x380c4894e158272 0x4e46fd8e109227 0x27ac1f64e03861a 0x386636b87b49c23) (w 0x234458b83c11c29 0xbb450d88511c32 0x24dc32a87bf0e86 0x20a40b84b1784d6)) (q (w 0x383c2d280f91053 0x251420b89290b36 0x172c2e4814309c6 0xc3409c836112b6) (w 0x155425487f081f3 0x29b442880f903b2 0x266c3da897d0272 0x24dc48986550f7a))) (q (q (w 0x228c58b893304d6 0x172636b88d081f3 0x24dc32a87b501f2 0x25f458340f984d6) (w 0x195466287b48b97 0xc346c189290fe3 0x3e4701813906d6 0x1ed42e4826b126e)) (q (w 0x38a413589370caa 0x388207cc26b126e 0x4d43564139810a 0xae4160858884d7) (w 0x3e607c86b28b93 0x1ad2359c22304e5 0x14dc5c24851826a 0x92c63048a3876e)))))) (q (q (q (q (q (w 0x984158823a91a3 0x1cc130491384ba 0x24ce13d823a9253 0x97a49bc6131261) (w 0x98258bc25d1b86 0x16141a34c618532 0x383e178861a9c07 0xc7a70ac3a1063d)) (q (w 0x522102c39f040a 0x2e72082c10506c2 0x362c389414985da 0x362e127859e973b) (w 0x9825f2c02317c9 0x235a70fc023004e 0xc7a710c81b06c2 0x18a0fcc1f9073e))) (q (q (w 0xb743894e258156 0xe6c1f74e2785ca 0xe5c3b88b709c53 0x20723b8c5d7136e) (w 0x7c41aa41db83b6 0x1ac21e4e2f83e6 0x24c0cc4e31883e 0x38d631c85788127)) (q (w 0xd0a71cc5a50af1 0x178c10e4e3b825e 0x39060ca83ee9c7f 0x22f471cc5691c71) (w 0x390e45a88b7130e 0x28aa148c0f90521 0x3e43ed4a2b81f2 0x294e07c8a528fb7)))) (q (q (q (w 0x2b02525c0f91495 0x3e44bc4ac181f2 0x28e607c8a3892f3 0x28b24e8c0f913a1) (w 0x3e45b44a2d81f2 0x4607c801096d3 0x5a4e3c0f9138d 0x3e400d401781f2)) (q (w 0x313e07c8c4e8037 0x3282636c0f918d9 0x3e466a4ca181f2 0x346e07c8d1a99ab) (w 0x367a3bdc0f90ef5 0x3e44d74d9f81f2 0x31ae07c8c6a935f 0x37aa530c0f914c1))) (q (q (w 0x3e455a4deb81f2 0x7ac06a813681f3 0x2ad609d8778826f 0x1f0a67bccf704b9) (w 0x54c1ad4e478022 0xc341b083329c97 0xf2438b4e4d9192 0x4400d878e9c9f)) (q (w 0x228e0eb88a29ca3 0x92c17c8603164d 0x6c00b87a09ca7 0x16cc6674e558022) (w 0x5c7234ccf8426 0x176c2bd4e478036 0x39662d98e57841e 0x396e0f981ef0669))))) (q (q (q (q (w 0x16cc10785db0b01 0x4400d87689cbb 0x398604a803c9cbf 0x1c5a6b2c5a91ac9) (w 0x208a731c399073e 0x5343b54e658752 0x16cc2eb85809ccf 0x7840ed882c9cd3)) (q (w 0x74c0ec87d483b7 0x20740ef87d683c3 0x84c6b241e183c2 0x292c17a80c68fab) (w 0x2540d381af037e 0x1f5e05780c6837f 0x359617b82fd0521 0x6a404c817d0521))) (q (q (w 0x37ca735ca4b035e 0xf7c1484e6d8426 0x4144484e6f87c2 0x1a12738c8931046) (w 0x5c00e42ab8556 0x1a1a739c0110036 0x5ec4d74e758542 0x39de18a8d82935f)) (q (w 0x394272fc0171cbd 0x17cc30c4e51802e 0x39e61868d828be7 0x2cce5258b330521) (w 0x39ee6c186411331 0x38ec11cc2b90471 0x90c7254dc19b82 0x4ee09d89ae9c97)))) (q (q (q (w 0x26be11f807f04dd 0x39f60a681530f81 0x4ea73fc5f70d15 0x82c737413b8032) (w 0xf844f04e819be6 0x3a065168e809d07 0x3a166c98b1b1bb1 0x3a1e2a185451c8d)) (q (w 0x159a744c61f0b41 0xa42745c6970962 0x185254fce6f153e 0x292c1554e8d8bee) (w 0x19041ae83e11cde 0xf8468842ab8c72 0x34464cc859d1636 0x3a3e0f98d8310f5))) (q (q (w 0x38d273dc5ad1cf5 0x32e42d98e358bae 0x3a4e22e84389d23 0x3a560a9814d11ed) (w 0x16bc65dccbb0b3d 0x3a6658d859c9d2f 0x25da74dc1290d61 0x381413b4e9d8782)) (q (w 0x123414882fd1d3f 0x25ac4cc82d31636 0xc4c320835b0b5e 0x16bc32e4ea186b2) (w 0x1a2468788b69d47 0x83c56f4b07960e 0x3a96301859c9a1f 0x3a9e25984b910cd)))))))))) (q (q (q (q (q (w 0x25b24afc95f1a05 0x15144334ea98dca 0x3ab62a28e8a9d57 0x32e25e6c07d1799) (w 0x16cc2bd4eaf8d2e 0x178c1484eb18bae 0x2cec56f82909d67 0x9e41618a2d1a26)) (q (w 0x1d0c3d84d1384ea 0x1a2c2f7859c9d6b 0x265e4cb8a6a9d6f 0x27a610989e91a25) (w 0x344e12082f504e1 0xa4275cc3d10d19 0xccc19c830f0416 0x2f3275ecac11d77))) (q (q (w 0x105c6814bcd85f6 0x3b0600582229d7f 0xfca761cb391d2d 0x5fc4334eb59d6a) (w 0x2b5e56b81649d8b 0xfca763c07505e2 0x2d4c0b24ec985c2 0x3afe4ad8ebe96a7)) (q (w 0x1b6a765c12b12cd 0x12646544e339c66 0x21403f84029953 0xc242d989e91d62) (w 0x3e47524ecd8426 0x359474f4ecf8522 0x39ec189896b091a 0x1dfa73dc2451b06)))) (q (q (q (w 0xb847464ed180fe 0x3b4e03481629d1b 0x2ad25c6cb8d0b39 0x9147504ab58282) (w 0x3b5e20e8bc69dab 0x3a5a65fc405197d 0x39bc5304ed9848a 0x3b6e58c83fe94c3)) (q (w 0x33aa09cc1d30271 0x63a675c613080a 0xd7276ec07505e2 0x4f41ac4edf87c2) (w 0x26066ab89809dc3 0x3a8a6abc17f034d 0x2c6c4cc4ee386ce 0x3b9e31c8d0e9dcb))) (q (q (w 0x219a774c2f107e5 0x186a775c6850bc2 0xbd41484eed8f56 0x267c7744eef85f6) (w 0x1ac46ff44ad895a 0x3bc617483f49dd3 0x168a779ca4b1ab1 0xbc46634ef595e2)) (q (w 0x393e1e18e4e998f 0x3bde75786391d61 0x6ba5aac2f116a9 0x3a941484ef9872e) (w 0x39bc1ae86410626 0x12c425b8c6a9df7 0x3bdc4628e910cbe 0x12a421f4c6b9d5e))))) (q (q (q (q (w 0x3b561b38ed49def 0x3bf65b68a4b189d 0x31a77fc12502c1 0x3ac44434f0183aa) (w 0x30b466f4f0383de 0x1c1e38382609e0b 0x3c1e14886071b2d 0x181c248849514a1)) (q (w 0x2ffe5ff8c8c94a3 0x2c3a784c7ab10f1 0x389a785c417044a 0x389e48982610dfe) (w 0xa42786c397063d 0x2d41484b2f965e 0x282e16a8a0a9e1f 0x38fe2bc8e3f0af9))) (q (q (w 0x309a02ec05d0b3d 0x3a642cf4f1180e6 0x3c4e09288549d33 0x2cbe1ae824b165d) (w 0x25ac1488a0b0b3d 0x1a121a4c3130692 0x1c8c18f4a0b8bd2 0x3c5608c81d08e47)) (q (w 0x180c30084570521 0x18e432f866119be 0x2cba78bc5dd0bbe 0x177c1484b2f9cde) (w 0x198462086871e33 0x2c1278dc6830c72 0xb0c3174b0585f2 0x21d643a82909e3b)))) (q (q (q (w 0xd7416782c30c69 0x18b278fc2911cde 0xb3c78e4f218c0a 0x3c8e005821c9e3b) (w 0x3c9670e829b0af5 0x14ae32f852b0d09 0x1682793c41d1aa9 0x105c4ff85ef044a)) (q (w 0x256c4be84e30d1e 0x198462082909e53 0x39bc0e74f2b8c72 0x33862d28ce09e5b) (w 0x3852782c6391e09 0xb1c1824e158e52 0x1f6a163c0d10192 0x19041a44f2f9cde))) (w 0x26e21a4cf2f1cde 0x3aca798c475055e 0x39bc43a4eb38cc2 0x43ac6850bc6)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,6936846554941240811728777253167108),(3,279256163923705876),(4,19949194611137382822494212),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(15,8412530502476195242009),(25,1121523314164293729),(36,1288063580369010695),(46,8560329705973257265287),(70,92369178460297),(71,131953274978448),(73,47193029724323313617874886896212115460),(122,463918593126686745),(124,1040433780048076967),(130,1139511323186667673),(152,188022327074823),(155,16321605477540953281576964),(156,55616823417928518548504709),(157,549711874266461908909560070291),(159,689133764974657566),(164,202317723689001),(197,981886983952621719),(199,270242367599181832),(200,53198639737299335484866695),(201,25636487227),(214,7382368287),(222,67405731727066671241920652),(223,2821343744180241810753128682455294829202047109),(225,563003285842878486),(237,725163659088871452),(240,725163654659670032),(244,19931783206),(245,548888),(246,138003474841748),(252,1387137825308483604),(258,1387164214124453908),(260,10773348927599370608644),(268,194065480187912),(270,810742502202318980),(271,1026915284316102788),(272,1026919682362613892),(273,1026919682631049348),(283,10846928735012546469894),(284,10847144917140509089798),(285,10847144912193109417990),(296,819750800968704134),(297,1035923583082487942),(298,3088446),(305,1441181021038223381),(308,194073801728008),(309,119989097627488584571437060),(310,463901001410486280),(318,18610530701354691351287750754771795977),(322,60478978449433),(325,391847256468676633),(327,1002816059063685925770140729350),(328,102266259734690),(337,68916557090809215412502669),(341,344403476630953371046973670445647983198356),(355,594274089346039146732810502280),(371,175925887344657),(385,846777897163571353),(387,126457663250599),(388,1031423831812808851),(389,76473745654667421699965096),(396,837769598330101906),(398,1477224662806372377),(400,138004615635100),(414,34155733432781783349534728),(415,279253416688271382),(420,315820422504798828409591007303267458998422),(421,125356406186036),(424,10920927384338228887577),(425,950360688592978068),(439,7584145505),(448,508960090381402120),(456,124258908332187),(457,1135011022027194523),(469,23690330174),(478,436899746759016496),(482,153941761663001),(491,25636069407),(498,12819284126),(500,9335178533710866424028),(501,22952861783),(507,80273342496835),(510,887298196832829572),(511,896305396087570564),(512,950348591616016516),(513,124804368744580),(517,1459221259950268420),(522,125358017388676),(531,12027736550504854511622),(536,126458200178887),(537,137454121574547),(538,126457663250566),(547,15053020595190753755202),(549,923326993851793540),(551,932334193106534532),(553,1657386792527724585),(554,986377388634980484),(555,119860593524899),(564,1153060606586691772),(572,196819494248527),(574,846784840889718351465965305860),(576,227056735150159),(591,123323420671532150286983234),(598,62128917037073),(599,2271892347914856037619194541916176),(617,3210012718392718598152),(627,1540287703248216083),(631,14966907031),(637,227056533954647),(644,227055325896730),(647,1008928926440472731),(661,1139540462795194525),(666,8301958157414907936913),(671,9335169515514481582200),(680,1585335794821365837),(693,15436906723),(695,7464659628802952667877398832029704),(715,563003285842878534),(736,1441214007326769193),(739,15089828501747556081668),(740,196819494101039),(741,27716886631),(742,991294),(745,2292182188181463838263381710028846),(754,8449626711987856973988),(756,1080994217999302828),(757,1135039063399170220),(758,1135037413527748780),(761,13577312601638340788271),(767,13503521126143398363182),(772,131957436039342),(773,131407076245678),(776,1585329198691262513),(779,15680241429891399680048),(789,56630687752217),(818,138555311210682),(840,62129319690278),(849,1751936540138848260),(850,176478126571600),(851,1769950938648330244),(852,62870046267194771252543621),(853,594278926303732231058777817224),(854,1787965337157812228),(855,1751958533056086060),(856,1823994134176776196),(857,4706083583113257583045430704406660),(858,1842008532686258180),(859,7748447747163028619411),(860,2809911),(861,563003285574303773),(862,4169401048307872350216),(863,1445717610041311280),(864,63475173286816934754680979),(865,3318029),(866,945818229869015573520586227756),(867,3318031),(868,3350799),(870,3547409),(872,193520556793885),(873,828761849185247365),(874,125354527137816),(875,3383351),(876,27649646672),(879,3449113),(881,3514649),(882,3547417),(883,3350811),(885,3416349),(887,3547421),(888,193522435891229),(889,2547999),(890,3547423),(893,3350821),(895,3252519),(897,3350823),(899,1589797059492610056),(900,3481897),(902,3547433),(903,1769972931565568044),(904,7382482992),(905,1783483730447679532),(906,14499618272979467206722),(907,1819512527466643500),(908,1842030525603495980),(910,117661570228375),(911,18610368442077862137924355328336510980),(913,1265544484197007380),(914,3449141),(916,3547445),(917,2548009),(918,3449143),(921,3547447),(922,8523251546600273993878),(923,8120680496),(929,3547457),(930,3252549),(932,3252551),(933,3318085),(935,14462706768234515324934),(936,12876304794493026664514),(937,3318087),(939,4161200150),(940,3481929),(941,3514697),(943,3318109),(944,14942340130748496445506),(945,2941225),(946,5838725145),(947,80273342496875),(948,756685010740740136),(949,1026900988382969956),(950,100615985537171),(951,1441220607819104301),(952,6247616059698279057990599152410644),(954,2809966),(956,1134987379439861884),(957,76473265944715673285705885),(958,2515281262251981717995589676318748),(959,1080944183911415920),(961,963850593599782998),(963,2892061),(966,175925887311889),(967,819735405523927094),(969,1071983720074371111),(970,3449191),(971,3481959),(975,71939646596753318401589398),(976,1035908187637710950),(981,3481969),(982,1040455769877504071),(985,684627416702812184),(987,3448953),(988,1071984270167023814),(992,1008886589873487968),(993,810728206269186100),(994,1121499673590669445),(995,8154348193072454975652),(996,657604719426961424),(1002,1040457421158785193),(1003,53199193144132843315757192),(1004,8781695141208258961583),(1005,8523251547150365327510),(1010,557135889458790364289495687303),(1016,8121016407),(1022,62870599741582824055120008),(1027,138554573168781),(1028,59546533321462762991394950),(1034,28790628449),(1039,7932928714643804070023),(1044,4624845006277499011746055524106388),(1049,1585447395251560456),(1053,66522131382292),(1057,6715326459403781218327),(1059,711649014467035166),(1064,123615875086332472095555588),(1068,21475328031),(1070,1121500773102297223),(1072,5838921750),(1074,5838921753),(1075,1117012568181407864),(1077,9150409303414520447096),(1078,77380144848956866029813934),(1080,1288063580368969747),(1082,42041906536141913247771881717579899037),(1084,1657386792662081584),(1086,9335097462319832539309),(1087,1116994424628510761),(1089,170430141227039),(1090,824258248953725061),(1092,22952468567),(1094,77380587593332632860598448),(1099,1491011),(1105,42041865968848336764812812286730371220),(1111,210560637919254),(1117,25703538775),(1121,77380144848956864486310063),(1122,5192923329040936262423041348542620),(1128,8892375605648435896495),(1133,623994626029900987564490457236),(1135,77380587633869427754893516),(1137,1080968925809049744),(1139,1035926876180766772),(1140,196819964190807),(1141,824256599484260375),(1142,1080990366486618164),(1143,23624032353),(1145,22012256297),(1147,1116972980930379896),(1149,16913301625),(1154,25300967521),(1161,732949363068065805943653335046),(1167,14905478176593219559468),(1172,10920688686960572833809),(1177,10847144912193042309126),(1179,13577884562641187070032),(1181,11437373169105750794247),(1185,175925887426591),(1186,22952075351),(1187,76473782579684608089497653),(1188,47832917008409),(1189,2892057),(1190,18858385500),(1191,855785096552554646),(1192,1261037034399662085),(1193,25636036639),(1194,125356406153316),(1195,227054990180374),(1196,391851652166107144),(1197,3383639),(1198,2810185),(1199,3800421130838347137049),(1200,56630687612950),(1201,3383607),(1202,2287643984011888607240),(1203,279253415144636436),(1204,7564052382712138514580),(1205,1071984270166614182),(1206,1261055728110739476),(1207,210014305050686),(1208,1265559328744988697),(1209,18858303510),(1210,47830433710088),(1211,2809918),(1212,68009604521225754697244822),(1213,15302295673),(1214,3383679),(1215,1328598175166021636),(1216,47833453879327),(1217,5838921759),(1218,824246153520529555),(1219,8744567407048492089396),(1220,188029844250711),(1221,23690141718),(1222,2891886),(1223,62129319977040),(1224,833250051756556328),(1225,495452589698629654),(1226,9335137996365948010692),(1227,508960090381541446),(1228,8560329705973257527465),(1229,3514721),(1230,2892097),(1231,21542740048),(1232,436893148481290288),(1233,7261357674914027856799856716726276),(1234,3129399),(1235,2810177),(1236,34088551841830),(1237,57429843203460139597349006),(1238,227052842434582),(1239,55617081744409742328144007),(1240,756688860037414952),(1241,1724940787072729168),(1242,1116976830227611700),(1243,9445872508951536042172),(1244,262470492037476332793191841836),(1245,70124486754712069675851909),(1246,846777897163399315),(1247,103366442524819),(1248,10920927384338228887560),(1249,1914160141344555088),(1250,1153060607526084765),(1251,77380587498732848208527522),(1252,11806740463773598007344),(1253,23689936944),(1254,53331683164208),(1255,833250047327371304),(1256,105015844151461),(1257,3416373),(1258,9445872508950931939516),(1259,9445872508949925167261),(1260,1337631218984419376),(1261,8781695141206178586793),(1262,176473294159880),(1263,7895918079571503816727),(1264,7010591510958125162646),(1265,3137857),(1266,393247),(1267,1153058409375244457),(1268,76473118411300978417803400),(1269,2629753),(1270,3383655),(1271,77380587593335931865440464),(1272,70126220762169645747732615),(1273,77380587593332631719485609),(1274,62129319690288),(1275,96723511387634440917876796),(1276,1121498015665127448),(1277,138548666081304),(1278,7382818903),(1279,20804198438),(1280,27649359932),(1281,4026982438),(1282,3449161),(1283,2629929),(1284,76473745654672370307825840),(1285,626473226597592430477972045996),(1286,1017933926403367090),(1287,125354526547992),(1288,7584145495),(1289,3449175),(1290,53332488454192),(1291,270242368673054728),(1292,4161200166),(1293,21475229727),(1294,27716673606),(1295,83572547723273),(1296,53331683213320),(1297,436899746759098376),(1298,53331683229704),(1299,66499000599473590939918484),(1300,2150190453584585897409895756611588),(1301,76171182117838041390874757),(1302,1139514621721690274),(1303,828762948898160788),(1304,193522435891291),(1305,47834125090884),(1306,3449129),(1307,3023145),(1308,626453277144609765429198618758),(1309,450608),(1310,70124486732194071404748933),(1311,1139531116677685405),(1312,153934379556886),(1313,21475287088),(1314,9335097462319832735908),(1315,1139534964633067667),(1316,828761849185075261),(1317,1139514621251829917),(1318,6510215230),(1319,6510215199),(1320,72241841050081336164081814),(1321,55617340025844523399823508),(1322,27649646684),(1323,1126024165750956215),(1324,991299),(1325,3514711),(1326,3129535),(1327,1720476225007665302),(1328,75262384554053699334561942),(1329,23623245921),(1330,23689936956),(1331,53332488470588),(1332,53332488675398),(1333,193521630584924),(1334,3129375),(1335,23019135068),(1336,1333127614860410888),(1337,76169374120719644240347284),(1338,175929444253737),(1339,833265998501306502),(1340,1044961022799282309),(1341,270242367599198216),(1342,138550679355445),(1343,436893149018005529),(1344,66497856775239681491239059),(1345,117661570228391),(1346,62870636653085369849487502),(1347,4169401060401426366472),(1348,436896997980028950),(1349,15053047628335000698926),(1350,391851652568784904),(1351,27649777761),(1352,1153058409375260853),(1353,391851653239922713),(1354,1661854653530554376),(1355,2695465),(1356,153941761531912),(1357,436899743067701256),(1358,3210048749938382413832),(1359,4503148070659668846165739286274198),(1360,1261030437330010129),(1361,1017933926738911410),(1362,1477219165248233497),(1363,14093816933753324945452),(1364,153941761531924),(1365,828761849184362517),(1366,8892402629997260054577),(1367,1153060608666992797),(1368,846777897297813668),(1369,72845455256526777146785932),(1370,9297875169613139968124),(1371,4169401048307872243732),(1372,1121496924677243028),(1373,436899746759081992),(1374,1477242806694625348),(1375,14610298737421724516418),(1376,851279847053607069),(1377,8855193813449732988937),(1378,3023201),(1379,175930249445405),(1380,75566055071195379098968221),(1381,756695457309204614),(1382,828761849185280148),(1383,163279154610184),(1384,154487894016080),(1385,66497856775238581375606917),(1386,1121499673590669476),(1387,279249566853939208),(1388,92368640614409),(1389,3579082725447514095624),(1390,1121500773102297238),(1391,9335097462319832473764),(1392,216195324652494868),(1393,163279154626568),(1394,1261038134985170951),(1395,1333091880732508185),(1396,2629913),(1397,279249566853939220),(1398,153941762449433),(1399,227056735281214),(1400,117661570228358),(1401,136903023714438),(1402,125356539822133),(1403,188023401275414),(1404,153933305774085),(1405,153935184863237),(1406,76473413379056670485979157),(1407,125354929201182),(1408,53331683147824),(1409,1477242804882251784),(1410,72845455265533977341075592),(1411,115461603283169071839584308),(1412,508967236401610800),(1413,3137895),(1414,12819210398),(1415,1121523316177813670),(1416,963857191877664901),(1417,1135012122142802076),(1418,9150553435095270719608),(1419,732948758531360015135107252228),(1420,896317493198864519),(1421,131957435981998),(1422,33551491928950896100589612),(1423,1697879602057478152),(1424,508966136084504593),(1425,1855545176266244144),(1426,828762948695810071),(1427,71937838568131166416920721),(1428,8523251547150365376687),(1429,1031424932129874068),(1430,196825936879654),(1431,41543060570417834259477853543242899606),(1432,846777897163235461),(1433,5131994375935777747448446611333268),(1434,9445872513900143747260),(1435,1080981565830127687),(1436,1044962122310688903),(1437,1022420481855627428),(1438,1477242804748099601),(1439,1022418282630906004),(1440,1085494519158849702),(1441,1477224662806372369),(1442,8523224525002509566087),(1443,67102393539577835217404049),(1444,75264044810566526567694486),(1445,1135011021691650204),(1446,8449437547608159715461),(1447,1076461478293684399),(1448,828762948898250902),(1449,360325355262885896),(1450,508963386902937617),(1451,828762946816958503),(1452,1657386792527913008),(1453,131951059410985),(1454,210560637960240),(1455,828762948696850495),(1456,67102172214685994126139542),(1457,66497856797758229383905413),(1458,196819494297638),(1459,193520556802065),(1460,6789226077373598974100),(1461,8892371076208741654664),(1462,1085494517078286505),(1463,25300549680),(1464,77380587570812985120686244),(1465,1540287703248265241),(1466,1396163716931960863),(1467,1477236207812411397),(1468,23624130657),(1469,120960373129285),(1470,14094443002827449352254),(1471,21476384816),(1472,7047444454062500708488),(1473,846777897163571333),(1474,41210692803472468118441934760533229716),(1475,1477242806694608904),(1476,1080994217999302821),(1477,138553767673942),(1478,911193995134991197654536257584),(1479,1657456070417588272),(1480,633901773084911518939671339176),(1481,14647012062339038109700),(1482,1139540462862303411),(1483,13577312605488041033805),(1484,1261023840260128773),(1485,175929444237353),(1486,262474118076966323544475885574),(1487,180329101525060),(1488,7932901679850289528979),(1489,968373436358566035),(1490,28991823952),(1491,212945636025492529259076435972),(1492,131957436063918),(1493,6510313534),(1494,1396149973036507155),(1495,3088681),(1496,10920936392636995239944),(1497,1153060607593251003),(1498,887303695062114436),(1499,227053312335894),(1500,1153060608130064541),(1501,210014103330847),(1502,1044961022799282325),(1503,125358687854678),(1504,9150589481488032718968),(1505,53331683049503),(1506,14942159953224739758086),(1507,196820165517382),(1508,1477234008655077393),(1509,8120664112),(1510,52292277418492987725455495),(1511,21476384830),(1512,1396149973036556313),(1513,1724912744223948822),(1514,3383358),(1515,68916889231285583149793437),(1516,1116978477884440637),(1517,9150553421901131186296),(1518,136354743689336),(1519,25635987503),(1520,153941627314184),(1521,74960337607122626161082516),(1522,1333088032240345093),(1523,14094960851357211934766),(1524,1117020816129425449),(1525,7564052382712339865754),(1526,8120967260),(1527,9298127387684947132540),(1528,999917328870719511),(1529,74960337607122625355743269),(1530,196819493773319),(1531,1612464595371802671),(1532,153934379556884),(1533,8412548563055132721192),(1534,2302073),(1535,591805464999363113123472277638),(1536,119687567288490562035482690),(1537,168797668150216573936684183442075429158916),(1538,77380587498732848476881044),(1539,3129451),(1540,3129403),(1541,120960709066900),(1542,9335183041156771053688),(1543,1477224662940590105),(1544,210030344020047),(1545,21475860539),(1546,19949194611138482535448580),(1547,108312969494662),(1548,23623114831),(1549,8412530531066719535204),(1550,120960708673605),(1551,1914056232663285768),(1552,153933305790471),(1553,9297974246605583335548),(1554,544961945942654984),(1555,1771072098453726330888),(1556,66525151657992),(1557,8523251546600273789063),(1558,3129583),(1559,990910128676315293),(1560,12684566576),(1561,7932955736241568268447),(1562,72845418376549429549342860),(1563,8892371093253319286929),(1564,855784546460033047),(1565,194065480204296),(1566,1819512527466668073),(1567,76473708490929757775700120),(1568,8892375605650314944687),(1569,981902380337037398),(1570,2629694),(1571,279249567927812104),(1572,170427993546777),(1573,8296213653172345526844703732006918),(1574,2891831),(1575,5192923329041046992433677784809634),(1576,29058646076),(1577,5111763974927156791759565879345288),(1578,507964),(1579,4161232925),(1580,9445872508951535780027),(1581,130307430326404),(1582,75264044833085625088704680),(1583,8117535719683770228744),(1584,10920747237604623458312),(1585,176481749901320),(1586,1512804170622910513160),(1587,1288059732078305294),(1588,180333127974920),(1589,5192923329040936284947636555161756),(1590,1026940575633998021),(1591,20804198422),(1592,238048428613670),(1593,8560081976655523119113),(1594,8892375605649576943782),(1595,20871757886),(1596,21542740060),(1597,455617249380587450256148602888),(1598,103366442524835),(1599,999917328870326343),(1600,436893145997934600),(1601,99515802632220),(1602,32989040214038),(1603,896315842521899142),(1604,1026900988382969981),(1605,2302007),(1606,70126220951332925597876358),(1607,62128917020720),(1608,126457663250575),(1609,138554572144741),(1610,138555311235258),(1611,2941209),(1612,7382769756),(1613,66498484090639526938181777),(1614,72845455265533977341075596),(1615,8523224525002509770911),(1616,6789217068525882196125),(1617,170431214968879),(1618,421967749342159459622661945971799740268548),(1619,1612482187558133839),(1620,180333934338116),(1621,131957436039345),(1622,7674638256168252850309),(1623,138555311210687),(1624,23623114769),(1625,727939573918184966781059522583),(1626,515044718053547161499015979150),(1627,810742502202318997),(1628,9445872513900143747292),(1629,8560329705974331129990),(1630,117661771554950),(1631,1044961018638082117),(1632,53332488675350),(1633,56631359144023),(1634,27716804695),(1635,1657386792527863825),(1636,210014305050655),(1637,4169459609949858037808),(1638,1049447026616762533),(1639,72846230123373860933148820),(1640,8412539555860442194052),(1641,68915560935102388437680260),(1642,5132068668962635908014202881851551),(1643,120960977502356),(1644,98967321780264),(1645,8892375604550803300525),(1646,1153058409979633848),(1647,9187550532977523703905),(1648,1085497268072390820),(1649,27716673558),(1650,1153058409979617464),(1651,55616491367525793297211525),(1652,1121526065091354820),(1653,911199133069738041490151178309),(1654,3691814546196360548097185681571974),(1655,6752265023136403062824),(1656,815243901531111464),(1657,9187519006128649724039),(1658,1139547611097505976),(1659,732917934022602877949127720968),(1660,1121527164602982497),(1661,1153058409308528824),(1662,8053768216),(1663,1035925232349929606),(1664,1153060608667295932),(1665,1540278906014588953),(1666,1126026915805282482),(1667,66498668558093459783843974),(1668,1261037034668236822),(1669,175925551824927),(1670,47833453879321),(1671,9335097462319832473769),(1672,326709624541774921928581951497819185733782),(1673,70126220762169095992148113),(1674,226503556505629),(1675,21475328055),(1676,70126147164355531113824388),(1677,5192923329041194566386265514852509),(1678,76473450434700800018350225),(1679,70126220762173494038659208),(1680,68009715161149554038136982),(1681,8449455562006065258644),(1682,9335137994716412084412),(1683,1153060608197173405),(1684,391851652166107156),(1685,594282856124500891624589729940),(1686,887308094182588581),(1687,1139547611097530552),(1688,584377824689863841435209760933),(1689,8744788136213368578196),(1690,1031445275040972933),(1691,1139548160517439645),(1692,1697904892972556313),(1693,53332488413215),(1694,72846488539946319787458735),(1695,1333088032106094600),(1696,34088887443478),(1697,175926021529617),(1698,25636487223),(1699,210014305050679),(1700,30238650351641),(1701,8523395679382683246727),(1702,9335137996365948010660),(1703,29058588694),(1704,71335183677961894706487477),(1705,153933305790481),(1706,463918595073040425),(1707,66499000473372251483439244),(1708,5192923328738667914020240177209492),(1709,8191322758109539254407),(1710,3375225),(1711,3137657),(1712,991287),(1713,10920936384940078211079),(1714,1085469776657326242),(1715,175925887426608),(1716,170430141227033),(1717,1135039063399170237),(1718,2695489),(1719,1657386792661942313),(1720,262474118076930293647676858374),(1721,60479649742910),(1722,887310293809905828),(1723,72845344589573134576918664),(1724,108209708004933900502892550),(1725,8120680508),(1726,8120664119),(1727,12684566583),(1728,12684566590),(1729,8523224525002509721750),(1730,828761849185206425),(1731,1139547611097522360),(1732,1153058409375260841),(1733,8560329705973257527431),(1734,8120721449),(1735,846777347407683732),(1736,47833453682713),(1737,1040457421293019305),(1738,1121496924677243037),(1739,981897982155882520),(1740,99516138307731),(1741,25636429903),(1742,1860034479021023257),(1743,1013429776952729733),(1744,8560068465856640852101),(1745,8892393620595224207441),(1746,574474002033391384641664237702),(1747,3383327),(1748,2629663),(1749,77380587593332631719485585),(1750,1121526065091354845),(1751,24093007975),(1752,1139547611097137321),(1753,8560118009301034123397),(1754,633901773084767401552370876584),(1755,1153058409979240617),(1756,47830433710100),(1757,9445872508950931742893),(1758,188022327025683),(1759,70124486763719268796407943),(1760,767611684168205080125381959686),(1761,10773348927599706152964),(1762,188022327271455),(1763,7010555477762455486575),(1764,9335178530961348853917),(1765,124809335308436),(1766,1261055726500126728),(1767,23623114829),(1768,16710811672),(1769,8412575584107504058500),(1770,136905304703000),(1771,1139547611097129129),(1772,1071983720276615337),(1773,8412679160296561352741),(1774,1134986279256858705),(1775,596758434119235748101247860910),(1776,25703202876),(1777,491551),(1778,1008926177124515936),(1779,14906410421716219519017),(1780,1153060608667254963),(1781,71939646596761015184359593),(1782,824258249356419222),(1783,47830836387860),(1784,103915929854108),(1785,846777347407683748),(1786,8560329705974398263431),(1787,13503521126143398363185),(1788,8449433044008532385925),(1789,824258249557876869),(1790,990907379897245829),(1791,222108462866476),(1792,20856405592772658254225414),(1793,93695846661227923003334678),(1794,117661570228361),(1795,8707903660214080315556),(1796,1071984270166999175),(1797,1333121018059104264),(1798,589329282504680839952236593287),(1799,1657386792527724561),(1800,66524614721584),(1801,1333091880732491801),(1802,1950087778125717524),(1803,6937173413731375992851509940633687),(1804,3088439),(1805,828762947890700311),(1806,71335183677961894102401192),(1807,1333091880732368901),(1808,9297992278594801811480),(1809,188022327271443),(1810,59847953106111429574983815),(1811,49183728018801218013165088064927760390),(1812,175926021677085),(1813,9445746397715199426717),(1814,66527366144041),(1815,104465954168995),(1816,1477228511097069575),(1817,154488296628246),(1818,9335183037310225391812),(1819,855785096552554662),(1820,1085497268072390852),(1821,1396163717401862163),(1822,1842030525804879918),(1823,626467786025566774630070681732),(1824,1441203012210237461),(1825,59244006547491298290204724),(1826,279249567927812121),(1827,981897982156111924),(1828,14610321264217631965228),(1829,7010591510957722427527),(1830,67706782689426603701436470),(1831,1819512527802261548),(1832,981897982156128310),(1833,8892371075658985758865),(1834,1035947774888738918),(1835,8892375604550803234985),(1836,1085493419445690537),(1837,101167217795220),(1838,1085493417432424617),(1839,981897982156013608),(1840,59243416400319521383055493),(1841,1819512527668027438),(1842,756690507694317608),(1843,68915523942520203527618660),(1844,9335137994714465509540),(1845,5131994375935408803559223275454609),(1846,1031427681043259561),(1847,860288145685758111),(1848,76470756885714495001133084),(1849,981897982155915292),(1850,9445872506202152607909),(1851,8523224525001905586323),(1852,8523224525002711048342),(1853,4888635188481643106590171373781142),(1854,8264965591174996852832),(1855,210014304714799),(1856,626455392838612595821153370271),(1857,6789226074075533926550),(1858,8855477612800871088297),(1859,8302039248048468779060),(1860,72846525433434467273851046),(1861,76473450434700800018735264),(1862,202317723697199),(1863,6789226070776596316262),(1864,77380587593330983257538729),(1865,1477231810236170308),(1866,9150409306713055330424),(1867,75264155684703894810968198),(1868,8855482117502895767718),(1869,122406949266701350246432772),(1870,2810047),(1871,574468863360720706075104714918),(1872,5050891984291736356703306610131094),(1873,1153058409308160169),(1874,8892375605650314879142),(1875,9150598490336890331256),(1876,1950106471098425364),(1877,74961702855362755492569208),(1878,76473450434699699634307231),(1879,9335178533710396661980),(1880,9335137994716478775460),(1881,9335183035111000359074),(1882,24763678768),(1883,14094357434436408361022),(1884,3129391),(1885,56826302738953897734586516),(1886,55617266207346879662104724),(1887,1860096053349900313),(1888,1026919682631049351),(1889,616564265785070718620582330505),(1890,74961001793487122862399608),(1891,508940844431228945),(1892,175929444253743),(1893,391847256132886548),(1894,76473450452694305189732505),(1895,596757225156504618829234905250),(1896,72541784865505680842326128),(1897,1261021641035644935),(1898,75264155630643656852258966),(1899,196820165517399),(1900,75264155684703895750516870),(1901,60150848751903525773131908),(1902,508939744919584785),(1903,6752310067929776644246),(1904,6789226075724599992467),(1905,1153058409308151977),(1906,594283460735034212017019142313),(1907,9335183032362221281449),(1908,32038969473756369778688004),(1909,5132068674705365723200650558799992),(1910,1914091971287842864),(1911,837766848812695697),(1912,175929444237357),(1913,42540427909027167551590758236629999764),(1914,71939609680763667063554182),(1915,1477234008789229576),(1916,8117288054694178029629),(1917,4888635188480499354405059534512278),(1918,42540427911504256962016688411885453469),(1919,1261055726500126740),(1920,53198602834803988945272968),(1921,9335083949867857633392),(1922,14094443012725336236129),(1923,4848067889464883355353859535077400),(1924,1914091971422199856),(1925,1121523316176773159),(1926,1387212592636002324),(1927,6862963503626974257287),(1928,1771072098453726330897),(1929,9150296695277598482455),(1930,8191210140077751648279),(1931,626473529161147283604921704545),(1932,9335137999111840972962),(1933,5192923329041046992433677113680034),(1934,9445818463007429484711),(1935,348489191426448074502500003894478792548502),(1936,77380144848956864553672879),(1937,810742502202318983),(1938,71335183677961894102442152),(1939,56630687752233),(1940,124833028901498275192356919),(1941,626473528865958842727098843298),(1942,549700692145365843807275499662),(1943,69822255308817260636004502),(1944,512560070679870683213390626860)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695527,get4 s2695527 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695527 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17bc2f88cf91021 0x398c11389a89e67 0x26a61e682ed0d62 0x320279ac06702c9) (w 0x119446f4f3780f2 0x1a0c75986869e73 0x3ce433f4eb39496 0x3cee2538f369e73)) (q (w 0x63a79ec24b1dbd 0x93c578418f80f2 0x3cfe304859d0b36 0x39d62f18e7515bd) (w 0x2c8a7a0c2a10afd 0x127624e84810bea 0x398a591c4051c7d 0x367436d4f4385c2))) (q (q (w 0x387c54b8b869e8b 0x14dc7594a978046 0x4944b98dcc9e8f 0x39bc39a877a9e93) (w 0x40e0818ad28e6b 0x23da569c06b04bd 0xb5477a4f4b80f6 0x2ed27a6c0b9016a)) (q (w 0xc346fd4bb5806e 0x37e61868df89bf7 0x36fa73cc35f1cf1 0x1a5c4464dbf86ca) (w 0x3c0e0fa8f02911b 0x3af2721c6671c85 0xdac7664ebd9cb6 0x3aee63e8eba9d9b)))) (q (q (q (w 0x294a78bc5ab1e2d 0x170c2e94a539cb6 0x3d361668f4c8ba7 0x297a72dce5b16d1) (w 0x146e04a5f8c7a 0x37062d68e7a800b 0x6fa553cc07154d 0x16b477e41bf801e)) (q (w 0x3bf61db89bc9cf7 0x15dc683800b18b5 0x18f4342864309be 0x44c19c853d0666) (w 0x349c5dc4d07876e 0x2f360ea8bcc9773 0x330207bc0f70275 0x292c43a413b824a))) (q (q (w 0xaae0fa82aa90eb 0x309a0dfc1d5037d 0x26b436d4d2780f2 0x175c6a88b34935b) (w 0x3b2e1e68eca9e9f 0x16727a8c70d15cd 0x8942bd87ab171e 0x59c57081f70dc2)) (q (w 0x1e42d385691a4e 0xdbc40b4b8f85da 0x15527a9c8111a4f 0x198478c498d931a) (w 0x3c6652586830d0e 0x18e43308d0f0521 0x84c7584f5590ea 0x3d6603a81669eaf))))) (q (q (q (q (w 0x3d6e45b8d871179 0xd72688c2451a21 0x150c7554f5d8c7a 0x72c05c8ec49d57) (w 0x37242f08eab039e 0x3d5411e83e11eba 0xe8441b853703ae 0x1c72762c88b072e)) (q (w 0x37646c98dc1091a 0x2fe65fc88a68e3b 0x2a7a6e0cdff07e5 0x272254fce6f168e) (w 0x8b45014b47844a 0x1ce0398ad69eab 0x9624c5c98b0aa9 0x10744af4259987a))) (q (q (w 0x12cc2b34f5f845a 0x3d8e2fb87109ec3 0xd8418681431051 0x75c75585669053) (w 0x269e4d384e49ecb 0x3d9e09283d307e6 0x258c36f893b02c9 0x328a7b4c7390e7a)) (q (w 0x31de1e685fb18ee 0x2bc2651ca2d1d75 0x19041ab4f6b8c0e 0x15a46988ce09edb) (w 0x3dbe0c285129a63 0x17bc1ae83c10d1d 0x4642cf85a10c82 0x25f427184e5082e)))) (q (q (q (w 0x14dc68d4f7192b6 0x1a5c3068f030bae 0x28b45d982909ee7 0x2dac7028dea9767) (w 0x100a5b5c2890c06 0x37ae00b801b0022 0xd727bac6390d05 0x14f478d4f779cde)) (q (w 0x34dc2ef8f2e9ef3 0x3de4349837b10aa 0x3de44688a4a9ef3 0x138c08c8125082e) (w 0x23ac0b048d189ca 0x1ce436d88eb87de 0x310412586411ee2 0x3dee32889229ef3))) (q (q (w 0x3dfe3498f7d917e 0x3c6c78c83971ef1 0x25f45534f798a7a 0x63c36d82e31f03) (w 0x3cdc1d081670936 0x194444e882f00f2 0x1c247058aa69f07 0x126c36d86e112fa)) (q (w 0x22d403c8f3702ce 0x160c7bc8f831122 0x1e44484f798c1a 0x3de67bf8f789f07) (w 0x3c6c10089d31e19 0x14bc45389230dba 0x2432786c4fd17f2 0x3c367868f7f8ca2)))))) (q (q (q (q (q (w 0x22fc7c2c4fd1165 0x245a786cf0d1f0f 0x3de478686930d2e 0x3c342d58f7c9e1b) (w 0x21dc328885e9e1b 0x283c4014f0d9e1a 0x361a786cf0d1ef3 0x3c3678688d506e6)) (q (w 0x1c5a7c4c651117d 0x36e27b1cdff1ec6 0xe7c7b14f8b823e 0x131c3604f8d8732) (w 0x3e367a18f8c8d83 0x22727c7c12909c9 0x3cec4904f918ca2 0x19444904f938ca2))) (q (q (w 0x3e5e6ff83ee9f2b 0x1bc3588f999f1a 0x5840b382050252 0x1e443a186e50e52) (w 0x228444a8f8b0aaa 0x3e4c44e88a5094e 0x3e4e27e8914840b 0x13f44864f9b927a)) (q (w 0x3e7e3288f9d9246 0x229c7d0c4fd1135 0x22f479d88909f47 0x3e1c7cf8205840a) (w 0x8ea102cf0d040a 0x8147bc4f0d808a 0x175c6d6830a840b 0x1b6c4be86889ef3)))) (q (q (q (w 0x17bc7c3c07902ce 0x105c6344fa599f2 0x3de45c78f9a9f4f 0x3cda5c7c2051f4a) (w 0x175c7928f871b46 0x24f26d1c5690b4a 0x34926d1cda31e76 0x34c62d285d71a62)) (q (w 0xfcc1e0888906b5 0x8944ad87411f0f 0x2fe457086db0dc6 0x190c64f4fa585da) (w 0x104c08884df1666 0x3ea64458f2f1d2a 0x14bc6988fa51279 0xdec46a8da3122e))) (q (q (w 0x397a5c7c205171e 0x2632698c5270a72 0x3de42f788a5094e 0x229c2d38fa319be) (w 0x2e3e1028569171e 0x1ebc6d1c99b0aa9 0x129c2f786198c32 0x205c3d7ccf905da)) (q (w 0x200427e8f79101a 0x8161028b8f1032 0x15545c7c94b02c1 0x3e9630186349f47) (w 0x1e45fecbfd02cd 0x3eb632588aa9f57 0xd627d7c6510ed5 0x8127d8c1f303e2))))) (q (q (q (q (w 0x33661028cd91f56 0xa427d9c64b1005 0x33647d94fb58496 0x3d0c1f94205840a) (w 0x3ec47974cd987de 0x25408881ae9e5f 0x151405881ce9e87 0x73c24280ce9f6f)) (q (w 0x10342bf4fb98162 0x3a3c7504fbb8bc2 0x3a3e122858306ce 0x16bc76c805f1331) (w 0x36cc15282229db3 0xb645754fbd84e2 0x1a141aa83c11f7a 0x3b6431c86410ad2))) (q (q (w 0x16bc1b38e8f0232 0x138a7dfc24509c2 0x376420b85ef0eea 0x1dd677189231b26) (w 0x3efc08c85151981 0x219a7dfc4e11d1e 0x1a827e0c5270a72 0x46409288551df6)) (q (w 0x105c694888b048a 0x15a42d48d931a1e 0x19443ba8fbf1246 0x32ac1394775840a) (w 0x3764758848d1c0a 0x248c2b485a91b26 0x9142708ee30ca2 0xa426ecc31f03ee)))) (q (q (q (w 0xd541c28fbf858a 0x3b6414e864103ea 0x16bc1b38e8f04e2 0x15a47034fc3848a) (w 0x19e47e186511246 0xe5c18f81f71bb2 0x1dd610284e10eea 0x140c2708aa91d1d)) (q (w 0x13843ba87270dc6 0xb647de4775840a 0x1d0441683f31a6e 0x58400386e30742) (w 0x39f46d08e6e800f 0x3f0c0034aa990e6 0x2aa45888b0d0446 0xd541e08ec70fd2))) (q (q (w 0x46431c86410ad2 0xd9c7cd8ea11db2 0x245c43985af1bae 0x81412284e10eea) (w 0x4642538fa2800f 0x375c1b388bd1d42 0x1c45f885f1166 0x1e102824509c2)) (q (w 0x313c26b8e6915e9 0x3e34778477590c6 0x313e3588aa99f32 0x32043c8806f0e86) (w 0x232a6ecc4a70aaa 0x111c46286b5040e 0x1b4424c849b0a2a 0x225c6e785550aa6))))))) (q (q (q (q (q (q (w 0x81e41388cf1156 0xa541e3806f0e3d 0xfbc7ac816717be 0x1d0c372897d07ea) (w 0x95c10387910f0a 0x22ac4678dd911a6 0x126c0014207912e 0x373c2aa86d100de)) (q (w 0x256c371899b02ce 0x81c18f87210e4e 0x1dd41cb8a4b104e 0x22ac44b8dd911a6) (w 0x4a408f88cf10c6 0x3a8c120803304ca 0x3c5c34147758b5e 0x126428a83010c6e))) (q (q (w 0x32c42aa85530fc2 0x385441348c58b5e 0xc04139853d03ee 0x3c143f080650d06) (w 0x1b944be8f5902ce 0x16bc46287910f0a 0x346c2eb8af4918b 0x218c18f82070a7a)) (q (w 0x22ac4678dd911a6 0x10dc2714207912e 0x1b8c4cd81670aaa 0x81c390872712b6) (w 0x376446988c5072e 0x225c08f81290eea 0x81e6dc88cf1156 0x233c44b81291bb1)))) (q (q (q (w 0x1a4c6dc8f8b11a6 0x235445588c9040e 0x3b8a003c205000e 0x12c460642078d2a) (w 0xbf44f9867f111a 0x91478d8efb0552 0x2c6a3bac2071116 0x18f42ce89991e7a)) (q (w 0x231612286831eea 0x15a47dd8eab1a21 0xc7c32881f71f3a 0x49442a81190a9e) (w 0xba477449f3840e 0x59c1fa83ef00de 0x1c9c4e986e30e76 0x47c47a893513e6))) (q (q (w 0x3b743fa81dd0252 0x81c0928855127a 0x1dd4462839713e7 0x215408c88bf0a5e) (w 0x3dea3bac207024a 0x22fc3ba88c58b52 0x9146d24775840e 0x1dd63ba8db8981b)) (q (w 0x2c08882ab1819 0x3bb43704da5848a 0x1fd47ac82f10956 0x251c59785cf179a) (w 0x20dc44586390c82 0x9fc3594b2f8742 0x2ce42168b1b1956 0x23dc597859d1332))))) (q (q (q (q (w 0x20dc0eb89851b4a 0x22fc12283a11d8a 0x1ace103893d0a5e 0x157432087fd1e7d) (w 0x39bc54f835d1f6e 0x369447b8bcd00fa 0x14bc4458245130a 0x27ca2aec1dd0d2e)) (q (w 0x1a5c27081190d66 0x1ace6dc8207117e 0x15746f88e851ef5 0x24f476e87f509c2) (w 0x1acc1cb88bf0d2e 0x4646dc455d840e 0x81c462455d8aba 0x1a1401b81ec8d67))) (q (q (w 0x75c0888d2b035e 0x1acc2ae40378a5e 0x21522aec207117e 0x81c3ba855d1bde) (w 0x157427e88d48abb 0x31ca003c205000e 0x15761fa816705b2 0x37fa359c6491169)) (q (w 0x3dc43da477585d2 0x6fa462c2450caa 0x85453c41bf8106 0x231400349f38ad2) (w 0x3b942ce48c5840a 0x100c1ff8998965f 0x7d41438b2e98e7 0x83468f4b2f848a)))) (q (q (q (w 0x534639834d1cde 0x68426f4da582a6 0xb544bc81c708d6 0x190c4b58de91332) (w 0x292c7378f3d0c82 0x14bc12281d70772 0x25e621680168343 0xe6c1d2891f07e5)) (q (w 0x1d0c1ae88eb0782 0x247e37281610232 0x37661cd83a50e2d 0x1dd61f7877507e9) (w 0x231410285a912f5 0x1e0038fad000e 0x3892462c1531e79 0x1c7d94e0780fa))) (q (q (w 0x3a86253898a9c2b 0x205c747880d0232 0x385440c8dd7040e 0x13841028007100a) (w 0x1f0a102cecb000f 0x3aa43df420781fe 0x2a0607f8a809c2b 0xfd2754c12b19c5)) (q (w 0x3b161cf831f052a 0x2bc421e800b1645 0x2c3c2ce8417091a 0x2c8e48685690b4e) (w 0x2062772c4a708a5 0x814774c8030c96 0x1ac437f80049ddb 0xfac58740058e26)))))) (q (q (q (q (q (w 0x284c328880f1de3 0x1ccc4ff82250f96 0x200c77689a50fa2 0x27fa003c007040a) (w 0x1052102cc6f1966 0x118c24184c11b3e 0x90478c88268983 0x3ada659c1f1048a)) (q (w 0x38142d04d9f8c72 0x3a2c314861f04e6 0x223230fc5ad0ace 0x2bc463680151aca) (w 0x16742cf84df0c02 0x18e431d86610cbe 0x168a314c5ad0a5e 0x130407c8c6d090e))) (q (q (w 0x35642b383b908c6 0x187c7608af0890f 0x16b42b38e891d16 0x197c24384de8983) (w 0x3ce41d886390c76 0xec629785671ab2 0x3a12243c01715e1 0x68230fc8271be2)) (q (w 0x222c2d489f31d2a 0x34420d0c8d510aa 0x15a46c98c0d00be 0x192c0d04d118b52) (w 0x167424684868343 0x137c07c840d0b3e 0x15a431d86610cbe 0x54c65e44878b52)))) (q (q (q (w 0xbdc3018efb0c6a 0x3c6c73d8f190772 0x32f629e82450b5a 0x385a742c64b122d) (w 0x30b631c863d185a 0x18246e583131c2d 0x37c4224846b0776 0x1a0c33f88df0552)) (q (w 0x29746164e17985a 0x248a616c95b12fa 0x121c3414e898c96 0x14bc2b48e750c3e) (w 0xfac6c9461f8b52 0x121c0d0868287d7 0x16a429785691cea 0x3bc3288e890c3e))) (q (q (w 0x1d94270800701ce 0x187e32588368343 0x150c22b8cbd1ca1 0xee40eb8ead0982) (w 0x18a433f85dd0d06 0x378c2708aff0a5e 0x14bc3148683072e 0x32cc30f8f7309c2)) (q (w 0x3bc073852f0342 0x138428141a1800e 0x6860d08e848983 0x78c1fa8b5b107d) (w 0x3ce41cb856703ae 0x75c77945438d06 0x232c43b884d193e 0x1d0c2a1863d0ca2))))) (q (q (q (q (w 0x150e29786550f7e 0x292c79c863d193d 0x21540eb8d590ace 0x14bc2a188d51116) (w 0x18a60ee8d1c8a87 0x18ec32f8c6d09bd 0x98e131826095ff 0x1efc3a1870d00f2)) (q (w 0x20dc41a865505da 0x338a68ec0ef1046 0xee44498f2f0232 0x232c43b87349ca3) (w 0x137c2368651037a 0x18ec31e8aff0ce6 0x14bc2ad8d590772 0x804713446d8a8a))) (q (q (w 0x232c094815f1812 0x6f479784e511a6 0x11b433f88df08e2 0x301c4ad85831ca2) (w 0x156c6ac83b912fa 0x384a236c0e70a5e 0x214c42682ed0402 0x34742a1846d107e)) (q (w 0x19543df870d0f6a 0x11b67bd876501ce 0x115c00b801b07f9 0x3ea22a1c413081a) (w 0x21522adc52f03ae 0x9fc2ad87359e92 0x222c4538f4700f2 0x3474236864b11aa)))) (q (q (q (w 0x6c20084de88db 0x115c00b801118da 0x2bfe1258f188ab7 0x3ab432081531de9) (w 0x9fc0eb8c9f1e5e 0x1cd4636c6030496 0x222c4538f1900f2 0x14bc270864b11aa)) (q (w 0x3bc1bd846d0c3e 0x19c627446d800e 0x140a033c0eb01e2 0x68627081a108da) (w 0x3dc2236c54f0981 0x11b40d0461f848a 0x4641dc8f2e8343 0x1cd66168ce30d06))) (q (q (w 0x19c5548e9b02c9 0x3ac07887390db6 0x2bfe0f88afe80cf 0x187a68ec0791b99) (w 0x4a46274d598b5a 0x7b2713c0eb01e2 0x6bc0518dc9082a 0x292c59980371a56)) (q (w 0x3d340e7403783ae 0x28e0b281190556 0x3442155c3fb09c5 0x13840eb8f7b0ab2) (w 0x25621fdc0ef106e 0x2aa26e4c069083e 0x4946e486b11b52 0x23d449e83fb10aa)))))))) (q (q (q (q (q (q (q (w 0x3c432588d5126a 0x684350800701d6 0x54c7b5859e87f7 0x327c5b0864112d6) (w 0x54c0314da98496 0x23421680b7049e 0x27c04c854307fa 0x197c0d78a8109be)) (q (w 0x21d45258b330c76 0x137c20983fc813f 0x2d84321831502a6 0xda04fc09f193e) (w 0x75c04f85bf1b52 0x338c033409f8ab2 0x138404f8855024a 0x23d449a852f01ce))) (q (q (w 0x229c07788371116 0xdec32588d5127a 0x1c0d086a107f6 0x2dc34b8e84816f) (w 0x153c28140b78342 0x1a341e8847c8343 0x11b405b43fb8d12 0x3043668790816f)) (q (w 0x385c2f38e6e88fb 0x30b41f588df0cfe 0x19543da895b12fa 0x210442f80e7048a) (w 0x2d5a2f3c52f0eca 0x5941f98ae70232 0x1e43a186e50e1a 0x224432a82ed0f7e)))) (q (q (q (w 0x1c45e85e706f6 0x179e05b88bf1156 0x21d62978c6b12f5 0x3cbc52f85df07d1) (w 0x256c4be84e50232 0x21d41bd86550f6a 0x1d9442088ab0bce 0x179e05b852f117e)) (q (w 0xec60eb8d110761 0x137c0de86431e79 0xdc33f846b08e2 0xec474383eb185a) (w 0x91432a87b512b6 0xec6297885f09c2 0x1c3439a822515cd 0x195417687bf0f6a))) (q (q (w 0x22f41d8837b1122 0x2104455800701ce 0x2dc29788bf0eca 0xdec63643b18bce) (w 0x179c1d88f19197a 0x22ac42f84e10a5e 0xec605b87651082 0x22ca2f3c9050ca9)) (q (w 0xec605b83b108da 0x1a243ba85f71bb1 0x13940948bc50e6b 0x1ed43a1895b12fa) (w 0x22b445c86550f7e 0x4a479a4875917a 0x1f7c2b187fc91bf 0x28c0eb806500ea))))) (q (q (q (q (w 0x14bc688803707c2 0x39c42f824503ae 0x19543df86e50ab2 0x20943b2884109c2) (w 0xdec04f403790ea 0x14bc43a8825006e 0x1c07384e10d42 0x1d9442088ab10be)) (q (w 0xde1d880b7117e 0x130204fc1291b91 0xde1d880370d2e 0x14f432f84c51591) (w 0x2de09584e48147 0xf3432a8d9d0f69 0xde43280368763 0x1d0230fc61f104d))) (q (q (w 0x23244698e27102a 0x4647478897119e 0x1ff627e84e119c6 0x3a3c76c85691f3d) (w 0x205627e86531192 0x369468f8b111ba5 0x19042b4806506aa 0x2cbc7478ed902ca)) (q (w 0x16bc2708367048a 0x298c4694875806e 0x3a3c08c8874920b 0x1b6c3c28815120a) (w 0xdc00384e10ffa 0x20b430f8a548ffb 0x2bca30fc5150a7a 0x372c24184150016)))) (q (q (q (w 0x3a942ee85d71412 0x39ec301881585ee 0x218c4138f191a36 0x1ff43498db71966) (w 0x3bc07384fd0c3e 0x187e01b85af000e 0x1b8c384874104c5 0xbb403c81650dc2)) (q (w 0x2c8a3fec4fd122a 0x2b9c13082250402 0x1cf45028a351136 0x1c270815f1c4e) (w 0xbb448888dd006e 0x245444d87fd1136 0x187c01b800709fa 0x1ff47bc8f9e8ffb))) (q (q (w 0x1ff630f80370ca6 0xfe43c887431c4d 0x57c2538a210aaa 0x28264be8c0710eb) (w 0x297e07880eb07f5 0x25f44ad8a0911e2 0x2b0c2aa4a0999c6 0x28243c286db02ca)) (q (w 0x3cbc32d834895e7 0x754735827f1e7a 0x221c41a88530fe6 0x155428a84a9094e) (w 0x2bcc08c81250aa6 0x39c2708a090f0a 0x338a1a4c54f01de 0x234c449806710ea)))))) (q (q (q (q (q (w 0x1c1a48897119e 0x19e3fe861f006e 0x256c4be82ab14bd 0xabc3e78be68693) (w 0x1a9c78c8a5b0f3a 0x225442d882309d2 0x1e421b8dc90936 0x183407580f101de)) (q (w 0x154c2aa81650a2a 0x36ac77d48758b06 0x1f7441f8a0995fe 0x244a52dc85b1046) (w 0x28243f54a5f8402 0x282643b882f109a 0x2824479897f14bd 0x57c2c18cb114b6))) (q (q (w 0x126408c81250252 0x154c2aa88750a2a 0x1b6c38287550f0a 0x16ac1b98f790692) (w 0x19c3068d870d26 0x3c407780370ffa 0x19e30f800701d6 0x256c4be8f0511a1)) (q (w 0xd2601b85ab0ca6 0x184614286111475 0x2052033c86500cd 0x16ac68d8e7b0482) (w 0x1a4c29e8f190c06 0xc723fec3730c3f 0x3a3c60a88910052 0x281475081190252)))) (q (q (q (w 0x138425385550f12 0x205627e88b3115a 0xbb41d2839b1ec5 0x2f1444888758eea) (w 0x338c08c81291d1e 0x15543c887850e86 0x22b445c84e1094e 0x205627e88b3102a)) (q (w 0x184675487850c21 0x13f445988151156 0x105c2028aa4902b 0x31043aa85a11b96) (w 0xdcc1a4824b0c06 0x14f430f8f191122 0x39c27e88b310be 0x16ac34985831eb6))) (q (q (w 0xdc0038815117a 0xf1c61e434980ce 0xfea468c3ef0c3f 0xfd2479c95b12fa) (w 0x23cc39c88d191a2 0x37fc61e89ca91e7 0x6541d2839b0aa6 0x25d40948bc511e6)) (q (w 0x22ac6db889100f2 0x22f434988ad1172 0x209407680e9102a 0xdc27e88b30692) (w 0x300a40ac067000e 0x154c6e786d10936 0x3aa46e487850aaa 0x209407688150256))))) (q (q (q (q (w 0x22b445c86670692 0x1c01b84fd1166 0xf046bd403780ce 0xd265bd843c80cf) (w 0x98a40ac12b1085 0x2e94131c7430e1a 0x210e03c84a705da 0x391a3fec7fd1b0d)) (q (w 0x812479c5270a72 0x3ca102c7130dfe 0x3ce0f586a30d9e 0x3ca367c1310d59) (w 0x75473540f38046 0x15543688c0092ff 0xdc77449cb9b9e 0x3a3c08c898a9413))) (q (q (w 0x13f440684a709c2 0x13a402686bc9317 0x139235ec41f00d6 0xa454b4137826e) (w 0x256c35e813694b7 0xbb452d84a71786 0x35bc7998a0e826f 0x205c25381370f4e)) (q (w 0x13f4406898b1002 0x2824401833b102e 0x3ca209bc037000e 0x1b643d3c3cd12c6) (w 0x13f440684a70b5e 0x26824c5c805102e 0x296c09a80d51352 0x7ac17683cd10c2)))) (q (q (q (w 0x204c4c58801094e 0x201440b84fd101a 0xdc4018007026e 0x3de450741379412) (w 0x4dc01b88031bae 0x1e9c68a498b9412 0x20143fe87f9079a 0x200c09b85ab1316)) (q (w 0x1c0738a090ffe 0xbb45804007806e 0x1eb42714137894e 0x1c27f8e848f5b) (w 0xd9409e8e768ffb 0x268624a80629317 0x2df42df842d0a85 0x168a4d4c65f1b3e))) (q (q (w 0x1a3a4d0c42d1342 0x13fc00347ad8f5a 0x238a3fec7fd1166 0x105c70348e3961a) (w 0x297e05580c89413 0x2a2a54bcf3d0521 0x14043fe4a8b8e32 0x198454b47fd800e)) (q (w 0x1a1c34185e30c7a 0x2bce0778dee952f 0xd5257fc0ef1b71 0x143c0e74b238c86) (w 0x143e0578fb9038e 0x220a3e3c7c70afd 0x290440c488392c6 0x2d5e03a87f4965f))))))) (q (q (q (q (q (q (w 0x258206bc0d71a91 0xd541ab82250232 0x2d943b189c096c3 0x1c8e39181669383) (w 0x150a5bdc3a101de 0x2e9665c8e910cbe 0x135c2a1865f1971 0x175c67c8ce90c02)) (q (w 0x3006280880097cf 0x1a02616c4d70b01 0x2e2619c863d1712 0x1dc626f80e70ee1) (w 0x137a635c4910c65 0x2d92636c57f196e 0x19244864cb3845a 0x1fa265ec917196f))) (q (q (w 0xbac3198d11896a 0x3d140b24d1585b2 0xf3468dc12b00f2 0x4944b98d1c9b53) (w 0x13a45928b6492e7 0x2c9620e895b13da 0x37926d5c64b1165 0xa426dbc5270a72)) (q (w 0x19846878d651186 0x230e2d985d70c72 0x2e926e4c0ef1eb1 0x8b44af4dd39186) (w 0x93421685a29c2f 0x19244904e278c0e 0x39ae06d81169ca3 0x39de6ce86db1b99)))) (q (q (q (w 0x191273dc20116f5 0x354233ac3330cea 0x33d44db830b0c72 0x35462d885d71972) (w 0x2d6e5ad8a1f04c1 0x3bfa22bc4570801 0x39da742c3cb1e8a 0x3afc2d04e77879a)) (q (w 0x25940b282250db6 0x36ec5d94e878256 0x3a2e18082769d13 0x32d2748c5dd1969) (w 0x376274dc27f05f2 0x36ec5d98de7055e 0x126c28a85190ec2 0x3a862aa85531b9e))) (q (q (w 0x155a6f3cdd91bcd 0xfca75bc4a10a3e 0x379c1e48ebf85b6 0x4340ec88289bcf) (w 0x34fe03b8d3e9053 0x2f2a714c3c71c51 0x3a2461e82af1bb2 0x1b4424d85150ec2)) (q (w 0x30246e785550aa6 0x1ed43de897d1336 0x22d45dc882f0caa 0x247443b88e1113a) (w 0x3b063258649121a 0xa3a774c1191e79 0x3afa147cbc51f16 0xa9c65a4ebf87a2))))) (q (q (q (q (w 0xcbc26f4eed819a 0x23bc3194b7196e2 0x2f2c3de82d91336 0x25f434485ef0caa) (w 0xe5c2eb86550f6a 0x220c3c248ef936e 0x1ede3db87889de7 0x3b04477851517d9)) (q (w 0x3bd617c829091df 0x1efc3a18d1507e9 0x150c782c6050caa 0x192c4598a2d16e2) (w 0x175c65c863b0cbe 0x23bc44d88731d82 0x3c145164f17872e 0xe5c78b8db71b56))) (q (q (w 0x226c4398ec10bae 0x39f41ae4f0591de 0xfcc1e083cd1192 0x29b412d884b044a) (w 0x1d0c386897d1a2a 0xa443df87b50c0a 0x7dc10d82170caa 0x36dc32588b30f8e)) (q (w 0x31644db86390c7a 0x21cc44d8f05166a 0x1f1e76085d711de 0x3942477c64b1179) (w 0x2ee441a4d1585da 0x3c16324889c9d83 0x3942760cec11179 0x3c5e3e38e518bce)))) (q (q (q (w 0x140a794c5e71149 0x93c1aa4f338ca6 0x31f663e885e9e6b 0x373c3688c110ec1) (w 0x1ed43de897d1336 0x35ec32a82e31bfe 0x2ee441a8f399796 0x23c41cb864b117a)) (q (w 0x3d163e388a51262 0x2f2a7a3c2cb0b39 0x1f1c7948f4d85da 0x23ba794cf45072e) (w 0x29b442981431bda 0x1ed44be89a511a6 0x19841488f330caa 0x145434386830bc6))) (q (q (w 0x3ca444384e10aa6 0x1ef44cd87c71e2e 0x173c77248ef8caa 0x23be2f388ee9dcb) (w 0x3c5e4168bb91b55 0x245444d82ed1861 0x2df2618c7c711de 0x50c5b44b7d8782)) (q (w 0x1cda794c10d06c2 0x393239bc3cd05da 0x3e3c1474e4d821a 0x256c75f83f51bb2) (w 0x1efc3da87430dca 0x1cdc726880d0caa 0x1cde176891111ba 0x22ca5b7c3cd16dd)))))) (q (q (q (q (q (w 0x2454618864b0e6e 0x3c5c477889b0f8e 0xba4727473791de 0xfca3e3c3f507de) (w 0x840cc48ef97be 0x1bbc37280ed02ce 0x139409686ce8043 0x2f5c15181ae825b)) (q (w 0x1b3e3a885228547 0x2e1a3a8c07b02e1 0x34da618c0710812 0x171a695c53d1a56) (w 0x388c4284f1780da 0x1b45cc48518556 0x1b603689509733 0x1ed44a8c97d1821))) (q (q (w 0x24c2608c7bd1336 0x2bc74d41498292 0x3d1617589289d37 0x14f408983b71709) (w 0x3afc36886c4970b 0xe943a1897d1336 0x1efc3da87bd1822 0x3c14608c6551e72)) (q (w 0x3ce632488e1123a 0x2694465810512a9 0x25f43248f39105e 0x1faa082c6550f6a) (w 0x2f8c0ea81f71e8a 0x22d408983b7170a 0x19543df870d0c96 0x20bc3b2884d0ca6)))) (q (q (q (w 0x2384082880f1822 0x4163248f05123a 0x24761d282e307e9 0x41608287b71b9d) (w 0x3c9434485ef0c61 0x25562eb85a50ad2 0xb0634482c10bfd 0x15fc2c085690b79)) (q (w 0x98420285cf03ee 0xbbc03b8b430c36 0x1d1e35187468bff 0xf4c4f28df70d1d) (w 0x1e8c4be895b128a 0x146424d8c070ec2 0x25f42a985550bce 0x3adc0ae81eb0f6a))) (q (q (w 0x1e8e32a87bd1336 0x251444f8f2912a9 0x216c70c883f1126 0x30443da897d12b6) (w 0x155424c86a1180e 0x4142a787370ca6 0x5740f587b512fa 0x19543de899b1d6e)) (q (w 0xc6c73847a38f46 0x255644f89a512aa 0x2a9c1718c611795 0x138c4a2843712aa) (w 0x1efc38681050936 0x194c35087a312b6 0x1ed44be854f0e6e 0x1ef44cd85550932))))) (q (q (q (q (w 0x183435041058caa 0x153c39b8653020a 0x11b6329846c820b 0xbe42874105820a) (w 0x146428f8c028f47 0x2a9e00b840092ab 0x2d0e4658d591235 0x37621eec3dd0d1d)) (q (w 0x19245a14c1197be 0x41432a87b5198a 0xf247644b439ac2 0x3942630c7c71bb2) (w 0x1c7445b4b439686 0x192c12b89cf1156 0x1ed44ad84e1128a 0x18347818ecd0caa))) (q (q (w 0x1c766b08b43020a 0x234c4a283eb1255 0x19543da895b0bce 0x35845a181050e3a) (w 0x9ae097826a820b 0xfae2e288e9124d 0x170e2e185c5126d 0x1f1a38ec6491099)) (q (w 0x9420549379bb2 0x232a012c43f0872 0x4ac68449cf8c92 0x416082846c9687) (w 0x25fa684c649101d 0xd7c6834df789b6 0x39467378e4a9c33 0x15e2738c0071021)))) (q (q (q (w 0x1ed2792c46508c6 0x192448d4f399106 0xc2476889e89e8b 0x3e92768c81706d6) (w 0x399a7adce8905ee 0x306c6514e679c96 0x37ec1af823d0486 0x3db4132835c9837)) (q (w 0x38b44644f638c82 0x38b6082890f1136 0x20044028cb31021 0xe5c6be89ce9ed7) (w 0x194c27f83791722 0x25ec71686970a5e 0x3dce0828cb69ee3 0x34027bccead0a85))) (q (q (w 0x3eb42eb86971afe 0x2a927c7ce2d1ee2 0x23344028f99883a 0x1ef43ad8d7d1126) (w 0x13fc5b884050caa 0xfa41cb863b1f1e 0x38b429786971a02 0x36aa6becf710bae)) (q (w 0x21cc7944dab820a 0x39c7d54e2d820a 0x212c71685029ee3 0x138432a87b51b4e) (w 0x38b66d581050ca6 0x35ec1fa8bc50c3d 0x1efc372874302ce 0x7545c2461f8caa))))))))) (q (q (q (q (q (q (q (q (w 0x3e763588dd89f1f 0x1f72716ce2d1af9 0x10f4756807503ba 0x10743b884050a86) (w 0x227c4008891107e 0x3abc32f863b0d2e 0x77450f47718a5e 0x3e7e2028f98943f)) (q (w 0x20c2636cf4118d9 0x38c4756861f03ae 0x2394493884f00f2 0x31b420285431f3e) (w 0x197c53687711f66 0x3abc1cb86390c76 0x1d6c4bd85d71a4a 0x1ed43de872912fa))) (q (q (w 0x14bc27f86550f7e 0x13fc68447719c5a 0x30245144c6d9c5a 0x2d941f58e0b0812) (w 0x102c094874687d7 0xfac4178b9902ca 0x139c7cc8c0f08b6 0x1b946c6841d00f2)) (q (w 0x27b44ad87bf0e1a 0x1ef43ad87b512fa 0x3c146368f450caa 0x38b43b886971772) (w 0x1814161863287d7 0x33bc7448e6f1eba 0x31b66dd885b107e 0x10747568a1f0879)))) (q (q (q (w 0x187a50fc8110ff6 0x249c41880791c62 0x31b450f8f9f11ca 0x101420985430962) (w 0x18ec32f8b7114da 0x175c6928eaf072e 0x1ef44be875b07d6 0x2ee427f86550f6a)) (q (w 0x1a5c2978d7d0ee2 0x2dfc72643eb9c5a 0xbb4082880d1966 0x1ed44f687bf0e86) (w 0x57428147718caa 0x226c48a8dab0ee2 0xfac08284e1121e 0x17c427d47718ca6))) (q (q (w 0x287e32a87b509f7 0x102c5bfc5c70e99 0x3d12636cb9902ca 0x13fc4084cb38fe2) (w 0x1dc63b887f11afb 0x32fe2298cbf0639 0xdec6b48f871199 0x38b644f815d05da)) (q (w 0x38c47a0cbc51bb1 0x31b47d583f51d7e 0x128c7168c3f1062 0x98411281f7197e) (w 0x1dc40ae807915ce 0x1d6c3d58cb30ada 0x1ccc372870d12b6 0x1ed43de87bb0e86))))) (q (q (q (q (w 0x24ac17686550f7e 0x1fc444f88e5124e 0xfae1f586530b7a 0x3dca251c15306b9) (w 0x1fc6684877189fe 0x1a2a636c1150f65 0x4ac1e68d391c06 0x1ed44be87bf0e66)) (q (w 0x27840808ca29967 0x37ec7258e7d0f82 0x3a0265fc87306be 0x21cc65f8d3987c2) (w 0x2dde0378b76997f 0x380e0b08bc5126d 0x268e20e84e71345 0x4041058e510efd))) (q (q (w 0x35ec1cb8d8f1be6 0x22f4429835f1bf6 0xd6a716c88711a6 0x37ec60d8d391cce) (w 0x232c32588b517f6 0x32cc3248877109a 0x95c3f886550eca 0x374c7574bfb87d6)) (q (w 0x1a5c3068f030a5e 0x3b3450f89149837 0x2fec325880d1166 0x23a269cc10507d6) (w 0x13fc69c48e99616 0x374c50f88169ba7 0x2fec1f58d391836 0x212c65f88c8943f)))) (q (q (q (w 0x22cc3b28cb3197f 0x34e608286550c96 0x1c043538bc515f1 0x392c3bf4dd38dfa) (w 0x37ec1af8b2b0202 0x234c42988bd0782 0x1d9465984fb1c5a 0x306c32a87b50c96)) (q (w 0x287c1f58bfb1a72 0x243a50fcf4509f7 0x2fee08284fb1afa 0x4041058e510f41) (w 0x3a0c5168ca31be6 0x4ac4668dfb06be 0x380a659c87b0232 0x2cac46683cd1cfe))) (q (q (w 0x5840b280e700d2 0x233269cc92711ca 0x34e44188e1918de 0x213c32588b71966) (w 0x1ccc372897d0eca 0x19543df87b50e86 0x2fec50f8c1b1256 0x41427d890f07d6)) (q (w 0x13ee177892887d7 0x24a62cd8a830b39 0x287e1e3839b1af5 0x2a0e33c8d3d1459) (w 0x1ff61f581050ff9 0x1ed41e68d9d1a11 0x5925fdc7710caa 0xe5c30fc61f0252)))))) (q (q (q (q (q (w 0x209c5c88cb380f2 0x20141bc8893119e 0x19543df86e50ca6 0x7140dc85669a73) (w 0xf4c1ae82d70ff6 0x18943138d7b0782 0x12c44fb41b98d2e 0xe5c62d800b15e2)) (q (w 0x3c6c2d083e91b96 0x14bc2708f2b1882 0x71612586030d2e 0x2c9c08c8d530fb9) (w 0x159e125883f1e7a 0x35ec1e083c506b9 0x159c32a87bf0dca 0xfa43418627072e))) (q (q (w 0x1a5c32a87bf0dca 0xf163b2824b0c06 0x105c2028aa51e09 0x18e431d85a309be) (w 0x92c3f881c5078a 0x1efc3a18e890c06 0x36ec32a87bd0eb6 0x2fec69c830d07d6)) (q (w 0x14bc3b886971772 0x2f8a0e2c97b1ee6 0x216c3ff88211966 0x194c0e281ef1102) (w 0x1dc432a87bf0dca 0x25ec7b986971772 0xde46bf8b90838b 0x1dc429786530676)))) (q (q (q (w 0xf164bd8f730d2e 0x3c6c2d0832b1631 0x3a24301824f061a 0x2c645be83e88acf) (w 0xe5c19581b91e6a 0xc3432a87b512fa 0x159c7448603049e 0x365a0dcc6970ffe)) (q (w 0x3dd432f85dd1c4e 0x3a240dc86830d0e 0x6e634b87ff0f66 0x159e41f8cef1e79) (w 0xc34073839711d5 0x25e41ff46258496 0x3dd432f85dd0b46 0x92c31286830d0e))) (q (q (w 0x216a312ce890c06 0x34e40dc86251f56 0x39c0808115078a 0xfac34b8bb9038a) (w 0x1b943a1897b0a5e 0x3dcc3b886550f7e 0x17a423484de8373 0x384a0e2c2a50c76)) (q (w 0x3cf457e43c585da 0x594176811910a6 0x347403c83f51f56 0x2be435845e9872e) (w 0xf447644625978a 0x47c31287751bb2 0x228c41184e50252 0x194c45088a5107e))))) (q (q (q (q (w 0x187a313c76512b6 0x187e32a87bf0dca 0x1e430f8649105d 0x19543dd87ab0292) (w 0x982440c3b7072e 0x1efc38680791a2a 0x22045f181f70caa 0x25ec32987f10c4e)) (q (w 0x1efc37287430f6a 0x6e47b987710caa 0xbb45b7462794b2 0x93c0a989c89103) (w 0x1fec4408805061a 0x205c3d982ed13ca 0x19543df87431002 0xc34127891e9103))) (q (q (w 0x25b408f88930c4a 0x2294411803f02c2 0x39c37288a119e2 0x22047d588a38226) (w 0x189c0738101022a 0x25ec1f58a590372 0x6e63b886550f7e 0x128a313c6490ed5)) (q (w 0xa2474444a3849e 0xca41394771851a 0x12c42d08b6b1c0a 0x3a247ad8d650c06) (w 0x1a0c27f87ff1103 0x36ec3b880f90b5a 0x2eca48fc6970a5e 0x18e475284ff0ffe)))) (q (q (q (w 0x1dc407c85ad123e 0x247e34b852f1b76 0x1dc407c85ad1101 0x218a440c6971b76) (w 0x25e600a81f5181a 0x22043018f750b39 0x1ed475489791d12 0x1dc407c891f0caa)) (q (w 0x13842d686971b76 0x25ec7b9852f07d6 0xd7c71b48818372 0x27de08f8624923f) (w 0x209c27287750252 0x256c44b88cf11a6 0x2a94033891e954b 0xed41d783b701f2))) (q (q (w 0x1b943a187b5072e 0x273a033c6550f7e 0xfac5fd80671b1e 0x1fc444081b912f6) (w 0x2be670a865480cf 0x376248fc245123d 0xfc4fbc16113ee 0x233c3c78827154a)) (q (w 0xf041e8891f112e 0x233c3128716954b 0xe941708e79112e 0xfcc08c8129023e) (w 0x1d0c0b08a1f1af6 0x287e32a87bf0dca 0x209c40e81531cf1 0x2a947168a1f1906))))))) (q (q (q (q (q (q (w 0x4540898eff15f2 0x1b9403380e70202 0x19543df87b50e86 0xc6c1f588810fe2) (w 0x1a12033c1b912f6 0x6e631e86431a66 0x1fc63428577066d 0x2bc24c8b9f018d)) (q (w 0x33b2440ca2d1506 0xccc148824d02de 0x1a1431e86611b3e 0xbac3f481d91102) (w 0x5be44d887305b2 0x220611380711f39 0x5bc12d826107da 0x7dc2028bb51c62))) (q (q (w 0x15ec2bc884b1c76 0x175c6e283cd10fa 0xfac03385690b4a 0x36ac39b891111ba) (w 0x1efc38687330e86 0x1d6c3da897d12b6 0x41444d86550f7a 0x194c350833b031a)) (q (w 0x51c200416f8e6e 0x28b4322843316a2 0x37e418683610cde 0x21cc2b488c91c9a) (w 0x2a0412687c09507 0x76c599821b1b3e 0x21f42bd8d371096 0x16942eb8dc5079a)))) (q (q (q (w 0x19c54188730ad2 0x41441683b707d6 0x256c329816f0d42 0x2a0c32a87b512fa) (w 0xfac03387371b56 0x2204130416f820a 0x18c20edcd6704b6 0x76c16c82eb1a22)) (q (w 0x7dc71d84051c62 0x180467083cd0af2 0x244446e85690b4a 0x1efc38687330e86) (w 0x1a8432a87bd0eb6 0x14f46db8677105a 0x19c3298a8302de 0x226c6d5873707d6))) (q (q (w 0x28b45f9416f820a 0x4a46e98f3d1226 0x3eac0b280e90232 0x1c3437285830ca6) (w 0xc3403c86550f7e 0x13840b7850283b7 0x3dc4406416f8ca6 0x226c6d5816f021a)) (q (w 0x1fc3e0416f820a 0x1cde1b5830913d2 0x1ed43b28ea9197d 0x36ac39b880d0caa) (w 0x4140b785a913e6 0xcca082c3eb00ce 0x15fa0b7cbe30372 0x19b42bf41b98826))))) (q (q (q (q (w 0x19b61e08cd51352 0x16942eb8f1d1d49 0x35fc0b747378ad2 0x14bc329833b06f2) (w 0x19c08287fd09fe 0x23ac04f8bc482df 0x2294186824b0eea 0x225440088231126)) (q (w 0x1efc37287431142 0x2e6c40b48818caa 0x22043df874311d7 0x1cdc32a87fd09fe) (w 0x26a61f58067020a 0xedc1cb861f104d 0xc342f4461f8ffa 0x26a42f4c0790c3e))) (q (q (w 0x1eac4408d8d0292 0x1efc3dd87430dca 0x19c27f87370caa 0xedc1cb816f07d6) (w 0x187e08287fd145a 0x159a0dcc21b0371 0x20044498765061a 0x220646287fa8e6f)) (q (w 0xc3421989e50f66 0x15a440b880505da 0xfac3fe873700ce 0x1cdc6c681490bd2) (w 0x1d0c37287ab0372 0x19bc32a87bf0f76 0x28b430f86970cf2 0x4143fe84ff0ad2)))) (q (q (q (w 0x5260b783eb00ce 0x33bc2198c2b0801 0x20fc33083df14ae 0x1cdc3b2830d0522) (w 0x19c2b488011126 0x369c44043df87d6 0x1bf435380d30f66 0x20142c182af1e1a)) (q (w 0x173c2b98b8c8bd3 0x17a414886610d0a 0x96c038806b044a 0x2014176830d04c2) (w 0x34941f58569102e 0x1c343da81f70a5e 0x19543dd87ab0f7e 0x85c10d83df1b1a))) (q (q (w 0x1dfa12dc7fd00ce 0x20d41ae8a8102a6 0xc340ed8e6f03ba 0xbb411288d310a6) (w 0x1e46e6826104ba 0xf7c6c68b5b04b6 0x19543df86e50e1a 0x2f8c0fb82170436)) (q (w 0x194c0b781491a4a 0x4143fe84ff0a5e 0x20020a4c3eb00ce 0x5be32a87bf1146) (w 0x5bc4b68a75102d 0xf343df87430dca 0x225c6bf8d250caa 0x19c27f852f0676)))))) (q (q (q (q (q (w 0x1ff40a480e707d6 0x2d3c706416f820a 0x3eac40287b30496 0xc9c1958a2d07be) (w 0xfac0338569076a 0x1ff408a810101ce 0x2a5c336835c83b7 0xbb44f287fb02a6)) (q (w 0x1ecc40b830d049e 0x194c400880504b6 0x25f408a81010ad2 0x76c69286550f6a) (w 0x1ff427f814902de 0x414033852f07d6 0x1efc44a88a284b7 0x349412d8fab0caa))) (q (q (w 0x524073816f03b6 0x4143fe84ff0a5e 0xfd20a4c3eb00ce 0xe5c48986f91b86) (w 0x4ac19b8dd30c4a 0x59407380e90252 0x1b943868fab1732 0x1e441087bf0e86)) (q (w 0x216c3ff8c3f0caa 0x5240f981ef10d2 0xc6c2b685830ca6 0x19c08287fd09fe) (w 0xb24139414987d6 0xa4459c896b02df 0xf3414541db81f2 0x2f140948c2084b7)))) (q (q (q (w 0x1d0c372855d0eea 0x233c46986550f7e 0x3e46bf8805104e 0x343c1cb83af076e) (w 0x225c10985690b52 0xc3c0ed83fc8517 0xa2c3f841db8622 0x14bc2708b2b090e)) (q (w 0x76c0828c1b09fe 0x343c3fe82130faa 0x15a40a485a913e6 0x1912145c3eb00ce) (w 0x1f540ed857b0ce6 0x15a42d48d0f0426 0xe941cd820483b7 0x1ccc3d58e8d1af6))) (q (q (w 0x19541e687bf0f76 0x95c4098ed10ff2 0x39c2d485831d96 0x1b944fb855c840b) (w 0x287c3df83d10e86 0x209c46788d30caa 0x39b444b8205100a 0xff401f824703b6)) (q (w 0x39c080811309aa 0x1f544f98c1b0516 0x15a4109857b0b9e 0x5243fe84ff0b52) (w 0x76e1f58067020a 0x76c3ff83b112f1 0x52427f85a909c2 0x19e1f58067020a))))) (q (q (q (q (w 0x3df2082c6511235 0x3df20a4c0670a02 0x284445241db80ce 0x3d7c4484205913e) (w 0x234a145c8b71006 0x219440843df86de 0x5247c88f2707d7 0x268a145c1490516)) (q (w 0x1bc3c2895b13da 0x1074512855500d2 0x13564218ab6890f 0xbce17986af0e35) (w 0x10f22aec0671ef5 0x1d34662840b0eaa 0x1e420e81ff0b8e 0x9247ae868283ff))) (q (q (w 0x32740e3808b0346 0x2bc17c8b05195a 0x14f40ea8f1907c2 0x7fc5bd882f0347) (w 0x128425481190fd6 0x213451289590932 0x2bd432888e110ee 0x1074507807901ea)) (q (w 0x3e520ffcf91020a 0x107469385e989aa 0x7fe0ff8205020a 0xbb476b876304c1) (w 0x7fc7bf461f9f36 0x349a0ffc28b0292 0x3dea336c8190d26 0x812339c0670d26)))) (q (q (q (w 0x107433686730bd2 0x4140ff814900ce 0x1e4349861e820b 0x226c48b880d0402) (w 0x7fc082890f121a 0x29a2082c14900ce 0x3b42e384470a32 0x17a666286da83ff)) (q (w 0x19ce0ff861f82ce 0x4643ef81a3104a 0x126424d84a10952 0x22fc3498a2512b2) (w 0x22b442f88b900ce 0x224407a884100f2 0xdbc45e41a39006 0x22cc47388ab0346))) (q (q (w 0x5241458105116e 0x52627e8f7a820b 0x22fa0d1c10500ce 0x19c08281a309fa) (w 0x68e60088a6820b 0x2d8459283c11401 0x2e0c357c3970517 0x23546688361061a)) (q (w 0x68c20e88191aaa 0x22a38dc067020a 0x79458880cf00a6 0x39bc5a882d1058a) (w 0x12a46dd8e890fa6 0x154c2aa85150932 0xc345b08b250f0a 0x1ffc6aa89f9100a)))))))) (q (q (q (q (q (q (w 0x68c38d8501101a 0x107418d806709c2 0x256238dc1051772 0x289424d84a10ce6) (w 0x24d4453883700f2 0x1074033891711ea 0x1cde38d81051772 0xe5c3c28b791721)) (q (w 0xd8c1868b250516 0x107444d8d0d1126 0x59464b8b648517 0x2d441aa8119044a) (w 0xc346dd8e891cde 0x136426786748ec7 0x19cc41344cf8ec6 0x256470b8897119e))) (q (q (w 0x107451284a10936 0x13645b4467580f2 0xd8c7d88b490ec6 0x10744ac81190cea) (w 0x19d603c81051772 0xc3454684cf1095 0x19d443988c906c6 0x107470b80790ad6)) (q (w 0x41439b871b0516 0x19c1b7893c8517 0x1e62267c067122e 0x20347b584a71b46) (w 0x4145488501102e 0x129c51246758b72 0x1e470b88c911a6 0x133c5488675040a)))) (q (q (q (w 0x1074082828b0b72 0xd8435783328517 0x20da267c30d021a 0x12a43fa8f8f0ce6) (w 0x2564512849b0942 0x206407a807910aa 0x229c6aa88d5099e 0x1a4c48b88f5126a)) (q (w 0x19c145841d020a 0x133c350828a899f 0x19b6336880c8b73 0x24c441a81ff02cd) (w 0x128425386db11e2 0x28944ac8b250936 0xd8c1868d07083a 0x107470b807907be))) (q (q (w 0xf7c508891487bf 0x16e410285010cda 0x414033828b099e 0x24b428083ea840b) (w 0x4644ba428b80ce 0xfae0738b6907bf 0x1b44267c49b0d89 0x1d043c88e0b1d7e)) (q (w 0x1b94250897d0e12 0x320436d86e10dc6 0x23341b183eb02ce 0x21ec49388e50516) (w 0x2ee4418890f1236 0x24b4280881100f2 0x814082889f00ce 0xd8c1868a488517))))) (q (q (q (q (w 0x3cdc466813701ce 0x129c17688111476 0xa2c349892b0a02 0x814496890f113e) (w 0x2da2102c10500ce 0x1e4407386e51532 0x26e2145c5551902 0x13fc40c43eb878e)) (q (w 0x1d522dcc067040a 0x126478f466d998a 0x256408c866d181e 0xc344458dbb0ee2) (w 0x107403c8a8d10aa 0x16e47af88d500ce 0x4142dd82050a5e 0x416033892d114e))) (q (q (w 0x4142dcca111279 0x81427e8067125a 0x16ee2dc892c820b 0x81408286950d2e) (w 0x1c1c2aa410580ce 0x10dc705420580ee 0x25f451a84e30d8a 0x1ce439e849b12b6)) (q (w 0x3a8436885551b9e 0x19b674482af189a 0xf3433685151755 0x222c49a88f50ce7) (w 0x19d60338bb9106e 0x4641e98ce31401 0xccc5b48855072e 0x222c08683611e52)))) (q (q (q (w 0x37fc53346af861a 0x3afc1478e0b1bb2 0x1e443a186e50e1a 0x3cf474485150aa6) (w 0x21544ba81190252 0x1abc40c80791e92 0x23d433a88d5061a 0x229c491888b126a)) (q (w 0x76c0338bb9106e 0x146428441db820a 0x114c35685d302ea 0x1eac38986bd1862) (w 0xe941cd895b140a 0x1e143c4878b0bee 0x129c2aa8619026e 0x3e220bac2ed093a))) (q (q (w 0x23d40ba88371772 0x19c49e8923126a 0x19c453891703b6 0xa3e779855483b7) (w 0x25fa0edc6a103b5 0x12a4102449d9ca6 0x25cc42a420585d6 0x14260ef81d51032)) (q (w 0x8140fb816d17c5 0xedc15185090fea 0x229c29e81131a0e 0x10647c0416d80ce) (w 0x28940fe82a38f0a 0x12a403b82050aaa 0x15541518a248a13 0x174e7c087848547)))))) (q (q (q (q (w 0x3afc33acdd907dd 0x215441488d48d7b 0x256c671812d10a2 0x111c6ff86bd0e72) (w 0x174c4e586d10ec2 0x7f4151849b0942 0x229c28487f50406 0x4b647a89351246)) (q (w 0x155436882db099d 0x266c1308e0b1d6e 0x1cf43a0897d146a 0x37fc35e44cf8e72) (w 0x12842e986d10ec2 0x2474151c2a30936 0x23d409684cf0a13 0x4b64538923126a))) (q (q (w 0xf4c46a8f2910a9 0x388a2e9c88b079a 0x1ae635e86b10d72 0x338c4cd826b1395) (w 0x235435c87390e82 0x1c403585d30d5e 0x24d447a8583025a 0x80c1fd406b914e)) (q (w 0x1ce4267895b12fa 0x4b6284807180f2 0x206403c8975023e 0x160c0b6883700d6) (w 0x248c49a88f5020a 0x1fd2035c067114e 0x22fa0b6c4a91702 0x76c306855d00d6)))) (q (w 0x27e2035c067122e 0x1ffc40987f90ce6 0x76e18d8693101e 0x76c135c07912e9) (w 0x233c096882683b7 0x1e408f812b1196 0x12d912e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,6936846554941240811728777253167108),(2,36997716954740925359774937684648262051865944965124),(3,1139537711398584407),(4,19949194611137382822494212),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(15,8412530502476195242009),(16,15975150599754777567237),(18,12102523333613684621382),(25,1121523314164293729),(27,9335092931777203462169),(36,1288063580369010695),(46,8560329705973257265287),(51,16979533911),(53,9335169519363980329047),(54,1261037035473543173),(56,436941170468611487103867517378872857534482),(57,2287612460463764455441),(70,92369178460297),(71,131953274978448),(73,47193029724323313617874886896212115460),(79,5838675975),(81,1139532766213562525),(91,188022327271449),(107,247715023613501459),(121,1033125766064871907334),(122,463918593126686745),(123,67103500276667713489936531),(124,1040433780048076967),(129,66497856775238581711151237),(130,1139537164864127063),(150,37886689664689112925336203035253350423),(152,188022327074823),(155,62128917020713),(156,55616823417928518548504709),(157,436899747228540953),(159,689133764974657566),(164,125359426043957),(182,5030510527697029477226265910714449),(183,72241877799447149084442760),(186,279806489139394929686701482013),(197,981886983952621719),(199,270242368672964628),(200,53198639737299335484866695),(201,25636487227),(208,136353804386401),(209,92367030124568),(214,7382368287),(220,1062975421308903557),(222,67405731727066671241920652),(223,5131994374424140835061297017135237),(225,563003285842878486),(226,42540427936265475820760492945653932180),(237,23112771411142207919035394618817598190457001943062),(240,725163654659670032),(244,19931783206),(245,548888),(246,138003474841748),(252,1387137825308483604),(255,144295842228689577749427052519764405706773),(258,53329065705489),(259,6641535013599545688116),(260,10773348927599370608644),(268,194065480187912),(270,810742502202318980),(271,1026915284316102788),(272,1026919682362613892),(273,1026919682631049348),(283,10846928735012546469894),(284,10847144917140509089798),(285,10847144912193109417990),(296,819750800968704134),(297,1035923583082487942),(298,3088446),(300,1000345016164209719624771862536),(301,47832782790681),(305,15975119085003753037832),(308,194073801728008),(309,47831507476502),(310,463901001410486280),(318,18610530701354691351287750754771795977),(322,60478978449433),(325,455617249491718301601795088392),(327,436896997979906079),(328,102266259734690),(337,435580041000930209130092589711345655717896),(341,22951944259),(352,14094960851357211934783),(355,594274089346039146732810502280),(371,175925887344657),(377,277330607474187983474303238160),(385,846777897163571353),(387,126457663250599),(388,1031423831812808851),(389,76473745654667421699965096),(396,837769598330101906),(398,1477224662806372377),(400,138004615635100),(414,34155733432781783349534728),(415,279253416688271382),(420,12102055019730140971016),(421,125356406186036),(424,10920927384338228887577),(425,950360688592978068),(439,7584145505),(448,508960090381402120),(456,124258908332187),(457,1135011022027194523),(469,23690330174),(472,66526292402201),(478,436899746759016496),(482,1333127614860394521),(491,25636069407),(494,210014103265311),(495,83018966573064),(498,12819284126),(500,9335178533710866424028),(501,262470492037476332793527386156),(507,80273342496835),(510,887298196832829572),(511,896305396087570564),(512,950348591616016516),(513,124804368744580),(517,1459221259950268420),(522,125358017388676),(531,12027736550504854511622),(536,126458200178887),(537,137454121574547),(538,126457663250566),(547,15053020595190753755202),(549,923326993851793540),(551,932334193106534532),(553,1657386792527724585),(554,986377388634980484),(555,65894242622850078675615876),(564,1153060606586691772),(566,83571004678231),(572,196819494248527),(574,13023761630398553096200),(576,227056735150159),(579,255044967754007784469865758745),(590,42041723999407240355317562715971682449),(591,123323420671532150286983234),(593,8523251546600273862791),(598,62128917037073),(599,2271892347914856037619194541916176),(608,136354475475031),(617,3210012718392718598152),(618,4169401048308677681177),(627,1540287703248216083),(631,14966907031),(637,10920981420936351916049),(647,37222724788103240020365959704943403144),(661,1139540462795194525),(666,8301958157414907936913),(671,9335169515514481582200),(673,125908712800453),(680,1585335794821365837),(685,8412706209390170570900),(691,571983613073922168831363842078),(693,15436906723),(695,7464659628802952667877398832029704),(715,563003285842878534),(732,1117024657037123671),(733,1117024664419237975),(736,1441214007326769193),(737,202326246514768),(739,15089828501747556081668),(740,196819494101039),(741,27716886631),(742,991294),(745,1116992223658836031),(754,8449626711987856973988),(755,8121098337),(756,18858434647),(757,1135039063399170220),(758,1135037413527748780),(761,13577312601638340788271),(767,500950148459655933253255014664145278935057),(772,131957436039342),(773,131407076245678),(776,508960090045734937),(779,15680241429891399680048),(780,508967237542608944),(783,463918592052854792),(786,122414069709916001290829830),(787,1026900988382969977),(788,76473450434700800018342033),(789,56630687752217),(818,138555311210682),(822,191585055290415677180087406026438275249659830839091229),(826,14906410421716353663005),(840,62129319690278),(849,1751936540138848260),(850,176478126571600),(851,1769950938648330244),(852,62870046267194771252543621),(853,594278926303732231058777817224),(854,1787965337157812228),(856,1823994134176776196),(857,125356406153268),(858,1842008532686258180),(859,7748447747163028619411),(861,563003285574303773),(863,1445717610041311280),(864,6567757048903082606739),(865,3318029),(866,945818229869015573520586227756),(867,3318031),(868,3350799),(870,3547409),(871,307041169708493860410606764060),(872,193520556793885),(873,828761849185247365),(874,125354527137816),(875,3383351),(876,27649646672),(879,3449113),(881,3514649),(882,3547417),(883,3350811),(885,3416349),(887,3547421),(888,193522435891229),(889,2547999),(890,3547423),(893,3350821),(895,3252519),(897,3350823),(900,3481897),(902,3547433),(903,1769972931565568044),(904,7382482992),(905,1783483730447679532),(906,14499618272979467206722),(907,1819512527466643500),(908,1842030525603495980),(910,125354929758238),(911,18610368442077862137924355328336510980),(913,2213847999418284015624),(914,3449141),(916,3547445),(917,2548009),(918,3449143),(921,3547447),(922,14906689762544417849373),(929,3547457),(930,3252549),(931,1463706163987136516),(932,3252551),(933,3318085),(935,14462706768234515324934),(936,55616491349509745386070151),(937,3318087),(939,4161200150),(940,3481929),(941,3514697),(943,3318109),(944,14942340130748496445506),(946,5838725145),(947,80273342496875),(948,756685010740740136),(949,1026900988382969956),(950,100615985537171),(951,1441220607819104301),(952,9445872508950931792053),(954,1819630178902294588),(956,1134987379439861884),(957,76473265944715673285705885),(958,2515281262251981717995589676318748),(959,1080944183911415920),(961,963850593599782998),(963,2892061),(966,175925887311889),(967,819735405523927094),(969,1071983720074371111),(970,3449191),(971,3481959),(975,71939646596753318401589398),(976,1035908187637710950),(977,40047537162667575893057693577821429896),(979,1860114204955697207),(981,3481969),(982,115465034386599273395052606),(983,9187519006122944765993),(985,684627416702812184),(987,2891897),(988,1071984270167023814),(992,1008886589873487968),(993,810728206269186100),(994,1121499673590669445),(995,14906410425567597264951),(996,657604719426961424),(1002,1040457421158785193),(1003,53199193144132843315757192),(1004,8781695141208258961583),(1005,8523251547150365327510),(1010,557135889458790364289495687303),(1027,138554573168781),(1028,59546533321462762991394950),(1034,819741999438700567),(1039,7932928714643804070023),(1049,1585447395251560456),(1053,66522131382292),(1057,4169401038962023407637),(1059,711649014467035166),(1068,21475328031),(1070,1121500773102297223),(1072,5838921750),(1074,5838921753),(1075,1117012568181407864),(1077,9150409303414520447096),(1078,77380144848956866029813934),(1080,1288063580368969747),(1082,14906410425567597109277),(1084,1657386792662081584),(1086,9335097462319832539309),(1087,1116994424628510761),(1089,227054990057503),(1090,824258248953725061),(1092,22952468567),(1094,9335137996365679403184),(1099,1491011),(1111,210560637919254),(1117,25703538775),(1121,633901773933556344464017268898),(1128,1819630178432155689),(1133,623994626029900987564490457236),(1135,1261055727171215367),(1137,1080968925808935056),(1139,1035926876180766772),(1140,210563859538007),(1141,11806997154651592531992),(1142,1080990366486618164),(1143,210028196249647),(1145,1139532215585505332),(1147,1116972980930379896),(1149,16913301625),(1154,1585399022444355638),(1161,732949363068065805943653335046),(1166,175924880678941),(1167,1040435979809628329),(1172,8781695141208057888974),(1177,10847144912193042309126),(1179,122113314206249756458860573),(1181,11437373169105750794247),(1185,175925887426591),(1186,22952075351),(1187,76473782579684608089497653),(1188,47832917008409),(1189,2892057),(1190,18858385500),(1191,855785096552554646),(1192,227072774250575),(1193,25636036639),(1194,168797668231353639991157475904853425307652),(1195,227054990180374),(1196,391851652166107144),(1197,3383639),(1198,2810185),(1199,3800421130838347137049),(1200,56630687612950),(1201,3383607),(1202,2287643984011888607240),(1203,279253415144636436),(1204,7564052382712138514580),(1205,1071984270166614182),(1206,1261055728110739476),(1207,210014305050686),(1208,1265559328744988697),(1209,47831507525657),(1210,47830433710088),(1211,2809918),(1213,15302295673),(1214,3383679),(1215,626464157218677831915835392145),(1216,47833453879327),(1217,5838921759),(1218,824246153520529555),(1219,8744567407048492089396),(1220,188029844250711),(1221,1040432130579177619),(1222,7382769744),(1223,62129319977040),(1224,833250051756556328),(1225,495452589698629654),(1226,9335137996365948010692),(1227,508960090381541446),(1228,8560329705973257527465),(1229,3514721),(1230,2892097),(1231,21542740048),(1232,69823804943402543954854023),(1234,3129399),(1235,21542658070),(1237,57429843203460139597349006),(1238,154485075001366),(1239,55617081744409742328144007),(1240,756688860037414952),(1241,1724940787072729168),(1242,1116976830227611700),(1243,9445872508951536042172),(1244,262470492037476332793191841836),(1245,70124486754712069675851909),(1246,846777897163399315),(1247,103366442524819),(1248,31133566489221897969254408),(1249,1914160141344555088),(1250,1153060607526084765),(1251,77380587498732848208527522),(1252,11806740463773598007344),(1253,14611406631727425667101),(1254,53331683164208),(1255,125356540370998),(1256,105015844151461),(1257,3416373),(1258,9445872508950931939516),(1259,9445872508949925167261),(1260,1337631218984419376),(1261,8781695141206178586793),(1262,176473294159880),(1263,7895918079571503816727),(1264,7010591510958125162646),(1265,3137857),(1266,393247),(1267,1153058409375244457),(1269,2629753),(1270,3383655),(1271,77380587593335931865440464),(1272,70126220762169645747732615),(1273,1044962122512277637),(1274,62129319690288),(1276,1121498015665127448),(1277,138548666081304),(1278,7382818903),(1279,20804198438),(1280,27649359932),(1281,4026982438),(1282,3449161),(1283,2629929),(1284,51083240913905368058355783),(1285,626473226597592430477972045996),(1286,1017933926403367090),(1287,125354526547992),(1288,7584145495),(1289,3449175),(1290,53332488454192),(1291,270242368673054728),(1292,4161200166),(1293,21475229727),(1294,27716673606),(1296,53331683213320),(1297,436899746759098376),(1298,53331683229704),(1299,66499000599473590939918484),(1300,2150190453584585897409895756611588),(1301,76171182117838041390874757),(1302,1139514621721690274),(1303,828762948898160788),(1304,193522435891291),(1305,47834125090884),(1306,3449129),(1307,3023145),(1308,626453277144609765429198618758),(1309,450608),(1310,70124486732194071404748933),(1311,1139531116677685405),(1312,153934379556886),(1313,21475287088),(1314,9335097462319832735908),(1315,1139534964633067667),(1317,1139514621251829917),(1318,6510215230),(1319,6510215199),(1320,72241841050081336164081814),(1321,6789226077373397647508),(1322,27649646684),(1324,991299),(1325,4169401036213244305413),(1326,3129535),(1327,62870046294216368882516103),(1328,75262384554053699334561942),(1329,23623245921),(1330,23689936956),(1331,53332488470588),(1333,193521630584924),(1334,3129375),(1335,23019135068),(1336,1333127614860410888),(1337,76169374120719644240347284),(1339,833265998501306502),(1340,1044961022799282309),(1341,270242367599198216),(1342,138550679355445),(1343,436893149018005529),(1344,8117414157133750182035),(1346,62870636653085369849487502),(1347,4169401060401426366472),(1348,436896997980028950),(1349,277332120402588641210264829996),(1350,391851652568784904),(1351,27649777761),(1352,1153058409375260853),(1353,391851653239922713),(1354,1661854653530554376),(1357,436899743067701256),(1358,3210048749938382413832),(1359,4503148070054836992469201363058833),(1360,1261030437330010129),(1361,1017933926738911410),(1363,65894242622850079749456004),(1364,1819630178902294581),(1365,828761849184362517),(1366,8892402629997260054577),(1367,1153060608666992797),(1368,846777897297813668),(1369,72845455256526777146785932),(1370,9297875169613139968124),(1371,4169401048307872243732),(1372,1121496924677243028),(1373,436899746759081992),(1374,1477242806694625348),(1375,14610298737421724516418),(1376,851279847053607069),(1377,8855193813449732988937),(1378,3023201),(1379,175930249445405),(1380,75566055071195379098968221),(1381,756695457309204614),(1382,828761849185280148),(1383,163279154610184),(1384,154487894016080),(1385,1333091880732508167),(1386,1121499673590669476),(1387,279249566853939208),(1388,92368640614409),(1389,3579082725447514095624),(1390,1121500773102297238),(1391,9335097462319832473764),(1392,216195324652494868),(1393,163279154626568),(1394,1261038134985170951),(1395,1333091880732508185),(1396,2629913),(1397,279249566853939220),(1398,153941762449433),(1399,227056735281214),(1400,117661570228358),(1401,391842306719981593),(1403,188023401275414),(1405,153935184863237),(1407,391842306585731094),(1408,53331683147824),(1409,1477242804882251784),(1410,72845455265533977341075592),(1411,115461603283169071839584308),(1412,508967236401610800),(1413,3137895),(1414,12819210398),(1415,1121523316177813670),(1416,963857191877664901),(1417,1135012122142802076),(1418,9150553435095270719608),(1419,732948758531360015135107252228),(1420,896317493198864519),(1421,131957435981998),(1422,33551491928950896100589612),(1423,1697879602057478152),(1424,508966136084504593),(1425,950363987329343654),(1427,71937838568131166416920721),(1428,8523251547150365376687),(1429,1031424932129874068),(1430,196825936879654),(1431,10331293657555873898518),(1432,846777897163235461),(1433,5131994375935777747448446611333268),(1434,9445872513900143747260),(1435,1080981565830127687),(1436,1044962122310688903),(1437,1022420481855627428),(1438,1477242804748099601),(1439,1022418282630906004),(1440,1085494519158849702),(1441,10330568524685056909337),(1442,8523224525002509566087),(1443,11806740463772523429927),(1445,1135011021691650204),(1446,8449437547608159715461),(1447,1076461478293684399),(1448,828762948898250902),(1449,360325355262885896),(1450,508963386902937617),(1451,1116971880478351369),(1452,1657386792527913008),(1454,210560637960240),(1455,828762948696850495),(1456,7010591510958325948503),(1457,66497856797758229383905413),(1459,193520556802065),(1461,4888635188481643205669913334481065),(1462,1085494517078286505),(1464,5192923327529778987905855465693365),(1465,1540287703248265241),(1466,1396163716931960863),(1467,1477236207812550661),(1471,11990775497364351410180),(1473,846777897163571333),(1474,626472621691749067621613674648),(1475,1477242806694608904),(1476,42540427909027166961358010368744906900),(1477,138553767673942),(1479,194065480204308),(1480,633901773084911518939671339176),(1481,14647012062339038109700),(1482,1139540462862303411),(1483,13577312605488041033805),(1484,1261030437598470149),(1485,175929444237353),(1486,262474118076966323544475885574),(1488,7932901679850289528979),(1489,968373436358566035),(1490,77380587593330983257620649),(1491,212945636025492529259076435972),(1492,131957436063918),(1493,6510313534),(1494,1396149973036507155),(1495,3088681),(1496,10920936392636995239944),(1497,77380587498728999716487330),(1498,108313439338637),(1499,227053312335894),(1500,140754468380829),(1501,210014103330847),(1502,1044961022799282325),(1503,125358687854678),(1504,9150589481488032718968),(1505,53331683049503),(1506,14942159953224739758086),(1507,196820165517382),(1508,1477234008655077393),(1509,8120664112),(1510,6383334645262242160775),(1511,21476384830),(1512,1396149973036556313),(1513,1724912744223948822),(1514,3383358),(1515,68916889231285583149793437),(1516,1116978477884440637),(1517,9150553421901131186296),(1518,136354743689336),(1519,25635987503),(1520,153941627314184),(1521,74960337607122626161082516),(1522,1333088032240345093),(1523,77380587629366378084737121),(1524,1117020816129425449),(1525,7564052382712339865754),(1526,8120967260),(1527,9298127387684947132540),(1528,999917328870719511),(1530,196819493773319),(1531,1612464595371802671),(1532,10331293666351966789652),(1534,66522131365896),(1535,591805464999363113123472277638),(1537,168797668150216573936684183442075429158916),(1538,77380587498732848476881044),(1539,3129451),(1540,3129403),(1541,120960709066900),(1542,70126220951341721758015622),(1543,1477224662940590105),(1544,14906689644893183549469),(1545,21475860539),(1546,19949194611138482535448580),(1547,108312969494662),(1548,23623114831),(1549,1139543212245655721),(1550,120960708673605),(1551,1914056232663285768),(1553,9297974246605583335548),(1554,544961945942654984),(1555,1771072098453726330888),(1556,66525151657992),(1558,1062977070777999524),(1559,990910128676315293),(1561,7932955736241568268447),(1562,72845418376549429549342860),(1563,8892371093253319286929),(1564,855784546460033047),(1565,194065480204296),(1566,1819512527466668073),(1568,8892375605650314944687),(1569,981902380337037398),(1570,2629694),(1571,279249567927812104),(1572,170427993546777),(1573,8296213653172345526844703732006918),(1574,2891831),(1575,792315781208054499549722492932),(1576,29058646076),(1577,5111763974927156791759565879345288),(1578,507964),(1579,4161232925),(1580,9445872508951535780027),(1581,130307430326404),(1582,75264044833085625088704680),(1583,8117535719683770228744),(1584,14906410425567597223965),(1585,176481749901320),(1586,1512804170622910513160),(1587,1288059732078305294),(1588,180333127974920),(1589,77380144848951916751347888),(1590,6678405983749633261592),(1591,20804198422),(1592,238048428613670),(1593,574474000446768720772995268740),(1594,8892375605649576943782),(1595,6912663599),(1596,21542740060),(1597,455617249380587450256148602888),(1598,103366442377268),(1599,999917328870326343),(1600,436893145997934600),(1601,99515802632220),(1602,32989040214038),(1603,896315842521899142),(1604,1026900988382969981),(1605,2302007),(1606,70126220951332925597876358),(1607,62128917020720),(1608,126457663250575),(1609,138554572144741),(1610,138555311235258),(1612,7382769756),(1613,66498484090639526938181777),(1614,72845455265533977341075596),(1615,8523224525002509770911),(1616,6789217068525882196125),(1617,76471347307691621823561876),(1618,421967749342159459622661945971799740268548),(1619,1612482187558133839),(1620,180333934338116),(1621,131957436039345),(1622,7674638256168252850309),(1623,138555311210687),(1624,23623114769),(1626,515044718053547161499015979150),(1627,125359358943328),(1628,9445872513900143747292),(1629,8560329705974331129990),(1630,136354744500320),(1632,53332488675350),(1633,56631359144023),(1634,27716804695),(1635,1657386792527863825),(1636,210014305050655),(1637,4169459609949858037808),(1638,1049447026616762533),(1639,72846230123373860933148820),(1641,68915560935102388437680260),(1643,120960977502356),(1644,14906410425567597281333),(1645,8892375604550803300525),(1646,1153058409979633848),(1647,9187550532977523703905),(1648,1085497268072390820),(1649,27716673558),(1650,1153058409979617464),(1651,55616491367525793297211525),(1652,1121526065091354820),(1653,911199133069738041490151178309),(1655,6752265023136403062824),(1656,815243901531111464),(1657,9187519006128649724039),(1658,1139547611097505976),(1659,732917934022602877949127720968),(1660,1121527164602982497),(1661,1153058409308528824),(1662,8053768216),(1663,1035925232349929606),(1664,1153060608667295932),(1665,1540278906014588953),(1666,1126026915805282482),(1667,139100570427549),(1668,125354527105048),(1669,175925551824927),(1671,9335097462319832473769),(1673,70126220762169095992148113),(1675,21475328055),(1676,70126147164355531113824388),(1677,391847256133017625),(1678,1261055727171264537),(1679,70126220762173494038659208),(1680,68009715161149554038136982),(1681,8449455562006065258644),(1682,9335137994716412084412),(1683,1080947480365637656),(1684,391851652166107156),(1685,626473226597592412882832957588),(1686,887308094182588581),(1687,1139547611097530552),(1688,1139532215585407016),(1690,1031445275040972933),(1691,1139548160517439645),(1693,53332488413215),(1695,162730472669201),(1696,34088887443478),(1697,175926021529617),(1698,25636487223),(1699,210014305050679),(1700,30238650351641),(1701,8523395679382683246727),(1702,9335137996365948010660),(1703,29058588694),(1704,77380587629366377950445736),(1705,153933305790481),(1707,66499000473372251483439244),(1708,15238096099400161239127),(1709,8191322758109539254407),(1710,3375225),(1711,3137657),(1712,991287),(1713,10920936384940078211079),(1716,170430141227033),(1717,1135039063399170237),(1718,2695489),(1719,1657386792661942313),(1720,262474118076930293647676858374),(1721,60479649742910),(1722,887310293809905828),(1723,72845344589573134576918664),(1724,108209708004933900502892550),(1725,8120680508),(1727,12684566583),(1728,12684566590),(1729,8523224525002509721750),(1730,828761849185206425),(1731,1139547611097522360),(1732,1153058409375260841),(1733,8560329705973257527431),(1734,8120721449),(1735,846777347407683732),(1736,47833453682713),(1737,1040457421293019305),(1738,1121496924677243037),(1740,99516138307731),(1741,25636429903),(1742,1860034479021023257),(1744,8560068465856640852101),(1745,28790497360),(1746,4706091014078297540169694620868744),(1747,3383327),(1748,47832447131673),(1750,1121526065091354845),(1751,24093007975),(1752,1139547611097137321),(1753,8560118009301034123397),(1754,633901773084767401552370876584),(1755,1139533865859792992),(1756,47830433710100),(1757,9445872508950931742893),(1758,188022327025683),(1759,8560113501852780404871),(1760,1819630178432057388),(1763,7010555477762455486575),(1764,1261037034668236817),(1765,124809335308436),(1767,23623114829),(1768,16710811672),(1769,89168609670513698986409990),(1770,136905304703000),(1771,1139547611097129129),(1772,1819512527667970077),(1773,8412679160296561352741),(1774,1134986279256858705),(1775,596758434119235748101247860910),(1776,25703202876),(1777,491551),(1778,1008926177124515936),(1779,14906410421715883859997),(1780,1153060608667254963),(1781,124809201172684),(1782,824258249356419222),(1783,47830836387860),(1784,103915929854108),(1786,8560329705974398263431),(1787,626464158067282104151404945553),(1788,1031424932129742981),(1790,990907379897245829),(1791,222108462866476),(1792,20856405592772658254225414),(1793,435607954930828453738943761955108021256198),(1794,117661570228361),(1795,59848063818106017361830023),(1796,1071984270166999175),(1797,1333121018059104264),(1799,1657386792527724561),(1800,66524614721584),(1801,1333091880732491801),(1805,828762947890700311),(1806,71335183677961894102401192),(1807,1333091880732368901),(1808,9297992278594801811480),(1810,59847953106111429574983815),(1812,21475319837),(1813,9445746397715199426717),(1815,104465954168995),(1817,154488296628246),(1818,9335183037310225391812),(1820,1085497268072390852),(1822,1842030525804879918),(1823,626467786025566774630070681732),(1824,1441203012210237461),(1825,76471790025011701868167220),(1826,279249567927812121),(1827,981897982156111924),(1828,14610321264217631965228),(1831,1819512527802261548),(1834,1035947774888738918),(1835,8892375604550803234985),(1836,1085493419445690537),(1837,828762948898046100),(1838,1085493417432424617),(1839,981897982156013608),(1840,59243416400319521383055493),(1841,1819512527668027438),(1842,756690507694317608),(1844,9335137994714465509540),(1845,6641530511650326749316),(1846,1031427681043259561),(1847,860288145685758111),(1848,9334863232799689334808),(1849,981897982155915292),(1850,77380587552798587014054061),(1851,391843406231576584),(1852,1040432131384615062),(1853,3726481016211514793992),(1854,8264965591174996852832),(1857,6789226074075533926550),(1858,391843406231576596),(1859,589329584920166268654061821960),(1860,77380587593326032837787810),(1861,72846340749786860317974664),(1863,9187518997881305768086),(1864,42041724014258893791073901641265717390),(1865,1477231810236170308),(1866,9150409306713055330424),(1867,75264155684703894810968198),(1868,8855482117502895767718),(1869,596749970605233053198351302801),(1870,2810047),(1871,574468863360720706075104714918),(1873,1153058409308160169),(1874,8892375605650314879142),(1875,9150598490336890331256),(1876,227054990057497),(1877,9150598493085333971064),(1878,76473450434699699634307231),(1879,9335178533710396661980),(1880,9335137994716478775460),(1881,77380587539282836839481501),(1882,24763678768),(1883,193520556679197),(1884,3129391),(1885,6936804533563708219540),(1886,6789217066326523355284),(1887,21475221545),(1888,9445872508393927114780),(1889,616564265785070718620582330505),(1890,1441321209106374676),(1891,508940844431228945),(1895,596757225156504618829234905250),(1897,1261021641035644935),(1898,75264155630643656852258966),(1900,75264155684703895750516887),(1901,60150848751903525773131908),(1902,508939744919584785),(1903,6752310067929776644246),(1904,6789226075724599992467),(1905,1153058409308151977),(1906,1657454962584330281),(1907,9335183032362221281449),(1908,8523220018653901873175),(1909,5132068674705365723200650558799992),(1910,515044718533180521813973803150),(1911,837766848812695697),(1912,12618694469733510856791),(1914,8892168410377017901201),(1915,1477234008789229576),(1916,8117288054694178029629),(1917,4888635188480499354405059534512278),(1918,1139511872942481555),(1919,1261055726500126740),(1920,53198602834803988945272968),(1921,1139536611148849264),(1922,125355600846888),(1923,4848067889464883355353859535077400),(1924,1914091971422199856),(1925,1121523316176773159),(1927,6862963503626974257287),(1928,1771072098453726330897),(1929,9150296695277598482455),(1930,8191210140077751648279),(1931,123615875086324775648419849),(1932,77380587593326032367927453),(1934,9445818463007429484711),(1936,77380144848956864553672879),(1937,810742502202318983),(1938,1044961022799651021),(1939,56630687752233),(1940,824258248484053145),(1942,549700692145365843807275499662),(1943,8523224525002106986646),(1944,512560070679870683213390626860),(1945,123159664853113),(1947,436893147071717396),(1948,207263780757535),(1949,508960086958481428),(1950,8523220018653901873302),(1951,594281345077933873674881261742),(1952,262463237855234218180017823750),(1953,8117414157133615865989),(1955,8781695141208057700527),(1956,47830836387848),(1957,74959046177398833338679416),(1958,66528037273641),(1959,5192923331761462132468469508546741),(1960,1950085029682266137),(1961,1080990364607455256),(1962,56628875812905),(1963,9335137994716478873769),(1964,153933305774097),(1966,1130507972356915350),(1967,463918594066292761),(1968,77379554490089513927573649),(1969,8375677594009993519254),(1970,5192910944804508034723052925460600),(1971,47831977287705),(1972,11843201538727361036295),(1974,1022421581367271574),(1975,75566055071195379099197599),(1978,1153060608063275196),(1979,55314924062969931588952214),(1980,5132046386042113369233623514087583),(1981,136354743648309),(1983,125359358738485),(1985,810740295393288201),(1986,136901278040116),(1989,47830433693715),(1990,1819516378978689077),(1992,125355600289832),(1993,136905304703072),(1995,1819630178432155692),(1996,12101528030948404568089),(1998,262463237855234218179547938820),(2000,136900472733736),(2003,180333263233032),(2005,66523205148692),(2007,1026900988382969909),(2010,8523233532201361793186),(2011,68009715161141307633746065),(2013,1139536614974398628),(2015,860289795288826018),(2016,1139547059999326328)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695527 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14542a987a70f09 0x204c3fc89f90cda 0x76c096880f0ffe 0xc6c6c3860d0b06) (w 0x16ac0038a91112e 0x219444941db8d26 0x2ee403381db0346 0x16ac28080071522)) (q (w 0x3a220edc693020a 0x3a1c30086031b6e 0x20344648079079a 0x2a440ed88731136) (w 0x4142d58501000e 0x2e1a0edc06b0d26 0x1c2425382ed0ade 0x1aa1fdc7ab0eb2))) (q (q (w 0x140400344cf8a02 0x15522aecbb90a13 0x1424035456f989a 0x1ac439a466d820a) (w 0xd8c145806900de 0x25f46de80b71126 0x1e443c2874312b6 0x68c41184a70aaa)) (q (w 0x228444a885b114a 0x36d41cb81368347 0x4b44ba4673861a 0x4dc40b812d80f2) (w 0x1abe28085830346 0x36d429c84d91711 0x3d2442946b99722 0x205c5168079193e)))) (q (q (q (w 0x14040d18673110e 0x1ae41cb86af061a 0x19ce03381050aba 0x203c40981750ff1) (w 0x5d441346af902e 0xbb451d88cb119e 0x225c357812d112e 0x19cc1b181a3025b)) (q (w 0x160c033866d0a02 0x41403581db0aba 0xf340958ad682eb 0x2d4408c89a68347) (w 0x1ae41cb8a2d07ea 0x1e40d188c906c6 0xbb44398007101a 0x5d4280889b122a))) (q (q (w 0x5d60ed810500d6 0x1e448a82ed0345 0x28b43e2455d9136 0xd544258e7d0496) (w 0x31ec1e083d306ae 0x15744648363061a 0x133c003880d00f2 0x21cc44d891505da)) (q (w 0x133e03581db020a 0x404678826b0f65 0x92c5168a390f8a 0x217471783550232) (w 0x1c1b1830d06ae 0x19b61e688928abb 0x19b2339c6591a0d 0x160c1e0855d025a))))) (q (q (q (q (w 0x4ac4ba455d820a 0x2002096c12d1126 0x1b6235cc8970d5e 0x1e456188931d52) (w 0x1aba096c6b9025a 0x1c415146af83d6 0x23c44988921106a 0x25d417682e3023e)) (q (w 0x1c6357807918f6 0xfbc6de82e11f39 0x1e143a1895b07e6 0x1554034806f0f22) (w 0x208c40084a70516 0x228444a885b114a 0x4b4186836300e2 0x160c00386730aba))) (q (q (w 0x76c2678501020a 0x13f4035c06b02ea 0x3cf44d08f3e80e3 0xde442a824f1d2a) (w 0x23dc7ba8b391bde 0x40408a832b0646 0x1c29784e101ce 0x2f8a096c0671032)) (q (w 0x14bc6808683038a 0x4a46e9823a838b 0x28d436f816515ce 0xfd415780e90e7a) (w 0x7141cb8a2d031e 0x4b41bc82ed0676 0x222c47a806b0b06 0x206403c85bf127a)))) (q (q (q (w 0x1c5dc8837114e 0x4b60388067020a 0x4640958f2f11a9 0x1b7c68e816510aa) (w 0xed417683f50e7a 0x1e40968b91072e 0x14bc08280071032 0x19c49e88a700d6)) (q (w 0x4b603584ff00e2 0x1e418683df1e79 0x7146d488d4838b 0x14bc4458e89114e) (w 0x13fc00380671032 0x2064453897310aa 0x19c038810509fe 0x2352096c12d00d6))) (q (q (w 0x68e03388190346 0x25cc0b28ee910a9 0x28b41fa873d0dbe 0xc3403c888b072e) (w 0x3a5408a8be2838b 0x29b4130885503ee 0x1b6c370897d0e12 0x2064453811902ca)) (q (w 0x1d045a38ae683b7 0xbb437086e30e12 0x1c2439f88748517 0x2f8c5e281f704c2) (w 0x2fe40b280e70252 0x23d40e281db0516 0x1e40d1830d126a 0x19c45382ed1032)))))) (q (q (q (q (q (w 0xa2c68e41c5800e 0xedc0eb81db10aa 0xc340e28837170a 0xbb440c80790346) (w 0x19c4538697127a 0x1c0358071025a 0x1ae03584ff020a 0x170a082c35f04e1)) (q (w 0x240a096c931094e 0xbb430a41a389ea 0x76e08a8b4c838b 0x98e372826302cd) (w 0x1ee2151cd5f0d15 0x25f460343238c02 0x68c49a86550f6a 0x133e1e9868e8347))) (q (q (w 0x22c22aec69317cd 0x1a6449f45c389ea 0xbfc14846159232 0x1ae618683588d5f) (w 0x2bc21e5c3cb09a5 0xd6430084ed1632 0xf8a269c59d0b3e 0x1841ae43e385a6)) (q (w 0x1c1e033886e8d7b 0x2266d9808904ed 0x3ed238dc48d0c65 0x1cd62b485a303e2) (w 0x10d20cbc1970181 0x30ea39bc483002e 0x5441fe476380f2 0x8c0b0479982b2)))) (q (q (q (w 0x10944af402382ca 0xe9c50b4425846a 0x3a541ae47a785c6 0xf346a047b9861a) (w 0x2eb401186b48fd7 0x1ce439e89630dbe 0x319c3798b748fe3 0x5940048041008a)) (q (w 0x3a1436d80d70046 0x2502020c12b1106 0x1a8434346f38c9e 0x86c59f8a788ffb) (w 0x20a628b84469043 0x59402280470b15 0xac41a0404597ea 0x21463238778909b))) (q (q (w 0x2e5a2ffc4ab0bfd 0xe846f14875894a 0x22062d3857c90ef 0x92c3ed82d30f3d) (w 0xe8c6f147db84fe 0x231666287849147 0x56a470ce3302c9 0x107426a497381b6)) (q (w 0x238608c88e092f3 0x59c08c80e714a5 0x16bc68f49a382ca 0xbf473749a786ce) (w 0x118c6ef49a99b66 0x21463944638892 0xd9412282751b7e 0x38cc0b049e99316))))) (q (q (q (q (w 0x17b431849f781de 0xe144e8869f0bdb 0x22c419983350cf6 0x154c3c2895b09d2) (w 0x195c1aa8515161a 0x10ca32bccf90cb2 0xd3432e858f195e 0x27e47c18958869b)) (q (w 0x5d41a6835506c6 0x3842288119082e 0x2bc42468cf90066 0x5d6771833b00be) (w 0x22c41a6c01f1131 0x195c77181751016 0x120c27e8119082e 0x105426f803301c2))) (q (q (w 0x1124006848d19f2 0x38c06d805f15e2 0x167a019c14d0a02 0x22c2070c1f103ea) (w 0x16c468c417580ce 0x195e32787c28b1f 0x285e3ff85011115 0x32ea50fc5d719c1)) (q (w 0x28e60fa81f1002a 0x223a51dc45f1d25 0x21bc524c0670c8e 0x295e1d48d7a94a7) (w 0x29a60fa81ef0af5 0x10e250bca49142d 0x1e0a524c4790836 0x54007801909ee)))) (q (q (q (w 0x2a0e2f0857e94eb 0x7d40f785d70afd 0x1ffc50b8a74952f 0x29d62418434942f) (w 0x23da43cceb510f1 0x5400c800f0bce 0x22552c4f51533 0x210c52d80d50252)) (q (w 0x59c0b28a6b032a 0x1cfc370878b07ea 0x1dac03c82ed07f6 0x28e474b85a70ed2) (w 0x6443d8aa510de 0x7d40f88015001e 0xdbc54c8a1710d2 0xf561ea868a9087))) (q (q (w 0x31f419a8113077d 0xa340f781f30502 0x13f4439428190be 0xbc41fa428d9086) (w 0x210c279887290d3 0x3c14688f714a6 0x2a7a146c0150032 0x191c47b484382ae)) (q (w 0x1f1c1d38e4e90f7 0x13cc2f38de48f8f 0xa3422a844b089e 0x294c27a886694a7) (w 0xa3422a844b089e 0x1cb6396834294a7 0x167c2cd82cf0c11 0x2a66327877894b7))))))) (q (q (q (q (q (q (w 0x14542908c8309bd 0x21460338850954b 0x16bc52d4ac391ee 0x113c1ff84030c1a) (w 0xdbc6f24ad7851a 0x113c56b87a109fa 0x2b5e14684550896 0x1b8257ac36f0f41)) (q (w 0x169c3b5816507f6 0x100c3c78c8d0256 0x2b5c3b4807907fe 0x294c62185010f66) (w 0x112c22784fd1bca 0x87a57cc28d08aa 0x2b341448b4f0e6a 0x39cc6418d951942))) (q (q (w 0x137a57ec30d06c6 0x2a942a08a6b04d2 0x296a134c18d0cce 0x1de258cc06b0b4e) (w 0x2be457e8b1904d2 0x1e41ff84030c1a 0x14043d98ad70ed2 0x294c62183fd0802)) (q (w 0x112c22784fd1bca 0x379457a828d08aa 0x1154225844f09fa 0x195e32b8269851a) (w 0x107428084d50f65 0x1ac71f85a70f42 0x13f46f286570ef2 0x9a43e18ad70ed2)))) (q (q (q (w 0x294c62183fd0806 0xa3422a844b089e 0x195e29884de84d3 0x294c62182691585) (w 0xa3422a844f0896 0x1914288801a84d3 0x59a561c5690852 0x35aa57ac1651c02)) (q (w 0x6e45f1857d0b4a 0x15a459584130436 0xca4190857e95f3 0x18ec2628eea8643) (w 0xcb41948fc109be 0x131c1c84afd800e 0x150c57e4b199b32 0x197c14887350c0e))) (q (q (w 0x1a8257ec88b0cc2 0x15cc34286810a5e 0x23dc127859f0b4a 0x86c2b48afd0866) (w 0x84c1bc8329042e 0x222c73787b895fb 0x1b841768c1e8f73 0x169468e893d00f2)) (q (w 0x2cae3b28854964b 0x86c47b824f0f72 0x105c54989089673 0xb644f24b47914e) (w 0x3034122805704e6 0xdde0ae856906ee 0x235420b89811211 0xdde5a3837706be))))) (q (q (q (q (w 0xddc2d48a93114d 0x2cba1bbc4171212 0xbb41fa873d0dbe 0x24cc1044981927a) (w 0x1a8c35886f70e02 0x134013812b023e 0x2b9c130816702ca 0x206a380c2ed00f2)) (q (w 0x1a9a499c0670c8e 0x17245fb4b2f81d6 0x47431289368b93 0x2d1e2db8e8a926f) (w 0x9824f8c07d13e1 0x2d6e0958b4995c6 0xc8a2a8c4a10aa1 0xa944364b658852))) (q (q (w 0x2d22152c27f0536 0x1224063486d80f2 0x17642bc448981a2 0x21e25b7c5b116d3) (w 0x1a943c64b7585da 0x126c54446a58952 0x8d44d6816496f3 0xe3c1ae49ad80d2)) (q (w 0xc5421982450522 0x2ec25bdc1511882 0x31fc21e4b7d80f2 0x18f631e80e49703) (w 0x136034804d02c9 0x4202ec05d1919 0x6925c2c53b0a52 0x379a06fc0db01be)))) (q (q (q (w 0x74c07b4b89978a 0x69c1c981ae81ef 0xe4e22d840a834f 0x150a22dc5691101) (w 0x104c73048818a8e 0x2ed42388580971b 0x191c4604b91814a 0x15520bac175172f)) (q (w 0xb5405d47638ec6 0x2b1656284528177 0x1ce25cfc509116d 0x1ccc5e84bb18dae) (w 0x2eee1e68bbb0fa2 0x14045e8c62b1005 0x194c4c88bd097cf 0x2f9c45b499184ae))) (q (q (w 0x2e7a5e8c8c10a12 0x33d45f3c8bd06de 0x375c5f34bf39182 0x1c64608bf300e2) (w 0x1c60388bd11155 0x154c25081ff0431 0x11d403c8a7f12b2 0x14f44798803104a)) (q (w 0x1a4c6a885010a2a 0x22b41b7841d117a 0x230403588911172 0x22da10cc8c1173e) (w 0xd9c28488ab1322 0x170c46080710432 0x86661a860a80e3 0x14262548ad11eb1)))))) (q (q (q (q (q (w 0x13b43ed8b1b0f3d 0x23ce00581168fb7 0x22f447684a71add 0x264627b880291db) (w 0xc74573804d15e9 0x129c456880300f2 0x1c34372889105da 0x23b43d48a050f62)) (q (w 0x3e123d8c8910c1a 0xd2e1a5807180e2 0x25f43268b071169 0x23b60388a6b0f0a) (w 0x22d4204806f0881 0x12045028b070006 0x1e143c4895b12fa 0x147425388b9115a))) (q (q (w 0x102603888ed0a2e 0x186a476c17f1c8d 0x18453b4a7f85ca 0x692030c59b0b3a) (w 0x2d743464a7782fa 0x150c2ec8e3895a3 0x2d765c78556960f 0x151c0c1863d0a25)) (q (w 0x130c26d84d70a86 0x18f65f084de8a27 0x22f25c7ce43172d 0x13cc4598b978bce) (w 0x144e0a78512973f 0x2e3c28989531081 0x2d9430685830ada 0x22ac32a87b512fa)))) (q (q (q (w 0x37d44f987c316f6 0x15a45cf85a51cae 0x191c4c3495390be 0x18342b4856d1c3a) (w 0x261e4a98b9f0b4a 0x9841eb8bdf1371 0x1d6c4cd8c191066 0x1ed43de870d12fa)) (q (w 0x195445988410f7e 0x141403c84f30a26 0x15e4670854303ee 0x22b44c382930bb6) (w 0x16945b285691172 0xf5e4a98891173e 0x18342c1856d171d 0xa545ef87128a27))) (q (q (w 0x97445583d50e92 0x93c2f7842704be 0x2d042cd8477044a 0x10bc03c843d063a) (w 0x101420987c3007e 0x1c344be875b0a26 0x19543df87b50f7a 0x15a42c184e11172)) (q (w 0x254c44883d70b4a 0xf5e4c883d5973e 0x2ea23bc15709e1 0x1a435640bb892a) (w 0x1edc2ab451380de 0x963a280248aaf 0x1a0a1ebc3d70d65 0x391a359c6850c3a))))) (q (q (q (q (w 0x1f0a3a4c5470a92 0x16945b2414f829e 0xb06160868c92a7 0x10e42208047084d) (w 0x109e0ea8842808f 0xd62220c3d30b99 0x81a421c31502a2 0x5540a742078222)) (q (w 0x261e206897a829f 0x23ca4c8c5291591 0x35fc40448f38026 0x13d445f885f1816) (w 0x81c26184771156 0x19546d187bc9593 0x22fc27988b316cb 0x83401e4b7b89ea))) (q (q (w 0x2f3404c82070f86 0x217c2138157130a 0x2e3e2948d56930b 0x58c04a80650191) (w 0x53e0ea8119029e 0x32b40b1cc9d0d5d 0x5f421587c3012a 0x53c0e484f102f6)) (q (w 0x200c261885f0162 0x19543df86e509ee 0x1abe0ea84f5117e 0x53e0ea814f0391) (w 0x81c1488099171d 0x198c0a780ab015e 0x1abc723817f1322 0x200c261885f03aa)))) (q (q (q (w 0x19543df86e509ee 0x22f424c84f5117e 0x2dec25487df094e 0x3bea0a7c4f31166) (w 0x81e12285ad1b42 0x2ac05887c3086a 0x37fc47746af90be 0x2440cc83a51bb2)) (q (w 0x22ac23b86af0196 0x1ab45c980d301b2 0x10c032806f0602 0x2afc3b088910232) (w 0x1b447d5883b02ce 0x22e4456814f104a 0x1d0c27b88030986 0x25f43df86ef0dca))) (q (q (w 0x19543de899b0f6a 0x128424c84f5117e 0x1f7c25388bd0936 0x13cc4598b7b0952) (w 0x6662208840829f 0x53e27a88bf029e 0x22ac32a8d4f0f7d 0x13b4220884108ee)) (q (w 0x13d445f84c30232 0x72c05888ec8d5f 0x3be46bd48ed839e 0x261421384d70132) (w 0x23b41e08bad1156 0x2904448873310be 0x22b4004882500ca 0x1f7c011816500d2)))))))) (q (q (q (q (q (q (q (w 0x1b9407386af1aa6 0x13d445f86550f7e 0x6640a784f71006 0x21c2477c4f5117e) (w 0x23bc0ea884107a6 0x1bd445688250012 0x1f7c0b280690046 0x19543df86e51aa6)) (q (w 0x200c27a88bf029e 0x1ab44e5487189ee 0x594034887101d2 0x200c45c88ad0046) (w 0x266c3df86e509ee 0x22cc0a786550f7a 0x21c627a88bf09e6 0x302a477c1831741))) (q (q (w 0x1454356804f18d2 0x22e445685531396 0x39c07684f31166 0x200c438815f01aa) (w 0x1ef43ad899b09ee 0x13d445f814f0caa 0x10fc0278af4930b 0x23b24c8c4a91792)) (q (w 0x48442081d514ba 0x2bd45c048ed904a 0x26144c887df11da 0x1d6c357887102be) (w 0x1ed43de86e512fa 0x22b40a786550f7e 0x22cc27b88030986 0x53e27a88bf09e6)))) (q (q (q (w 0x22fc07389871815 0x53c412853b09ea 0x10f4324840a8d5f 0x1ab40348165009e) (w 0x3a407689cb0e8a 0x1b943ad899b0d5e 0x22b432a87bf0f7a 0x22cc27b88031172)) (q (w 0x116427a88bf09e6 0x2ff4401440b829e 0x1abe27a88bf09ee 0x1d1627a87b7117d) (w 0x266c3dbc5131395 0x195441d87bd0236 0x22fc45c88ad1082 0x13cc45986af09ea))) (q (q (w 0x21c620584f71006 0x144c476c7451395 0x22cc35788b9115a 0x102c27b880309e6) (w 0x22e445688ec930b 0x22da476c4f31166 0x2e5a4c3c4171af2 0x261c21787c3040e)) (q (w 0x4744f688ab08ee 0x195441d87b50232 0x261406988ed0dfe 0x2244357806910e2) (w 0x200c261885f1f56 0x22fc27988b309ee 0x25ea103c40b09ea 0xf5c45f43d587aa))))) (q (q (q (q (w 0x66445f43d789ea 0x3bbc3d8419989ea 0x72425d817d117a 0x6640ea8a5f018e) (w 0xf5c21a805b00ae 0x22cc27b885f09da 0x209404d844909e6 0x22f202dc14f040e)) (q (w 0x3321ebc8b712de 0xf041eb84bb02c6 0x2ac0e481cf02fa 0x75404d885f02aa) (w 0x19543da897d1592 0x209429d84f5117e 0xf5402d814f040e 0x22fc27b88030332))) (q (q (w 0x30745e4405b89ea 0x155c3de85150eb6 0x12a435780e70caa 0x200c02d87df00ea) (w 0x22fc27988b309ee 0x110445f405b89ea 0x2694455414f89ea 0x22fc32a87b512fa)) (q (w 0xe9c6ec877c82c7 0x3d8c2bc41998ec2 0x25ec2d985430b02 0x224432388c10bba) (w 0x1b140cc83f5187a 0x151c3df87430ec2 0x129c0b188bd0a92 0x19543da897d1812)))) (q (q (q (w 0x126c2e683d10782 0x53c420874908b2 0x13cc459805b09d6 0x22b445c84f5117e) (w 0x32746fb847282c7 0x23040ea809b0bba 0x217c3688517104a 0x32c43ef81630a2a)) (q (w 0x53c42087490e8a 0x129c45e849900b6 0x22cc2a984f31166 0x1d142aa874509e6) (w 0x302a02dc4f31166 0x192445f414f8826 0x6661e68d4282c7 0x343a103c2d30c11))) (q (q (w 0x2f1a1eac5690b52 0x206a1ebccc91616 0x2cba205c8a906e2 0xa747df44eb81e2) (w 0x1bfe13786af870a 0xd7c2d789bb1571 0x20aa3a2c211048a 0x22c43a4c80b01de)) (q (w 0x20042ff88168f63 0x21c649988188bff 0x13f427988ed9016 0x120c2f6497b89fe) (w 0xbdc5b68b6b0892 0x13d466f86411942 0x11ca2f6c36d0b6e 0x1ab204bc40f012e)))))) (q (q (q (q (q (w 0x28324c2c11b0242 0xd3c35b44cd899a 0xd724c3c30d0666 0x92c3ec899185a6) (w 0x26ee0a88af08fb3 0x167c2ce835d091a 0x131c322838f0026 0x261a506c569061a)) (q (w 0xe441c58a0d0202 0xc342b484c70c8a 0x28360808336930f 0xa4410b857b0552) (w 0x6418685690496 0x176c1034ac9930e 0xd64148832d0af6 0xc3406d87d906ba))) (q (q (w 0x167c24689870032 0x2bd62b48ac90b3a 0x85c2bd82a9066d 0xa444dd87d89617) (w 0x16742468af51616 0x644c38ac90b3e 0x261e18685690026 0x7bc1468a1f110d)) (q (w 0x2b26323890a9377 0x215a57ac87b0ef1 0x26ec4474b0b8eca 0x150c5b480169377) (w 0xd741c78645098a 0xc342cc8af100be 0x15a46208cdb0522 0x2bd22ccc6011472)))) (q (q (q (w 0xff257ac24f0436 0x2bd2597c57d14f2 0x2cbc2eb861d1522 0x261c2cc859f049e) (w 0x305c2bc8a390ad2 0x16642cf824f165e 0x166651c89870ad2 0x93c1ff821b165d)) (q (w 0x261c2b4859d0b36 0x9a43bf4af59472 0x2cbc5b5c21b16d3 0x17c3ec8b1a96f7) (w 0x15a45bd824f0b3e 0x2bd451c8987061a 0x19522cccaf50b32 0x1e454888f7163e))) (q (q (w 0x166c3d9861d044a 0xffc27b85791682 0x84c10d8c170ed2 0x261c5978b7b03ee) (w 0x30a23ecc5690b32 0x4143b44af580f2 0x2a443ff888b15ea 0x188420b840509ee)) (q (w 0x3842be859d0c3a 0x7c4146888714d2 0x261c3ec800f03de 0x362a070c5690b32) (w 0x15a42cc80e1085e 0x416146888681c3 0x19920f7c647127d 0x1666226838f0bc2))))) (q (q (q (q (w 0x86c00884111505 0x17fe2ff87d28823 0x63a310cd6b0afd 0x27745cd418f85da) (w 0x5923ffc0790fb3 0x3b8476d488795b2 0x261e1868df906c2 0x188619483b70c41)) (q (w 0x20644538b2510a9 0x29a62d485a71212 0x22644058af51211 0x20641bb88549507) (w 0x17c0a683fe86ef 0x86c10b8e6f06ba 0x19c0f74b1f861a 0x3842d285a7127a))) (q (q (w 0x7be07085a5120e 0x20644538a9310a9 0x17361e083e10b9a 0xddc32a89570f69) (w 0x4144c384170b4e 0xd7408c83550b4a 0x255e18680e10b2a 0x6240e681dd0a05)) (q (w 0x5341ff84130c42 0x123c16b808f12ae 0x17c578844908a2 0xd541ae832909de) (w 0xc342b482890b9a 0x164420b85a90b4e 0x16940828595130e 0x5344ab408f81c2)))) (q (q (q (w 0x2bc42248af907fe 0xd74195832900be 0x261c2d3830d06aa 0x4140478a2d0b2a) (w 0x10f20c4c0e10b4a 0x229c03c83ed1ada 0x208a195ce111032 0xbb445388a914ae)) (q (w 0xaa42bf84050656 0xf041c28291042e 0x23c5608a2d0312 0x16a42d38569072e) (w 0x4142ca8987082e 0x23e0f780e10b4a 0x19c0c4c6471151 0x169c17688a70657))) (q (q (w 0xfb60f780e10b52 0x2622277c0a5058d 0x272432a87b512b6 0xc3432a87bf0e86) (w 0xfb61f680e10b2a 0x261c0fb8b1f14d1 0x3842d281050b2a 0x3a5414581668b23)) (q (w 0xcdc1bb80e7022a 0x229c03c85911562 0xc3404783ed1032 0x16544c385a90b4e) (w 0x7bc07085a5020a 0x82414c8774811f 0xe4c3a6874b0df6 0x1d6c7098c0f0056))))))) (q (q (q (q (q (q (w 0x1efc3de87430e1a 0x242454182ed0caa 0x23c44c880b1206 0x16a42d3831b0ada) (w 0x4142ca8987082e 0x23e0f780e10b4a 0x6e4285846f0021 0x2c7c0c341ef829e)) (q (w 0x166426f857f0a76 0xd745618511081a 0xffc0a88d991632 0x130c643864503de) (w 0x1654047842f0852 0x1694082830d0ad2 0x14e4332408f81c2 0x1444261840d09be))) (q (q (w 0x178c29e87fc83df 0x1cd433281870772 0x7bc00d84910a92 0x2c64278851109e6) (w 0x169c2d281511b32 0x130c322808f01c2 0x1dfa0c3c569061a 0x11bc6b541ef94a6)) (q (w 0x86c0dc83370ce2 0x1244103428b829e 0x93c27885a306ba 0x454145437782b2) (w 0x7bc08081868517 0x130c32283770516 0x3842d2830d0ad2 0xed419b4187811e)))) (q (q (q (w 0x92c4c841ef842e 0x41418682910e6a 0xa2e04780e10b4a 0x144414581ef0cc9) (w 0x4041868d991632 0x221a1bbc5690866 0x2ba468e43ed8dca 0x229c49e88551736)) (q (w 0xfb43df86551212 0x1446499880a8a17 0x1cd2285c50b11d9 0x16461c58291169e) (w 0x41418689bf159a 0x40404780e10b4a 0x38422cac5690866 0x205c3fd82ed07a6))) (q (q (w 0xc722ccc8191002 0x140c0f18e2b0932 0x1a6c28684df080a 0x131c1df8665192a) (w 0x1ef43ad838b0202 0x197c7dd801a8b9b 0x159e53685668c43 0xa44006830d0b9a)) (q (w 0x1ed44be81050716 0x229c03c8b528b9b 0x38ac24c85cd0caa 0x137c202850303c6) (w 0x199464a869b0a1a 0x181c2cc8621077e 0x168c26381050522 0x404285808f069e))))) (q (q (q (q (w 0xddc08c813d029a 0x16942d385a9030e 0x15a4219838b01c2 0x32a0f1c5950652) (w 0x9fc14e82a71752 0x2ec006808b03c6 0x15a42ca834f0b46 0x5342858013011e)) (q (w 0x61c1bb8119027a 0x3842d285a70b52 0x14c42af84ee8177 0x137c28185610a5a) (w 0x2ec19b8575042e 0x169c2d2830d0a16 0x53408c84c7030e 0x16a41bb813d0116))) (q (q (w 0x40400680e10026 0xb1c44385fe8177 0x1b94386875b0f56 0x1efc3de87bb014a) (w 0x158429685310abe 0x29a426f85030caa 0xcdc0fb8575042e 0x169418680bb072e)) (q (w 0x46426381870b4e 0xddc09e808b029a 0x3407080130b52 0x1144304400d8202) (w 0x93c2d180bb8cca 0xaa419081b907fa 0xa0c10b83370766 0x414186856904fe)))) (q (q (q (w 0x3404780e10b4a 0x59403c856683c7 0x1ed42cc86e512fa 0x19540a983970f7e) (w 0x2be42ba83fd066e 0x325408c844d09be 0x16a414582910cca 0xc34322800d020a)) (q (w 0x3842d385a50ad2 0x1efc1f6897a853b 0x15842988655196a 0x15d408c84df0a06) (w 0xcdc1ae8449092a 0xe3c18286091752 0x168c14e82890716 0x3842d285a90b4e))) (q (q (w 0xc343228187011e 0x2dac19b429d8ad2 0x164c12787350716 0x3842d281e3053a) (w 0xc34322800d011e 0x137a14ec3610ad2 0x181c2a18c430a72 0x7bc03387350522)) (q (w 0x41414e865f0cc2 0x61c04780e10b4a 0xa762b4830d0c8a 0xa447dd860710cd) (w 0x19840f78afd0e6a 0x41418685690cbe 0x24241b0808f0b4a 0xb1e07085a7030e)))))) (q (q (q (q (q (w 0x113442a8af90f71 0x1cd42c986651ece 0x20640c38909011e 0x229c2d2893d05da) (w 0xc1607085a70b52 0x29a447b824f0f71 0xe2c19b81f70436 0xa7416381e3060a)) (q (w 0x61c07085a706c2 0x15a41868645001a 0x2b342c8833283c7 0xc342b4864503c6) (w 0x23c07085a5020a 0x6f40eb8e2a83c7 0x62c29a850a837b 0x14ec2328503037a))) (q (q (w 0xefc34d8d6b100e 0x2a9a0c5c3970232 0x15fc0c584111f76 0x13142a181050652) (w 0x6f629c86848317 0x191c48587651035 0x214c1e287fa853b 0x1efc386829d107e)) (q (w 0x5c53481bd0caa 0x86c2b9840102a6 0xd840c5833703ee 0xa2c1488b4f0c0e) (w 0x169c18685690e6a 0x3842d281050b52 0x18ec0068187011e 0x215a0c5c1e3098a)))) (q (q (q (w 0x6f642480670c8e 0x4c438b8bc51dfd 0xbb445088991046 0x3474452413187ea) (w 0xa5409882c7920e 0x1d0c6bd83f5079e 0x1ed44ad87bf0dca 0x23ac40041318caa)) (q (w 0x19543df87430262 0xcdc1cb83ad14b2 0x2262098c37d03ee 0xb1c1e282958656) (w 0x19543df86e50e1a 0x16a418681310a22 0x62c0c380e10b4a 0x2602098c187037a))) (q (q (w 0x4940fb8337072e 0x20644538a6910aa 0x169418681311212 0x61c07085a90b4e) (w 0x28d436f87008263 0xeb441b8ac70e7a 0x160c2b68b39066e 0xbb447a830d0636)) (q (w 0x169c49e85a9114e 0x3eea163c0e10b4a 0x2064163894115fa 0x3842d385691212) (w 0x62c0068187011e 0x24fc38088a8858f 0x160c2b68a590c8e 0x1efc38686e50636))))) (q (q (q (q (w 0x241a182c0670caa 0x205a190c89914e2 0xc84182880114e2 0xf4032835d044a) (w 0x61c2d4821b08e2 0x6e432a87bf0e1a 0x3418684a30802 0x15a42d2810503c6)) (q (w 0x1792182c0e1081a 0x18242d14321842e 0x23c07085a5049e 0xc840c582890892) (w 0x205a1bbc569081a 0x1eac0b28801038a 0x1efc3dd85ef0dca 0x4641a786550b46))) (q (q (w 0x39bc01e830500ca 0x4c42e78471058e 0x37e410d81b9169a 0xc340f183770802) (w 0x3842d281050b52 0x1034190800d011e 0xa24304403d8ad2 0x20ec14e87fa8263)) (q (w 0x24245958818838b 0x2d3c1968fbb038a 0xa2c148811902a6 0x112c12785a30262) (w 0xf40738115021a 0x169408285a7061a 0x340c3808f01c2 0x15a420683210892)))) (q (q (q (w 0x24f41768710807b 0x16a41e082a3114e 0x93c2d185ef0b4a 0x3842d3808f0ad2) (w 0x215417681ac838b 0x6f20f1c8a7127a 0x17bc0f182a307a6 0x15a42d185a90b4a)) (q (w 0x3842d38187011e 0xc3412781c50946 0x178c1d7818a811f 0x86c0dc8af9066e) (w 0x23c5b481151bf2 0x16941868569007a 0x3600680e10b4e 0x2da201ec1591689))) (q (q (w 0x286a047c0fd021e 0x7dc5a440e193ba 0x62e2a18578830f 0xdea0dec64f1215) (w 0x7161ae835b061a 0x31b20f1c31313a1 0xbac563428b8202 0x1124226854a853b)) (q (w 0x2e6446f86ac8547 0x5060a08750858f 0x8e61a182390689 0xc16292852d10cd) (w 0x3c0a0e6c17d0399 0x2a5c082428d851a 0xcb62d489f28643 0x40a145c10d0515))))))))) (q (q (q (q (q (q (q (q (w 0x7747db410383be 0xdde08a8820869f 0x230a191c5a50645 0x4445c6428d851a) (w 0xefe2e28a8a86fb 0x118a1e2c1d5153d 0x10645bc43cf88d6 0x10461758f1087db)) (q (w 0x1a1a039c2eb00e5 0x11743be445196e2 0x118e1ec884c88bb 0xb9a238c1271359) (w 0xd7c75e42e7874e 0x445b444ef96da 0x14363d282c08a17 0xd0a288c27f1695))) (q (q (w 0x10b4191452586fe 0xc8e2b48b6f002e 0x351229ac6971a01 0x232a2afc3cd1bc2) (w 0x144c38945618c9a 0x104c6e5857c8acf 0x39641484591842a 0x16567b689e10b27)) (q (w 0x164e32083130b25 0x16561ab83130b29 0x10f22ccc0671151 0x290a1c9c43f0726) (w 0xe5c6a045cd85e2 0x2b9c39583468bcb 0x18863a383928bff 0x23ea338c3631cb5)))) (q (q (q (w 0x242a37dc8c10436 0x5c408c814509ca 0xe5c3c687f703b2 0x1d0c45486fb0672) (w 0xc6c3da895b0f7e 0xe5c3c641098212 0x4240408b310fee 0x4263df87431152)) (q (w 0x25420a2c24509a5 0x134e36d86e50f22 0x311a272caf11919 0x179c48c46fb85d6) (w 0x1c0649f894109fe 0xdac38088db11f5 0xa42380c5011282 0x26fc56683890a22))) (q (q (w 0x1cae26383110d6e 0xbac3c681970aad 0x1fdc6ee87430d9a 0x1de432a807b0f7e) (w 0x20e4380872b1152 0x15520cbc065111e 0x19543de899b1bba 0x1b361e98d7a8aaf)) (q (w 0x1adc1cb817b10ae 0x1ec3bc84c7137a 0x195203dc1970aae 0x13fc48c41979e72) (w 0x5746b08e208aaf 0x5c2395c5011282 0x74c55a873580f6 0x65c32a88570212))))) (q (q (q (q (w 0x1cac27b890b021a 0x1d1e28089410aae 0x155c08681390e69 0x74c39585011282) (w 0x2d940ec8ddc8273 0x42455a807b02e2 0x1c040cb865510ae 0x1cac27b890b021a)) (q (w 0x1ee28089410aae 0x220c42b88890271 0x1d1c27b890b12b6 0x14044a08d5d00f6) (w 0x3ca46f1885680f7 0xc341818397111e 0x1ee395807b11ae 0x502084c7431a85))) (q (q (w 0x14f4617413983b2 0x155e03c8a9a832f 0x1c060b08f1702cd 0x22d4326807102c5) (w 0x1cae1ce8d4082c7 0x1cd64cd87f1093d 0xfcc19f87410462 0x1d02118c12b05c2)) (q (w 0x3da219fc12b0e6a 0x3e9c22d47358256 0x384c11281f7161e 0x1e45028a3504be) (w 0x1d2e17f8ef48e8f 0x6623a8c3d31755 0x1e420ccc7d10e86 0x7fc60a41098212)))) (q (q (q (w 0x22e446f81671482 0x1e427e88b3115a 0x29ac28e876083ff 0x1df639e87890f8e) (w 0x1dfe75f89e31d71 0x1ce43a0899b12a1 0x7ee0fd87a68f73 0xef61d485210779)) (q (w 0x1ea20ccc1991349 0x33e42f78d6f0e8e 0x298a3d3c2ed094e 0x102627e88b30812) (w 0x304c013823b04b1 0x1c0c43287010efe 0x3b6476a40278002 0xc28980271122))) (q (q (w 0x126c2238761157e 0x284c4cd8dbd0aaa 0x14743a186e50e1a 0x1f443e587cf0a2e) (w 0x337c2f786891932 0x22ac20488bd0b56 0x22e442f88b110ca 0x22cc4018071115a)) (q (w 0xe27a858309fa 0x1404001856902c5 0x59c0148f988007 0x1e436d875503fe) (w 0x2894250849b198a 0x22cc401889100f2 0x1db4412416389fa 0x2eac12185210f86)))))) (q (q (q (q (q (w 0x39741e083590826 0x3a0c53085950b26 0x1c427e88b310be 0xc0451e407186ce) (w 0x1f0c25482150fbe 0x4640a9814d1512 0x16c427e88b300e2 0x3644420407186ce)) (q (w 0x22ac45e816300e2 0x200c473862b0812 0xd2c00188b70a02 0x26455940038b86) (w 0x58e1048d6280e3 0xc45f805b02e9 0xac415b858c8007 0x5d6773868480b7))) (q (q (w 0x1c4a0ffc1271da5 0x2eb4289815f0a4a 0x8ee2478c908413 0x29212cc6630729) (w 0x1a5c4f7434b88ce 0x9561e98254872b 0xa204c6491211 0x40420144678ca2)) (q (w 0x16360808c228a4b 0x19543de899b1395 0x15a42d28cda8b2b 0x1b945c98a408b87) (w 0x19547d587bf01da 0x2ef419c45958b2a 0x1f9406747019676 0x14a451344b38966)))) (q (q (q (w 0x1dfe280880e8e07 0x11ca3e1ca6514d5 0x36123e3c4bb0bba 0x2da23efc30d06c2) (w 0x22623f2c11101fe 0xf6c3ab47f189ea 0x33fc3eb48038246 0x152423b480784a6)) (q (w 0x5640a88b689043 0x154029835a904b 0x92405682d69083 0x213603d881a815b) (w 0x23f242fc0671201 0x19c47f488380ce 0x222653e8002910f 0x17aa448c64f0005))) (q (q (w 0x15a422d857b081a 0x2632455c21d0b4e 0x234c2538cdf0bde 0x22b62b485a70aba) (w 0x22b4458c4fd1191 0x1860308634915b 0x18742bd82131121 0x153c45688d70d3e)) (q (w 0x169c2b488b119be 0x222645688889167 0x235c45989e71121 0x3262459c5a7115a) (w 0x15a44588cdf0bde 0x33ac5c348b58b4e 0x15a466f85ef094e 0x9c22348b78b4e))))) (q (q (q (q (w 0x59c24d80090ec2 0x1804272803f0aaa 0x266c6de88b711a6 0x1c345098a050f56) (w 0x1f343e787430dca 0x1e434487d10f96 0x140427a8805118e 0x22d429085170a3a)) (q (w 0x235c46788970b06 0x22c466f85ef115a 0x22cc44985a70ad2 0x1c62013c8890636) (w 0x14340fc81931d7e 0x134c4e9897d0e82 0x59c36e86db0dc6 0x398c468419380f2))) (q (q (w 0x25f428641f99d7e 0x1ad40fc87390f72 0x64c07880eb0d62 0x23e427a890b013e) (w 0x18342f785831272 0xc2d3856919be 0x5120c9c8a9001a 0x206c0c983670b26)) (q (w 0x169c62089bb0a02 0x3444841938ad2 0x1336266801a8a1b 0x22620c9c50d0325) (w 0x105c26a45938f4e 0x24fc006800319e6 0x206a26ac8a90326 0x3b6474748898a02)))) (q (q (q (w 0x22ce2868888915b 0x9fc2b480bb0865 0x2ee00688ab0506 0x2ec5b4864f09a9) (w 0x3400188ad1166 0x64c2d3856919be 0x2bc452d40bb89ea 0x169c2b4844909ea)) (q (w 0x28ac05d800b0326 0x2ec0c985a70ad2 0x364c3ed88ac8177 0x169c2b48367048a) (w 0x1c40589070b26 0x140427a800d0176 0x9c05d855d004e 0x23f4003869e8177))) (q (q (w 0x10ce27e89188327 0x135601380bb0a1a 0x1c286c4fd11f9 0x3427a84d50a02) (w 0x10ca013c0270176 0x13b445640bb8c9e 0xd541ad86411332 0x13562d7824506ce)) (q (w 0x64c0038879120d 0xa6c50541938d3e 0x64c651833109b2 0x13f416c81050d3e) (w 0x190427a81050d5e 0x112458d89990c72 0xf042f782d3040e 0x9c6c4836709aa))))))) (q (q (q (q (q (q (w 0xe1475d41938b5e 0x36c58682910446 0x9dc0298c73029a 0x4140c98db304e2) (w 0x26643208d83048a 0x9c26a82d31636 0x1aa20c9c3670b5e 0x9dc63988e3006a)) (q (w 0x50c0b4816b028e 0x360c0c989e91316 0x2ea424a89990c82 0x41416982071636) (w 0x13542d7824506ce 0xd406488e28327 0x5a40b58edb04ee 0x4144f4898b0286))) (q (q (w 0x1ec4575416b848a 0x13f434f80071016 0xb6426a83c10537 0x30c06f85af1b12) (w 0x363c11189a7018a 0x56c4718b0d01b6 0x41435781191622 0x69414d40c389aa)) (q (w 0x3b6c017802d159a 0x7040dd8da51cde 0xb6435780c3029a 0x4641e08d89020a) (w 0x2bc4241848f02d6 0xd9c26a805f09da 0x13f434f402d8b5e 0x30e1b38cb51dfa)))) (q (q (q (w 0x15940f28efd0d3d 0x53458682230186 0x36cc138808907fe 0xd9c082816b005a) (w 0x112426a8d89048a 0x13b4578848f0906 0x1e7c4b5805f0b5e 0xd9c122819313b6)) (q (w 0x13a2016c5af004e 0x2a04134408994de 0x9c2b040c39e86 0x37e01688d7018b) (w 0x90436985251945 0x166c2d0864102d7 0x1f842f782d913e2 0x64e66386130c36))) (q (q (w 0x5aa0d2c60f0d11 0x166c2d08641048e 0x64c0d286190bde 0x1e2c3d5878512fa) (w 0x13a20b5c4a70aaa 0x101c28c84470b8e 0x105c5bb8439132e 0x256c2408a0502d6)) (q (w 0x209c2aa87850f12 0x1c1b689e70ce6 0x233c44b85af020a 0x234c25380271196) (w 0x231a0b5c02d100a 0x14040b5819389ea 0x13f401688c901be 0xbbc4ec84fa805b))))) (q (q (q (q (w 0x5ae6de82c681bf 0x235c27a806b118d 0x6960168027018a 0x31720ddc3a70e31) (w 0x2d140a98b0d1626 0x706186836310ba 0x23fa134c64d105d 0x7c48a429b8ca2)) (q (w 0x324a177cdd5114a 0x119c49082ef00d6 0x13f401680271242 0xfec3c5855485df) (w 0x193c49284a700f2 0xffe003829a87f7 0xbbc1fdc00307f6 0x9c0d2836306d2))) (q (q (w 0x193c003881a880f 0xda4203880b0903 0x3e440d283630006 0xd8c001802d004e) (w 0xd8c2334407834a 0x101e27a840689db 0x3742292c64d1151 0x7c001456189c2)) (q (w 0x183e00f84668b27 0xfea30dc1250ec5 0xc6c27a82ef02ba 0x19443bf43fb804e) (w 0x9c7c8802707f6 0x1ac29243fb805a 0x4da339c899113a 0xc342538f371556)))) (q (q (q (w 0x174456285548d53 0x1aa4407884d094e 0x1746339850100d6 0x1744329801f19f9) (w 0x13d41fd80030ce6 0x6940168027080e 0x193448641a585de 0xbbc035891885df)) (q (w 0x9c01684f511fa 0x3dfa016c1a509fa 0x36c76d41a5804e 0x188c35789db1b1e) (w 0x36e73c891f061a 0x18521fdc07918c9 0xd8c5488d870c9a 0x232448681a50006))) (q (q (w 0xb42d5860d004e 0x180c2f641a589fa 0x14041b68006880f 0x16ac697802700d6) (w 0x31606288d7005a 0x64a2e8c0751901 0x9c1ff40c5818a 0xda42d58a910006)) (q (w 0x64e062802d19ba 0x64c01384671249 0xb427a85ab1522 0x2a44001864f018a) (w 0x64e01685ab018a 0x396c6698c9f1621 0xda618681131942 0x1d1401e84030289)))))) (q (q (q (q (q (w 0x210c01685ab061a 0xf60628367048a 0x202c44c801f1121 0x5160d2802709ea) (w 0x40401984ef14e5 0x36c13b805318e6 0x247c73c803d10de 0x16ac001830d0e8a)) (q (w 0xb40c98693034a 0xce062824506ce 0x54c26a89a918e5 0x21bc76a8849029a) (w 0x9141b3802d0b56 0xcc45184f5018a 0xcc28081448067 0xf627a890a8067))) (q (q (w 0xb40c986930066 0x1fdc5768b468067 0x3b5436d87851962 0x28e41b382451ab2) (w 0x16ac01984e11112 0xb40c98693018a 0xf7c72d40db834a 0x9c1b481c10b1a)) (q (w 0x22a403c85011472 0xcc270888901b6 0x64c34980c50b56 0x9c4928467005a) (w 0x13b401681930d26 0x1a4c0628027124a 0x193c06dc02d0326 0x32841058406828b)))) (q (q (q (w 0x69401383691b2a 0xc3451c81930d26 0xb42d580c506c6 0x330408c8adc805b) (w 0x9a42908bab0782 0x5140018501005a 0x9c01984e101b6 0x2832013c0c5034a)) (q (w 0x18742bd402d8622 0x3161d487fe8067 0x127c38c83c90461 0xf0c06dc33b112e) (w 0x1d0439a833f1336 0x1caa0a2c33b112e 0x8241f741938786 0x51419d88970462))) (q (q (w 0x1e4439986e502ca 0x516095819301b6 0x5141e480051c9d 0x1b940b280231276) (w 0x225c06d87910e66 0x1609581930676 0x51629083a90f85 0x15ba0d2c2130e01)) (q (w 0x203401381c1894e 0x1934426420989fa 0x16bc10488171a5e 0x187433c8d6a8413) (w 0x84c0d2840d0af6 0x203c2b48cf90faa 0x203475185af0412 0x1204001420989fa))))) (q (q (q (q (w 0x82627a880b0412 0x102a118c0071ba1 0xc1b882310c9e 0x822118c25706da) (w 0x1d3a104c2310a02 0x25f46a242318d4e 0x198418b8d0484d3 0xa440b7859c862f)) (q (w 0x13f4406416f81f2 0x169c035433f8a02 0x28641128ef086d3 0xf344d287cb1426) (w 0x9c405864d101e 0x129c14743718a02 0xdc62b08370851f 0x3d3c1e1cb75102d))) (q (q (w 0xdc440d8801079a 0x33e42f785a70ad2 0xcec67d8373067e 0x3c1a1e4c209004e) (w 0x285c1e4865f0cc2 0xdcc43e833f19f2 0x824013833b19f6 0x15a42d383711036)) (q (w 0x33a419484688793 0xdcc1e485e1148a 0x824013833b19f6 0x169c2b483711036) (w 0x3414192868486e7 0xf2632f8527098a 0x17bc1b986930785 0x2004407881b19f2)))) (q (q (q (w 0xf341b88209067e 0x20aa19fc501004e 0x1ac67e43738a7a 0x82432985011036) (w 0x82619f856d06e2 0x157a19fc12b13bd 0x4422b43718752 0xf7e17784328787)) (q (w 0x29521ffce651151 0x14454440b9d52 0x164508899114a 0xc8e30085430645) (w 0x3a1a1b8c3711055 0x115e44e88ff00f2 0x3212233c2ed158d 0xea4415446985da))) (q (q (w 0x127e00b850a8903 0x227226ac34d11f9 0x127a00fc90d003e 0x1e9c483449f8036) (w 0x59226ac20909aa 0x3c2c68144ed8246 0x1f2c3998a13068e 0x4ac1e68d450fa2)) (q (w 0x9a1a3c0270412 0x16ac74344ef879a 0x23f444d84ef00f2 0x13f4013820909ea) (w 0x17bc1a382ee89df 0x13d447e84ef05df 0xd1e27e891509fa 0x84c76783871ae9)))))))) (q (q (q (q (q (q (w 0x15a42e181a50faa 0x13f433383de834b 0x21cc2d5836d034a 0x24541a3800309fa) (w 0x36b46a841a589fa 0x1a4c1b6806b0bae 0x24540d284331b0e 0x13f427a88fd0006)) (q (w 0x1d1c39e8a42834b 0xdb444d806b05da 0x13f427a88fd0006 0xd1e0d280270412) (w 0x29ec0fb83970e01 0xda403c82ed1692 0x23f4095889b00d6 0xd1c0d2802709ea))) (q (q (w 0xda610484fd0006 0x2cec5b482471d31 0x328c51681150202 0x39c65143879a26) (w 0xf7e16c82f515d6 0x27c45b485e5137d 0x1fa41c3821107be 0xda42d783cd1d8e)) (q (w 0x4ac4398003068e 0x82427e84f511fa 0xd1e0d2860d004e 0xc2d7869f13cd) (w 0xd1c0d2860d09fa 0x1e43ec81a486d3 0x23f409583691136 0x13f4104802709ea)))) (q (q (q (w 0xe5c0c38338870f 0x3144168113070e 0xda444d807905da 0x13d447e812b0006) (w 0x694013820909fa 0x9a0c3c3470866 0xbb4104807916b6 0x894177859c86d3)) (q (w 0xcdc3208ae315ce 0x196c1cb836903ee 0x20b408982ed00f2 0x61c1b6889b018a) (w 0x13d447e812b034a 0xd1c21980270412 0x1e43ec800309fa 0x6940c3836d1136))) (q (q (w 0x13f427a88fd0256 0x61e0018209004e 0x384a06fc4ab01bd 0x1fca0d2c2e503fa) (w 0x2dc10441fd8952 0x82205bc95b004e 0x1dba172c02710ca 0xcec44b80db0efa)) (q (w 0x1e4437187410dbe 0x1b843d5812d0dca 0xe9c1748b0081b7 0x36c0b08a41000a) (w 0x70c1f684e1094e 0x29fa002c12b0326 0x2ee206dc1a5146e 0x9620d2cd070cb2))))) (q (q (q (q (w 0xa44262830f0722 0x2ffc30183231582 0xd342b485c319f2 0x9c19d84f510de) (w 0x16ac0c380030412 0x69400141c385ca 0xc27a84d484b3 0xba63f881870a9e)) (q (w 0x101a0e1c2e50386 0xdb46d8827f050e 0xb960c381c30006 0xb94177c1131d79) (w 0xb960e1800306da 0x15a4109803319f1 0x16bc00189e7030e 0xb960e182e50067))) (q (q (w 0x2da2191c3b70d3d 0x381434f842f1dfa 0x181c6d9859f04ee 0x44c75e82410592) (w 0xc8e19183328593 0x153c16486410226 0x16bc00189e706da 0xb260c382e50386)) (q (w 0xc8c1a3c1130005 0xb24191ccdf0c82 0x279c1b681870a9e 0xb940e185af0006) (w 0x7d456685ec8387 0x61c66f83470c82 0xc1b68db10b5e 0x180c17741f58066)))) (q (q (q (w 0x7d6001836d03ea 0x7d419182d305dd 0xc2d7836d13ce 0x7d60e181870a9e) (w 0x115c74380790a49 0x33e427a81a5069a 0x70c1e081870006 0xb26013820903ea)) (q (w 0x61c27a82850699 0x17bc013820903ea 0x4ac17442858006 0x7240ea8ad912ca) (w 0x1254248805d044a 0x81c58d8e99071a 0xa142b483e507c6 0x70c1e082c905a6))) (q (q (w 0x9c19d820903ea 0x229400288a880bb 0x13d40d2834d1a36 0xc2c1805d0b4e) (w 0x7d40e183c1030e 0x2dba002c0270412 0x5c1e1405d92d2 0x59a103c4cd0393)) (q (w 0x2fac07381d515b2 0x13141038b6f00ba 0xf9410485691a0a 0x7d400280270676) (w 0xe3c1c28003061e 0x7a02ec1c3071a 0x1b9402e801f8c9a 0x18041f18d450fa2)))))) (q (q (q (w 0x8242a780030bde 0x7d400280270676 0x7a002c1870386 0x153c001800519f2) (w 0xf40c381f50412 0xf044a48003034a 0x1610480270386 0xf341048d9d004d)) (q (w 0x8240958a410db6 0x3a4289401f804e 0x2dc36d896d02ca 0x4ac19d8897157e) (w 0x208c45080270412 0x1464660403d800a 0x1a46e9823880bb 0x1b944b6816501d2))) (q (w 0xf475b87910e66 0x7c41183ed00ba 0xcec44b85830256 0x61c1048005004e) (w 0x3f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1474612),(2,136904701091892),(3,1139537711398584407),(4,19949194611137382822494212),(6,127008962437301),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(15,1121523312083263540),(16,15975150599754777567237),(17,153933305790469),(18,14648192030184112226374),(19,16711999542),(22,103366241058963),(25,9187564043226515316788),(27,9335092931777203462169),(32,26296571794562483098976281),(34,1612442605138944007),(35,99143944944950097314693188),(36,1288063580369010695),(38,153934245339143),(45,1612345296145489967),(46,436899197472710678),(48,5192893617573409778599407530746038),(51,16979533911),(53,139103523110999),(54,1261037035473543173),(56,72845455256526777952116878),(57,279245718563242001),(61,138550613057660),(68,436899747228860438),(70,92369178460297),(71,1080963426908545158),(73,47193029724323313617874886896212115460),(75,8707854109071897665669),(79,5838675975),(81,1139532766213562525),(86,71938096854073946101915783),(93,138555175993397),(97,544750442702763470776028938353),(98,4612194947727215501334),(107,247715023613501459),(109,34156139355740741298364441),(111,4169450571960519172113),(112,216189826221916168),(121,1033125766064871907334),(122,463918593126686745),(123,8191345248066774179987),(124,1040433780048076967),(129,8117414155484079988869),(130,1966243),(132,194067963387921),(150,202326246514785),(152,131957436039355),(155,62128917020713),(156,6789117975588439728263),(157,436899747228540953),(159,689133764974657566),(160,55616491376532992417734791),(162,563012082338349085),(164,125359426043957),(167,1031445275376517253),(177,49187358562692026742142920777399328772),(181,983027764680737519795907567641),(182,5030510527697029477226265910714449),(183,4706091024656509155776789665300616),(186,626468995062080377695061254313),(195,136904700592180),(196,138549740380200),(197,8707908163813708087502),(199,508939745993367572),(200,53198639737299335484866695),(201,68723436609558),(203,1139528916379541661),(204,3691323409),(208,136353804386401),(209,876630),(211,623988277361513036796581281932),(214,7382368287),(220,1062975421308903557),(221,15089999660526044921902),(222,138552827101237),(223,5131994374424140835061297017135237),(224,7584096311),(226,74960411403106120388247702),(228,981900731069595794),(230,67102393593621030745907342),(237,1031425481885761669),(240,725163654659670032),(241,860288146155643045),(244,19931783206),(245,548888),(246,138003474841748),(247,9335083925129450070164),(252,1819630178432098345),(253,562974695184465925),(254,1080943082923106385),(255,1261038133911388167),(258,53329065705489),(260,16711999512),(268,4888652519338559649412119413268620),(270,810742502202318980),(271,1026915284316102788),(272,1026919682362613892),(273,1026919682631049348),(280,252565762797351157964002607108),(283,10846928735012546469894),(285,15436669071),(296,819750800968704134),(297,1035923583082487942),(298,3088415),(300,139104932306996),(301,47832782790681),(305,15975119085003753070600),(308,27716862007),(309,47831507476502),(310,463901001410486280),(318,18610530701354691351287750754771795977),(320,138550814466100),(325,99515802632216),(326,77380587638373577205080233),(327,508960090045734943),(328,102266259734690),(330,117659019452456),(333,125358687567925),(334,1441220602986995729),(337,123160269340877),(338,9445818460808271995045),(341,22951944259),(352,1720576275800440910),(355,983009019209995691254937231378),(371,175930249420817),(377,277330607474187983474303238160),(385,846777897163571353),(386,1117016417478754424),(387,126457663250599),(388,1031423831812808851),(389,76473745654667421699965096),(395,9335092958719131476115),(396,837769598330101906),(398,1477224662806372377),(400,139103590449315),(405,92367097618472),(406,127008962322565),(414,34155733432781783349534728),(415,963857185367072791),(419,10537312308),(420,12102055019730140971016),(421,941346890590560388),(422,68916667739741308687400985),(423,8301967182756440096913),(424,10920927384338228887577),(425,950360688592978068),(439,7584145505),(440,7895909093816417304631),(441,1139532216121606172),(443,1044961019980849285),(446,8449347462419258081413),(448,508960090381402120),(456,124258908332187),(457,12102523333613012975620),(458,76473450493253093336817872),(469,23690330174),(472,66526292402201),(478,563003285104361501),(479,33854018585804027250196524),(482,549700692145365843257385468049),(484,76473265994285508910817445),(485,3209981193195327004680),(487,72846340956972236466946222),(490,1139537714687090857),(491,62129319755807),(494,210014103265311),(497,131404458836150),(500,9335178533710866424028),(501,262470492037476332793527386156),(502,53332153065494),(507,80273342496835),(509,184668477859242006),(510,887298196832829572),(511,1134999475543580712),(512,950348591616016516),(513,124804368744580),(516,136353803968598),(517,436899747228737561),(520,184667377609375761),(522,125358017388676),(530,463918594066161671),(531,549710363957796167558068674705),(536,126458200178887),(537,138555176222816),(538,126457663250566),(544,991263),(547,15053020595190753755202),(549,923326993851793540),(551,932334193106534532),(552,633901773380099974109601497269),(553,1657386792527724585),(554,986377388634980484),(557,1121523316177797284),(558,307041169708493862060008423452),(561,170427993694255),(563,1441220607818932253),(564,508939746933022742),(566,83571004678231),(568,56628540022791),(571,8191322758108935544991),(572,196819494248527),(574,13023761630398553096200),(576,963856090553565245),(579,255044967754007784469865758745),(580,7637744768020833730696),(590,42041723999407240355317562715971682449),(591,131956026753228),(593,8523251546600273862791),(598,62128917037073),(599,2271892347914856037619194541916176),(601,4564054720894298257203219592708231),(608,136354475475031),(615,25636487199),(617,18858385487),(626,574474002033391397286920388742),(627,1540287703248216083),(629,14499438108649850052614),(630,1261038134314082312),(637,10920981420936351916049),(644,436899743067701265),(646,136903559741526),(647,37222724788103240020365959704943403144),(648,138551150108828),(649,1787965337627672585),(661,1139540462795194525),(666,1139543212715417788),(671,9335169515514481582200),(673,125908712800453),(680,193522435891277),(683,436899744141484052),(685,8412706209390170570900),(686,9335174030110903541857),(687,7382466615),(691,262463237744553761984097697801),(693,15436906723),(695,6510215223),(710,1135006621899997308),(711,616566985794377865346520776836),(712,8560320695473521459333),(713,8412152194057900466201),(714,299613529620247432313098706969),(715,563003285842878534),(716,756672915240050728),(732,1117024657037123671),(733,1117024664419237975),(736,1441214007326769193),(737,1085494519158710445),(739,15089828501747556081668),(740,196834057052207),(741,27716886631),(742,175929444196369),(744,436893145997934609),(745,1116992223658836031),(755,8121098337),(756,18858434647),(757,1135039063399170220),(761,13577312601638340788271),(767,18740379562070184911118358),(772,131957436039342),(773,131407076245678),(775,8412170214506005602329),(776,508960090045734937),(779,15680241429891399680048),(780,508967237542608944),(781,3579060207450451075097),(783,463918592052854792),(784,812118891499541243854078394372),(786,122414069709916001290829830),(787,1026900988382969977),(788,76473450434700800018342033),(789,56630687752217),(798,10331167588657244872712),(811,1013425378033901716),(818,138555311210682),(822,100066832932904),(824,1121496924677128340),(826,14906410421716353663005),(840,62129319690278),(849,1751936540138848260),(850,436899745416683537),(853,594278926303732231058777817224),(854,1787965337157812228),(855,105016045478050),(856,1823994134176776196),(857,9335178533711067709628),(858,1842008532686258180),(859,7748447747163028619411),(860,828762948898177174),(861,563003285574303773),(862,7342659925882862485639),(863,1445717610041311280),(864,6567757048903082606739),(865,3318029),(866,945818229869015573520586227756),(867,3318031),(868,3350799),(870,8120664095),(871,307041169708493860410606764060),(872,193520556793885),(874,125354527137816),(875,3383351),(876,27649646672),(879,3449113),(881,3514649),(882,3547417),(883,3350811),(885,3416349),(887,3547421),(888,193522435891229),(889,138555109081141),(890,3547423),(893,279245719435616264),(895,472950223541155074972583215240),(896,8560320677882342318244),(897,8080520668986331078804),(899,139102583545977),(900,3481897),(902,3547433),(903,1769972931565568044),(904,7382482992),(905,1783483730447679532),(906,14499618272979467206722),(907,1819512527466643500),(908,1842030525603495980),(909,77380144848943670346965168),(910,125354929758238),(911,18610368442077862137924355328336510980),(913,2213847999418284015624),(914,3449141),(916,3547445),(918,231451358846998),(921,3547447),(923,1035947775090065607),(929,3547457),(932,7895909108658213396501),(933,1085469776657268881),(936,6510313503),(937,3318087),(939,4161200150),(940,3481929),(941,3514697),(943,3318109),(944,14942340130748496445506),(946,5838725145),(947,80273342496875),(948,756685010740740136),(949,1026900988382969956),(950,100615985537171),(952,9445872508950931792053),(954,1819630178902294588),(956,1134987379439861884),(957,76473265944715673285705885),(961,963850593599782998),(963,2892061),(966,175925887311889),(967,819735405523927094),(969,1071983720074371111),(970,3449191),(971,3481959),(972,7932987261437885997188),(976,1035908187637710950),(977,40047537162667575893057693577821429896),(979,75264155698159163523014681),(981,3481969),(982,115465034386599273395052606),(983,9187519006122944765993),(985,684627416702812184),(987,871541827770093105021769105417),(988,21542740047),(992,1008886589873487968),(994,1121499673590669445),(995,76473450412173454421926028),(996,657604719426961424),(1003,53199193144132843315757192),(1007,100617461989529),(1010,131951932645510),(1013,4026982422),(1022,76473708756679523212951740),(1025,3691241497),(1027,4665370207171640728446653743300742),(1028,59546533321462762991394950),(1034,819741999438700567),(1039,7932928714643804070023),(1040,7933045821429597528223),(1042,1080982120351064196),(1044,1010196854899879905402200621122),(1049,1585447395251560456),(1053,66522131382292),(1056,855785096552194183),(1059,711649014467035166),(1062,138550612819992),(1064,657599221734514775),(1068,21475328031),(1070,1121500773102297223),(1071,1139537163924217958),(1072,5838921750),(1074,5838921753),(1075,1117012568181407864),(1076,175929444237329),(1077,9150409303414520447096),(1078,216195324518277142),(1080,136349643104280),(1082,13577312605488041173069),(1083,3557023773),(1085,1116972980930379901),(1086,9335097462319832539309),(1087,1116994424628510761),(1088,8449613206687204286623),(1089,1139533865389334624),(1090,824258248953725061),(1091,1139536064412590180),(1092,138555176222744),(1094,9335137996365679403184),(1099,1491011),(1105,8389042207),(1111,210560637919254),(1112,136901412257846),(1117,25703538775),(1122,23690272855),(1135,1261055727171215367),(1136,680100174420451336),(1140,210563859538007),(1143,8080642276071874658451),(1145,810733705035423879),(1147,1116972980930379896),(1149,16913301625),(1154,1585399022444355638),(1161,732949363068065805943653335046),(1166,175924880678941),(1172,8781695141208057888974),(1179,435607954930828453738943761955108021264390),(1185,175925887426591),(1186,22952075351),(1187,76473782579684608089497653),(1188,47832917008409),(1189,2892057),(1190,18858385500),(1191,855785096552554646),(1193,1085494519158989007),(1194,168797668231353639991157475904853425307652),(1196,391851652166107144),(1197,3383639),(1198,2810185),(1199,3800421130838347137049),(1200,56630687612950),(1201,3383607),(1202,2287643984011888607240),(1203,279253415144636436),(1205,1071984270166614182),(1206,1261055728110739476),(1207,210014305050686),(1208,1265559328744988697),(1209,7895918115861831000198),(1210,47830433710088),(1211,2809918),(1212,34155954870289454520934425),(1214,3383679),(1215,626464157218677831915835392145),(1217,5838921759),(1218,14647012049144898576388),(1223,62129319977040),(1225,495452589698629654),(1226,9335137996365948010692),(1229,3514721),(1230,2892097),(1231,21542740048),(1232,69823804943402543954854023),(1233,84631596599101415626055688),(1234,3129399),(1237,57429843203460139597349006),(1239,55617081744409742328144007),(1240,756688860037414952),(1241,1724940787072729168),(1242,1116976830227611700),(1243,9445872508951536042172),(1244,262470492037476332793191841836),(1245,127008962273404),(1247,103366442524819),(1248,31133566489221897969254408),(1249,1914160141344555088),(1250,1153060607526084765),(1251,77380587498732848208527522),(1253,14611406631727425667101),(1254,53331683164208),(1255,125356540370998),(1257,3416373),(1258,9445872508950931939516),(1259,9445872508949925167261),(1266,393247),(1267,1153058409375244457),(1269,2629753),(1270,3383655),(1274,62129319690288),(1275,3800421121490753363990),(1276,1121498015665127448),(1277,138548666081304),(1278,7382818903),(1279,20804198438),(1280,27649359932),(1281,4026982438),(1282,3449161),(1283,2629929),(1284,51083240913905368058355783),(1287,125354526547992),(1288,7584145495),(1289,3449175),(1290,53332488454192),(1291,1335320),(1292,4161200166),(1293,21475229727),(1294,27716673606),(1295,1139543212379906212),(1296,53331683213320),(1297,436899746759098376),(1298,53331683229704),(1300,2150190453584585897409895756611588),(1302,1139514621721690274),(1303,828762948898160788),(1304,193522435891291),(1305,47834125090884),(1306,3449129),(1309,180326148710470),(1311,1139531116677685405),(1312,153934379556886),(1313,21475287088),(1315,1139534964633067667),(1316,1612468993418453060),(1317,1139514621251829917),(1318,6510215230),(1319,6510215199),(1320,72241841050081336164081814),(1325,8855482117502896029894),(1326,3129535),(1327,62870046294216368882516103),(1328,75262384554053699334561942),(1330,23689936956),(1331,53332488470588),(1333,193521630584924),(1337,76169374120719644240347284),(1338,126457864577158),(1339,56826413324834500674486412),(1340,1044961022799282309),(1341,270242367599198216),(1344,8117414157133750182035),(1346,62870636653085369849487502),(1347,4169401060401426366472),(1348,436896997980028950),(1350,391851652568784904),(1351,27649777761),(1352,1153058409375260853),(1354,1661854653530554376),(1356,1134987379439861813),(1358,3210048749938382413832),(1360,1261030437330010129),(1361,1017933926738911410),(1362,63475837468670134038831197),(1364,1819630178902294581),(1366,8892402629997260054577),(1367,1153060608666992797),(1368,846777897297813668),(1371,4169401048307872243732),(1372,1121496924677243028),(1373,436899746759081992),(1374,1477242806694625348),(1375,14610298737421724516418),(1376,851279847053607069),(1380,138552827387990),(1381,756695457309204614),(1382,828761849185280148),(1383,163279154610184),(1384,4161241136),(1385,1333091880732508167),(1386,1121499673590669476),(1387,9187239737317724815473),(1388,92368640614409),(1389,3579082725447514095624),(1390,1121500773102297238),(1391,9335097462319832473764),(1392,216195324652494868),(1394,1261038134985170951),(1395,1333091880732508185),(1396,2629913),(1397,279249566853939220),(1399,227056735281214),(1401,391842306719981593),(1402,544974042382540825),(1403,188023401275414),(1405,153935184863237),(1407,391842306585731094),(1409,1477242804882251784),(1410,72845455265533977341075592),(1411,8892371100950639263949),(1412,508967236401610800),(1413,1134993975838171161),(1415,1121523316177813670),(1416,963857191877664901),(1418,9150553435095270719608),(1419,732948758531360015135107252228),(1422,33551491928950896100589612),(1424,508966136084504593),(1425,950363987329343654),(1427,71937838568131166416920721),(1428,8523251547150365376687),(1429,1116979577060253721),(1430,196825936879654),(1433,5131994375935777747448446611333268),(1434,9445872513900143747260),(1435,1080981565830127687),(1438,1477242804748099601),(1439,1022418282630906004),(1440,1085494519158849702),(1441,10330568524685056909337),(1444,1771072098453726347272),(1447,1076461478293684399),(1448,828762948898250902),(1449,360325355262885896),(1450,508963386902937617),(1451,1116971880478351369),(1452,1657386792527913008),(1454,3579082725447514112020),(1455,828762948696850495),(1456,7010591510958325948503),(1457,66497856797758229383905413),(1459,193520556802065),(1460,131951194325124),(1465,1540287703248265241),(1466,508967237542461481),(1469,594281345004146879235148103814),(1470,10920936392636995239961),(1471,11990775497364351410180),(1473,846777897163571333),(1474,121509860581509),(1476,6490633536406168386434417777876998),(1477,138553767673942),(1479,8080394567646874599564),(1480,70126146921143557438939268),(1481,14647012062339038109700),(1482,1139540462862303411),(1484,1261030437598470149),(1485,175929444237353),(1486,262474118076966323544475885574),(1489,968373436358566035),(1490,77380587593330983257620649),(1491,212945636025492529259076435972),(1493,6510313534),(1494,1396149973036507155),(1495,3088681),(1496,2629687),(1497,77380587498728999716487330),(1498,108313439338637),(1499,227053312335894),(1500,140754468380829),(1501,60476830769177),(1503,125358687854678),(1504,9150589481488032718968),(1505,53331683049503),(1506,14942159953224739758086),(1507,196820165517382),(1508,1477234008655077393),(1509,8120664112),(1511,21476384830),(1513,1724912744223948822),(1514,3383358),(1515,68916889231285583149793437),(1516,1116978477884440637),(1517,9150553421901131186296),(1518,136354743689336),(1519,25635987503),(1521,74960337607122626161082516),(1522,1333088032240345093),(1524,1117020816129425449),(1526,8120967260),(1527,9298127387684947132540),(1528,999917328870719511),(1530,196819493773319),(1537,168797668150216573936684183442075429158916),(1538,77380587498732848476881044),(1539,3129451),(1541,120960709066900),(1544,14906689644893183549469),(1546,19949194611138482535448580),(1547,108312969494662),(1548,23623114831),(1549,1139543212245655721),(1550,120960708673605),(1554,544961945942654984),(1555,1771072098453726330888),(1558,1062977070777999524),(1561,7932955736241568268447),(1562,72845418376549429549342860),(1563,8892371093253319286929),(1564,855784546460033047),(1565,194065480204296),(1566,1819512527466668073),(1569,981902380337037398),(1570,2629694),(1572,170427993546777),(1573,8296213653172345526844703732006918),(1575,792315781208054499549722492932),(1576,29058646076),(1577,5111763974927156791759565879345288),(1578,507964),(1579,4161232925),(1580,9445872508951535780027),(1581,130307430326404),(1583,8117535719683770228744),(1584,14906410425567597223965),(1585,176481749901320),(1589,77380144848951916751347888),(1591,20804198422),(1592,238048428613670),(1594,8892375605649576943782),(1595,6912663599),(1596,21542740060),(1600,436893145997934600),(1603,896315842521899142),(1604,1026900988382969981),(1605,2302007),(1607,62128917020720),(1613,66498484090639526938181777),(1614,72845455265533977341075596),(1615,8523224525002509770911),(1616,6789217068525882196125),(1617,76471347307691621823561876),(1618,421967749342159459622661945971799740268548),(1619,1612482187558133839),(1620,180333934338116),(1621,131957436039345),(1622,7674638256168252850309),(1623,138555311210687),(1624,23623114769),(1626,515044718053547161499015979150),(1627,125359358943328),(1628,9445872513900143747292),(1630,136354744500320),(1632,53332488675350),(1633,56631359144023),(1634,27716804695),(1636,210014305050655),(1637,4169459609949858037808),(1638,1049447026616762533),(1639,72846230123373860933148820),(1643,120960977502356),(1644,14906410425567597281333),(1648,1085497268072390820),(1649,27716673558),(1650,1153058409979617464),(1651,55616491367525793297211525),(1652,1121526065091354820),(1655,6752265023136403062824),(1656,815243901531111464),(1658,1139547611097505976),(1659,732917934022602877949127720968),(1660,1121527164602982497),(1661,1153058409308528824),(1662,8053768216),(1665,1540278906014588953),(1666,1126026915805282482),(1667,139100570427549),(1668,125354527105048),(1669,175925551824927),(1675,21475328055),(1678,1261055727171264537),(1680,68009715161149554038136982),(1681,8449455562006065258644),(1682,9335137994716412084412),(1683,1080947480365637656),(1684,391851652166107156),(1685,626473226597592412882832957588),(1686,887308094182588581),(1687,1139547611097530552),(1688,1139532215585407016),(1690,1031445275040972933),(1691,1139548160517439645),(1693,53332488413215),(1695,162730472669201),(1696,34088887443478),(1699,210014305050679),(1700,30238650351641),(1701,8523395679382683246727),(1702,9335137996365948010660),(1704,77380587629366377950445736),(1705,153933305790481),(1709,8191322758109539254407),(1712,991287),(1713,10920936384940078211079),(1716,170430141227033),(1717,1135039063399170237),(1718,2695489),(1720,262474118076930293647676858374),(1721,60479649742910),(1723,72845344589573134576918664),(1724,108209708004933900502892550),(1725,8120680508),(1728,12684566590),(1732,1153058409375260841),(1734,8120721449),(1735,846777347407683732),(1738,1121496924677243037),(1741,25636429903),(1747,3383327),(1748,47832447131673),(1751,24093007975),(1752,1139547611097137321),(1756,47830433710100),(1757,9445872508950931742893),(1758,188022327025683),(1760,1819630178432057388),(1763,7010555477762455486575),(1764,1261037034668236817),(1765,124809335308436),(1767,23623114829),(1768,16710811672),(1770,136905304703000),(1771,1139547611097129129),(1772,1819512527667970077),(1773,8412679160296561352741),(1774,1134986279256858705),(1776,25703202876),(1777,491551),(1779,14906410421715883859997),(1780,1153060608667254963),(1781,124809201172684),(1782,824258249356419222),(1783,47830836387860),(1784,103915929854108),(1788,1031424932129742981),(1790,990907379897245829),(1791,222108462866476),(1793,435607954930828453738943761955108021256198),(1795,59848063818106017361830023),(1796,1071984270166999175),(1797,1333121018059104264),(1799,1657386792527724561),(1801,1333091880732491801),(1805,828762947890700311),(1807,1333091880732368901),(1810,59847953106111429574983815),(1812,21475319837),(1818,9335183037310225391812),(1820,1085497268072390852),(1822,1842030525804879918),(1824,1441203012210237461),(1826,279249567927812121),(1828,14610321264217631965228),(1831,1819512527802261548),(1834,1035947774888738918),(1837,828762948898046100),(1839,981897982156013608),(1840,59243416400319521383055493),(1841,1819512527668027438),(1844,9335137994714465509540),(1845,6641530511650326749316),(1846,1031427681043259561),(1847,860288145685758111),(1848,9334863232799689334808),(1850,77380587552798587014054061),(1851,391843406231576584),(1852,1040432131384615062),(1853,3726481016211514793992),(1854,8264965591174996852832),(1857,6789226074075533926550),(1859,589329584920166268654061821960),(1860,77380587593326032837787810),(1864,42041724014258893791073901641265717390),(1866,9150409306713055330424),(1867,75264155684703894810968198),(1868,8855482117502895767718),(1869,596749970605233053198351302801),(1870,2810047),(1871,574468863360720706075104714918),(1874,8892375605650314879142),(1875,9150598490336890331256),(1876,227054990057497),(1877,9150598493085333971064),(1878,76473450434699699634307231),(1879,9335178533710396661980),(1880,9335137994716478775460),(1881,77380587539282836839481501),(1883,193520556679197),(1887,21475221545),(1888,9445872508393927114780),(1889,616564265785070718620582330505),(1890,1441321209106374676),(1891,508940844431228945),(1902,508939744919584785),(1903,6752310067929776644246),(1906,1657454962584330281),(1910,515044718533180521813973803150),(1915,1477234008789229576),(1917,4888635188480499354405059534512278),(1919,1261055726500126740),(1920,53198602834803988945272968),(1922,125355600846888),(1924,1914091971422199856),(1927,6862963503626974257287),(1929,9150296695277598482455),(1930,8191210140077751648279),(1932,77380587593326032367927453),(1934,9445818463007429484711),(1936,77380144848956864553672879),(1937,810742502202318983),(1938,1044961022799651021),(1939,56630687752233),(1942,549700692145365843807275499662),(1944,512560070679870683213390626860),(1945,123159664853113),(1949,508960086958481428),(1950,8523220018653901873302),(1952,262463237855234218180017823750),(1953,8117414157133615865989),(1955,8781695141208057700527),(1957,74959046177398833338679416),(1958,66528037273641),(1960,1950085029682266137),(1961,1080990364607455256),(1962,56628875812905),(1963,9335137994716478873769),(1964,153933305774097),(1966,1130507972356915350),(1967,463918594066292761),(1968,77379554490089513927573649),(1970,5192910944804508034723052925460600),(1971,47831977287705),(1975,75566055071195379099197599),(1978,1153060608063275196),(1979,55314924062969931588952214),(1980,5132046386042113369233623514087583),(1981,136354743648309),(1989,47830433693715),(1990,1819516378978689077),(1993,136905304703072),(1995,1819630178432155692),(1996,12101528030948404568089),(2000,136900472733736),(2005,66523205148692),(2007,1026900988382969909),(2013,1139536614974398628)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695527 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x241c2ae83711215 0x226467c87af0bde 0x824013801f069a 0x13d400281870006) (w 0x13d44328b8a803f 0x82401380331b62 0x7e00f800306da 0xce36d8e4102c1)) (q (w 0x4ac754840b0e72 0x704483403d879a 0x184441a403d807a 0x189201ec03d1056) (w 0xf205bcdd9024e 0x61c002801f09ea 0x154a002c0270412 0xf0478a401f8756))) (q (q (w 0x31241a083451092 0xc6c01b829a807b 0x61e002820902ba 0x2c3c1328f2304a1) (w 0x12343038cfb034b 0x116c62185e30cee 0x135c293853919d2 0x23f467c80270676)) (q (w 0x1418d803709fa 0x70e0c3820902ba 0xcec24686070349 0x696002831b004e) (w 0x15a4005832d09c9 0x131432f8d0483eb 0x62c2f08c42840f 0x18241448319040e)))) (q (q (q (w 0x8741328e970026 0x33ec73a81a503ea 0xc6c01b80270676 0x15a4104815d000a) (w 0xb3c74f40138b4e 0x6963048cab14b6 0x91c22784c7062d 0x12343038b0f0522)) (q (w 0x22641ea8215034a 0x21bc00986590f4e 0x241c67c85a70ad2 0x61c27e88fd0aba) (w 0x574002831b006e 0x2262009c1c30412 0x1cbc1238759063a 0xe4418b803d07fa))) (q (q (w 0x181c5878291044a 0x9c248848d092a 0x241c2538cf910de 0xdc27e88fd0aba) (w 0x8240ae80050636 0x15a42d38adf14f2 0x4c22d84d1080a 0x1ebc44c403d830e)) (q (w 0x574002831b006e 0x3b0c0b741a58412 0xf40d2813101f2 0x1574483801315be) (w 0x169c27e88fd19f2 0xdc43781870ad2 0x8240ae80050636 0x17f46b9401389ea))))) (q (q (q (q (w 0x3e61ed8a4c807b 0x4c00284f50379 0x4e0738dca800b 0x9c10488650009) (w 0x9e1cb855e800b 0xd52098c36d0005 0x39bc5658095100e 0x396c566815319de)) (q (w 0xc34002885b1572 0x1d2c656416f83aa 0x1f7456c8ef6830f 0x13242a38f6e834b) (w 0x7d61c586648387 0x39c4d8896d1001 0x8265528002840f 0xa11ccb830005))) (q (q (w 0xde468382658c96 0x1da41418186850b 0x216c3b681d5084e 0xfcc02d8dd88507) (w 0x8942c5405b87de 0x1d8402d83c1038a 0x228444a8eb70da2 0x1d0c23a865302ba)) (q (w 0x266c3da89ed0f7e 0x208c44f86550f7a 0x120c24781a50506 0x11dc20b84290856) (w 0x19543de875b02ae 0x22a141c4c30a92 0x29d2164c0cf195a 0x26454280c700ae)))) (q (q (q (w 0x2a043b442e58476 0x292c0c442e99e86 0x155424c82c9015e 0xb6441f81d510b6) (w 0x75417483971796 0x266c0ae8441107e 0x1d6c20b8515034a 0x1445386550f7a)) (q (w 0x321c1324189885e 0x1c543ce82c084cb 0x10e460c84a70593 0x22541328c0b080a) (w 0x25f42c1885b1142 0x28ec28a899b0f6a 0x19543de875b082e 0x14642178005114e))) (q (q (w 0x153c28181891046 0x156a0c4c00502ba 0x9960a7840f171e 0x1ef44cd81890aa5) (w 0x62600288a70caa 0x2e1404a82651815 0xa0c183426583aa 0xf043368119038a)) (q (w 0x1d84601805b1076 0x57445088950a32 0x62444f8653082e 0x1ed44f687bf0e86) (w 0x166444c8441107e 0x154c2f388a51b9e 0x1ef44cd85550936 0x716034806f0caa)))))) (q (q (q (q (q (w 0x397c1e0848b0399 0xb643a5809b07e6 0x75451f80cf0192 0x216c03281c51046) (w 0x1efc3a181890476 0x20fc20b875b034a 0x166444c88a90882 0x155424c85e7114a)) (q (w 0x32632a87bd1336 0x59c20280e71815 0x154c28a80c9087a 0x1b9420b85991132) (w 0x1ef44cd875b0f7e 0xd1a064c6470caa 0x62633383ff0746 0x6962eb85431c71))) (q (q (w 0x7163a0899b0de1 0x81c37287910de1 0xfbc1e0885d1126 0x44c6788823038a) (w 0x44e00188990312 0x46409586711125 0x7164cd8b668313 0x73a0e6cadd0005)) (q (w 0x44a0cfc1d1033e 0x44e45484f50c9e 0xa103c5491cbd 0x330c44f42e98622) (w 0xe5c6f142ef800a 0x224c1b1830d0666 0x200409d85210082 0x193c44a80030a02)))) (q (q (q (w 0x33145004041907e 0x2b641b1816e8277 0x107443289591126 0x200444c8005113e) (w 0xc28088010312 0x13d444c80410c9e 0x22a429088230226 0x13d417788988083)) (q (w 0x1f1400140418082 0x5be03389388227 0xa0c4c0ef1d89 0x82c00142ef8766) (w 0xc1e19880028417 0xa188c3350005 0xccc0014317929e 0xc8e1b180028633))) (q (q (w 0xa086c10d0005 0xce4001432d866e 0x45e18d81168663 0xa087c10f0005) (w 0x40400140fd81fa 0x45608a80028203 0xa199c36b0005 0xd7c00142118422)) (q (w 0xcde1b08002866b 0xeea186c30d0005 0xc9400143398636 0xc9e1938002864b) (w 0xa187c30f0005 0xebc0014341875a 0x84e1098002868b 0xa10bc2170005))))) (q (q (q (q (w 0xc6c1bd421b8436 0xd7e18d8374869b 0x88210ec31b0439 0xc6c11142218636) (w 0xca619480028447 0xa197c32f0005 0xed40014361876e 0xda64f3800286c7)) (q (w 0xa1b5cab10005 0x2b04001436d95aa 0xdd655c800286e3 0xa1bcca910005) (w 0x29cc001437b959a 0xe1e5168002870b 0xa1c5ce5b0005 0x2cfc001438d96a2))) (q (q (w 0xe465d18002871f 0xa1d6c8850005 0x2f5c00143af97c6 0xed660280028767) (w 0xa1dbcca10005 0x348c00143bb90ba 0xc2e18d830a8787 0xa1eac6b70005)) (q (w 0xc2400143df945e 0xf966ca80028613 0xa1ffcdbb0005 0x271400144079b1e) (w 0x10e65dc80028857 0xa22bc31b1a59 0x37f4001445b990e 0x123e6f680028917)))) (q (q (q (w 0x37c224acdf90005 0x39e400144cd8636 0x1396667800289ab 0xa277ce6d0005) (w 0x21f4001450b9a0e 0x156e7ab80028a4b 0xa01bc31b006d 0x328c001455d9766)) (q (w 0x162e18d8e708ac3 0xa228c4510005 0x1dc400141b98372 0x167e74480028b33) (w 0xa2d3c9a30005 0xddc00145ab8ba6 0x163e18d858e86ef 0x39aa003c31b000d))) (q (q (w 0xc0c00145af8636 0x69e18d81a68607 0xa2e9c9bf0005 0x7bc00145e596f6) (w 0xa2e145800283df 0x23ca047c08f0005 0x76c001431b8636 0x36006800283b7)) (q (w 0xa2f6c6b90005 0x65c001407b80f6 0xd4e1a98002832f 0xa303c7df0005) (w 0x1c040014609909a 0xb601680028c2b 0xa2c6c58d0005 0xf2400145c38b86))))))) (q (q (q (q (q (q (w 0xf2625d80d08007 0x187612f8793087d 0x188e0a9814d0f05 0x19662d88e351669) (w 0x23f427e864b1211 0xf342f88d728cb7 0xd04196466d894e 0x11bc2bf4671861e)) (q (w 0x1034321832509be 0x6ee1ce81ba88df 0x1cf44ad86df02d5 0x24746ff416b8e72) (w 0x1d8455f816b07de 0x3e2a339c51f0a32 0x1c4c46f86ad178a 0x3afc5cc83c71bfe))) (q (q (w 0x1ee426983ef123a 0x373c36246738ce6 0x134c4be87910da2 0x3afc48e86db0dca) (w 0x19de0748f8a89a7 0x24d40b584d3058d 0x351a0b5c67711ea 0x342440c44d3915e)) (q (w 0x1a7e32689408cf3 0x242a353c13312c1 0x164a354c91909e6 0x18ec1d946b7801a) (w 0xd841a3853d1a56 0xe841b9890a8d73 0x140448443738746 0x3afc48e83ea8d8b)))) (q (q (q (w 0xe1c1b543eb87de 0x1c06209848a8da7 0x3092360c2e90d81 0x4e43f382eb00ee) (w 0x174c0fb821b0f06 0x1cae362810d0662 0xb5c0e786050a95 0xf041488907015e)) (q (w 0x60c16c82ed044a 0x98412e83ef0712 0x1e0c03284c707aa 0x1f9c0ec814102e2) (w 0x1efc3a1870d0f1a 0x86c09f84ff0caa 0x43443781f70542 0x212439583970d8a))) (q (q (w 0x5065e586c4827f 0x1e0c09c87e705d6 0x19f456441839092 0x60c20981b90916) (w 0xe3c1a9831105d2 0x1b143958397027e 0x17aa09fc849021a 0x122c27282a90cfa)) (q (w 0x11bc1a984130372 0x60e109838f0622 0x242c16c89af070d 0x60c3c186470282) (w 0x84c1e18309072e 0x1b14437813f1132 0x4fe3628441021a 0x62a0a0c2dd0be5))))) (q (q (q (q (w 0x60e2a08deb0bae 0x24620dcc52f1105 0xcfc46342a98c8e 0x13140e442d7902a) (w 0x220c15441c9898e 0x17e02f86bc8553 0xc262ed82170b01 0xe1a19fc62b125d)) (q (w 0x1bca1a9c67b1e42 0x1e1c0cd43898bc2 0x13cc14a43c38aa6 0xf5615e83be852b) (w 0x35c2220c2170659 0x151c103446f994a 0x122e29d8c9a840f 0x14f4088814f1e09))) (q (q (w 0xcac44c86471152 0x177417f877a89cb 0x229424c80cd193a 0x81c2f385550136) (w 0x1da405580c908ee 0x266c41f876d03aa 0x130c42d87bd04aa 0x13dc40084e50a7a)) (q (w 0xcac44c86471152 0x33632a82951136 0x22a427b86530509 0xa1619588990c8e) (w 0x13963de899b1961 0x226c14280cd0fba 0x592066c655052a 0x1ef4372899b0f6e)))) (q (q (q (w 0x225445086550f7e 0xe0018a1e850b 0x57c5d3804f0691 0x39c07680e9050a) (w 0xa0c69887bd0eb6 0x179c4528d611126 0x226426180cd1046 0x195412a883f0656)) (q (w 0x22a444a82951136 0xa4c14842858c8e 0x16c3428dff0cc2 0x93c124889f070e) (w 0x25c3b087691c4a 0x1774069849b086e 0x81c5d385550976 0x1940378ad900d2))) (q (q (w 0x3adc23b81571076 0x1b44698828502ce 0x27b44cd883f0506 0x95444987430dca) (w 0x3243df87b50f7a 0x179c45286551ac2 0x225442d88a10c96 0x22a419588990986)) (q (w 0x208c14a889b0c8e 0x13dc400405b819a 0x16e195889900b6 0x229a064c4a71ae5) (w 0x25ba066c05b09ea 0x13f445342079bc2 0x2c40e8428380b6 0x4640b987dd0782)))))) (q (q (q (q (q (w 0x20fc1e1850914ce 0xe846dc85151a62 0xde46a8887701de 0x224c45285b10d26) (w 0x2004035862b06de 0x2264002889f0a02 0x33402d88a70082 0x1aa0b9c2831136)) (q (w 0xdbc44f42859aa2 0x226c02d88a7000a 0xa1445242958506 0x14f40668899052a) (w 0x226c02081731046 0x5ce02d88a70506 0x5cc349836f1149 0x227c141889b0082))) (q (q (w 0x5ce02d88a7000a 0x34c424284910c59 0x5cc2d885d71aa2 0x229c14a88a50d26) (w 0x33444c806b00b6 0x3340208fa0819b 0x3542020c05b114e 0x39c196405b8d26)) (q (w 0x5ce29989d4819b 0x2422141c5451ec1 0x1472a428595ee 0x2cc148429590ce) (w 0x2062195c449196a 0x13f427f880b00ce 0x2f7c0348f408693 0x25b40b283ef1486)))) (q (q (q (w 0x1ccc37187390fa2 0xcec44b873112c6 0xf0e1a183cd0256 0x4ac49a8837079a) (w 0x23fa21bc43900ce 0x13f421b85338812 0xf0c41b43498692 0x21543fa81dd0d72)) (q (w 0x4ac1e689831d8e 0x19c40c8935127a 0x1a5c34a84ff0a66 0x192c0a483498692) (w 0x177431941498692 0xf0e27f89168693 0x1aa21bcdaf178d 0xf6c4b34541810e))) (q (q (w 0x1ac40fc43db8246 0x1f447b41f980da 0xbb406380410106 0x444132454585b2) (w 0x152e37f835484cb 0x9655f84af0049 0x3b7a257cdd91f2d 0x1022f0c1590492)) (q (w 0x1dc37d45f389de 0x47409386a28c5b 0x15ec31c86808d47 0x1a062eb85b10d26) (w 0x164a35cc04f174d 0x13f447e85b10536 0x1af632986c51016 0x1a0432c82a508ad))))) (q (q (q (q (w 0xe5c14d8693000a 0x7e222bc2570d7a 0x1d0c372870d1ac6 0x14f4185829a8cb3) (w 0x194c36282570e92 0x202c03c87228617 0xc2c22b86530d8a 0x175c616805a8617)) (q (w 0xc2c0fb8ddb08af 0x164a185c6bd04ae 0x194c362880b08ae 0xc2c12b84fd11fa) (w 0x2b3c5be44578d7a 0x2e24415468180f2 0x1b8c39f8ae50a7a 0x2df4340870b0e12))) (q (q (w 0x16c463845703ee 0x1af4185859306f2 0x240446c890304ae 0x1b144058693000a) (w 0xc2e27e88fd0ca6 0x5840378b931395 0x115e371899b02ce 0x1042db869306d1)) (q (w 0xec0f646bd8616 0x1a0c15282230072 0x141cb8373136e 0xc2c02085b70d26) (w 0xa6c35e42238d7a 0x32e41468ba4854b 0x104349828d854a 0x1cec68b42a58616)))) (q (q (q (w 0x14f43a4831f13a6 0x7dc35e8223054a 0xc2c0208dd7118e 0x39a2111c6530d8a) (w 0x104111829b09ae 0x16dc34983690616 0x1a4c146830b0082 0x1862111c30b0082)) (q (w 0xa362f882ed094e 0x241c00289010082 0x3c2437042a58446 0x2adc57081670b0a) (w 0x1432185c2ed00f2 0xeac53542a5854a 0x241c2f884fd11fa 0x145400289010446))) (q (q (w 0x173c5e7868686d3 0x1f343a187ab0c26 0x23f4253868b0fa2 0x241c2f884fd06d2) (w 0xf0400289010446 0x8f413386d286e7 0x4c46c4830d06aa 0x231c2f8802684cf)) (q (w 0x2404437837304ce 0xa941118907000a 0x173c4d9868a804f 0x129c2f883690d0e) (w 0x1448084fd11fa 0xf340138223120e 0x21bc1b98267118e 0x44c3114027854a)))))))) (q (q (q (q (q (q (q (w 0xf4c4638849039a 0x25ca133c3c1079a 0xeec0e68b69029a 0x1c542838a6a86d3) (w 0xaec23f82370dfa 0x21d408c81b3036e 0x1bd43d5899b06b2 0x1f343e7822500a2)) (q (w 0x33241eb86910fa2 0x82c1b48e6f1092 0xdb4089840711fe 0x240c46384ef061a) (w 0x17c412b886f11b2 0x4c40028901120e 0x14613386530d8a 0x1448084d3120d))) (q (q (w 0x1a5447e805104ce 0x44e0138223054a 0x17345e38a090fcd 0x20aa0d9c7430f2a) (w 0x105c703808f08ae 0x16245e387e7044a 0x1f3c3a187950b9a 0x236448187d10f96)) (q (w 0x1a2c48380e70be2 0x1b1440582670be2 0x241c00289010ca6 0x1f2c11f81b2811f) (w 0xba44b78ad70fa2 0x158419883190422 0x44c08c82d7011e 0x21bc13380510676)))) (q (q (q (w 0x1b1440580051202 0x4c411189070ca6 0x9c34a88fd054a 0x23e1e6820680a3) (w 0x14c067834b018d 0xb445aa815b0fce 0x79407183c10d5e 0xe34311864506aa)) (q (w 0x15ac04788c7047a 0x24044378213064a 0x194c3628131000a 0x157c46340c7872e) (w 0x24042f8837501c7 0x8440634113800a 0x39bc0298972818f 0x8f41b4838d0a96))) (q (q (w 0x2402029c3270262 0x1441cb8005011e 0x152a047c223120e 0x231c11e8053005e) (w 0x31c0898327011e 0x19bc1b1838706c2 0x9c34a8051072e 0x194c362886f0262)) (q (w 0x1461528223120e 0x4640b085cb0db5 0xa6a029c0ef14c2 0x3202047c2790b6a) (w 0x14c17d808f00ca 0x21bc2538edd0fce 0x378c42480051202 0x1b1440580ef072e))))) (q (q (q (q (w 0x14c15083670ca6 0x202c002890110de 0x378c42486530d8a 0x241c2f880e3072e) (w 0x14e1cb80051202 0x241c002866d1201 0x1d45a9408f8446 0x137c0df84050fce)) (q (w 0x188c253853d0222 0xf847418b230232 0x23c4638367047a 0x2124029882b1496) (w 0x1b14405886f1bc6 0xa9411189070ca6 0x14432d839700a2 0x23e2f1817480a7))) (q (q (w 0x85437089c30b01 0x46431181610826 0x1b14405886f14c2 0x322063c5b50ca6) (w 0x1642071c84907a6 0x188c07387490a7a 0x129c4378a61018e 0x38c028866d118e)) (q (w 0x241c00289010be2 0x16d432986c50446 0x30b404740c7854a 0x16d406385e3041e) (w 0x14414d82a500a6 0x383a028c0510cb6 0x2f4c34640538956 0x1f9c4f5878c811f)))) (q (q (q (w 0xe5c366884903ba 0x31e34b852f136e 0xf345df8d81136d 0x38e34b852f118e) (w 0x39c4248f7903d9 0x202c32f8fab0d9a 0x306c27f8cb90082 0x1a5c02889090a5e)) (q (w 0x31c0204113872e 0x44c02889091836 0x102063c5d70a6a 0x7dc183411384f2) (w 0x5d6109804082b7 0x342a0d9c4a703f9 0x24f417684a7133e 0x20dc2908d3a837f))) (q (q (w 0x1020fec8d510aa 0x176c319407f80fe 0x84e13a8040840f 0xfd41e382e30e31) (w 0x88e75f8e3d07de 0x152a11bc0c91279 0x8e40178387047a 0x84419a830d075a)) (q (w 0x99e3238818805f 0x127a13ac6470c11 0x39bc67b42798852 0xc341ef837b03ee) (w 0xa8619b838a8537 0xab2152c0671055 0x6a215dc7fd05fe 0x135207ec17b01fa)))))) (q (q (q (q (q (w 0x1adc020802f104a 0xf0457742d789c2 0x20f40178825062e 0x209418b43078c1a) (w 0xe5c1f982390782 0xc1c0208f4d05da 0x1ed43a182d7109e 0x20f418686550f7e)) (q (w 0x13d442a42d78c1a 0x3d443df42d785ae 0x332183c2ed0caa 0x46441281610436) (w 0xf04183822506ba 0x1efc3a186e507e6 0x164c7a68655072e 0xc8c020885505da))) (q (q (w 0x13cc42582d7066a 0x183442b830d09c2 0x213c1b7884a819b 0x19c42a800509fa) (w 0x33642b80cd1092 0x164c42484f91095 0x375c67a804100d6 0x18143bd42d78646)) (q (w 0x384c24c82d90c62 0x10142a18ccd063a 0xebc0fb853d032e 0x10441e83610a56) (w 0x1efc38685d701ce 0x212432a87bd0eb6 0xc1e42a815d00ce 0x3a45208bf5174d)))) (q (q (q (w 0x27b4183881d1732 0x213c3df87b50dca 0x164c35b81ef0caa 0xcec07384f31096) (w 0x19c4248845061a 0x3eac16b88550082 0x214c16b88550082 0xa42183c857019a)) (q (w 0x13bc105856b148e 0xe3426a838706d6 0xbc42381510996 0x21241838335103e) (w 0x214c16b885500ce 0xc3442b883d019a 0x3362ad8626805f 0x231a0b9c69702e5))) (q (q (w 0x16cc4ca42d780ce 0x214427e888a860f 0xc5e1fe84f30f06 0x189c192c4f51115) (w 0xff2193c78307fa 0xc8c140434b942e 0x1e847af88630ca2 0xc9c3b583fd000a)) (q (w 0x1ac3bc887b0696 0x1f221b9c32704ae 0x194139830100ea 0x16dc1a581f1182e) (w 0x222c1b9804116d2 0x32c20f8c3fd0c4e 0xc043ac87c90f16 0x105420e83cf087a))))) (q (q (q (q (w 0x2da42db8287080a 0x143d083730082 0x7c41fe86271116 0x7c619383170f82) (w 0x7c42d88d4d1531 0xa1e5b48403182e 0xa04315832310c5 0x143d08a17050e)) (q (w 0x305c6a684f50f06 0xff40f885b10806 0x1b441f5428796d2 0x20cc1cb8361003a) (w 0x1d0c3ad899b065a 0x1efc3de841b01ce 0x1e432a8af51f56 0x3ac450b87a10082))) (q (q (w 0x191c325888f1376 0x1f040f8828711ee 0x305c1fe81f3062e 0x100c3b38b69080a) (w 0x183c3e0401d87ee 0x1dac50b84e109e6 0x1e0a0f8c01d0642 0x7c400e832100d6)) (q (w 0x189a0f8c7790082 0xc943bc801d0642 0xa1e315878e83e7 0x222c0028dd70f42) (w 0x7c40f987830e0e 0x7c63bc8b69142e 0x14043c1806711ed 0xa1a0f9c77909ee)))) (q (q (q (w 0x60a143cb691bae 0xa1c035805b0b62 0xa540f987b309fa 0x19c43386930872) (w 0x7c4225844f08aa 0x1aa02dc77916d2 0xc1c7d7406b8b1e 0x19c433805b00d6)) (q (w 0x113c00e840316d2 0x1de40f8844b08aa 0x3eac066804080b7 0x1ecc27a88f70806) (w 0x1e0c3bc8b6903e6 0x2fb447b406b80b6 0x1e0c27987c109ea 0x39c26f851500b6))) (q (q (w 0x740f8840100d6 0x3ac32c87be80d7 0x7dc7d586550f42 0x175c2bf80411c72) (w 0x100c3b38b69060e 0x23dc7d7801d07ee 0x1ac02d878309ea 0x763bc81f30f66)) (q (w 0x70a01bc15d006d 0x55c311405b8cc6 0x3360ef8ce680d7 0xa0a0c1c449160d) (w 0x3c0c341c383ba 0x7c600285aa830f 0x30a082c1050bc9 0x2cc25940c383aa))))))) (q (q (q (q (q (q (w 0x36e2ea80da8167 0x1020f9c67d06a5 0xbec02042838b6e 0xa5617e8040850f) (w 0x102106c20d0081 0x16d4020420b8416 0xbf62d9804085f7 0x102183c5a90081)) (q (w 0xd9c02043178b5a 0xc0618080408643 0x10217bc2f70081 0x21c02042f585ea) (w 0x2160428040810f 0x102041c0830081 0x844020407d80fa 0xc961b280408423))) (q (q (w 0x102193c3350081 0x8fc020423d847a 0x9061208040847f 0x102123c2470081) (w 0x83c0204245848a 0x85610a8040841f 0x102121c2430081 0x4c402043338666)) (q (w 0x9c613880408263 0x102137c26f0081 0x9cc020427784ee 0x94612b82508083) (w 0x87a129c25704a5 0x95c10e421f84ae 0x88612b8220843b 0x16fa046c2570119)))) (q (q (q (w 0x95c2de427384ae 0x22e12b808a866b 0xd7a1a5c2570699 0x191c00e425784ae) (w 0xd4e0ba857c869b 0x23da1afc64f0039 0x721b2c34d09ea 0x7432781751912)) (q (w 0xc3419b830286cf 0xeae17e835286e7 0x23da1b2c3650f05 0x1e821a6c34d0a02) (w 0xd343d980050c56 0xdb41298366875b 0x19940fa83550512 0x100422a8645195e))) (q (q (w 0x1e3c18683230502 0x743338403075a 0xd941af88f7000a 0x7600e864703eb) (w 0x195a140cbdf05e5 0x83c0204365898e 0x90c00e4367852a 0xebe18083c8875b)) (q (w 0x249a1e4c2fd0c61 0x161a1e7c935000a 0xb141ad43d78bf2 0x3b943fe42c5847a) (w 0x24221fbc917127a 0x44426f43fd96e6 0x112429f84c3081e 0x12e02580a68807))))) (q (q (q (q (w 0x156416a82d303a1 0x18c431b860b01ba 0x26c18081170b5e 0x3bfc7ac88550fea) (w 0xe8c18f87270dc6 0x39c25b88190892 0x2c0a053c3e91282 0x13ea06ec7f516ae)) (q (w 0x1d742c0870d03ee 0x1fd430680dd066a 0x62c0098c26822f 0x112449e833505da) (w 0x4e03c840d089a 0x10fc28d84790049 0x27b43ac83a9033a 0x1b6c37089410dd6))) (q (q (w 0xcbc0b381730dba 0x24d42a7845901ce 0x183403c841d11ea 0x4641128f76804b) (w 0x34740b2825d10aa 0xe4c3ae86e50e1a 0x3b407486b50e9a 0x131c200803f0c3e)) (q (w 0xc34009802509be 0x222c2b681f7043a 0x235403c841d11ea 0x24b427f88191ebe) (w 0x14b420684f31212 0x39c30f401389fa 0x4c2bf8dcb004b 0x24404d809d106e)))) (q (q (q (w 0x2424496809708e6 0x1e4296840d09e6 0x2f427e84ff1032 0xac31040138972) (w 0x139c5738261045e 0x1e420e8a13146a 0x2d64496402b9f32 0x28140154097927a)) (q (w 0xac3d480968057 0x173c2ec893d05da 0x206447a856d0026 0x13cc484892d09fe) (w 0x173c029401389fa 0x2424496841d022e 0x49405440538fea 0x7d40fb803f1692))) (q (q (w 0x2843638365065a 0x20dc38b830d068e 0x250414e82e70746 0xe5c1bf82bf02e6) (w 0xbac49a878d07e6 0x2767898958812f 0x2fc060847b012d 0x12dc2ec84730122)) (q (w 0x1b2c3d48053127a 0x1fd4175802b0e7a 0x1e47af88d50026 0x13fc40c88f50ada) (w 0x10342798909125a 0x5d2009c4fd0a5a 0x372c0fb8215014e 0x11cc0c585810c72)))))) (q (q (q (q (q (w 0x112425b85d905fa 0x13cc48484ff089a 0x4c27e852d081a 0x3746b688688027) (w 0x4c2dc40538fea 0x13f42798909125a 0x25e12183548027 0xc1c0c5838906a5)) (q (w 0x4c22685690892 0x1bca050c40d09fa 0x20da01bc819006e 0xcc44a08347018a) (w 0x29ec0fb83971f76 0x235443f812b1692 0x1e41768037001a 0x206427989090142))) (q (q (w 0x60c49e856909fe 0x4e27e844d0026 0x93c14881810039 0x19c40d40378496) (w 0xf0432087ac8143 0x338c08c835b06b2 0x29e4be895b048a 0x29e2054c2110c0d)) (q (w 0x2fe1838569042a 0xd6c1ac81e304ed 0x37611e82908183 0x7d208bc2950225) (w 0x73c0bd817d1e1e 0x4f40fa41738396 0x5d41ef413d828e 0x169425a8060828f)))) (q (q (q (w 0x138415440618ad2 0x34ba0c0c501122e 0x2844487419d8506 0x24540f1c00503a3) (w 0x1f40c84215833a 0xaa606082128323 0xafe1aa86af04e1 0xb4e1e885fb0d15)) (q (w 0x1c6a10ac3210429 0x31ac27842d58906 0xa44105811285cf 0x302a197c23f00aa) (w 0xb9a19ac5430a76 0x90475242e785aa 0xec10e4365862e 0xbf40ba85808713))) (q (q (w 0xcbe197827087d3 0x6c00b80110039 0x83c2ed8ce08023 0x178c107857a802f) (w 0x1fc042835e8037 0x30410683ac80ff 0x30618a807e810b 0x9ba107c20b06d5)) (q (w 0x3362137c24300fa 0x5642f643158d62 0x83a1afc3270486 0x23f2107c32706c6) (w 0x2eb418a43638302 0x4218ac33b112e 0x82c08b436b8162 0x3c00a801c822f))))) (q (q (q (q (w 0x119425f400f8032 0x2640688489055a 0x661b1880c802b 0xc5c17b824104ed) (w 0x1f40aa8e248417 0x35aa156c42f048e 0x8bc56943ad88d6 0x101e1668252845f)) (q (w 0x43e0878b630659 0x2a8a177c2ef0881 0x1bdc58b440f861e 0x10fe5f286a302be) (w 0x356a02cc059080d 0x1d413e415582aa 0x1f40418b6884fb 0x67e0cf831a880f))) (q (q (w 0x642220c5270021 0x994008801d0136 0x5d417e80408897 0x113e0ea844a889b) (w 0x302a13ac64b04e9 0x2af400e840501fe 0x20942788417085e 0x24dc70144558986)) (q (w 0xebe04d83ae88cb 0xe2c188821117dd 0xd7c193830d0b1a 0xb96172847688e7) (w 0x302a085c10b0699 0x28a45ce434d8a86 0x387c1bf82990572 0x2e6c5738e1307e6)))) (q (q (q (w 0x5da14ccfab05da 0x5de0db81b501b2 0x7546bb836b019d 0x6d425a8010836b) (w 0x11a15cc3011aee 0x1524796436b8ea6 0x55c25a80b100e2 0x26e2038c00f03aa)) (q (w 0x3721bfcb1d07ba 0xd5c1ad82930626 0xf762fa80c881bb 0x11e63a187291d89) (w 0x19415cc1d50571 0x1f441588c7088f7 0xf342fe868f0e22 0x59c23d87f488ff))) (q (q (w 0x1bd40bb447b9eb2 0xdfc38887d1056a 0x35ca0bbc27b0bf6 0x329a13dc49b0bf2) (w 0x6a15ac7910f36 0x175c342877b0c72 0x6e0078a4b1246 0x18e43028f250021)) (q (w 0x1c7a244c6370c5e 0xe7c1cc849f81e2 0xfbc1f98cb108f6 0x1d0c372899b10aa) (w 0x1f443e78d49023a 0x1a342838c770eae 0x11c41e6860d0a0a 0xe7c06b827c8967))))))))) (q (q (q (q (q (q (q (q (w 0x378c1ed8bc31442 0x2d5c5f88b5287b7 0xf2425a87370973 0x28fc5e088670c0a) (w 0xabc17b83db10aa 0x248c17e85d70036 0x117422c845f0ca2 0x24b413d84b30d9e)) (q (w 0x23d449a818d0cce 0x13dc40c860d0986 0x299200dc515079a 0x11fc3c085551c7a) (w 0xf3436785230936 0xe64158849e88ff 0xfcc23d8cb1073e 0x1b944cd885507de))) (q (q (w 0x352408e81270e86 0x1d5c50c87d10f9e 0x1834282868d0a0e 0x10a425c42b1879a) (w 0x28fc5e08867186e 0x2f0c15b83da893f 0x128424f88551776 0xac423f845908be)) (q (w 0x24d40c686670036 0x206430684c311ea 0x106c1eb401b89ee 0x55c1498efa8563) (w 0x378c1f788551bfe 0xf2149c00f126a 0xa4c1cf8e3d1bfe 0xac44968317048a)))) (q (q (q (w 0x1e443c2874313da 0x126c3c0875f0aaa 0x23d449a86cf0a46 0xe7c1cc82f2807b) (w 0x266c1f783f31962 0x1a343e887cf0e86 0xc04038844e8527 0x12a462f42b18eda)) (q (w 0x17221ebc7f516ae 0x1f443e587430f2a 0x183449a868d0526 0x180c1f38f5c8527) (w 0x251c3188b150cc2 0x219c2ee84bb0806 0x24b418b824518ea 0x21541e98de30526))) (q (q (w 0x14141eb83010562 0xbca149c4f71032 0xe7c1cc80bd0bf6 0x378c5e183d71ae6) (w 0x53c7bd40bd926a 0x219c0aa81f50222 0x130c51f876d1782 0x21541e980bc85e7)) (q (w 0x183427b881905e6 0xbce15b83be817b 0x2f0c6b9839f0732 0x127c42a83d31bc6) (w 0x117c25080bd125a 0xa4c01e844308b2 0x634333801b11aa 0x183427b88190986))))) (q (q (q (q (w 0x25f46cd401b8a2a 0xf624d85550f0a 0x2f649685f10191 0xad43af87431551) (w 0x28ea064c6cf0a46 0x11dc3d48417140a 0x11642308bc10c26 0x2f41e988550192)) (q (w 0x24b433685f111aa 0x130c47a8935031a 0x70449e40bd894e 0xdac73140c98036) (w 0x1e242fb8de3140a 0x2f046e7823710aa 0x24f4253893509c2 0x2814023423788b2))) (q (q (w 0x15547c687890ea6 0x11da149c4a71bc6 0x215451f827984f2 0x116422f82370526) (w 0x63427083dd0d9e 0x160c26188f5126a 0x8de333893d017a 0x100c00e82ad07ad)) (q (w 0xa4e27b88190a2a 0x1db41498bc104f1 0x8dc1e98855147e 0x199c05e80c911aa) (w 0x2f600d893d0986 0x115403184930a99 0x56421782ad00fa 0x101460587e50222)))) (q (q (q (w 0x1d4c46a8047048a 0x25f45028aa9134a 0x1e143c4892d0e86 0x15541eb898f0f22) (w 0x129c05e84450a0a 0x24d42a7851509c2 0x6c49e84f71032 0x115c3a0401b89ea)) (q (w 0x133435940479a2e 0x62c1e486390c16 0x3dea05ecf7b05fa 0x12ec18080bd0306) (w 0x151c2a483d70bba 0x33f443b88551782 0x3cb205ec83709c2 0x3c180829503ce))) (q (q (w 0x3dec2eb83c88193 0x11dc21a8a75091a 0x20dc43b885511aa 0x16c19c868482b3) (w 0x175c1a683670cbe 0x90c02b8f7b05fa 0x3240ac831b02aa 0x11dc0ab854f0476)) (q (w 0xe84077804711aa 0x2154261893511ea 0x3dea02dc83710ee 0xc5c1228efb002e) (w 0x235405e815700b6 0x33f427b80ef008e 0xe8447a893509c2 0x3c41b887710aa)))))) (q (q (q (q (q (w 0x1b0c06c8092802f 0x11e455481610c4a 0x1bc3a186e50dde 0x1554640879100d2) (w 0x129c1d080ef1dba 0x24d42708cfd00b7 0x20dc00b893d11ea 0x6c28a88370a3e)) (q (w 0xe845d88d16802f 0x5e27a80168037 0x1bca049c3070af5 0x37fa00bc4f5002e) (w 0x2f600783c101ba 0x39bc148831306ad 0x60c43340c9801e 0x53c49140dd92a6))) (q (q (w 0xfc02681f506a2 0x59c07380eb174e 0x28d436f806d1482 0x13603c88f509c2) (w 0x2f0a036c5491101 0x148c24d875f187a 0x128451041598d9e 0x3dd42cd418388be)) (q (w 0x39120c5c6a104e6 0x6b61e981ad07aa 0x1c3437a80491225 0x2eec024c6fd0fa2) (w 0xb6c179870f099e 0x8040c5860d035a 0x24b449a854f1246 0xe7c1cb83d300f2)))) (q (q (q (w 0x23520c5cde30732 0x6fc2d18eb30496 0x62c06e85690d42 0x10a4007892d0a9e) (w 0x1414283854d0922 0xe640c18159088a 0x24d42a781b11bc6 0x2504496883711ea)) (q (w 0x5c03c85150c9e 0x39c64e897e8317 0x1c8c0ea809b0976 0x374491820107ae) (w 0x28fc03c8137127a 0x1f1c49e41bf801e 0x122c07384db1e76 0xf5c0fac1d50136))) (q (q (w 0x21545e081bf072e 0x250449688370316 0x62e28a80170c9e 0x8de17684a71785) (w 0x133c5dd82010091 0xb6c17989230e1e 0x8dc49e81ad01ba 0x56422285050a0e)) (q (w 0xf4c1cf83990306 0x23d449a864f1bc6 0x12600b892d00f2 0x101418e82630eb9) (w 0x1f9417684a71816 0x7d20c1c079127a 0x30dc00881bf072e 0x352c51f818307ae))))) (q (q (q (q (w 0x62c02488550986 0x250400b8515125a 0x2882024c8370c9e 0x5660ac845d08be) (w 0x60e3a186e503f1 0x23c3e881210236 0x9ec0ac85070d1a 0x1e46f183d30732)) (q (w 0x1dec11082ba811f 0x1f1c64e806d1496 0xdbc49e85dd0976 0x2f040ea82650136) (w 0xf5c04788550a92 0x23d449a854f0a2a 0x5c41b864f1282 0x22a04dc00f0092))) (q (q (w 0x18140da849700ae 0x53c17c80b9096a 0x3c51f897f069a 0x67c4be8a5c8173) (w 0x2f6c00e86db0156 0x39c08880ff02ce 0x2e47bd40ff82ba 0xf5c146893d01fe)) (q (w 0x20dc4a0815d0a2a 0x26c047885500f2 0x193c49a88f50092 0x2e6c49e4049802e) (w 0x248c3718a1f0e82 0x1c8c73d816703ee 0x23e07783a100f2 0x1b943a082b507d5)))) (q (q (q (w 0x24d403c81670dc6 0x3bc047892d11ea 0x12428f85190742 0x5e3278941002e) (w 0x5c024c4e119f9 0x1e2c3d583f6802f 0x153c09b8555072e 0x5a047c93d094e)) (q (w 0xe242bc401789ea 0x175c65c86391a9a 0x5204dc6930b62 0x5ec203801d0072) (w 0x7544bf81ab0322 0x26414383b904fe 0xb942134039801e 0x3c0ea84c90a8e))) (q (q (w 0x3fe27989168173 0x7200bc4f5002e 0x574024411180fa 0x53e04383ae8093) (w 0x12220acc4a90ba1 0x1f5a0c5ccb90bae 0x197c0c5419185ea 0x144c5c981648317)) (q (w 0x1c243ac861c833f 0x14ec29480108357 0x2d5c2548ada835b 0x30d443341b58fea) (w 0x1ac47278cd8837f 0x59c0ff811d00de 0x1d0c2538b5d08f2 0x47653587910dca))))))) (q (q (q (q (q (q (w 0xf3463781270629 0x1e443a1873301e2 0x245c49e811d14d6 0x206400b893511ea) (w 0xe0c06c8566823b 0xfd45ae81670566 0x3bc1f781890336 0x292c4e341f58742)) (q (w 0x109c2a4844b05ea 0x75429e8a3f0072 0x46c42a86f3001e 0x2aa435086b101a6) (w 0x1e443a188f5126a 0x5c48b893d14d6 0x2d740b3804300de 0x1bbc0fa8837036a))) (q (q (w 0x1e443a186e50e52 0x245c49e84a714d6 0x7d600b893511ea 0x1a40b2804f0701) (w 0x7d407880eb189e 0x1e443a186e511aa 0x23d448b893d14d6 0x206408e8017126a)) (q (w 0x23d449a8046809f 0x206441b80ef0742 0xfd41e38280823b 0x1c9439d818907de) (w 0x1ba437686eb12fa 0x1bc5d380d90336 0x25340b081670086 0x3bc28483a110ee)))) (q (q (q (w 0x23d449a801709c2 0x206441b811d0c1a 0x1b6a021c04f122e 0xf3453340d997aa) (w 0x2f7c093846e823b 0x25f45218c6f13fe 0x1e443c287430e66 0x4741cf83990aa6)) (q (w 0x28fc23d80f101d6 0x2154645864f1282 0x23d449a80171a76 0x28fc1584189922e) (w 0xadc08d827c8337 0x1b941f9816102ce 0xe7c00f87910e86 0x46e6f183d30aa6))) (q (q (w 0x46c42a819b0de5 0x183447a8017036a 0x354c35c843a8237 0x1e443c486e5140a) (w 0x1fd45ab8b670952 0x23d427081b10336 0x26140b2419b91aa 0x286c15b827d0e26)) (q (w 0x7c3c887430dca 0xf4c2a9839f0732 0x30740cd41b59bc6 0x6d442a86f30a7a) (w 0x46c07380f101d6 0x245c47a8935002e 0x10c0c488d50c1a 0x155a021c819009e))))) (q (q (q (q (w 0x245c021804f802e 0x46e41b881901de 0x10c48b804f1031 0x62661d8552809f) (w 0x322c5728c7903f1 0x154a0cdc8f5126a 0x23543b6804d0f12 0x6c400b853d0336)) (q (w 0x66e19a8010809b 0x60a026c04d0de5 0x154c0c487910242 0x5c03c804d10aa) (w 0x13c07588f5126a 0x10c48b88190236 0x190c02c835c802f 0xa42021c23b08ee))) (q (q (w 0x3c525404d801e 0x1660078370809f 0xe1a08dc00f1011 0x3c20041b1801e) (w 0x7d600783b6836b 0x116a0fcc00f0ef5 0x3c73741ff801e 0x8de0078f188443)) (q (w 0xf1211dc00f1665 0x3c2ae424b801e 0x996007897e84c7 0x127213cc00f0b3d) (w 0x3c3cc4281801e 0xa4e00786ae8523 0x7ca14ac00f0e95 0x3c19541f3801e)))) (q (q (q (w 0xa6e007829a855b 0xcba0b9c00f02e5 0x3c01b42b1801e 0x3e00782be806f) (w 0x73a00bc4f3002d 0x12400b41cf8086 0x4e406688f6802f 0x13c53b804c8093)) (q (w 0x83400a42b38322 0x644159804f050e 0x17bc0d54015812a 0xb741148a94809f) (w 0x55c0e741418282 0x8a45ef825e8357 0x5e27a8016839f 0x345a106c64f125d))) (q (q (w 0xbfc12542298742 0x10da05cc5470172 0x1c2dd425f8846 0xa1e00b89091282) (w 0x4ac1ec82270bfd 0x193c143422785ba 0x24e2b48092850f 0x3d92159c6bf07e9)) (q (w 0x2d2215bc4490962 0x23144e542bb8232 0x3bc2f481670a26 0x2d5a15fc9f7023e) (w 0x140a16ec0650572 0x60c3bb42e5802e 0x27c4ac811f128a 0x23520c1c079083a)))))) (q (q (q (q (q (w 0x287436d42f38292 0x182c1a48eaa8627 0x70c1808629160a 0x1fd403281dd097a) (w 0x3bc1898dc902ce 0x1a5c2978819106e 0x24b420e828705ca 0x5c4848941000e)) (q (w 0x3aac05188668387 0x18cc2f789fc8147 0xbdc05185dd096e 0x14bc0e18237056e) (w 0x24b414382e50d2e 0x5c4848941000e 0xabc73188588387 0x3ac11b87430d62))) (q (q (w 0x34a441b877700de 0x2bcc1fe809f12b2 0x23d40e18855024a 0x1a5c2978819126a) (w 0x24b420e828705ca 0x5c4848941000e 0x242454e883680df 0x2d820e1c819002e)) (q (w 0xf8405185dd1bd2 0x27434b852f056e 0x3d7c46a81c3046e 0x107403780790696) (w 0x1c2978697125a 0x5c14389091282 0x1e32782e51032 0x2a82037c3e11a41)))) (q (q (q (w 0x5c204ec78d15d2 0x28e043810310d6 0x9920e1c07f02e1 0x107451242878a1e) (w 0x8a64cf8228856f 0x121471280f716d1 0x90406786ab0906 0x764043801505ea)) (q (w 0x3d1a00ac265015e 0x26ac3208de90ae2 0x5ec072854109be 0x1240b885ef098e) (w 0x5417682571612 0x14f40838265015e 0x1fd40ec8229106e 0x12b449688550232))) (q (q (w 0xdbc253828f10c2 0x25041e6833b000e 0x1a8449e80171212 0x299465840158a9e) (w 0xc7c079843a81cb 0x107466287210eaa 0x168420b8a3281e7 0x1040fb80f3125a)) (q (w 0x137c202841505fa 0xb2c04a8499098a 0x64458282b907c6 0x53c04382870512) (w 0x3943fa830104ca 0x541e6833b02ba 0x218409a812f0232 0x74c4a081070a7a))))) (q (q (q (q (w 0x260c42a801b106e 0x1c00b89090a9e 0x27fc16f8d7081cb 0x1d0c3998cc507e6) (w 0x1fd465887910f0a 0x2a04381807f0572 0x3941cb839f0732 0x218409a8015079a)) (q (w 0x74c4a081070a7a 0x215449a801b106e 0x1c00b89091306 0x9fc10e8a1e80ff) (w 0x14f413280cd0a82 0x3360e9810702e2 0x3343fa81091961 0x1fc7938257125a))) (q (q (w 0x46442a801b106e 0x242400388611306 0x5c4a083cd0676 0x29a00ac64f002a) (w 0x1e1409b807f864a 0x33625383a10aaa 0x24b4253807f0db1 0x23a03fc90906de)) (q (w 0x1fc32789410a7a 0xdbc49680cd106e 0x5446a8007127a 0xaa203fc0171212) (w 0xc5c12283590182 0x3ec085408f864a 0x33c0b880ab0183 0x1fd424c81d9010e)))) (q (q (q (w 0xfc4658855505b2 0x33666287390f0a 0x76404380c102e1 0x33143c28cb10fea) (w 0x3341e0835b0486 0x21540a1808f125a 0x5c48483a110ee 0x5446a832500fe)) (q (w 0x1db40e14087800e 0x41c192814303a6 0x1fd40ef80a2811f 0xe5c3c2853d1962) (w 0x228c6f18da71282 0xc94083808f10aa 0x20dc003801511aa 0x12a415b4087810e))) (q (q (w 0x3314484408f80ee 0x306422340a3802e 0x1e141118eb70da2 0x26743c640c18e72) (w 0x306416440cd9962 0x3044be8eb70da2 0xb0420c84e281cb 0x256c4be82230f4a)) (q (w 0x28c07287910e86 0x24d403f860d0182 0x5c484808711ea 0x2060408f4a8147) (w 0x6fa072cc530359 0x2e3c0d382ff1aee 0x1e8a079c007020e 0x14f413240f787c2)))))))) (q (q (q (q (q (q (w 0x153c07280f281f7 0x2ac0be89aa81cb 0x26447b8221009a 0x3dc07d80e5012a) (w 0x50c083876d0102 0x33442a87f503c2 0x5446a80071bc6 0x21c03f854f002e)) (q (w 0x11f204ac0a3106e 0x1dc2548cb105d6 0xa040d787f50122 0xbac5e1407783a6) (w 0x26840da40918952 0x137c6e584c70392 0xdc50f8541082a 0x6bc4358099043a))) (q (q (w 0x77c24581030352 0x1dc42a80910fea 0x21c03f801511aa 0x41c29e8909072e) (w 0x5c04a83a31282 0xde00380a3106e 0x20414a83e10a1d 0x2a040d4817d01f6)) (q (w 0x41c29e814303a6 0xf4c4bb894480ef 0x23c3fa807710aa 0xe8c4a08037125a) (w 0x28c41b8095072e 0x153c003807f010e 0x5446a80171212 0x245c27f8006802b)))) (q (q (q (w 0xdbc4974007802a 0x20c200ac005127e 0x232201bc83506de 0x1fe48780778c56) (w 0x2f2043c64f0029 0x147c4a68a670c4a 0x24ac09b805b0642 0xe8400288e5124e)) (q (w 0x23c449882be80b7 0x47c08c805b06de 0x85202dcaff0252 0x3d4a04ac3a1031e) (w 0x2d0c466800500b6 0x162c2aa87910dca 0x144002836f094e 0x205a02dc007002e))) (q (q (w 0x24ac4788931057e 0x5c028800500b6 0x1c0028037000e 0x28e4b88b4280b7) (w 0x3bc05180951191 0x243c00c8915083a 0x1c00b8051000a 0x21c02dc05b105a)) (q (w 0x1c02d80bb000e 0x21e280800680b7 0x1440de405b80b6 0x202a04ac007002e) (w 0x13f400340a38d8a 0x242a02dc05b0177 0x2bec358405180a2 0x1b944ad8aa91b7a))))) (q (q (q (q (w 0x15543c887850e86 0x249c47284a7013e 0x140440840cd800a 0x396002890f019a) (w 0x3941b7821500ed 0x1de00b800700a2 0x39403b836f0865 0x1de00b800700a2)) (q (w 0x1c028836f01c9 0x5c03b80e58032 0x1444bc80cc80ef 0x1de03b8007002e) (w 0x1c00b81e300a1 0x1de00b80e500ee 0x336002862b1255 0x13ac3cb86fd1af1))) (q (q (w 0x34a4274809f0ee6 0x334002892b11e2 0x884162850e81cb 0x101c0ea80390192) (w 0x214c3b684870366 0x2cdc0728119024a 0x23c4002892b0642 0x16c29e80cd11a6)) (q (w 0x5c0288915127e 0x60a01cc00700ee 0x14495893111e2 0x1dc00b800700a2) (w 0x1c03b8dd50072 0x7201cc00709fa 0x1284511405b82a6 0xac39e40778a3a)))) (q (q (q (w 0x3960a6801c819b 0x197201cc64f0071 0x21406440f38642 0x216180811301ee) (w 0x21604280830221 0x3532081c8650129 0x1fda083ccb90c72 0x1d603280750572)) (q (w 0x232c084c18b1971 0x14f411b82f70ca2 0xe414182bf104e 0x233c00288cd112e) (w 0x235c04a88c9000e 0x3cc05d864f0206 0x2ee00380390506 0x193c081c86511ad))) (q (q (w 0x25401c80bb0d26 0x1db4042410b800e 0x4643fb885703aa 0x20e469481591bde) (w 0x1d4282845c810b 0xfb44ba80891512 0x20e420e88f91272 0xfcc45d8bde80eb)) (q (w 0x331409d87391cc6 0x3c43588119017a 0x2c2a044c09f01d6 0xafc042808900ea) (w 0x24bc49c88f9083a 0xa0c00280170866 0xe405d86990d26 0x1c0858321012a)))))) (q (q (q (q (w 0x233c0c140758c9e 0x1d444b8865119a 0x2160038005012a 0x3bc1d086730aad) (w 0x61c056801c8113 0x5fc00884850c0a 0x2bc12581c70546 0x8143f681d505f2)) (q (w 0x8843b6891b0402 0x9fc144884f0136 0x9ac11b8119024a 0xe400b86930a7a) (w 0x224418854f010a 0x25403a88e5124e 0x141068007000a 0x13f44874085800e))) (q (q (w 0x2160038005010a 0x14f455783b90135 0xe42eb80070d26 0xaac4ae8f988113) (w 0x23a4603409b87f2 0x26c0c180ad8b8a 0x1d604a8075010a 0x18ba042c4bb0021)) (q (w 0xbfc2ed80990432 0x424507409584fe 0x1fe429e823705ee 0x1c01c82830a02) (w 0x201400d89fb00ea 0xe4141850101e6 0x222200dc075000e 0xe4003869300ea)))) (q (q (q (w 0x206a00dc01b0c9e 0x30204cc7fb1146 0x7ac04487f9198a 0x28c00288111026) (w 0x2260038075002e 0x204c0f58a1d0181 0x204400b80a3083a 0x2ee03a8007000a)) (q (w 0x25844c982251b8d 0x89459340bd883a 0x5fc00889c10c0a 0x3dc0e382a300ca) (w 0x2bc05e81190496 0x8dc13f83e105f2 0x2ec3fc853d03aa 0xe43498089101e))) (q (w 0x1f4c79388050a9e 0x1c0028811011e 0x27ec03a80170146 0x1c28080750036) (w 0x2640448a0e8073 0x6c01c808700ea 0x37 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,76473450484245344326213684),(2,2040039),(3,16643981365),(4,19949194611137382822494212),(6,127008962437172),(7,574461306762619314506298589224),(8,14631420108),(9,125909182554232),(10,1135044011402166369),(11,14429388853),(12,123159664394264),(13,8053858357),(14,9798992004),(15,60479649841214),(16,15975150599754777567237),(17,153933305790469),(18,671092975165710344),(19,9445872513348574822452),(21,1042376646607885932362908114969),(22,103365100068916),(23,6752219967892031258649),(25,124531165755382831260049430),(27,1080990364875890716),(30,6913007695),(32,8560081975006121230376),(33,4665503919204100297630403827720233),(34,1612442605138944007),(35,262472607214866736981920129044),(36,41209800226411852443926134648843935864),(37,9961593105865477586959),(38,12483674284),(39,1052318857197084243358136999944),(40,136903559970902),(41,74958714018894319572189209),(44,103915527053364),(45,824246153117843588),(46,436899197472710678),(47,896320791733747847),(48,5192893617573372876093613952909457),(51,16979533911),(53,824246153117728854),(54,1031446924644360351),(55,68009715129624356646543510),(56,72845713664078841734471825),(57,279245718563242001),(58,8053497881),(59,563003284903215112),(61,138548733771828),(62,79723788034088),(63,8486511180284926025753),(64,9150274191577006022776),(65,79723788017704),(66,1085487370991157393),(69,684622468900487209),(70,83572548509737),(71,463924093771915281),(72,53329065664529),(73,1062976521021718568),(74,42540184500305487897926282413381755025),(75,7010591510958326210600),(77,463918594871599129),(78,270238519308501009),(79,5838675975),(80,684615321202122776),(81,117655797940248),(83,15238051037565363609640),(84,824242853374230568),(86,7181492311),(89,557135586046667267725002342535),(91,46525129951316565962466534535553277970),(92,4888630233094745395196537099960465),(95,127008962027560),(97,66497856770734981546819697),(98,4612194947727215501334),(99,9335137994716412035158),(100,6789226073525979439254),(102,794788638750809877383083270169),(107,247715023613501459),(108,2302014),(109,4169419068204208431129),(110,74962293187207959471120504),(111,4169450571960519172113),(112,216189826221916168),(113,76473450434696399421382742),(114,824246153117745284),(122,463918593126686745),(124,53331683106847),(125,9334836215053907296401),(126,66497856775239681491230772),(127,136353871233120),(128,10000425012),(129,1135007169977704473),(130,72544109497576520995094580),(131,77380587593332633129156772),(134,10268876852),(135,66497856856305024539598900),(138,10000310324),(139,72846340749789057327202344),(141,7268863929193220677766),(142,53332488454199),(150,202326246514785),(152,136901613223976),(156,6789117975588439728263),(157,56630687809596),(158,824242854582845560),(159,8449572657244570042420),(160,4169428075403597389832),(162,563012082338349085),(163,8449437548705657290792),(164,1139536065151549495),(170,8191322758109539328135),(173,846777896961212453),(177,49187358562692026742142920777399328772),(181,982999349021063519964391251993),(182,5030510527697029477226265910714449),(183,68177841971287),(185,4503165401215313196312055503683704),(186,125905154768936),(187,3144549369832028396601783415593114829922230300),(192,123155570753623),(196,436899743067717640),(199,508939745993367572),(201,68723436609558),(203,1139528916379344948),(204,3691323409),(205,8449590688689067106452),(206,1139547611097137192),(207,119996218070701036592578564),(208,136353804386401),(209,876630),(210,9335137995816192131278),(213,569519521387219274613153587241),(214,14832746653),(216,139100905914420),(220,1139532216121892960),(221,1842040974185308206),(224,7584096311),(226,235851754471441),(228,14161658060),(230,1121500773102043188),(231,14094645594431802384392),(232,1035951067181613143),(237,1031425481684066356),(244,19931783206),(245,548888),(246,138003474841748),(247,9335083923479846879284),(248,1040415634615689268),(249,626470506219318860588716105780),(250,828760199649271860),(252,9335115471767049961629),(253,562974695184465925),(254,74960116142604350529667169),(255,109411407282228),(259,77380144857962414540718253),(260,63475837256996001871011892),(261,8892371076208741384232),(263,1139511322648936488),(264,90718635196456),(265,8560118003803140194344),(266,76473745578080930944966696),(267,125905692565556),(269,125905155432500),(271,1026915284114505769),(272,105015642783903),(275,4169356004065664114713),(279,1333122117772058631),(280,252565762797351157964002607108),(284,846777896961876020),(285,626464157218722868461999202452),(286,100617059360808),(287,96218475716648),(288,127005338427432),(289,100616522227752),(291,127004801294376),(296,819750800901324841),(297,1035923583015108649),(298,3088415),(300,139104932306996),(301,47832782790681),(303,62129319895119),(305,9445872497402972569652),(307,136349643415576),(308,27716862007),(309,47831507476502),(310,463901001410486280),(311,55617340003327623834951720),(312,8560118009300832780328),(313,1117024664621449257),(314,16912424984),(315,8560118009300832550952),(316,9445872508950931685428),(317,56631359037502),(318,2271793298505211346592743012057097),(321,136905372803112),(322,12618689956780719267862),(325,81922609283096),(326,62129319977001),(328,968382234062151812),(329,12819341489),(330,132503634845841),(332,435610613549096643650116988835962625867782),(333,6004048859929574453035585094623240),(334,1441220602986995729),(336,824242854515867700),(338,1139528363938881564),(342,515045625116864774940935815313),(344,574460400068223070638363279400),(345,508966136889966640),(346,237501424607311),(347,463924093772234760),(349,5571132905584802865160),(355,983009019209995691254937231378),(361,25636429871),(362,9445818463005751959728),(363,1139528365683712054),(366,5030634334696873759175264235102217),(371,5192893616968319584908098972024982),(372,12013690932),(375,8449410521610939695156),(377,76473708702630279699153016),(378,97318524297256),(379,132503030849576),(381,136904835899432),(382,132506789388328),(384,132503030603816),(385,846777896962039860),(386,1117016417478754424),(387,128108608659496),(388,8892375604548789968948),(389,4169428084749043441684),(390,12282388532),(391,12550823988),(392,828760198978109492),(395,132506789404712),(396,846777896961998900),(398,1477224662806372377),(401,136901614297140),(403,101717106917416),(404,103916265316404),(406,846774597487591476),(408,846777896022474804),(409,101715093651496),(411,101717107744820),(414,34155733432781783349534728),(415,9298194909239469072409),(416,103916399468596),(418,139100906020916),(419,10537312308),(423,8301967182756440096913),(425,8560320698773867495464),(431,968374534258720808),(432,139100905775156),(433,123159664861280),(434,1085494518957334568),(436,5050914267212664854467792319053876),(438,1121499673590530100),(439,7584145505),(441,103366375186484),(442,1121496923536261172),(443,1044961019980455988),(444,1153058409375260724),(445,828760199582089268),(446,8449347462419258081413),(447,63472786989190571809985776680819851295),(448,508960090381402120),(450,76169374120717993496444980),(453,828762946817654836),(454,828762948495392820),(455,1022418281489924148),(456,968361341596360756),(457,12102523333613012975620),(458,76473450493253093336817872),(469,8892362092100639424552),(470,1135039063399112893),(472,66526292402201),(473,68916889231285581740482612),(474,77380587498732847335899188),(477,1121500773101920308),(478,563003285104361501),(479,33854018585804027250196524),(481,136349710483552),(485,3209981193195327004680),(487,8053940326),(491,74961518351852533810208793),(495,828762947757178932),(498,1121496923536334900),(500,8892393618947298459688),(501,6490633543660572011995913737543709),(509,184668477859242006),(511,9445872508950931677236),(515,1080944184649654312),(516,136353803968598),(517,436899747228737561),(519,1017933926738911284),(520,184667377609375761),(530,463918594066161671),(533,1153060607525888052),(536,126458200178887),(537,138555176222816),(540,140754468184116),(543,49183464248426962298819205536252354581),(544,139103053660364),(547,15053020595190753755202),(550,72846230033291969760231464),(552,633901773380099974109601497140),(553,1657386792527724585),(555,1062184593820041681650153889812),(561,170427993694255),(562,53174799185892145231804658441785647110),(563,1441220607818932253),(564,508939746933022742),(566,83571004678231),(568,56628540022791),(569,9298127387683134537768),(571,8191322758108935544991),(576,963856090553565245),(579,255044967754007784469865758745),(581,7564011834922329342097),(583,824254949345116212),(586,1031424930250530868),(593,8523251546600273862791),(599,14906410421715279904797),(608,136354475475031),(626,25300836369),(630,1261038134314082312),(645,139100570230836),(646,136903559741526),(648,138551150108828),(649,1787965337627672585),(658,9335097462319832473652),(661,1139540462795194525),(665,136354744418390),(672,9335079406134445023319),(673,125908712800453),(674,5030433766649328198130347639971889),(680,193522435891277),(683,436899744141484052),(695,6510215223),(710,1134989028707237940),(713,8412152194057900466201),(714,299613529620247432313098706969),(715,563003285842878534),(716,9445872508950931791924),(723,84631596599089313817501704),(733,1117024664419237975),(736,1441214007326769193),(737,1085494519158644788),(739,15089828501747556081668),(741,27716886631),(742,175929444196369),(745,103366442246196),(752,7932924208295196221575),(755,8121098337),(756,18858434647),(757,1135039063399170220),(761,1031427681042202664),(767,18740379562070184911118358),(771,100616321048628),(772,138546787024920),(773,131407076245678),(776,508960090045734937),(778,8560320677882342178868),(779,15680241429891399680048),(781,3579060207450451075097),(786,122414069709916001290829830),(789,56630687752217),(790,34087612235793),(798,10331167588657244872712),(824,842263300809064500),(825,2150175606465433765491256347303961),(826,14906410421716353663005),(827,47830702170131),(828,136354743910424),(832,3800276999706077503508),(847,138555109081189),(850,436899745416683537),(851,463918594066268191),(852,138546787385430),(854,1787965337157812228),(856,1823994134176776196),(860,212947147625596995554257289220),(861,563003285574303773),(864,5866771763054439981108),(866,117658012811350),(868,3350799),(872,193520556793885),(874,125354527137816),(875,3383351),(879,3449113),(881,3514649),(882,3547417),(883,3350811),(888,193522435891229),(890,3547423),(896,1031445275040849972),(897,8080520668986331078804),(900,3481897),(902,3547433),(904,7382482992),(905,1783483730447679532),(907,1819512527466643500),(910,125354929758238),(918,231451358846998),(921,3547447),(929,3547457),(936,6510313503),(939,4161200150),(941,3514697),(944,14942340130748496445506),(946,5838725145),(950,100615985537171),(954,1819630178902294588),(981,3481969),(987,871541827770093105021769105417),(1013,4026982422),(1025,3691241497),(1040,7933045821429597528223),(1044,1010196854899879905402200621122),(1053,66522131382292),(1056,855785096552194183),(1071,1139537163924217958),(1074,5838921753),(1075,1117012568181407864),(1077,9150409303414520447096),(1078,216195324518277142),(1080,136349643104280),(1087,1116994424628510761),(1091,1139536064412590180),(1094,9335137996365679403184),(1099,1491011),(1112,136901412257846),(1136,680100174420451336),(1143,8080642276071874658451),(1147,1116972980930379896),(1149,16913301625),(1154,1585399022444355638),(1166,175924880678941),(1172,8781695141208057888974),(1185,175925887426591),(1188,47832917008409),(1189,2892057),(1193,1085494519158989007),(1194,168797668231353639991157475904853425307652),(1196,391851652166107144),(1197,3383639),(1199,3800421130838347137049),(1200,56630687612950),(1201,3383607),(1202,2287643984011888607240),(1205,1071984270166614182),(1206,1261055728110739476),(1207,210014305050686),(1214,3383679),(1217,5838921759),(1223,62129319977040),(1225,495452589698629654),(1229,3514721),(1234,3129399),(1242,1116976830227611700),(1253,14611406631727425667101),(1254,53331683164208),(1255,125356540370998),(1259,9445872508949925167261),(1266,393247),(1270,3383655),(1274,62129319690288),(1276,1121498015665127448),(1278,7382818903),(1281,4026982438),(1282,3449161),(1283,2629929),(1288,7584145495),(1290,53332488454192),(1295,1139543212379906212),(1297,436899746759098376),(1304,193522435891291),(1312,153934379556886),(1313,21475287088),(1316,1612468993418453060),(1319,6510215199),(1320,72241841050081336164081814),(1327,62870046294216368882516103),(1331,53332488470588),(1333,193521630584924),(1338,126457864577158),(1340,1044961022799282309),(1341,270242367599198216),(1344,8117414157133750182035),(1347,4169401060401426366472),(1350,391851652568784904),(1351,27649777761),(1366,8892402629997260054577),(1373,436899746759081992),(1375,14610298737421724516418),(1384,4161241136),(1394,1261038134985170951),(1395,1333091880732508185),(1397,279249566853939220),(1402,544974042382540825),(1410,72845455265533977341075592),(1416,963857191877664901),(1418,9150553435095270719608),(1422,33551491928950896100589612),(1424,508966136084504593),(1428,8523251547150365376687),(1429,1116979577060253721),(1430,196825936879654),(1435,1080981565830127687),(1438,1477242804748099601),(1440,1085494519158849702),(1444,1771072098453726347272),(1447,1076461478293684399),(1449,360325355262885896),(1451,1116971880478351369),(1455,828762948696850495),(1456,7010591510958325948503),(1466,508967237542461481),(1471,11990775497364351410180),(1480,70126146921143557438939268),(1481,14647012062339038109700),(1482,1139540462862303411),(1484,1261030437598470149),(1485,175929444237353),(1491,212945636025492529259076435972),(1493,6510313534),(1494,1396149973036507155),(1495,3088681),(1498,108313439338637),(1499,227053312335894),(1503,125358687854678),(1504,9150589481488032718968),(1506,14942159953224739758086),(1508,1477234008655077393),(1516,1116978477884440637),(1517,9150553421901131186296),(1518,136354743689336),(1519,25635987503),(1524,1117020816129425449),(1541,120960709066900),(1544,14906689644893183549469),(1546,19949194611138482535448580),(1547,108312969494662),(1548,23623114831),(1555,1771072098453726330888),(1561,7932955736241568268447),(1564,855784546460033047),(1570,2629694),(1572,170427993546777),(1573,8296213653172345526844703732006918),(1576,29058646076),(1578,507964),(1579,4161232925),(1580,9445872508951535780027),(1581,130307430326404),(1584,14906410425567597223965),(1585,176481749901320),(1591,20804198422),(1607,62128917020720),(1615,8523224525002509770911),(1620,180333934338116),(1622,7674638256168252850309),(1624,23623114769),(1627,125359358943328),(1630,136354744500320),(1632,53332488675350),(1634,27716804695),(1637,4169459609949858037808),(1643,120960977502356),(1649,27716673558),(1650,1153058409979617464),(1658,1139547611097505976),(1662,8053768216),(1665,1540278906014588953),(1668,125354527105048),(1675,21475328055),(1680,68009715161149554038136982),(1682,9335137994716412084412),(1683,1080947480365637656),(1685,626473226597592412882832957588),(1690,1031445275040972933),(1691,1139548160517439645),(1693,53332488413215),(1695,162730472669201),(1696,34088887443478),(1701,8523395679382683246727),(1702,9335137996365948010660),(1712,991287),(1716,170430141227033),(1721,60479649742910),(1725,8120680508),(1734,8120721449),(1741,25636429903),(1748,47832447131673),(1760,1819630178432057388),(1768,16710811672),(1770,136905304703000),(1772,1819512527667970077),(1774,1134986279256858705),(1777,491551),(1779,14906410421715883859997),(1791,222108462866476),(1796,1071984270166999175),(1797,1333121018059104264),(1801,1333091880732491801),(1805,828762947890700311),(1812,21475319837),(1820,1085497268072390852),(1824,1441203012210237461),(1828,14610321264217631965228),(1840,59243416400319521383055493),(1851,391843406231576584),(1854,8264965591174996852832),(1859,589329584920166268654061821960),(1864,42041724014258893791073901641265717390),(1866,9150409306713055330424),(1868,8855482117502895767718),(1869,596749970605233053198351302801),(1870,2810047),(1874,8892375605650314879142),(1875,9150598490336890331256),(1877,9150598493085333971064),(1878,76473450434699699634307231),(1879,9335178533710396661980),(1883,193520556679197),(1887,21475221545),(1888,9445872508393927114780),(1891,508940844431228945),(1910,515044718533180521813973803150),(1920,53198602834803988945272968),(1934,9445818463007429484711),(1939,56630687752233),(1944,512560070679870683213390626860),(1945,123159664853113),(1950,8523220018653901873302),(1952,262463237855234218180017823750),(1962,56628875812905),(1964,153933305774097),(1967,463918594066292761),(1970,5192910944804508034723052925460600),(1971,47831977287705),(1993,136905304703072),(1996,12101528030948404568089),(2005,66523205148692)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2695527 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d400d84fd0031 0x115a003c007002e 0x1a00bc33b112e 0x17d434440078c96) (w 0xe642f892e8037 0x1d60af8b7f0725 0x10f2043cd4b0039 0x2d02044c1650d72)) (q (w 0x97457a8225082e 0x287c71c81f7080a 0x1efc38680790bae 0x15441bf40998caa) (w 0x1ac205dcd9b1462 0x1efc3728717008a 0x11632a87b513da 0x246205ecead0021))) (q (q (w 0xb5c46b40c180ce 0x1b4460c876081d7 0x254c0d240ef9d6e 0x3ce29c844081e3) (w 0x68a07bc2211865 0x5bc481410982de 0x31e06389068217 0x42088c51d1051)) (q (w 0x3532008c7030916 0x5d417e8333071e 0x37641f54113800e 0x52c150411f81de) (w 0x25f44d280ea825f 0x4fc19b86550f6a 0x1c27b807b00ce 0x1c1b08d36826b)))) (q (q (q (w 0x4fe27f8362826f 0x17bc183824112d5 0xdbc1e68d73125a 0xf0c00381b1094e) (w 0xcc4280893d11aa 0xccc08983df0622 0x44e003810d02ea 0x3f43018e09182d)) (q (w 0x14f41b081f903a6 0x1d0c75f40fd800e 0xe941cd8791077e 0x299c00f855308ea) (w 0x31520a1c51501e6 0x5361e6814b872e 0x14641d2839b1e61 0x3154433804d0a3e))) (q (q (w 0x1a1432f86611756 0x3f441b8143029a 0x170c50f8e39081a 0x24b442a85a50ad2) (w 0x175c306815d03d6 0x3c9c1e78983079a 0xa6a07ec0070226 0x33140b8870500ca)) (q (w 0x4ec1e9885503b2 0x1fd424a886b066e 0x1c006892d011e 0x23541b983970287) (w 0x44c086850101fa 0x7c44e640fd800e 0xbb4253836f125a 0x1c07e8113127a))))) (q (q (q (q (w 0x4d409f86c50a02 0x1ee003807b09ee 0x13407ec007081d 0x254c1b283ab0a86) (w 0x44e00385690b86 0x3403880b90335 0x58a038c00702ae 0x24740778ba70df2)) (q (w 0x35403888391732 0x266c01787f702ca 0x39c3a186e50e1a 0x1efc3de825509ca) (w 0x11cc32a80791f56 0x358446b800d125e 0x206c49c88f90ada 0x2e6003890b00f6))) (q (q (w 0x2e605c85e7127d 0x2e209ac54f1e65 0x2da05cc07b08da 0x290c2318343175a) (w 0x1efc3a187330dca 0x2de1e686551af6 0xec405cc0b90d51 0x386a09fc07b1036)) (q (w 0x16341f7883b0486 0x17cc0a3839701ce 0x19543df8743064e 0x2e4270813f01d6) (w 0x53e003807b1036 0x10740b2802900e9 0x1b9403c8f991f56 0x19543de875b0f7e)))) (q (q (q (w 0x3ac0068039029e 0x15b405c84e1027e 0x1c47c807b1036 0xd7c145814680eb) (w 0x202c6b08805064e 0x1c03a806700f6 0x1a1426e832c8173 0x10e4416413f800e)) (q (w 0x53e27980070d42 0x1c19382910719 0x8fc03e844c82b3 0x2220afc00705ee) (w 0x1b9c28981790042 0x3adc3688447157e 0x1b9412a8d7b078e 0x1ef44cd875b0f7e))) (q (q (w 0x29240af801d01a6 0x1ef43f089ed0eb6 0x232432a84e50f6a 0x56444b88cd104e) (w 0x4dc09f83970362 0x18e432084050826 0xbf40898d4d07d2 0x5d403384f30bae)) (q (w 0x40400e4021800e 0xc9c1af814703b6 0x1dd2044c007061a 0x266c48240d39bb2) (w 0x13cc46441598f7a 0x2240acc65502b2 0x1d46b081090042 0x38c28140218172)))))) (q (q (q (q (q (w 0x19c329802100f6 0x33a071c33b00ea 0x101c2b182f5016a 0x3ec0eb8a810186) (w 0x1f9c1a383610872 0x236405b85cd054a 0x241c32a87bf0e86 0x23f40dc800700ce)) (q (w 0x1ccc6248849026a 0x38c03386550f7e 0x42c05c807500f6 0x386c41d40cf8042) (w 0x6c4073823d1af6 0xc9c2f98147072e 0x2e401080cf01d6 0x3c2010c00700ea))) (q (q (w 0xe00385d70006 0x130c209806d010d 0x2ed406581e6810f 0x22c12983910586) (w 0x10c02f8a75003a 0x104c03684770356 0x3dc11081570986 0x208202fc007061a)) (q (w 0x17c60580f3165a 0x130c0f780f7044a 0x19543da89ed061a 0x2474257406d800e) (w 0x1b41a387f901de 0x7ac12a8ebf0ff6 0x1efc3a1854f1026 0x204432a87bd1336)))) (q (q (q (w 0x1c6b08805001a 0x2e603d802100ea 0x1ec05c84f31019 0x10fc11688308173) (w 0x3eac52085950a16 0x19c32981a310fe 0x1efc38686e51b1a 0x15b4003833b0caa)) (q (w 0x1ec036802e819f 0x39c03a80990a9e 0x1c01080b91f56 0x37646ff8d7a80db) (w 0x266c6c680ef123a 0x1efc3a18ebf0f7a 0x142c41340e38caa 0x65a078c00710fe))) (q (q (w 0x1b40f7883100be 0x38c078830d005e 0x194c12a8fab01ce 0x33c084854f0caa) (w 0x1d401080b90132 0x3b02036c00700f6 0x194c07186a10bce 0x1eec3d5812d0a9e)) (q (w 0x1d403680070caa 0x142c416406d8042 0x363432980b710fe 0x384a067c0070676) (w 0x7dc2ba831d155a 0xcb420285430c0a 0xd840cb852b03f2 0x1c0f785d70a7a))))) (q (q (q (q (w 0x2474714804481c7 0x354071882d1732 0x1e47d5816501ce 0x1c3437287431b1a) (w 0x19543de875b0f7e 0xc342798099121e 0xb4c06788c9000e 0x1ec2798099121e)) (q (w 0x1ed44be806d0346 0x19c01080b90caa 0x13cc067409980ea 0x1d403d80670346) (w 0x33e03680210172 0x354022839b1735 0x3afc5cc890f122a 0x342798fab02ca))) (q (q (w 0x363403c8159123a 0x19543df86e50e86 0x33c329814f000e 0x8405c806d0346) (w 0x11604c807500ce 0x153c03d86530a06 0x236408580b680db 0xcec43f850b1056)) (q (w 0x11440586530042 0x1c03d807500ce 0x19545d78e128133 0xd1c1b0832d03ee) (w 0x8bc14c40b7800e 0x1efc07487430e1a 0xbb446c86551f56 0xc3401c80b71056)))) (q (q (q (w 0xbb404c80eb001a 0x42c03688fd018e 0x1ec01080451016 0x86003807500ce) (w 0xe601084f51281 0x116270802119f9 0x18e4320814b027d 0x175c17e83e91a9a)) (q (w 0x1c0ba893d079a 0x1b604484f511aa 0x129c044856f11a9 0x8427a803900da) (w 0x1b601084f501fe 0x7dc3408f411405 0x49c13682db0662 0x1e41e6822d12ca))) (q (q (w 0x2e540ad4075800e 0x1d407384d90d02 0x281c21f4075800e 0x1d41cb80471a2e) (w 0x21fc4b2850b106e 0x15b419d822d079a 0x1e447a893500f6 0xc49685d7008a)) (q (w 0x1c03680210072 0x126414a8630808f 0x181442a8a4f07ae 0x1984433805f03f2) (w 0xbbc196840d0aea 0xd840cb81370a56 0x153c03d853d068e 0xe400185d7008a))))))) (q (q (q (q (q (q (w 0x11c46a830d00da 0xab203ac0070042 0x293c43382950932 0x302c32f8661081a) (w 0x3d0204cc5d70d0a 0x6242ab85fb0242 0x26428a801f14ce 0x7941e980910fea)) (q (w 0x23d449a807b10aa 0x1142a7806d00f2 0x1d441b8003125a 0x11c46a830d03de) (w 0x24600380390042 0x94c0f382f90195 0x6ac0218a750116 0x2f04052882102aa))) (q (q (w 0x88426f853901e6 0x2c54048805f01ee 0x1ec19681ef0436 0xc2a7806d0986) (w 0x11c46a830d0072 0x10e00380750042 0x73c3688eb7023d 0x1c243a08791056a)) (q (w 0x1b8437186e512fa 0x9ec4aa40918db6 0x2661e9812114ce 0x3cc33d82d51041) (w 0x17c07b84df0586 0xe5c0d8809910aa 0x290407381ef0086 0x20dc0488b9902ce)))) (q (q (q (w 0x11c46a830d00ea 0x1ec2eb8003125a 0x23d449a80390986 0x1142a7806d00f2) (w 0x1cfa001c0070042 0xf345218b75009e 0x24b42b4800d11aa 0x129c1768079051a)) (q (w 0xcf201cc007127a 0xe2021c4a700f2 0x11403680210006 0xe27a802101fe) (w 0x40417b82b111ed 0xbf40ed81b1068a 0xc3419385f3028e 0x18ac1b788d5127a))) (q (q (w 0x24f201cc00702ea 0x3450f88d50c22 0x1c0ba8039125a 0x1a5c17e81068073) (w 0x24b2022c00702ea 0x1142dd40479422 0x101c059404f8a5e 0x46c0d480110476)) (q (w 0x77429783611502 0x158c52f406d800e 0xb41da840711ee 0x774297804502ea) (w 0xe5c3f54075800e 0x1140368b9100ea 0x235405f81750a5e 0xc1c2928353001a))))) (q (q (q (q (w 0x1512036c0070ad2 0x2bac5c888f70156 0x1b407383470202 0xc1c29280bf02ea) (w 0x3b1c3fa81dd0ad2 0x24f400688d5079a 0x2154003852f008a 0x3446a812b1306)) (q (w 0x206401c8917009e 0x2504001890900f6 0x68201cc0070042 0xfd2022c00300f6) (w 0x169416c892d019a 0x12c430283950c66 0x18ec32f84510a86 0x34947578279072e))) (q (q (w 0x23d42b685d70d2e 0xc484807b1032 0x11448b852f0072 0x11600380211282) (w 0x11e003800d008d 0x8ac5758f4114f5 0x89c28585ff106e 0x235443f812b079a)) (q (w 0x242447a8935008e 0x206403c89410006 0x11449e82ed00f6 0x8600380210072) (w 0x51c00782430b19 0x4c40ba830d0be6 0x144081800705f6 0x8403d881b0006)))) (q (q (q (w 0x11626d83088073 0xe341c580478192 0x3d44ac88570232 0xe42d8841d00f2) (w 0x14431588d70646 0x206c002892f0006 0x54003802100f6 0x33d201cc0210866)) (q (w 0x349c027c0070262 0x1440884fd0032 0x339479389f880db 0x1b400288110d26) (w 0xdbc408406d800e 0x1b440b800500eb 0x13f400c807b00a2 0x1b600180390042))) (q (q (w 0xda40d882cb001d 0x5d418685f3028e 0x3e00382fb0262 0x256c4ac87850f6d) (w 0x24c44698d030256 0x19dc44b8a11083a 0x2334308892a8133 0x3c03f80370132)) (q (w 0xbec027850b06ee 0x1b4002807b0262 0x8427e800300a2 0x3162007c0070072) (w 0x18da027c007068a 0xadc3f08499052a 0x1ee03c8f5f011e 0x1ee03d8da91199)))))) (q (q (q (q (q (w 0x1ec4878f5f1191 0x1a4c2d88379009e 0x1c27e80050bae 0xdc04885a6809f) (w 0x234c42983230a16 0x3d7c07a809b015a 0x1c03c80051422 0x15544a585a680f7)) (q (w 0x213c02188cd0646 0x1ec49584a70c36 0x1ee0038079000a 0x13c03d81d11229) (w 0x1440368005001e 0xe401084fd0006 0xccc0a683308007 0x99c0038175021a))) (q (q (w 0xea47aa400f8006 0xe632380028043 0xc27b86470d89 0x1b600386c0809f) (w 0x1860088a5100c1 0x2c142028ca90b41 0x1642be8603049a 0x15a40ec80610652)) (q (w 0x43403680810092 0xdf2024c0070b4a 0x122030c0070436 0x199c2a7869d0676) (w 0x204030801d0006 0x126003810d00da 0x29ac2e0866b08a5 0x20dc024893d094e)))) (q (q (q (w 0x266c79386f1125a 0x4643a18a050f56 0x1f343e788550fea 0x6643ab87d10f96) (w 0x260c1e689a50c8e 0x13fc0c040498006 0x99c007804f0092 0xba4477400f8006)) (q (w 0x24c1d6857c8093 0x5d40018667060e 0x6ec088404f800e 0x1c10d8a7880c3) (w 0x104c0418e6080db 0x254026815f003a 0xd1c1c8867103aa 0x1fe00382fd02ea))) (q (q (w 0x20617481010621 0x2aec3ae866918a1 0x3d6460a80291792 0x1fc3fa8b570952) (w 0xcec44b812310aa 0x11c441b83cd0006 0x3c01c8113125a 0x2ec42a4029800e)) (q (w 0xe9c03f899b0fa2 0x35045ab87310e66 0xa40b2819318de 0x24b449a833b112e) (w 0xf3400780030226 0xf3406c8039106e 0x14841d4811c8053 0xc333869d0052))))) (q (q (q (q (w 0xe449e8039122e 0x129c4c7892c8053 0xc1c043835280ff 0x20dc1c8807f0ad2) (w 0x3e41e68855028a 0x245c01484a70006 0x242427980070072 0x57426040298072)) (q (w 0x20e007802900ff 0xb72040c0070101 0xfbc0b283970e06 0x2edc0eb87390db6) (w 0x4ac4c183cd10aa 0x3502043c007068e 0xc095808717b2 0x20c1e6800f0052))) (q (q (w 0x18ac00740838072 0x21e01c892d0052 0x12ac17885ef0c2d 0x5943fa85a10dc2) (w 0x104032840700ae 0xb414f8105048e 0xd4c2e7846b0bd6 0x15a41838093009e)) (q (w 0x5d40018667010e 0x24f4014800f0256 0xa600380390106 0x25940b381e9087d) (w 0xcec44b822d01b2 0xb600383cd00f2 0x3c7447b85770101 0x1343018ea51c12)))) (q (q (q (w 0x6b41bb80fd19ae 0x254c2e185a501ba 0x1a74016892d0ad2 0xd1c00186670ada) (w 0xcec43f803909e6 0x1c007815d0052 0x3a020c039106e 0x10449e80290086)) (q (w 0x10601c84f3122e 0xa402080210005 0x7fc024801c8043 0x151c5ed8d4b09e2) (w 0x130c2d280dd00da 0x8c2021c0070ad2 0x1b944be8ae50036 0x1e443c280e901da))) (q (q (w 0x24f45358381150e 0xcec44b81fd0086 0x3c0c6802900f2 0x24b402080030a42) (w 0x3fc01c89090042 0x168200dc0391212 0x860458055085a 0x106270815d0341)) (q (w 0x9a2021c00f0036 0x59474386db0bde 0x942024c3cd0256 0x3824010859d160a) (w 0x16400840219252 0x12f401086030c02 0x215403981d70fea 0x57419d8e77079a)))))))) (q (q (q (q (q (q (q (w 0x1b41a3812b00f2 0x245c27085690b4a 0x6c7af892d0086 0x1c01c8029001e) (w 0x3a9c1cb87028043 0x1cc7b287f508d2 0x4ac33383cd0d36 0x21540eb8531068e)) (q (w 0x24f403c82ed0796 0x245c0098021000e 0x3c00d80030086 0x122010c0390052) (w 0x3d7c49685a500f2 0xe4014800f0036 0x10c062893c8087 0x6c0958021106e))) (q (q (w 0x3c00180290072 0x1c086812e801f 0x84c14988408037 0x1c121832704e2) (w 0x4404680628043 0x1bc12480b50862 0xd1c0d4817d009a 0x1c0a981d70a62)) (q (w 0xcdc0a181468023 0x6c4848373072e 0xe400788d5021a 0x13fc00c4029800e) (w 0x3c46a801b0052 0x9ba014c0391032 0x24f402980970526 0x23dc20e802105fa)))) (q (q (q (w 0x2040ed8909072e 0x5d419380890be6 0x2354006892d061a 0x1c0148039001e) (w 0x1fd410486a48087 0x2154038805f0bc2 0xcb402683971bc6 0x130c021815d0ce2)) (q (w 0xc27989170052 0x235418682ef001a 0x1c1a3800f0072 0x1b9c0bb81ba8093) (w 0x147428b8111073a 0x13e1e987511bc6 0x34fc28a81c50e15 0x1c402f87f51816))) (q (q (w 0x1240fb804f10aa 0x24d441b834705de 0x10c0ae830d11ea 0xc006892d007a) (w 0x3c46a84f3122e 0x12600380390052 0xbfc10382e70c15 0x3412980f70bb6)) (q (w 0x18ca02ac007061a 0xcb416786350ae6 0x9fc28882f901ee 0x1084511849900aa) (w 0x3a45d38119007e 0x290442a87f501ce 0x378c35281671732 0x6341d485210122))))) (q (q (q (q (w 0x24d4333869d0092 0x10c03c830d11ea 0xa4261800d125a 0x235448484f3122e) (w 0x1c0018039001e 0x332a01fc039127a 0x17c4647803d00c2 0xbb42538141094e)) (q (w 0x23d449a8003007e 0x34496804300f2 0x235448484f3122e 0x1c01c8029001e) (w 0xfc0208028807f 0x4408788f68083 0x75c3b68531061a 0x7243804011800e))) (q (q (w 0x75c2988d2102e6 0x16447080070026 0x4c1108eab0022 0x24b4186834705de) (w 0x10c03c815d001a 0x2354014803f09c2 0xe40208917001e 0x6144334011800e)) (q (w 0xbac066829c8093 0x72c1a7804880ab 0x8840268eab03ba 0x72469a808a8093) (w 0x2ac05880d1060a 0xbfc1968eed054e 0x4c74d8049042e 0x3c01c88d5061a)))) (q (q (q (w 0x77425e802902ba 0x256408c8025000e 0x4441b80550fea 0xc2b68a8d10aa) (w 0xa4021807911ea 0x34496803f083a 0x10448b800f11aa 0x2d22009c0070072)) (q (w 0xcb442a81f7024a 0xe5c41b83470022 0xac39e8b9b08ce 0x15b4009893d05da) (w 0x1e418688f50006 0x2354006892d0086 0xa401c803f001e 0x3e6e8800d800e))) (q (q (w 0x1852008c4f50019 0x5d409882fb029a 0x1c008800d118e 0x444638901005a) (w 0x3c00680050ada 0xe5c1e6813a8023 0x4c417d81750c2a 0x3428080051022)) (q (w 0x14040088805000e 0xbdc1584013801a 0x9600380590682 0x4c1cb825b0021) (w 0x4c417d81750c2a 0x209a009c007001a 0xdbc46986bb004a 0x4c46688c9083a)))))) (q (q (q (q (q (w 0x18541bb84fd003a 0x5d409882fb0102 0x3400280110006 0x3c9c4084013800e) (w 0x4400680050a02 0x441e689490026 0x942808804804b 0x7ec6ff4029801a)) (q (w 0x111c2e381bb18aa 0x1dc4ac85fb0ec2 0x1e44fe803d0b2e 0x225c458802d883a) (w 0xc00288cd119e 0x3401280130022 0x16c1c540118052 0x1fe43fd83470eda))) (q (q (w 0x107401e86bb009e 0x7ac6e888131022 0x76c28080050006 0x440068323061a) (w 0x8400e4013800e 0x76c0ba85f30102 0x1c0068323061a 0xe2c03588488043)) (q (w 0x23640c68347009e 0x2122012c0070346 0x12040488de30b4e 0x1e401e80251056) (w 0x1c46c81a31202 0x26c056802c804b 0x8400980250053 0xc340ed85b109ea)))) (q (q (q (w 0x3400280110646 0x213a01cc0070006 0x4941c6838b008e 0x9401c826b0232) (w 0x76c00280030026 0x8419184f5061a 0x1c008800d0b62 0x3417d8020804b)) (q (w 0xe2c0fb82ba8043 0xc2c07383750073 0x13d4480890705da 0xc8c0128079000a) (w 0x440078021001a 0xa4495400f800e 0xd1c01c4029800a 0xe6003832307ca))) (q (q (w 0xbb425383bd006e 0xc00980790052 0x9400780050042 0x882007c00d0022) (w 0x39f40e6838b008a 0x1e420e8a8d1096 0x13d447e8019121e 0x76c00285b109fa)) (q (w 0x840068323061a 0x4e003800f0022 0x3427a800f0a19 0xeec07281cc804b) (w 0x27d44f283c10ff6 0xa600380051022 0x119a01bc2ed1ecd 0x211440e802b0e7a))))) (q (q (q (q (w 0x2d7a015c2ed109e 0x1d0457383f3044a 0x169c37086e30e12 0x1e401c80370056) (w 0xbb4002856d0052 0xc340ed80251f26 0x140400780130646 0x440108003001a)) (q (w 0x3bc6f34003800e 0xc42006c7431336 0x1c18c400f800e 0x4e003832c8023) (w 0xd1a010c0070661 0x1c0804025800e 0xae00381148053 0xc3a01bc0070619))) (q (q (w 0x1c1b04039800e 0xfe00389b4807b 0x27e2020c00706d9 0x1c1ba4043800e) (w 0x11e003837a808b 0x6c2024c0070709 0x1c1d9404f800e 0x26003800880ab)) (q (w 0x7d202bc0070b25 0x1c1dd4059800e 0x17e003823880b7 0xffa030c00707c9) (w 0x1c2154063800e 0x1ae003843880cb 0x123a036c0070715 0x1c131406f800e)))) (q (q (q (w 0x1de003859880e3 0x169a040c00704f1 0x1c0f84083800e 0x2260038258810f) (w 0x174a046c0070605 0x1c1454093800e 0x25e0038606812b 0x142a04cc0070c11)) (q (w 0x1c19b409b800e 0x2ae0038322814b 0x7ca056c0070219 0x1c09840b1800e) (w 0x2d600383328167 0xba05bc00706d1 0x1c013402f800e 0x2e60038210804f))) (q (q (w 0xdca05dc007064d 0x1c10740bf800e 0x31e0038116818b 0x2a2064c00706bd) (w 0x1c08740a9800e 0x33627c893c800f 0x27d2067c4331281 0x12d404240d18782)) (q (w 0x2efc05140858196 0x2c625a80b08147 0x28c00184f70cf1 0x191c5ee40a38006) (w 0x273a06ac0030197 0xc38e80031006 0x35c034800881b3 0x13b40118161032a))))))) (q (q (q (q (q (q (w 0x1ce436d89431a76 0x235442a81230dae 0x32f4051889701b2 0x35844e740098006) (w 0xc5ee40238006 0x1540ea83d680d3 0xc4a084c30a7a 0x5940008b9281af)) (q (w 0x376413e87130c4a 0x1ccc3728bad17be 0xfbc1cd8a43052e 0x3bc6084001879a) (w 0xfbc52180010f22 0x39042a94001879a 0x43e7899b002e 0x1a449a80d7106e))) (q (q (w 0x61e683ef072e 0x5c076819f1395 0x32c43fa40179336 0x14f401e805503aa) (w 0x266c5d68017106e 0x1cf43a089630dbe 0x1a44a080010e72 0x8c46a8935079a)) (q (w 0x28c02b88970986 0xc29980030012 0xf429e80548003 0x465e40098006) (w 0x6c68440018006 0x17c00e40238006 0x378c38e40558126 0x2ec0648055072e)))) (q (q (q (w 0xc01b802300ae 0xa4015801c80bf 0x2ec064806d00d3 0xc0ab802300ae) (w 0x2e4007402380be 0xa4036400f8056 0x3240078b15003a 0x6c40c80570176)) (q (w 0xc00080370046 0x90c02780548003 0x314110835b047a 0x14ca02ac0bb006e) (w 0x1b2000c0030002 0x3c00e802902a2 0xa601b80bb0192 0x32f202fcf3d009d))) (q (q (w 0x179c000c0030002 0x11944a580ee8147 0x2eb400b40c998c2 0x1cf43a089630dbe) (w 0x49c39640178e72 0xb8407780c90f12 0xf3400b8a4318c2 0x20dc035869e8193)) (q (w 0x24d44918cfd0192 0x183435080a311aa 0x32f40018001112e 0x8c65b40018006) (w 0x15c40c40238006 0xa400d8023122e 0xc29980030002 0x6e05c80208003))))) (q (q (q (q (w 0x860498095003a 0x24c00e802b0035 0x7627a80008037 0xc47f864d00a1) (w 0x9d2000c001003a 0xc491801d80ce 0xa605a88708047 0x8d422386f51895)) (q (w 0x12a43bb8993057a 0xa1420e86a704f6 0x138428c851f149e 0x20dc49a833b112e) (w 0x442a8133079a 0x26c42a81331982 0x15e00080670052 0x4e4582804f0041))) (q (q (w 0x12643fa854103b2 0x33143c285551962 0xa4056806700ae 0x19c40c80030002) (w 0x8c32680010132 0x7449e40218002 0x431580010042 0x13401c808c803b)) (q (w 0xc5c10580c7009e 0x1fd4254856e8043 0x19c49680210a82 0xc0008029003a) (w 0x404c80671032 0x74033893c803b 0x8c32680010132 0x7600088650002)))) (q (q (q (w 0x13a010c0670131 0x2a405f813d00de 0x264010881911aa 0x7606a801d0002) (w 0x8f4121804f0035 0x1fc00e401b8176 0x2cc0ce401d8002 0x74010c0991baa)) (q (w 0x249c00b80328047 0x102c1e686d71062 0xcec44b80050c56 0xcfc04d80010256) (w 0x2cc00280010046 0x1d940174017803a 0x8e01b805907c2 0x1a4121807d04ed))) (q (q (w 0x377418080230092 0x24bc01b8b61090e 0x2cc00288d711f2 0x4059819d0506) (w 0x1b2402581b68047 0xaf43bb84470dea 0x13a402e84a90942 0x9ec42989611326)) (q (w 0xf041108119090e 0x20d459b835506b2 0x22401b801b018a 0x24c4495893f11a6) (w 0x2cc002802311e2 0x7427080170042 0x140436a40178002 0x5c00e80030043)))))) (q (q (q (q (q (w 0xd52011c00110ca 0x46411e84e91d3a 0xdc036841d00b2 0xc012891b1196) (w 0xa605980050c9a 0x246c417841d0d75 0xa4019c64d0006 0x5c00e8001000a)) (q (w 0x177c10f40178046 0x190c09b8013000e 0xf429e80090c76 0x1f3a003c1d30006) (w 0x20dc4d287d1001a 0x24d44c18855000e 0x4033803f127a 0x2141688b60800f))) (q (q (w 0xbe4052803719ae 0x3405880f2801b 0x160c0478be90fea 0xc03380bf009e) (w 0x5a40b68a4e801b 0x327c0378b2910aa 0xd4018800d125a 0x11c027821f0076)) (q (w 0xdc05280bf012e 0x206401f800711aa 0x7ac04c8067127a 0x1e0018001002e) (w 0x3600188fb1281 0xb8c1d286731429 0x7c1cd8e48803b 0xf1c389401f94ce)))) (q (q (q (w 0xb6c388402387a2 0x14641cd8b1d0e26 0x7400f851f0ce6 0x1c4c6228ebe803f) (w 0x74011801d18ae 0x8e49a88f502d6 0x354003807f0001 0x7947488632800f)) (q (w 0x88414a8b4f05a2 0x126403180770102 0x1e142a985550a2a 0x1f4c01b8b61198a) (w 0x23c0358043100a 0x205c40886931e4e 0x5c00080990a02 0x2014c007000a))) (q (q (w 0x17a404140399b52 0x2ac03c802f0077 0x1449788d701ea 0xb1c6ff801e807f) (w 0x19dc00e80910c4a 0x23344138079013e 0xfea00ec897119e 0x2c441f08355044a)) (q (w 0x7dc08c821f009e 0x11403680470022 0x2ac01b815d09c2 0xe5c020401f8006) (w 0x18c1e0821f18aa 0xac03484d900b6 0x1a4c035801d003e 0xfc03d8003000a))))) (q (q (q (q (w 0x5c00080290072 0x84003401d800e 0x233200fc003003a 0x219444b88cf005a) (w 0x1fb43f1802c8043 0xb0c1668f010fde 0xc404e83c106aa 0x46462a8b11006a)) (q (w 0x11c0368397043e 0x9403080590022 0x8401b80ab0066 0x4270801f02ba) (w 0x740038005002e 0x28440c40078006 0x5e07588d48023 0x249200ec1c1000d))) (q (q (w 0x7e0018923110e 0x145403882af01a5 0x1e1436885530ec2 0x172c12f84a50e72) (w 0x2a3a010c0c5131e 0x20dc010892d014e 0x19c03588f5126a 0x183435080bb001a)) (q (w 0x138400e8017000e 0x21c56840218002 0x19c1cb836f125a 0xbb40088099017e) (w 0x1ac0118836804b 0x84012800d00ce 0x5c003860d0d42 0x35400084e1003a)))) (q (q (q (w 0x141b7891a801b 0x140403a40178006 0x293c0174021800a 0x3141aa84a70442) (w 0x1446680370036 0x183400a836f0166 0x1c006801d0042 0x4010801500f6)) (q (w 0x5600680070c1a 0x3400a864d002d 0x3d044b64007800e 0x350421286db0466) (w 0x4ac20e8bb712be 0x244446e8019079a 0x20b4002890f09c2 0x245c349806b001b))) (q (q (w 0x1c48c80010182 0x2a3401d884a802b 0x2ac10a8079083a 0x138400c80151192) (w 0x30448b8005121e 0x245400389190002 0x2240064015800e 0x406089171232)) (q (w 0x34405b400d800e 0xbb430681810056 0x243c00688c9042a 0x30448b8919000a) (w 0x1c00a800109c2 0x7dc08c886c802f 0xbb400b804500da 0x3446480ab042a))))))))) (q (q (q (q (q (w 0x246400a84e10032 0x1c00080c1122e 0xc003890d0c9a 0x427988fe8003) (w 0x13f400f40078006 0x191c000800709c2 0x3627e8000800f 0x1e00180071246)) (q (w 0x19405e40158c92 0x200bc6970a6e 0x9c484401989e6 0x153c06786970032) (w 0x1c32680150002 0x400a80cc8037 0x1a00dc01b120e 0x13fc000401d8c9a))) (q (q (w 0x8600a8819003f 0x1a5c01e89d7002d 0xc05d82f2802f 0x8c00e89408047) (w 0x54000801b09c2 0x9674a80548047 0x1ce436d86250ce9 0xf4c6718677013e)) (q (w 0x3c0128855024a 0x20dc0a488d5006e 0x14bc040806b055e 0x42a780cf0d2e) (w 0xc47a893509c2 0x8400a8023003a 0x75c00b401d8036 0x1a7c0018148802f)))) (q (q (q (w 0x235427080070002 0x6a011c01b002a 0x9e01080151656 0xdc3168c3900e5) (w 0x128c5f4402987c2 0x2c14656888d0116 0x77417c80af1d36 0xf8400b8037097a)) (q (w 0x80c208402b8006 0x1c4c6ff86ad178a 0x281c48e402d878e 0x27c01640319c16) (w 0xc4003801b0cee 0x20dc01587f50052 0x14bc0408017055e 0x57447a89350d2e))) (q (q (w 0x1c0118001004e 0x74010801500f2 0x13f400a80070d3e 0x5449e40078002) (w 0x1e00084fd000e 0x6447f80510811 0x6447f864d0006 0x35a440740178006)) (q (w 0x25bc3e88733003e 0x232c00283cd1236 0x5400b80071246 0x13f417940058006) (w 0x5400b84e10002 0x193400240198006 0x42a78019019e 0x1d9400b4005802a))))) (q (q (q (q (w 0x2ec007802510aa 0x7c0088005006e 0x54000854f019e 0x2844003400f802e) (w 0x4940704019802e 0x316c31e401b802e 0x18fc39e86850dbe 0x13c74c83f30c72)) (q (w 0x93c2518f3d0782 0x1c306800b02a6 0x14000852f006e 0x3d040b3400b8006) (w 0x1d0c3728b9b1d7e 0x243ae8129106e 0x10142688b3d16a6 0x4403c88f5126a))) (q (q (w 0x42a780cf003e 0x54255800f002e 0xf46954009800e 0x173c06f401d8006) (w 0x1c009868503ee 0x42978005006e 0x3a420f802c8043 0x63c02982af0052)) (q (w 0x20dc0108397009e 0x24d400481ed003a 0xbc005806911ea 0x6449680050036) (w 0xbb4306827300f2 0x1c3fa84ab01b6 0x14bc00f80111246 0x3c00b854f019e)))) (q (q (q (w 0x2600180150002 0x173c08c805f0d0d 0x1401b8b2116a6 0x7600384ab00f2) (w 0x19fc1cb85cf0565 0x7420281ed0d06 0x1fd425580090aca 0x6c017800b00d2)) (q (w 0x1e400c892d000a 0x1c176860d04e6 0x14bc00f8011001e 0x5c000854f019e) (w 0x3cf2004c003002a 0xe5c0278b9b18c6 0x760028037000e 0x1c245e2873f1b81))) (q (q (w 0x2d241308c270252 0x4c41b81f70062 0x1a4004801d0186 0x24b400d802f0016) (w 0xbb413980790032 0x14bc00f8011001e 0x1834000854f019e 0x1401b8017000e)) (w 0x5449188f5126a 0x3400180cb0006 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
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
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  intro h16 h28 h32 h36 h44 h47 h52 h58 h63 h64 h106 h108 h123 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have good : Claims4 f s2695527 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3922,(R u1 Z3 1),(R u1 Z3 1)⟩,Z898,(R u101 (R u65 Z1703 65) 101),Z2838⟩,⟨⟨Z178,Z4007,Z178,Z178⟩,(R u85 Z1061 85),(R Z1983 u47 47),(R Z3206 u122 122)⟩,⟨⟨(R u106 Z495 106),Z4126,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1227,(R u108 (R u106 Z2265 106) 108),Z3505⟩,⟨Z650,(R u21 Z1455 21),(R Z2593 u122 122),Z3749⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3942,(R u1 Z36 1),(R u1 Z36 1)⟩,Z933,(R u36 Z1775 36),Z2889⟩,⟨⟨Z291,Z4028,Z291,Z291⟩,(R u85 Z1107 85),(R u36 Z2022 36),(R (R Z3315 u96 96) u127 127)⟩,⟨⟨Z517,Z4144,Z517,Z517⟩,Z1315,Z2345,Z3563⟩,⟨Z703,(R u32 Z1512 32),(R Z2645 u123 123),Z3823⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3964,(R u1 Z89 1),(R u1 Z89 1)⟩,Z969,(R (R (R u36 Z1844 36) u44 44) u52 52),(R u121 Z2943 121)⟩,⟨⟨(R Z379 u16 16),Z4048,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u21 Z1144 21),(R Z2060 u100 100),Z3341⟩,⟨⟨Z543,Z4165,Z543,Z543⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2379,Z3618⟩,⟨Z762,Z1553,Z2700,Z3866⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3985,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1015 u28 28) u52 52),(R u37 Z1913 37),(R u121 Z3138 121)⟩,⟨⟨(R u65 Z446 65),Z4087,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u32 Z1191 32),Z2170,Z3436⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1423,(R u108 Z2474 108),Z3663⟩,⟨Z816,Z1596,Z2796,Z3902⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3927,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z908,(R u36 Z1728 36),(R Z2856 u127 127)⟩,⟨⟨(R Z189 u100 100),Z4011,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u85 Z1066 85),(R u101 Z1988 101),(R (R u63 (R (R (R Z3232 u47 47) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z499,Z4130,Z499,Z499⟩,(R Z1233 u96 96),(R (R (R Z2299 u41 41) u47 47) u61 61),Z3512⟩,⟨(R Z669 u69 69),(R u85 Z1481 85),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3760⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3948,(R u1 Z44 1),(R u1 Z44 1)⟩,Z943,Z1808,Z2901⟩,⟨⟨(R Z326 u5 5),Z4032,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1111 85),(R u36 Z2029 36),Z3320⟩,⟨⟨Z521,Z4149,Z521,Z521⟩,Z1325,(R u106 Z2362 106),Z3570⟩,⟨Z720,(R u32 Z1516 32),Z2677,Z3828⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3971,(R u1 Z99 1),(R u1 Z99 1)⟩,Z979,(R u101 Z1889 101),(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z401,Z4056,Z401,Z401⟩,(R u85 Z1159 85),(R u121 Z2102 121),Z3390⟩,⟨Z547,Z1369,Z2426,Z3635⟩,⟨Z772,(R u32 Z1558 32),(R u101 (R u85 Z2742 85) 101),Z3881⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3991,(R u36 Z150 36),(R u36 Z150 36)⟩,Z1020,(R u101 Z1936 101),(R u58 Z3177 58)⟩,⟨⟨Z460,Z4091,Z460,Z460⟩,(R u32 Z1197 32),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3451⟩,⟨(R u108 Z598 108),Z1430,(R u121 Z2516 121),Z3670⟩,⟨Z830,(R (R Z1604 u96 96) u127 127),Z2802,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3933,(R u65 Z23 65),(R u65 Z23 65)⟩,Z923,Z1757,Z2869⟩,⟨⟨Z247,Z4017,Z247,Z247⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1998 101),(R u63 (R (R (R Z3237 u47 47) u59 59) u61 61) 63)⟩,⟨⟨(R u106 Z503 106),Z4135,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u121 Z1271 121),(R u101 Z2322 101),Z3519⟩,⟨Z681,(R u85 Z1490 85),Z2626,Z3764⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3954,(R u65 Z64 65),(R u65 Z64 65)⟩,Z953,(R Z1812 u100 100),Z2908⟩,⟨⟨Z335,Z4040,Z335,Z335⟩,(R u21 Z1130 21),Z2045,Z3325⟩,⟨⟨Z530,Z4154,Z530,Z530⟩,(R Z1336 u122 122),(R u106 Z2368 106),Z3578⟩,⟨Z724,Z1536,Z2684,Z3832⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3976,(R u1 Z104 1),(R u1 Z104 1)⟩,Z983,(R u101 Z1895 101),(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z405,Z4060,Z405,Z405⟩,(R u85 Z1169 85),(R u108 (R u106 Z2145 106) 108),Z3417⟩,⟨Z554,Z1378,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3645⟩,⟨Z776,(R u63 (R u32 Z1562 32) 63),Z2764,Z3886⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3999,(R u36 Z157 36),(R u36 Z157 36)⟩,Z1037,(R u101 Z1941 101),Z3192⟩,⟨⟨Z473,Z4095,Z473,Z473⟩,(R u32 Z1202 32),(R Z2222 u123 123),Z3460⟩,⟨Z612,Z1440,Z2579,Z3719⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R u63 Z2811 63),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3937,(R u65 Z31 65),(R u65 Z31 65)⟩,Z928,(R u36 Z1770 36),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z287,Z4024,Z287,Z287⟩,(R u21 Z1081 21),Z2011,Z3307⟩,⟨⟨Z512,Z4139,Z512,Z512⟩,Z1282,Z2333,Z3525⟩,⟨(R Z692 u16 16),(R u32 Z1501 32),Z2639,Z3791⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3959,(R u65 Z69 65),(R u65 Z69 65)⟩,Z959,(R (R (R u36 Z1839 36) u44 44) u52 52),(R u121 Z2939 121)⟩,⟨⟨Z346,Z4044,Z346,Z346⟩,(R u21 Z1140 21),Z2052,Z3333⟩,⟨⟨Z538,Z4158,Z538,Z538⟩,(R Z1340 u122 122),(R u106 Z2372 106),Z3614⟩,⟨Z755,Z1546,(R Z2696 u100 100),Z3861⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3981,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1010 u28 28),Z1905,(R u108 Z3097 108)⟩,⟨⟨(R u1 Z417 1),Z4083,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1182,(R u108 (R u106 Z2156 106) 108),Z3428⟩,⟨Z558,(R Z1391 u123 123),(R u108 Z2467 108),Z3656⟩,⟨Z808,(R u63 Z1571 63),Z2791,Z3898⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4003,(R u36 Z161 36),(R u36 Z161 36)⟩,Z1041,(R u37 Z1961 37),Z3199⟩,⟨⟨Z488,Z4099,Z488,Z488⟩,Z1218,(R u108 Z2255 108),Z3495⟩,⟨(R Z644 u5 5),(R Z1445 u96 96),(R Z2588 u122 122),Z3733⟩,⟨Z894,(R u37 (R u1 Z1666 1) 37),(R u63 Z2823 63),Z3918⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3923,(R u1 Z6 1),(R u1 Z6 1)⟩,Z899,(R u101 (R u65 Z1704 65) 101),Z2839⟩,⟨⟨Z179,Z4008,Z179,Z179⟩,(R u85 Z1062 85),(R u101 Z1985 101),(R Z3207 u122 122)⟩,⟨⟨Z496,Z4127,Z496,Z496⟩,(R Z1229 u96 96),(R u108 (R Z2274 u100 100) 108),Z3506⟩,⟨Z657,(R u21 Z1461 21),Z2594,Z3756⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3943,(R u1 Z37 1),(R u1 Z37 1)⟩,Z934,Z1782,Z2894⟩,⟨⟨Z293,Z4029,Z293,Z293⟩,(R u85 Z1108 85),(R u36 Z2023 36),Z3317⟩,⟨⟨Z518,Z4145,Z518,Z518⟩,Z1317,(R Z2354 u42 42),Z3564⟩,⟨Z705,(R u32 Z1513 32),(R Z2646 u123 123),Z3824⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3965,(R u1 Z90 1),(R u1 Z90 1)⟩,Z970,(R u37 Z1873 37),(R u121 Z2944 121)⟩,⟨⟨Z391,Z4051,Z391,Z391⟩,(R u85 Z1156 85),(R u121 (R u106 Z2093 106) 121),Z3378⟩,⟨Z544,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2412,Z3619⟩,⟨Z763,(R u32 Z1554 32),(R u37 (R u21 Z2710 21) 37),Z3868⟩⟩,⟨⟨⟨Z139,Z3986,Z139,Z139⟩,Z1016,(R u101 Z1932 101),(R u121 Z3150 121)⟩,⟨⟨(R u65 Z447 65),Z4088,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u32 Z1193 32),(R (R (R (R Z2191 u41 41) u44 44) u47 47) u59 59),Z3437⟩,⟨(R (R Z589 u28 28) u44 44),Z1424,(R u108 Z2478 108),Z3665⟩,⟨Z818,(R (R Z1601 u96 96) u127 127),Z2797,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3930,(R u65 Z19 65),(R u65 Z19 65)⟩,Z920,(R Z1737 u42 42),(R Z2858 u127 127)⟩,⟨⟨(R Z191 u100 100),Z4012,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u85 Z1068 85),(R u101 Z1995 101),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u106 Z500 106),Z4131,(R u106 Z500 106),(R u106 Z500 106)⟩,(R Z1234 u96 96),(R u101 Z2310 101),Z3514⟩,⟨(R Z670 u69 69),(R u85 Z1482 85),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3761⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3951,(R u1 Z45 1),(R u1 Z45 1)⟩,Z944,Z1809,Z2903⟩,⟨⟨Z331,Z4034,Z331,Z331⟩,(R u85 Z1112 85),(R u36 Z2030 36),Z3321⟩,⟨⟨Z522,Z4150,Z522,Z522⟩,Z1326,Z2365,Z3572⟩,⟨Z721,Z1525,Z2678,Z3829⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3972,(R u1 Z100 1),(R u1 Z100 1)⟩,Z980,(R u101 Z1890 101),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z402,Z4057,Z402,Z402⟩,(R u85 Z1166 85),(R u121 Z2106 121),Z3394⟩,⟨Z548,Z1372,(R Z2429 u127 127),Z3639⟩,⟨Z773,(R u32 Z1559 32),(R u101 (R u85 Z2745 85) 101),Z3883⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3992,(R u36 Z151 36),(R u36 Z151 36)⟩,Z1022,(R u101 Z1937 101),Z3178⟩,⟨⟨Z462,Z4092,Z462,Z462⟩,(R u32 Z1199 32),(R u108 Z2203 108),Z3452⟩,⟨(R u108 Z600 108),Z1434,Z2537,Z3680⟩,⟨(R u21 (R u1 Z836 1) 21),(R u32 (R (R Z1627 u16 16) u28 28) 32),Z2803,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3934,(R u65 Z25 65),(R u65 Z25 65)⟩,Z924,(R u106 Z1758 106),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R Z270 u5 5),Z4018,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1076,(R u101 Z1999 101),Z3301⟩,⟨⟨(R u106 Z504 106),Z4136,(R u106 Z504 106),(R u106 Z504 106)⟩,(R u121 Z1274 121),Z2325,Z3521⟩,⟨Z688,(R u85 Z1493 85),Z2627,Z3784⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3956,(R u65 Z65 65),(R u65 Z65 65)⟩,Z954,(R Z1813 u100 100),Z2909⟩,⟨⟨Z336,Z4041,Z336,Z336⟩,(R u21 Z1131 21),Z2046,Z3326⟩,⟨⟨Z531,Z4155,Z531,Z531⟩,(R Z1337 u122 122),Z2369,Z3579⟩,⟨(R (R Z747 u16 16) u47 47),Z1543,Z2686,Z3854⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3977,(R u65 Z116 65),(R u65 Z116 65)⟩,Z985,(R u101 Z1896 101),Z3052⟩,⟨⟨Z406,Z4061,Z406,Z406⟩,(R u85 Z1170 85),(R u108 (R u106 Z2147 106) 108),Z3420⟩,⟨Z555,Z1384,(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),Z3649⟩,⟨Z804,(R u63 (R u32 Z1563 32) 63),Z2765,Z3895⟩⟩,⟨⟨⟨Z158,Z4000,Z158,Z158⟩,Z1038,Z1957,Z3193⟩,⟨⟨(R Z481 u42 42),Z4096,(R Z481 u42 42),(R Z481 u42 42)⟩,Z1205,(R u108 (R u106 Z2250 106) 108),Z3465⟩,⟨Z618,(R Z1441 u96 96),Z2580,Z3721⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2813,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3938,(R u65 Z32 65),(R u65 Z32 65)⟩,Z929,(R u36 Z1771 36),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z288,Z4025,Z288,Z288⟩,(R u85 Z1103 85),(R u36 Z2016 36),(R (R Z3312 u96 96) u127 127)⟩,⟨⟨Z513,Z4141,Z513,Z513⟩,Z1288,Z2339,Z3545⟩,⟨(R Z694 u16 16),(R u32 Z1503 32),(R Z2641 u123 123),Z3792⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3961,(R u65 Z71 65),(R u65 Z71 65)⟩,Z962,(R (R u36 Z1840 36) u44 44),(R u121 Z2940 121)⟩,⟨⟨(R Z352 u69 69),Z4045,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1141 21),Z2053,Z3335⟩,⟨⟨Z539,Z4159,Z539,Z539⟩,Z1341,(R u106 Z2373 106),Z3615⟩,⟨Z756,(R Z1547 u96 96),(R Z2697 u100 100),Z3862⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3982,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1011 u28 28) u52 52),(R u37 Z1906 37),(R u108 Z3098 108)⟩,⟨⟨(R u65 Z434 65),Z4084,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u32 Z1187 32),(R u108 (R u106 Z2158 106) 108),Z3432⟩,⟨Z560,(R Z1392 u123 123),(R u108 Z2468 108),Z3658⟩,⟨Z810,(R u63 Z1572 63),Z2792,Z3899⟩⟩,⟨⟨⟨Z172,Z4004,Z172,Z172⟩,(R u21 Z1044 21),(R u37 Z1962 37),Z3200⟩,⟨⟨(R u106 Z489 106),Z4100,(R u106 Z489 106),(R u106 Z489 106)⟩,Z1220,(R u108 Z2259 108),Z3496⟩,⟨Z645,(R Z1446 u96 96),(R Z2589 u122 122),Z3742⟩,⟨Z895,(R u37 (R u1 Z1672 1) 37),(R u63 Z2824 63),Z3919⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3924,(R u1 Z9 1),(R u1 Z9 1)⟩,Z901,Z1712,Z2842⟩,⟨⟨Z181,Z4009,Z181,Z181⟩,(R u85 Z1064 85),(R u101 Z1986 101),(R Z3209 u122 122)⟩,⟨⟨Z497,Z4128,Z497,Z497⟩,(R Z1230 u96 96),Z2276,Z3508⟩,⟨Z660,(R u85 Z1475 85),Z2613,Z3758⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3944,(R u1 Z39 1),(R u1 Z39 1)⟩,Z936,Z1785,Z2897⟩,⟨⟨(R Z298 u69 69),Z4030,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1109 85),Z2025,Z3318⟩,⟨⟨Z519,Z4146,Z519,Z519⟩,Z1319,(R u106 Z2356 106),Z3566⟩,⟨Z718,(R u32 Z1514 32),Z2674,Z3825⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3967,(R u1 Z91 1),(R u1 Z91 1)⟩,Z971,(R u37 Z1879 37),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z396,Z4052,Z396,Z396⟩,(R u85 Z1157 85),(R u121 (R u106 Z2096 106) 121),Z3384⟩,⟨Z545,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2417,Z3620⟩,⟨Z768,(R u32 Z1556 32),(R u37 (R u21 Z2716 21) 37),Z3875⟩⟩,⟨⟨⟨Z141,Z3989,Z141,Z141⟩,Z1017,(R u101 Z1934 101),(R Z3155 u127 127)⟩,⟨⟨Z455,Z4089,Z455,Z455⟩,Z1195,(R (R (R (R Z2193 u41 41) u44 44) u47 47) u59 59),Z3439⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1428,(R u108 Z2480 108),Z3666⟩,⟨(R Z826 u96 96),(R (R Z1602 u96 96) u127 127),Z2798,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3931,(R u65 Z21 65),(R u65 Z21 65)⟩,Z921,(R u106 Z1755 106),Z2859⟩,⟨⟨(R Z192 u100 100),Z4013,(R Z192 u100 100),(R Z192 u100 100)⟩,(R u85 Z1069 85),(R u101 Z1996 101),(R (R u63 (R (R (R Z3234 u47 47) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u106 Z501 106),Z4133,(R u106 Z501 106),(R u106 Z501 106)⟩,(R u121 Z1265 121),(R u101 Z2316 101),Z3515⟩,⟨Z671,(R u85 Z1487 85),(R (R Z2619 u52 52) u59 59),Z3762⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3952,(R u65 Z62 65),(R u65 Z62 65)⟩,Z945,Z1810,Z2906⟩,⟨⟨Z332,Z4036,Z332,Z332⟩,Z1128,Z2031,Z3322⟩,⟨⟨Z525,Z4151,Z525,Z525⟩,Z1328,(R u106 Z2366 106),Z3575⟩,⟨Z722,Z1532,Z2680,Z3830⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3973,(R u1 Z102 1),(R u1 Z102 1)⟩,Z981,(R u101 Z1891 101),(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z403,Z4058,Z403,Z403⟩,(R u85 Z1167 85),(R u121 Z2109 121),Z3399⟩,⟨Z550,Z1373,(R Z2432 u127 127),Z3641⟩,⟨Z774,(R u63 (R u32 Z1560 32) 63),(R u101 (R u85 Z2746 85) 101),Z3884⟩⟩,⟨⟨⟨Z155,Z3997,Z155,Z155⟩,Z1033,(R u101 Z1938 101),Z3186⟩,⟨⟨Z470,Z4093,Z470,Z470⟩,(R u32 Z1200 32),(R u108 Z2205 108),Z3454⟩,⟨(R u108 Z610 108),Z1435,Z2541,Z3689⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2804,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3935,(R u65 Z26 65),(R u65 Z26 65)⟩,Z925,(R Z1761 u100 100),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z284,Z4020,Z284,Z284⟩,(R u21 Z1077 21),(R u101 Z2000 101),Z3302⟩,⟨⟨(R u106 Z505 106),Z4137,(R u106 Z505 106),(R u106 Z505 106)⟩,(R u121 Z1277 121),Z2329,Z3522⟩,⟨Z690,Z1496,Z2630,Z3787⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3957,(R u65 Z67 65),(R u65 Z67 65)⟩,Z956,(R Z1814 u100 100),Z2910⟩,⟨⟨Z343,Z4042,Z343,Z343⟩,(R u21 Z1132 21),Z2047,Z3327⟩,⟨⟨Z532,Z4156,Z532,Z532⟩,(R Z1338 u122 122),Z2370,Z3602⟩,⟨(R (R Z748 u16 16) u47 47),Z1544,Z2688,Z3858⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3978,(R u65 Z117 65),(R u65 Z117 65)⟩,Z988,(R u101 Z1898 101),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨(R u1 Z408 1),Z4062,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1171 85),(R u106 Z2152 106),Z3424⟩,⟨Z556,(R Z1389 u123 123),(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),Z3652⟩,⟨Z805,(R u63 Z1566 63),Z2766,Z3896⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4001,(R u36 Z159 36),(R u36 Z159 36)⟩,Z1039,Z1958,Z3194⟩,⟨⟨(R Z484 u42 42),Z4097,(R Z484 u42 42),(R Z484 u42 42)⟩,Z1214,(R u108 (R u106 Z2252 106) 108),Z3467⟩,⟨Z625,(R Z1442 u96 96),Z2583,Z3722⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R u63 Z2814 63),Z3915⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3940,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z930,(R u36 Z1773 36),Z2887⟩,⟨⟨Z289,Z4026,Z289,Z289⟩,(R u85 Z1104 85),(R u36 Z2017 36),(R (R Z3313 u96 96) u127 127)⟩,⟨⟨Z515,Z4142,Z515,Z515⟩,Z1305,Z2343,Z3546⟩,⟨(R Z697 u16 16),(R u32 Z1504 32),(R Z2642 u123 123),Z3820⟩⟩,⟨⟨⟨Z87,Z3962,Z87,Z87⟩,Z967,(R (R (R u36 Z1842 36) u44 44) u52 52),(R u121 Z2941 121)⟩,⟨⟨Z353,Z4046,Z353,Z353⟩,(R u21 Z1142 21),Z2057,Z3337⟩,⟨⟨Z541,Z4162,Z541,Z541⟩,Z1358,(R u106 Z2374 106),Z3616⟩,⟨Z757,(R Z1548 u96 96),(R Z2698 u100 100),Z3863⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3983,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1013 u28 28) u52 52),(R u37 Z1907 37),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u65 Z437 65),Z4085,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1189,(R u106 Z2161 106),Z3433⟩,⟨Z565,(R Z1393 u123 123),Z2469,Z3660⟩,⟨Z812,(R u63 Z1573 63),Z2793,Z3900⟩⟩,⟨⟨⟨Z173,Z4005,Z173,Z173⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1970 37),Z3204⟩,⟨⟨Z491,Z4124,Z491,Z491⟩,Z1221,(R u108 (R u106 Z2261 106) 108),Z3500⟩,⟨Z647,Z1447,(R Z2591 u122 122),Z3746⟩,⟨Z896,(R u101 (R u65 Z1692 65) 101),(R u63 Z2826 63),Z3920⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3926,(R u1 Z15 1),(R u1 Z15 1)⟩,Z903,(R u36 Z1724 36),Z2851⟩,⟨⟨Z184,Z4010,Z184,Z184⟩,(R u85 Z1065 85),(R u101 Z1987 101),(R Z3210 u122 122)⟩,⟨⟨(R u106 Z498 106),Z4129,(R u106 Z498 106),(R u106 Z498 106)⟩,(R Z1232 u96 96),(R u37 Z2285 37),Z3510⟩,⟨(R Z668 u69 69),(R u85 Z1478 85),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3759⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3945,(R u1 Z43 1),(R u1 Z43 1)⟩,Z941,Z1791,Z2898⟩,⟨⟨(R Z323 u5 5),Z4031,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1110 85),(R u36 Z2028 36),Z3319⟩,⟨⟨Z520,Z4148,Z520,Z520⟩,Z1320,(R u106 Z2361 106),Z3569⟩,⟨Z719,(R u32 Z1515 32),Z2675,Z3826⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3968,(R u1 Z92 1),(R u1 Z92 1)⟩,Z972,(R u37 (R Z1888 u5 5) 37),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z400,Z4055,Z400,Z400⟩,(R u85 Z1158 85),(R u121 (R u106 Z2100 106) 121),Z3388⟩,⟨Z546,(R (R Z1366 u28 28) u59 59),Z2421,Z3632⟩,⟨Z771,(R u63 (R u32 Z1557 32) 63),(R u101 (R u85 Z2736 85) 101),Z3880⟩⟩,⟨⟨⟨Z149,Z3990,Z149,Z149⟩,Z1019,(R u101 Z1935 101),Z3158⟩,⟨⟨Z459,Z4090,Z459,Z459⟩,(R u32 Z1196 32),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3449⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1429,Z2485,Z3668⟩,⟨(R Z829 u96 96),(R (R Z1603 u96 96) u127 127),Z2799,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3932,(R u65 Z22 65),(R u65 Z22 65)⟩,Z922,(R u106 Z1756 106),Z2863⟩,⟨⟨(R Z193 u100 100),Z4014,(R Z193 u100 100),(R Z193 u100 100)⟩,(R u85 Z1073 85),(R u101 Z1997 101),(R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64)⟩,⟨⟨Z502,Z4134,Z502,Z502⟩,(R u121 Z1268 121),(R u101 Z2317 101),Z3517⟩,⟨Z677,(R u85 Z1488 85),Z2623,Z3763⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3953,(R u65 Z63 65),(R u65 Z63 65)⟩,Z946,Z1811,Z2907⟩,⟨⟨Z334,Z4037,Z334,Z334⟩,Z1129,Z2035,Z3323⟩,⟨⟨Z528,Z4152,Z528,Z528⟩,Z1331,(R u106 Z2367 106),Z3577⟩,⟨Z723,Z1533,Z2682,Z3831⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3974,(R u1 Z103 1),(R u1 Z103 1)⟩,Z982,(R u101 Z1894 101),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z404,Z4059,Z404,Z404⟩,(R u85 Z1168 85),(R u108 (R u106 Z2144 106) 108),Z3412⟩,⟨Z551,Z1375,Z2435,Z3644⟩,⟨Z775,(R u32 Z1561 32),Z2753,Z3885⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3998,(R u36 Z156 36),(R u36 Z156 36)⟩,Z1036,(R u101 Z1939 101),Z3188⟩,⟨⟨Z471,Z4094,Z471,Z471⟩,Z1201,Z2214,Z3458⟩,⟨(R u108 Z611 108),Z1436,Z2560,Z3716⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2806,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3936,(R u65 Z27 65),(R u65 Z27 65)⟩,Z927,Z1765,(R Z2883 u64 64)⟩,⟨⟨Z286,Z4021,Z286,Z286⟩,(R u21 Z1078 21),Z2009,Z3304⟩,⟨⟨Z506,Z4138,Z506,Z506⟩,(R u121 Z1280 121),Z2332,Z3524⟩,⟨Z691,Z1500,Z2636,Z3789⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3958,(R u65 Z68 65),(R u65 Z68 65)⟩,Z957,(R u36 Z1825 36),Z2911⟩,⟨⟨Z344,Z4043,Z344,Z344⟩,(R u21 Z1133 21),Z2051,Z3328⟩,⟨⟨Z533,Z4157,Z533,Z533⟩,(R Z1339 u122 122),Z2371,Z3613⟩,⟨(R (R Z749 u16 16) u47 47),Z1545,Z2691,Z3860⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3979,(R u65 Z118 65),(R u65 Z118 65)⟩,Z989,(R u101 (R Z1904 u69 69) 101),(R u108 Z3095 108)⟩,⟨⟨(R u1 Z411 1),Z4063,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1180,(R u108 (R u106 Z2154 106) 108),Z3427⟩,⟨Z557,(R Z1390 u123 123),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3654⟩,⟨Z807,(R u63 Z1569 63),Z2790,Z3897⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4002,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1040,(R u37 Z1959 37),Z3198⟩,⟨⟨Z486,Z4098,Z486,Z486⟩,Z1215,(R u108 (R u106 Z2253 106) 108),Z3488⟩,⟨(R Z643 u5 5),(R Z1443 u96 96),Z2586,Z3724⟩,⟨Z883,Z1659,(R u63 Z2815 63),Z3916⟩⟩⟩,⟨⟨⟨⟨Z35,Z3941,Z35,Z35⟩,Z932,(R u36 Z1774 36),Z2888⟩,⟨⟨Z290,Z4027,Z290,Z290⟩,(R u85 Z1106 85),Z2019,(R (R Z3314 u96 96) u127 127)⟩,⟨⟨Z516,Z4143,Z516,Z516⟩,(R (R Z1309 u25 25) u28 28),Z2344,Z3547⟩,⟨Z698,(R u32 Z1511 32),(R Z2644 u123 123),Z3821⟩⟩,⟨⟨⟨Z88,Z3963,Z88,Z88⟩,Z968,(R (R (R u36 Z1843 36) u44 44) u52 52),(R u121 Z2942 121)⟩,⟨⟨(R Z374 u16 16),Z4047,(R Z374 u16 16),(R Z374 u16 16)⟩,(R u21 Z1143 21),(R Z2058 u100 100),Z3339⟩,⟨⟨Z542,Z4163,Z542,Z542⟩,(R (R Z1362 u25 25) u28 28),Z2375,Z3617⟩,⟨Z761,(R Z1550 u96 96),(R Z2699 u100 100),Z3864⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3984,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1014 u28 28) u52 52),(R u37 Z1910 37),(R u121 Z3137 121)⟩,⟨⟨(R u65 Z443 65),Z4086,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u32 Z1190 32),(R (R u106 Z2168 106) u122 122),Z3434⟩,⟨Z567,Z1422,(R u108 Z2472 108),Z3661⟩,⟨Z814,Z1591,Z2794,Z3901⟩⟩,⟨⟨⟨Z175,Z4006,Z175,Z175⟩,(R u85 Z1060 85),(R u37 Z1971 37),(R Z3205 u122 122)⟩,⟨⟨(R u106 Z492 106),Z4125,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1224,(R u108 (R u106 Z2262 106) 108),Z3501⟩,⟨Z648,(R u21 Z1449 21),(R Z2592 u122 122),Z3747⟩,⟨Z897,(R u101 (R u65 Z1698 65) 101),Z2829,Z3921⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
