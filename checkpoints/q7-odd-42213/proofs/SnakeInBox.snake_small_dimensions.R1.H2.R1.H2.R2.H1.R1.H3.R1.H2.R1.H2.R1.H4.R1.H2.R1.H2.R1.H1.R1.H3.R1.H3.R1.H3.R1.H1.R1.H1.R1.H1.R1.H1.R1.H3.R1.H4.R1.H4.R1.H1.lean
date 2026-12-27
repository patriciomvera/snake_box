import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1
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
private def s2720983 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125356405981236) (lf 57349) (lf 57349)) (lf 1532079) (lf 5839151123) (lf 1080995317645164718)) (node (lf 9731956871) (lf 32988906012692) (lf 14967070875) (lf 16577650871)) (node (lf 3691175943) (lf 12819325111) (lf 140202699579599) (lf 1157564759124410608)) (node (lf 855771900466610318) (lf 7315497029) (lf 62129454243941) (lf 3227973))) (node (node (node (lf 9463472261) (lf 1753174) (lf 9463472261) (lf 9463472261)) (lf 8707709976289488437388) (lf 50583239688212) (lf 9445818464107210014928)) (node (lf 7674566190327676371080) (lf 16577388711) (lf 68725718556749) (lf 17114816731)) (node (lf 2214780937) (lf 46734412128261) (lf 141302345441441) (lf 3277077)) (node (lf 1351717) (lf 7449747535) (lf 136905372803301) (lf 3277139))) (node (node (node (lf 4765048839) (lf 123159664394326) (lf 4765048839) (lf 4765048839)) (lf 16040452263) (lf 51682885648406) (lf 2007251)) (node (lf 12013756563) (lf 12685107379) (lf 123709890928797) (lf 139104127525053)) (node (lf 1286173) (lf 56630687948871) (lf 486445941139456068) (lf 3227941)) (node (lf 1368103) (lf 16040714383) (lf 132507057823949) (lf 3342701))) (node (node (node (lf 139273) (lf 139653278580836) (lf 139273) (lf 139273)) (lf 3691421747) (lf 136904298930389) (lf 16712114357)) (node (lf 46732801187861) (lf 11658617006051033448476) (lf 69825364418639) (lf 9445881521099734106334)) (node (lf 8117414157133615939724) (lf 43985163288584) (lf 495453140528414790) (lf 3211569)) (node (lf 1035927981531652230) (lf 123709085573265) (lf 69826572574799) (lf 138548129792016)))) (node (node (node (node (lf 1106053) (lf 139650057355316) (lf 1106053) (lf 1106053)) (lf 4094042157) (lf 14698586323) (lf 62129856946257)) (node (lf 13892722831) (lf 12685058213) (lf 53332555817045) (lf 17249018073)) (node (lf 47832446984199) (lf 140200551833775) (lf 9371954918371161194702) (lf 1157563659344281824)) (node (lf 999903581619536014) (lf 14832771277) (lf 7584161895) (lf 3211591))) (node (node (node (lf 11074117765) (lf 1966192) (lf 11074117765) (lf 11074117765)) (lf 7449485359) (lf 121510330671253) (lf 9445818464106941382832)) (node (lf 7674638256168252833928) (lf 2039991) (lf 105180088500219139439820828) (lf 2072701)) (node (lf 2147663880) (lf 117111747289221) (lf 9445746397716005126304) (lf 3293463)) (node (lf 1315079681447600132) (lf 7449862223) (lf 1941613) (lf 3342685))) (node (node (node (lf 13355786375) (lf 136353804124246) (lf 13355786375) (lf 13355786375)) (lf 8781505959783715618958) (lf 122610110881991) (lf 2023635)) (node (lf 1946329107) (lf 12819325083) (lf 139103053717709) (lf 9445872513899808129212)) (node (lf 18143888187405) (lf 118211393151111) (lf 130307766132933) (lf 3211559)) (node (lf 1324087980348203014) (lf 7583965263) (lf 132507057627309) (lf 3309935))) (node (node (node (lf 86321394720901) (lf 139653412798566) (lf 86321394720901) (lf 86321394720901)) (lf 3691405331) (lf 136354476007636) (lf 16443547861)) (node (lf 117108525670547) (lf 139100906021021) (lf 123710025195735) (lf 9445881518900173848766)) (node (lf 10805797007) (lf 647245) (lf 131407277777095) (lf 3178813)) (node (lf 1908903) (lf 132505178579089) (lf 13503521126143398363182) (lf 1277980)))) (node (node (node (node (lf 1089541) (lf 123157516910646) (lf 1089541) (lf 1089541)) (lf 7315365933) (lf 14698569875) (lf 508966138500743216)) (node (lf 927837190414786694) (lf 34638307581975) (lf 51133398294557) (lf 8389615707)) (node (lf 118209782145171) (lf 1613893) (lf 53332555735073) (lf 3227907)) (node (lf 6509830173) (lf 15906480325) (lf 8121032805) (lf 3195211))) (node (node (node (lf 13221798021) (lf 117661971955796) (lf 13221798021) (lf 13221798021)) (lf 4228243471) (lf 9002984002601856041108) (lf 1007667)) (node (lf 3422740499) (lf 4228358203) (lf 123709890978005) (lf 68727664902204)) (node (lf 1270064576834273307) (lf 116561924366468) (lf 6913040483) (lf 3326235)) (node (lf 15369347237) (lf 14027448519) (lf 68727060930637) (lf 3318163))) (node (node (node (lf 13355901063) (lf 126458870415456) (lf 13355901063) (lf 13355901063)) (lf 11879702673) (lf 8191327264458147414166) (lf 2056371)) (node (lf 46732801122323) (lf 1548349) (lf 9298167940976811344076) (lf 69827243532351)) (node (lf 51131384602653) (lf 126457663250566) (lf 8707908163813707907236) (lf 3326247)) (node (lf 11745419399) (lf 5436448785) (lf 139104127393965) (lf 3219847))) (node (node (node (lf 112710479126669) (lf 138555109113976) (lf 112710479126669) (lf 112710479126669)) (lf 12282388627) (lf 8255152219) (lf 16712130791)) (node (lf 117110136348821) (lf 139100905906333) (lf 140202833862871) (lf 141304359002337)) (node (lf 14966595735) (lf 1794253) (lf 131407143297191) (lf 3326269)) (node (lf 1908873) (lf 1080978823360118928) (lf 132507192058063) (lf 125354795368476)))) (node (node (node (node (lf 4630618117) (lf 136351656640566) (lf 4630618117) (lf 4630618117)) (lf 15906218149) (lf 51132995510293) (lf 132507191877809)) (node (lf 88520417992845) (lf 34088551759894) (lf 53332555767837) (lf 13946306041455445753914)) (node (lf 118209782145159) (lf 6778691653) (lf 53332488618016) (lf 3318163)) (node (lf 10805813393) (lf 8707854109071898083468) (lf 15638257893) (lf 3342667))) (node (node (node (lf 2617319431) (lf 131955623329876) (lf 2617319431) (lf 2617319431)) (lf 12819243183) (lf 52232641470535) (lf 67076786634802)) (node (lf 10403094675) (lf 4228341787) (lf 121510733455517) (lf 139105067180221)) (node (lf 120407060603027) (lf 6912860231) (lf 59930162520133) (lf 3293473)) (node (lf 99517413499013) (lf 14966972615) (lf 13429734148748914294828) (lf 3309923))) (node (node (node (lf 1140924423) (lf 126459138850916) (lf 1140924423) (lf 1140924423)) (lf 16174686381) (lf 9076798001593970114710) (lf 9224480056518695862450)) (node (lf 3556941829) (lf 33538661785629) (lf 53332690001999) (lf 69827176415294)) (node (lf 103914654638229) (lf 4765294601) (lf 1892455) (lf 3260715)) (node (lf 15503515783) (lf 7583965201) (lf 1957999) (lf 1179664))) (node (node (lf 918828891648401540) (lf 33538661834789) (lf 4501428942933745877018) (lf 17114783959)) (node (lf 954862087519248516) (lf 69823216705591) (lf 17114603743) (lf 141304224751857)) (node (lf 12819062927) (lf 5436448837) (lf 9076843046387410583718) (lf 3309887)) (node (lf 483375) (lf 5839167571) (lf 132507191861423) (lf 139648446742556))))) (node (node (node (node (node (lf 155653) (lf 126455917625396) (lf 155653) (lf 155653)) (lf 12483674284) (lf 6107586579) (lf 1144046262788145326)) (node (lf 96216999387271) (lf 29140413874196) (lf 16846119067) (lf 2039929)) (node (lf 5838659591) (lf 140200551866551) (lf 14967038159) (lf 1157564759124410592)) (node (lf 999887088542466190) (lf 7315628109) (lf 66527500755045) (lf 3293509))) (node (node (node (lf 10000343173) (lf 1835104) (lf 10000343173) (lf 10000343173)) (lf 1433647) (lf 119311307530389) (lf 9445818464107210014896)) (node (lf 7674638247921714299016) (lf 9076653868811560468630) (lf 51132995575837) (lf 17114816699)) (node (lf 2214764553) (lf 55531042021381) (lf 9445746397716005191888) (lf 3162391)) (node (lf 29140078338053) (lf 6375989319) (lf 16175145189) (lf 3178845))) (node (node (node (lf 2582715319200744800263) (lf 125358687682646) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 12819226767) (lf 47834259308566) (lf 2007219)) (node (lf 14161240211) (lf 12685107355) (lf 139103322218701) (lf 9445872513900345131228)) (node (lf 18143888236565) (lf 56630687883271) (lf 486445941139456036) (lf 3309861)) (node (lf 30239724199943) (lf 8781650092566125265038) (lf 132507057823917) (lf 3211631))) (node (node (node (lf 9731907719) (lf 131956831289446) (lf 9731907719) (lf 9731907719)) (lf 3959857203) (lf 123159866687700) (lf 16980549861)) (node (lf 46732801122309) (lf 11658900734477227884572) (lf 12913153249393756520526) (lf 9445881521099734106302)) (node (lf 8117414155484147122316) (lf 57179302821896) (lf 495453140528414758) (lf 3244337)) (node (lf 1368229) (lf 132505178595473) (lf 69826572574767) (lf 139647641436176)))) (node (node (node (node (lf 1204357) (lf 1490998) (lf 1204357) (lf 1204357)) (lf 7315267629) (lf 14295916691) (lf 508967238281003088)) (node (lf 11745222791) (lf 9002857884217955877012) (lf 68725987057755) (lf 9445854497302812360920)) (node (lf 10256777044238822162438) (lf 17114325175) (lf 1843297) (lf 3162371)) (node (lf 999903581216882830) (lf 15906513101) (lf 8121032807) (lf 3227975))) (node (node (node (lf 13221601413) (lf 2031736) (lf 13221601413) (lf 13221601413)) (lf 4228243495) (lf 9003002018649834406084) (lf 9445818463007429755056)) (node (lf 1204243) (lf 2039989) (lf 105181121531399715726917660) (lf 68727732019293)) (node (lf 2147647496) (lf 125907840311429) (lf 9445746397715736690848) (lf 3244315)) (node (lf 1315106069726666756) (lf 6375989263) (lf 68727060930661) (lf 3211615))) (node (node (node (lf 11208351879) (lf 138552827412566) (lf 11208351879) (lf 11208351879)) (lf 1450033) (lf 119311441649815) (lf 2023603)) (node (lf 3556941843) (lf 12550824091) (lf 121510330736797) (lf 9335178535360133824700)) (node (lf 33537319477269) (lf 127008023044231) (lf 130307497435301) (lf 3227943)) (node (lf 1324114369164197927) (lf 62128917192783) (lf 139104127590605) (lf 3342703))) (node (node (node (lf 95117487743109) (lf 136355548954736) (lf 95117487743109) (lf 95117487743109)) (lf 12550840499) (lf 1794139) (lf 16443547829)) (node (lf 117110136283283) (lf 103915996946589) (lf 140202833862875) (lf 9408965512754617893054)) (node (lf 12819112091) (lf 745551) (lf 128108608413863) (lf 3195197)) (node (lf 1450149) (lf 132506252353681) (lf 13503584177088541343790) (lf 116558702215196)))) (node (node (node (node (lf 1409359877) (lf 125356540198966) (lf 1409359877) (lf 1409359877)) (lf 12685025453) (lf 981902380739747986) (lf 141303419363565)) (node (lf 1187857) (lf 34088551858214) (lf 68725718605853) (lf 8389615675)) (node (lf 12282159239) (lf 5704884293) (lf 53332622934096) (lf 3252619)) (node (lf 53328528777233) (lf 13758931085) (lf 8121098345) (lf 3244363))) (node (node (node (lf 7231862348606289805445) (lf 123159530176596) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7449600047) (lf 9003002017000365523092) (lf 811091)) (node (lf 5570224147) (lf 4094124083) (lf 139103322218715) (lf 68727664771132)) (node (lf 10537361555) (lf 125358017388676) (lf 194620404039779) (lf 3178785)) (node (lf 12148056197) (lf 14966989007) (lf 68727060930605) (lf 3342687))) (node (node (node (lf 13356032135) (lf 131956428636256) (lf 13356032135) (lf 13356032135)) (lf 16174686383) (lf 9076798002144061571222) (lf 1859795)) (node (lf 1946329093) (lf 33539064504349) (lf 1826911) (lf 69826438225983)) (node (lf 88521223397525) (lf 126458200121478) (lf 9003056068993060733092) (lf 3162411)) (node (lf 15503581351) (lf 62128917192781) (lf 1080994217999302828) (lf 3342715))) (node (node (node (lf 95118293049477) (lf 139654889193596) (lf 95118293049477) (lf 95118293049477)) (lf 12550824083) (lf 6241869851) (lf 16712130775)) (node (lf 117110136283269) (lf 851282596235411612) (lf 15101321431) (lf 141304358969585)) (node (lf 10403111055) (lf 1794255) (lf 9076870068535266394310) (lf 3211583)) (node (lf 1044931881714614408) (lf 1080987069898670224) (lf 132507192058031) (lf 126454307012636)))) (node (node (node (node (lf 2483200005) (lf 138550679928886) (lf 2483200005) (lf 2483200005)) (lf 12684992653) (lf 50583239802948) (lf 132507057856721)) (node (lf 97316511015053) (lf 12282388647) (lf 68725987057741) (lf 17114833147)) (node (lf 963870385950048390) (lf 5704818693) (lf 141302345490649) (lf 3326211)) (node (lf 15100813469) (lf 1695823) (lf 136905372803303) (lf 3178833))) (node (node (node (lf 4764803079) (lf 136353669906516) (lf 4764803079) (lf 4764803079)) (lf 16040468655) (lf 47834326425623) (lf 2023669)) (node (lf 12013707411) (lf 8254906427) (lf 139103053766813) (lf 141304224653533)) (node (lf 120409073885339) (lf 6912925767) (lf 59930162520101) (lf 3326241)) (node (lf 125906229502117) (lf 16040714439) (lf 13429788193594314162220) (lf 3342691))) (node (node (node (lf 73735) (lf 131956697071716) (lf 73735) (lf 73735)) (lf 132503030833297) (lf 123709622509781) (lf 16980582645)) (node (lf 5704425477) (lf 68723570810925) (lf 69825498701911) (lf 69826371108926)) (node (lf 6936696433977169445004) (lf 5436399625) (lf 61029808365639) (lf 3309867)) (node (lf 127005875364007) (lf 62128917192721) (lf 69826572574823) (lf 116557896908816))) (node (node (lf 918828892453732493) (lf 33538661834773) (lf 14967087323) (lf 17114783927)) (node (lf 1237015) (lf 69823216672815) (lf 140202699612375) (lf 141304224751841)) (node (lf 14966546575) (lf 6241787981) (lf 9076870068535266164902) (lf 3326271)) (node (lf 163831125229612) (lf 6107603027) (lf 140203773452495) (lf 100067638165556))))) (node (node (node (node (node (lf 155655) (lf 131953475846196) (lf 155655) (lf 155655)) (lf 1417261) (lf 12470404365078758055954) (lf 1144045712428351662)) (node (lf 113809185431687) (lf 32988905898004) (lf 9224371956933029675162) (lf 17249018103)) (node (lf 5838921751) (lf 17114325179) (lf 17114587351) (lf 1157564759124345056)) (node (lf 999903581619568790) (lf 3984911095072614285324) (lf 7047274597) (lf 3342661))) (node (node (node (lf 13221568645) (lf 1867876) (lf 13221568645) (lf 13221568645)) (lf 3288719399) (lf 117112149942421) (lf 8892402629997261095088)) (node (lf 7674638256168252850316) (lf 1499317) (lf 68725718556701) (lf 16846119099)) (node (lf 2147663892) (lf 11953940565911115702276) (lf 8302034753247350751392) (lf 3227927)) (node (lf 55528894341157) (lf 7449731143) (lf 16712016101) (lf 3244381))) (node (node (node (lf 10134560903) (lf 126458199326806) (lf 10134560903) (lf 10134560903)) (lf 16040583343) (lf 51682885550102) (lf 2056439)) (node (lf 7748434236364146507923) (lf 16845873339) (lf 123709890863261) (lf 9445872513900345131196)) (node (lf 33537319477275) (lf 12027736550504854511622) (lf 468429893160960036) (lf 3326245)) (node (lf 56628540203047) (lf 1712209) (lf 139104396091597) (lf 3244399))) (node (node (node (lf 9731907717) (lf 136354877866086) (lf 9731907717) (lf 9731907717)) (lf 3557187603) (lf 136354006221012) (lf 16980549845)) (node (lf 83418980840616371454885892) (lf 103916399665309) (lf 12913288357932669026382) (lf 9445881521099733975230)) (node (lf 8117414157133615890572) (lf 57179973926920) (lf 468430992672604198) (lf 3309873)) (node (lf 1450151) (lf 132506252353741) (lf 69826438291535) (lf 98966515908636)))) (node (node (node (node (lf 1204359) (lf 116560447045686) (lf 1204359) (lf 1204359)) (lf 4094009381) (lf 14698602707) (lf 508967238281003056)) (node (lf 13892706439) (lf 1499191) (lf 53332555816989) (lf 2056315)) (node (lf 12282159251) (lf 17114325167) (lf 53332690051153) (lf 3187075)) (node (lf 1318945) (lf 14027432077) (lf 66528037642341) (lf 3342663))) (node (node (node (lf 11074183301) (lf 2064508) (lf 11074183301) (lf 11074183301)) (lf 3154436111) (lf 8117540287063797563540) (lf 1007715)) (node (lf 1543675923) (lf 16644489396) (lf 105181121517887267174711324) (lf 68726792364093)) (node (lf 1270046982634954770) (lf 125908377182341) (lf 9445746396616225063072) (lf 3277083)) (node (lf 12148121765) (lf 7449731087) (lf 62129722662989) (lf 3244383))) (node (node (node (lf 13355835527) (lf 139652339056726) (lf 13355835527) (lf 13355835527)) (lf 62125695688721) (lf 118211661586583) (lf 2056419)) (node (lf 5704425491) (lf 16845856923) (lf 139103053717661) (lf 9445872510601273245884)) (node (lf 51129505521685) (lf 126458200178887) (lf 9003074085041039229124) (lf 3260711)) (node (lf 1324114368627269638) (lf 6510223437) (lf 139104127590573) (lf 3252619))) (node (node (node (lf 112709673787525) (lf 138554572243056) (lf 112709673787525) (lf 112709673787525)) (lf 12148170899) (lf 6376104027) (lf 16443416757)) (node (lf 99516339626117) (lf 139100905971885) (lf 15101321435) (lf 141304359002361)) (node (lf 10805764239) (lf 181425459019852) (lf 131407143526599) (lf 3277117)) (node (lf 1351817) (lf 1080987069898670284) (lf 13503584176538181550126) (lf 117658213859356)))) (node (node (node (node (lf 2483101701) (lf 126456051843126) (lf 2483101701) (lf 2483101701)) (lf 15906250925) (lf 1744981) (lf 132507192107217)) (node (lf 26940249612297) (lf 34088551858198) (lf 53332555767885) (lf 8523833435)) (node (lf 14429642887) (lf 6778626117) (lf 53332622934048) (lf 3260675)) (node (lf 6509830161) (lf 15906611405) (lf 132506789404901) (lf 3260747))) (node (node (node (lf 1105927) (lf 125358553464916) (lf 1105927) (lf 1105927)) (lf 4058562945784431820814) (lf 9003002018649834291348) (lf 811059)) (node (lf 3025491222364862709779) (lf 4094124059) (lf 123709890977949) (lf 68726725247036)) (node (lf 12550643867) (lf 1630279) (lf 15504023779) (lf 3211553)) (node (lf 15369412773) (lf 16040730831) (lf 68726792429645) (lf 3162467))) (node (node (node (lf 7305658333200028598407) (lf 138553498501216) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 132503030849681) (lf 9076770979996205891734) (lf 1859763)) (node (lf 3557007381) (lf 68723570860085) (lf 53332690034775) (lf 69827176546398)) (node (lf 103914654638235) (lf 5436399685) (lf 9003074083391570215076) (lf 3195179)) (node (lf 12282290311) (lf 7584096337) (lf 1135039063399170220) (lf 85771570872336))) (node (node (lf 112710479093893) (lf 837769598330101906) (lf 6376087635) (lf 16712130743)) (node (lf 810733704834072708) (lf 1135011022429913260) (lf 140202833862863) (lf 141304358969569)) (node (lf 12819062935) (lf 14631420108) (lf 9076870068535266394278) (lf 3244351)) (node (lf 385069) (lf 1080987069898653840) (lf 140203907735759) (lf 131951865233436)))) (node (node (node (node (lf 4630683653) (lf 139650191573046) (lf 4630683653) (lf 4630683653)) (lf 15906349229) (lf 50583239802900) (lf 141303419347153)) (node (lf 114910844559503) (lf 12819292327) (lf 53332555702301) (lf 16980599003)) (node (lf 2214780949) (lf 6778560517) (lf 123710025179297) (lf 3350935)) (node (lf 15100813457) (lf 5436465223) (lf 16175145191) (lf 3162451))) (node (node (node (lf 2617434119) (lf 138552693194836) (lf 2617434119) (lf 2617434119)) (lf 12819226791) (lf 52232641372183) (lf 2056437)) (node (lf 10403111059) (lf 4501284810151336230938) (lf 123709890928845) (lf 141304224653501)) (node (lf 12550627475) (lf 5839052807) (lf 55531981545509) (lf 3178789)) (node (lf 125906229436549) (lf 13893165199) (lf 13429788191944442740780) (lf 3178861))) (node (node (node (lf 1140924421) (lf 136354743648356) (lf 1140924421) (lf 1140924421)) (lf 16174686353) (lf 136903762043093) (lf 16712114405)) (node (lf 5704687637) (lf 68723570810909) (lf 69825498701903) (lf 141304358887615)) (node (lf 8117288054694580748428) (lf 5436383241) (lf 56631493189671) (lf 3326251)) (node (lf 127005338427527) (lf 101553901350691461298487312) (lf 62129856897103) (lf 117657408552976))) (node (node (lf 918828892453707908) (lf 33538661720085) (lf 16846135515) (lf 16577781975)) (node (lf 3691175955) (lf 1432179320012849198) (lf 14967070935) (lf 141304224686305)) (node (lf 14966841499) (lf 7315529805) (lf 9076870067985174806694) (lf 3350935)) (node (lf 1433773) (lf 5704933395) (lf 140203773452463) (lf 1474612))))) (node (node (node (node (node (lf 141838207991812) (lf 138550545711156) (lf 141838207991812) (lf 141838207991812)) (lf 3288703013) (lf 14430150867) (lf 1974385)) (node (lf 11745239183) (lf 12685058227) (lf 1810525) (lf 16712130777)) (node (lf 47832446984211) (lf 12819292335) (lf 17114587343) (lf 1157564758855909600)) (node (lf 999903581619568782) (lf 14027432133) (lf 66528037642343) (lf 3162439))) (node (node (node (lf 10000375941) (lf 1884262) (lf 10000375941) (lf 10000375941)) (lf 4228259887) (lf 121510599237829) (lf 9445818464107209818288)) (node (lf 7674638256168252850312) (lf 16711606453) (lf 68725718491165) (lf 1144052860663316666)) (node (lf 1476558856) (lf 125908377247941) (lf 9445746397716005191840) (lf 3277079)) (node (lf 55528894275589) (lf 5302181903) (lf 16712081641) (lf 3277149))) (node (node (node (lf 11208302727) (lf 131955757547606) (lf 11208302727) (lf 11208302727)) (lf 16040452239) (lf 119311441748167) (lf 2023651)) (node (lf 1220629) (lf 12819325107) (lf 139103322218653) (lf 9445872513900345000124)) (node (lf 51131384569883) (lf 127008023109831) (lf 486445941139210276) (lf 3162407)) (node (lf 56628540137479) (lf 6510223439) (lf 139104396091565) (lf 3285391))) (node (node (node (lf 1155085) (lf 138553901154406) (lf 1155085) (lf 1155085)) (lf 3959873587) (lf 136354476007638) (lf 16980549813)) (node (lf 99516339626131) (lf 139100906021045) (lf 12913288357382577635406) (lf 9445881521099197104318)) (node (lf 10805797015) (lf 57179973910536) (lf 495453140528185382) (lf 3326257)) (node (lf 1368201) (lf 123709085556881) (lf 69826438291503) (lf 100066027552796)))) (node (node (node (node (lf 9798992004) (lf 117659958689846) (lf 9798992004) (lf 9798992004)) (lf 7315234853) (lf 14430134419) (lf 508967238012370992)) (node (lf 13892968591) (lf 34638307680279) (lf 68725718605909) (lf 8523849851)) (node (lf 14429642899) (lf 1144019321196298414) (lf 53332690051105) (lf 3195139)) (node (lf 2214830097) (lf 14832738501) (lf 7584161893) (lf 3162443))) (node (node (node (lf 13221666949) (lf 2080894) (lf 13221666949) (lf 13221666949)) (lf 7449468967) (lf 9003002018649834406036) (lf 1007699)) (node (lf 5570207763) (lf 1531963) (lf 105181121531399715324264476) (lf 68727664902236)) (node (lf 1270064574820999186) (lf 125358554316997) (lf 1859683) (lf 3293467)) (node (lf 11611185285) (lf 4058707078566841466894) (lf 62129722662957) (lf 3293535))) (node (node (node (lf 11208417415) (lf 125359358771296) (lf 11208417415) (lf 11208417415)) (lf 1369121227842879504) (lf 9076798002144061571270) (lf 2056403)) (node (lf 29139004465171) (lf 9224227824150620029082) (lf 139103053652125) (lf 2089087)) (node (lf 33537319477261) (lf 117661570228358) (lf 9003074085041039229092) (lf 3309863)) (node (lf 12282355879) (lf 7583965261) (lf 130307497500845) (lf 3187075))) (node (node (node (lf 95118293082253) (lf 139654083887216) (lf 95118293082253) (lf 95118293082253)) (lf 12550856883) (lf 6241869907) (lf 17114800375)) (node (lf 117108525670533) (lf 139100905971869) (lf 123710025162959) (lf 141304359002353)) (node (lf 12819112087) (lf 1695949) (lf 127008828350631) (lf 3309885)) (node (lf 1908913) (lf 1008921229322190992) (lf 140203907735783) (lf 123155772080156)))) (node (node (node (node (lf 4630585349) (lf 131953610063926) (lf 4630585349) (lf 4630585349)) (lf 12684992677) (lf 51132995624981) (lf 132507192107185)) (node (lf 2951695233922430500872) (lf 30239925518358) (lf 68725987057749) (lf 8523833403)) (node (lf 14429905047) (lf 5167947781) (lf 53332622835744) (lf 3293443)) (node (lf 1297089471455658000) (lf 15906480269) (lf 136904835916005) (lf 3293515))) (node (node (node (lf 1543577607) (lf 126458065109076) (lf 1543577607) (lf 1543577607)) (lf 11879702695) (lf 1761367) (lf 679987)) (node (lf 10134659219) (lf 8254890043) (lf 139103053766869) (lf 141304224768237)) (node (lf 14698127515) (lf 5839118407) (lf 1876069) (lf 3244321)) (node (lf 15369281669) (lf 14027448463) (lf 68726792429613) (lf 3228003))) (node (node (node (lf 1122313) (lf 139653010145376) (lf 1122313) (lf 1122313)) (lf 11879686289) (lf 9076798002144061472918) (lf 1728691)) (node (lf 5704491029) (lf 68723570860061) (lf 69825498701915) (lf 69827176546366)) (node (lf 103914386186389) (lf 7047012421) (lf 9003074085041038983332) (lf 3244331)) (node (lf 15503646887) (lf 6510223377) (lf 1135037413527748780) (lf 100065222246416))) (node (node (lf 112711552966797) (lf 1482805) (lf 8255168603) (lf 17114783975)) (node (lf 954862087519248530) (lf 1564735) (lf 15101321423) (lf 141304358904033)) (node (lf 14966546583) (lf 1679437) (lf 8781695141208057757862) (lf 3277119)) (node (lf 483373) (lf 1728595) (lf 140203907735727) (lf 138548935098396)))) (node (node (node (node (lf 4630814725) (lf 1736788) (lf 4630814725) (lf 4630814725)) (lf 15906218125) (lf 46734747664404) (lf 132507057660081)) (node (lf 6493974569610265067656) (lf 12819292311) (lf 68725987057693) (lf 16980598971)) (node (lf 1543675913) (lf 55531042086981) (lf 141302345441489) (lf 3326223)) (node (lf 123705863938193) (lf 6376005711) (lf 16712016103) (lf 3227987))) (node (node (node (lf 4764917767) (lf 139652204838996) (lf 4764917767) (lf 4764917767)) (lf 11745419407) (lf 51682885648454) (lf 2007267)) (node (lf 12013723795) (lf 12819341499) (lf 139103322218709) (lf 141304224522429)) (node (lf 14698373275) (lf 6912794631) (lf 59930162274341) (lf 3195173)) (node (lf 1026919682631049348) (lf 16040845519) (lf 139104396091621) (lf 3309933))) (node (node (node (lf 73733) (lf 138553766936676) (lf 73733) (lf 73733)) (lf 1466419) (lf 136904298930391) (lf 16712114389)) (node (lf 29139004465157) (lf 68723570745373) (lf 69825364451415) (lf 140204578824383)) (node (lf 8117414157133615939732) (lf 57179973926980) (lf 61029808136231) (lf 3178801)) (node (lf 127005875298439) (lf 132506252353743) (lf 62129856897071) (lf 125353990062096))) (node (node (lf 1216014783430656015) (lf 32988906012708) (lf 16846151899) (lf 16577781943)) (node (lf 5838659603) (lf 1432213954964701230) (lf 17114587355) (lf 141303956250849)) (node (lf 12819030159) (lf 6241755205) (lf 1908841) (lf 3178821)) (node (lf 1532077) (lf 6107619411) (lf 131407143362735) (lf 123157382692916))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b6243ac33b087d 0xfe422048778d1e 0x1abc317841a90f3 0x21f631786d890f7) (w 0x1b26366863d0d91 0x984366c0dd0501 0x19e4280844e90ff 0x159431a82969103)) (q (w 0x221606e81249107 0x15462a8863f0aad 0x1c2c386873d0355 0x19542ba4557800e) (w 0x41409248878c96 0x222e2ed86d69113 0xa2c0da81ad0ba5 0x223632b84250722))) (q (q (w 0x223e324864f0dc1 0x10bc2df802f0665 0x199434e86c30856 0x18409448918812) (w 0x225631882949127 0x13dc44bc4ed06e9 0x226e31b84409133 0xbc44ec0e9001d)) (q (w 0x10b244fc42b085e 0x10ba216c4350c82 0x199436184358c9e 0x228e13082949143) (w 0x1994452c69b0d85 0x22a61fc841c914f 0x115a455c1ed0515 0x782228c4510c92)))) (q (q (q (w 0x1d3222bc23d053a 0x1bb4452474d8f8e 0x16fc41a48a58cb6 0x208a456c839107a) (w 0x22c641688af8df6 0x1582459c6450d85 0x1bb441648b58a62 0x1e4245cc82f116f)) (q (w 0x1a6c36348bb8fa2 0x22fe1fc843e917b 0x1a2a460c65b0d15 0xc3410148c38cbe) (w 0x231e376868a918b 0x10fa464c5870c1d 0x18cc2a248cb8c66 0x20ac2d28824919b))) (q (q (w 0x234634786d4919f 0x1b52469c4f308a5 0x235e21f88d58c5e 0x1b5a46cc3f9083d) (w 0x1a6c36248db8d1e 0x237e0ec805491bb 0xa0a470c6f11179 0x8b414948e384c2)) (q (w 0x16a4365422d8462 0x16fc36448e5890e 0x1c6638c872891cf 0xdb43ad87b10f2d) (w 0xeb446b472983f6 0x1c743ae43a7874e 0x101c21743ad83f6 0x23a60ea80548ebb))))) (q (q (q (q (w 0x1b1a475c6350a89 0x1c92476c2ef0cce 0x176c36d47258f9a 0x1334332842e91df) (w 0x23ce265837491e3 0x190436348f58972 0x133c2e286c891ef 0x23ee099800e91f3)) (q (w 0x9c447ec1330189 0x19fc2bd48ff81d2 0xc0c101490183ae 0x240e2d486c88607) (w 0x1212482c6950db1 0x130c29149078d3a 0x242e25d83749213 0x7ea486c637083d))) (q (q (w 0x131c476475b8eb6 0x244632186c2921f 0x4e620881390909 0x10462e382590c55) (w 0x244e24f82dd0d65 0x1aca48ac8f5113d 0x120428449178d1e 0x12060c481810772)) (q (w 0xa02284c6a50cb1 0xf5428b49198c6e 0xdb445d87c29237 0x984149491d8bd2) (w 0x248634d86e0923f 0x1d5c491c7cd0e21 0x8642ea4925800e 0x80a493c54d0aa6)))) (q (q (q (w 0x1e4a494c2e705da 0x248e1b680071246 0x150a495c26104fd 0xb44358492d8c5a) (w 0x24c626d843e925f 0x106a499c3190835 0x12ec24249358622 0x172c2a74937826e)) (q (w 0x9cc34f86589273 0x6c400782031277 0x172c2a6854f0656 0x24fe31a8292927b) (w 0x250617482f10405 0xe62485c4cf1215 0x80c00785d1005e 0x4dc09a80b906ea))) (q (q (w 0x242c4a0816502c2 0x3c34e81388733 0xe64038806906ea 0xb411041399216) (w 0x1a7c05c8203001e 0x274365816502c2 0x4e41f6838b071a 0x242c11f80911282)) (q (w 0x60c164830e813b 0x1c7438d41398312 0x9d435086588593 0x2c2ea81ff0e0a) (w 0xdd4493840d0662 0x78c2a941ff8556 0xc3e28581ff0722 0x106c1ccc6330a81)))))) (q (q (q (q (q (w 0x1c762d486ae8e37 0x1aba4a1c26f0cb1 0xf5428949458d1e 0x2526319841e928f) (w 0x10724a5c69d0cb1 0x80a4a6c49901c2 0x1a7434f83750ba2 0x242c4a086c90d8e)) (q (w 0x2546231868a929f 0x20924a9c5050dc1 0xee41a749558632 0x256632e868a92af) (w 0x256e029850512ad 0x20924aec3d50a31 0x1abc2d485ab0a9e 0x17241ba495f892e))) (q (q (w 0x172631486230762 0x20a24b0c1050531 0x78c0f285c912be 0x1a84351823d0406) (w 0x1b84374863d0d1a 0x15c42b5867112b6 0x854310495b8ade 0x1124370495f8c52)) (q (w 0x112431e868a92c7 0x1a2a4b2c6e90dc6 0x207c4b3c65f08ba 0x202a4b5c82112d3) (w 0x1ba417b829d12c2 0x14c0e0834f0772 0x15ac2b8896b086e 0x255c37449618ce2)))) (q (q (q (w 0x256e4ad896092af 0x11124b0c6a30405 0x25b626d896b820a 0x136c4b7c96b1015) (w 0x25ce130829692e3 0x25c440e8809020a 0x20840eb82ab12eb 0x19c44b481c1066a)) (q (w 0x4a24b4c95b0ad6 0xc64210497781f6 0x16ac311880492f3 0x35c3f2497b8b52) (w 0x20244bd89448fcb 0x15c42b582ab03ca 0x1c742a7497b892e 0x1a3c32e81e312fb))) (q (q (w 0x15ac404880112ff 0x25ee4bd84970ade 0x16a42d586231051 0x1a3c4be88250d5e) (w 0x15ac24b856f0ae2 0x26060f281e3105e 0x125c4c1c0dd12f1 0x1c4c3888006930b)) (q (w 0x1c4e4c288248e23 0x1c4a4c3c2d110fd 0xaac4bd89810cba 0x260632e854c92f7) (w 0x262614186370839 0x25a24c5c1950a31 0x175a4adc95b12f6 0x25a631186290716))))) (q (q (q (q (w 0x21ea4bdc5ab0d5d 0x153c2a985a90622 0x263e09a8184931b 0x1892284c40d0a11) (w 0xe0435749918b52 0x265606384209327 0x1b5a4cbc1d30405 0x374471499985ee)) (q (w 0x249649281fa9337 0x1ff406e84970841 0x15ac4bf88250632 0x25fe15584970ade) (w 0x153a4c5c3d51315 0xc3e32e8415061e 0x103c35182730cb1 0x6dc0d8800f0406))) (q (q (w 0x14c2858705061e 0x1bcc417430f8cba 0x75c0e986a9061e 0x15bc2b5867112fe) (w 0xd7a187c95b068e 0x2554210495b87aa 0x1c4a4cec0dd12ff 0x1d5c0fd430f861e)) (q (w 0x107431786ae8e27 0x267e31685408eaf 0xdb24d0c18d0255 0xb9410147938f26) (w 0x26963f489a385d6 0x106c4d3c62f0d65 0x26ae15587fc9353 0x374210430f861e)))) (q (q (q (w 0x217c4c18806935b 0xc642c7835e935f 0x217c37688609363 0x1bb4379886c9367) (w 0x21cc37c886e936b 0x258c34549b5936a 0x26bc4b1c65b0d36 0x79431449af8556)) (q (w 0x3741558808936f 0x218418c84211373 0x253a4d7c8b9135e 0x21cc3fc865b03a6) (w 0x4dc24249bb8932 0x26fe35084ff137b 0x25a64b485c9081a 0x21b44e0c3d51361))) (q (q (w 0x217c3fb81e512d2 0x19c419a89bb12c6 0x121c1a385710ad6 0xcd44e049698932) (w 0x26bc4b489b3136a 0x25a62b8856b0ce2 0xdd410185cf0a9d 0x1b8435086a303c6)) (q (w 0x1a2c4b28449047a 0xe440ff49af8cba 0x19740f1854f0aa6 0x21cc4d786f303ae) (w 0x15c42b5850b0ce2 0x24ea0ffc3470ade 0x6c40078203081e 0x1264210493b836e))))))) (q (q (q (q (q (q (w 0xb2c0b187f9135f 0x1034017802b0cb2 0x26e410183750662 0x1adc2e685cb0622) (w 0x153c2a986bd0d76 0x19c437681d31276 0xd1c2b7856b00a6 0x10544b481ff0cba)) (q (w 0x37418889ae9277 0x253c40485530ff2 0x19740e982ab03c6 0x25a40ff893b12c6) (w 0x15bc2b8856b0ce2 0xa0a0ffc347082a 0x264019493b81ba 0x3c07b818b030a))) (q (q (w 0x4fc32c8273058e 0xcbc1ba82030d3a 0xe2c1f785c70b7e 0x7940f389b70c46) (w 0x253c224844b088e 0x142c41486f90d16 0x78c32d841500a6 0x15c42b7834703a6)) (q (w 0x26615586710ad6 0x4e21f7c49912b9 0x6443f4809d813a 0x272223c50b031a) (w 0x3743f2409d8332 0x30606082748fcb 0x121432c82cb0405 0xdd435d86b70b9a)))) (q (q (q (w 0x209235dc93d0a9e 0x1aee19a86bb1382 0xcc49ec3110841 0x2743f480f70932) (w 0x4ac03087d900da 0x142c3fe837501ba 0x181c223800f082a 0x103422680530d9e)) (q (w 0x15ac02986bb081e 0x74c0eb83470ade 0x5840bd809e80db 0x1fa43ec894100e2) (w 0x121c24c818d032a 0xf5426985130a2e 0x1b41a384fd06ea 0x196c0f281e70556))) (q (q (w 0x26433881d303c6 0x1fa2036c30f03fe 0x112c223894f07de 0x181c036868b0892) (w 0x19c40eb81d30132 0x1b3c1a3856b00a6 0x1b632d830f03fe 0x153a04cc135059d)) (q (w 0x6443f4409d8b9a 0x7fe31886d882f7 0xfbe386870b000d 0x1b6187806d1059) (w 0x1452187c4990839 0x64428a44478932 0x1aee08284428adf 0x125c385c0dd1151))))) (q (q (q (q (w 0x253e07d84448e1b 0x1aea4b1c68f12f5 0xa9c3fe496987f2 0xfe435d880a854f) (w 0x1c3419a82a7135f 0xa9e416806d1042 0x1aa445c833512e1 0x75c153806d1042)) (q (w 0x26ce1ae851692e3 0x46a4dac13706e9 0x1a6c37149b78266 0x26ee17b82989373) (w 0xa9c32d897112a1 0x142c338841500da 0x17c095406d8ad6 0xee44908974854f))) (q (q (w 0xaac21b8335069e 0x15c402981c103ae 0x1b440f49518ce2 0x1b422e882080db) (w 0x15ac338868b12a2 0x136c41049518cb6 0x31c243842e92e3 0x270625b837492eb)) (q (w 0x270e218842f071e 0x10ac4e2c4c91381 0x270c05b800f005e 0xd1c22e840708a6) (w 0x25c432d80530ce2 0x246c414497189a6 0x25c437c817b1387 0x227c2038820938f)))) (q (q (q (w 0x196c02989c7099a 0x1b44b8833512de 0x208244fc95103ae 0x227c22e880b12da) (w 0x22e4036833503ae 0xa5a44fc9510d52 0x4144a8c4430c6e 0x25c6196855292df)) (q (w 0x1baa0aac1550315 0x36409549c78616 0x245648a87e89393 0x2924e5c13302bd) (w 0x18c435949cd80de 0x14624e8c281139f 0xcd44b749d3893e 0xb7414049d58382))) (q (q (w 0x101c48a89d781aa 0x2754410834708ba 0x197c44f8053105a 0x1b6405826100da) (w 0x29244fc26113ad 0x75c036491584b6 0x23f607488fc80db 0x1baa47fc40b11fd)) (q (w 0x75c40549d5860a 0x276e4b3834e93b3 0x1b6155806d0ff9 0x29c04f838d07d9) (w 0x277e37c862893bb 0x25324f0c13702bd 0x15c1b2494d87f2 0x2796203845293c7)))))) (q (q (q (q (q (w 0xb3616682cb0cb1 0x279e2d982db0d61 0x22ee1b688bb0f55 0xb0c17a44e789ce) (w 0x275635189d493d3 0x1fa24f5c4970a31 0x25944ab49ed85ba 0x20444b7884092af)) (q (w 0x20844d7881e92cb 0x1a2c19a896508c2 0x1b824b2c1c10c7a 0x15ac036896509f2) (w 0x21024f7c5710ce2 0x134c4f7881112d6 0x1b419a89650dc2 0x2596338856b0ae2))) (q (q (w 0x18f4345845f1045 0x19c44b285050dc2 0x259603685710ad6 0x19c44b2829d12ad) (w 0x20bc2b8856b00a6 0x6141de89b4853b 0x153a2b5c8990312 0xc4421649578722)) (q (w 0x25ae203843092cb 0xa7441786f51045 0x1294359429d80da 0x18d42a149b585ba) (w 0x18a41c5862293df 0x27ce1a3846293e3 0x110c4fac6330ac1 0x27e61ec836493ef)))) (q (q (q (w 0x1b524fdc087014d 0x129420e49fd8bb6 0x165c29a857893ff 0x1bc0b24a018ce2) (w 0x2816277844e9407 0x281e20684e9089d 0x444504c40f08a9 0x13e43724a0b8d02)) (q (w 0x283e4aa841e941b 0x1ca2508c3bb0c05 0x1592509c5e50bce 0x14d42ba4a158c66) (w 0xf7c277852a942f 0x286e2d586b09433 0x151a50ec3350af9 0x21c1244a1f8b56))) (q (q (w 0x70419a85789443 0x285650a84429447 0x2792512c33b0889 0x4d40af49e588b6) (w 0x28a62df86c4944f 0x28ae41c85db106d 0x15e2516c33b0885 0x942a94a2f8092)) (q (w 0x28ce18883669463 0x1a51ac3d906cd 0x13c422842c98592 0x165433e8578946f) (w 0xcec2b34a398a6a 0x28f604381889477 0x158a181c3090605 0x176c30643098a62))))) (q (q (q (q (w 0x29061ec8610947f 0x592521c3eb0151 0x14c42b24a458052 0xf0a524c33b148f) (w 0x12fc2174a4b8112 0x293e29a8572949b 0x2582528c2150a9d 0x294e37486e50bee)) (q (w 0x1a3414a82f70dc9 0x23145294a558c62 0x295e33b85ef13aa 0x2966361864d0aa9) (w 0x258410183050dc9 0x1b9c32286e894b7 0x1ba633989668dcf 0x24e2060c2cb0181))) (q (q (w 0x198c04e42cb8cc6 0x24e63348970813b 0x29624b3c5851491 0x66c2b549718cc6) (w 0xe9e27083a68ad7 0x1a38bc717000d 0x1c54003470f8e1e 0x1c563a981fa800f)) (q (w 0x7ea3a9c75503f5 0x1e3c1b641fb8eb2 0x1d663c8836c8eab 0xdb23c7c79506d9) (w 0x1e641b647918f2e 0x1e563cf840486db 0x10123cbc7a10809 0x1edc29944058f3a)))) (q (q (q (w 0x1e763dd85328f33 0x14ca3cfc7b90a65 0x1f4c34c45338f6a 0x1c8e3e787228d33) (w 0x1e1a3a3c7cf0e8d 0x1f3c38a47878f9e 0x1d563e787548e2b 0x14ca202c7cf0809)) (q (w 0x1f4439f45338f9e 0x1dae3e8876a8e7f 0x1d4a387c7d10e1d 0x1f443ac47538fa2) (w 0x1d063e687408eb3 0x1e023a5c7cd0e95 0x1f343c547818f9a 0x1e563e687948f17))) (q (q (w 0x1a3ccc7cd0f31 0x1f1c0fd40078f8e 0x1e3e3e3878e83f7 0x1ce2397c7b10e5d) (w 0x1ec43c147398f62 0x1e863d887ae8f07 0x1e4238bc7b10e2d 0x1df43bd47918f62)) (q (w 0x1c7e3be871e8ef7 0x1cc23a2c77d0e89 0x1df43a847318efa 0x1dc63be87708ea3) (w 0x1d9a39dc77d0e75 0xdc444847678efa 0x1ebe320888c8efb 0x15523d8c6350505)))))))) (q (q (q (q (q (q (q (w 0x121c32986b50b52 0x1ed6334842d0862 0x1ede13282631249 0x75c3dcc67f0af1) (w 0x1a7c12c82f28f77 0x16fc36486c30c56 0x18823e3c5a30cc6 0x1b1a3e6c5c107ca)) (q (w 0x1f462e987cf843a 0x10b43e9c3910c9e 0x12fc4508665085e 0x22461308280911b) (w 0x1004524c33d0e21 0x218252cc441088a 0x16444304a5d8632 0x29862c8881294bf))) (q (q (w 0x1b0a531c5911069 0xf7c29147d18fa2 0x10ac1c887d094cb 0x29a62c8885e94cf) (w 0x10ca520c5931481 0x176436b4a6b8622 0x29b6326868d0afa 0x27a537c25f0529)) (q (w 0x1aba538c2390486 0x248a539c5430c5a 0x108253ac3fd07f6 0xf541b34a7781ae) (w 0x29ee24c8a7694f3 0x1b92486c90d0501 0x3f43884a7d8d36 0x241626b890494ff)))) (q (q (q (w 0x2a061e583d306d9 0x1842541c5ad0c15 0x262472c51911ca 0x134c370409984d6) (w 0x103449b4a858bb2 0x31249bc69d09fa 0x9b4062c40f021e 0x1072543c0e70266)) (q (w 0x1c3934a8981ae 0x29bc14547278216 0x16f2537c0c7023a 0xa52545c7910f7e) (w 0x2a3e07e8a8d84d2 0x1452548c4890835 0x2a562448a9389ae 0x2a5e33c850514f9))) (q (q (w 0x18e254cc67914f9 0x18dc14a4a9b8a7a 0x2a7e2ec860e953b 0x1c82550c69f0d8d) (w 0x12345494721800e 0x2a8e1c9807c9527 0x2a963ec81990fd1 0x199c26680f1085d)) (q (w 0x2aa61ca86c6954f 0x1582555c0c90e2d 0x1842556c5310bb6 0x18c41494aaf8a7e) (w 0x2ace2d4860a9563 0x20455ac06f013d 0x2ae61e98518956f 0x29fa55dc3a90c15))))) (q (q (q (q (w 0x176c3054a7f8202 0x2afe2d58540957b 0xb82560c68f1435 0xadc561c7150ed2) (w 0xbfc0fd8776856f 0x1aba563c2b1158b 0xcca15bc6b5056e 0x59421983930056)) (q (w 0x1aca564c66d01e2 0x2b3616b8acb8d26 0x1b5a567c6790dd5 0x1b6a568c2270452) (w 0x16ea569c2270452 0xd9256ac7550f7a 0x2ac45684ad7866a 0x1e6a558c227044a))) (q (q (w 0xc1c510479b8eaa 0x2b6637789209443 0x24a256dc30b14f9 0x4440074add8482) (w 0x1d9c1b641198232 0x89c112829895bf 0x16d418f871a95c3 0x39639080e495c7)) (q (w 0x1592390c505105d 0xea42b04ae5807e 0xf45724ae78746 0x19e428286e495cb) (w 0x18a2574c69b0616 0x14c42a04aeb8bde 0x199c494828a95db 0x2bc61e3879295df)))) (q (q (q (w 0x12b2579c38315a9 0x1c443d380cd0192 0x1b1a57ac7930f1e 0x20a257bc28b0ca2) (w 0x20b44178af98dde 0x2bf61c1854095f7 0x2b9257bc66715ed 0x101c2194aff8a62)) (q (w 0x2c0e2d486c29603 0x137428b83a10da9 0x16dc10486b0960b 0x1aac29d8638960f) (w 0x1aae4cf86b08a77 0x392584c3c706c9 0xc400740ad815a 0x2c3635685469617))) (q (q (w 0x2c1a587c3d706cd 0xa8a496c5b7125a 0x2cc20e4b0783b6 0x17bc3844b11819a) (w 0x2c02589c6e50dd6 0x3c42194b158622 0xbdc36c4b17880e 0x2c6e3e285e89633)) (q (w 0x1b5a58ec4dd0db1 0x171c46e4b1f8d2e 0x292590c66705da 0x2662591c08907c6) (w 0x1bbc45e4b258bb2 0x16e2593c667117b 0x17a23dfc7910f7e 0x76c2ba4b298f96)))))) (q (q (q (q (q (w 0x19343754b2b8be6 0x2cbe2038458965b 0x1b2a598c3fb0835 0xc741b14b338d3e) (w 0x2cde2ec86d4966b 0x28e054816d0145 0x80a0b6c33508a1 0x1a7c2bc85730482)) (q (w 0x1b2436385c70c9a 0x10c41c783329673 0x2c0758b3b885e 0x2cfe1cf8514967b) (w 0x2a64490824514b5 0x17cc2bd4b219642 0x24a42e386c49683 0xc441b14b438406))) (q (q (w 0x10c41c78374968b 0x19342ba4b47885e 0x166c37985ef0dc2 0x1b8432685729693) (w 0x2d242f7806d1697 0x294a5a4c6f30b36 0x135c3c84b4d861a 0x135c3c94b4f89ba)) (q (w 0xfec5484b5189ba 0x101c22e842e9523 0x2d5637986e896a7 0x2d5e27e850306e9) (w 0x18425acc6ed11b9 0xeec3754b5b8b56 0x2d7e1d883ec96bb 0x11625b0c3d70a2d)))) (q (q (q (w 0x15e25b1c0fb066a 0x1c6a5b2c4590ca6 0x3a5b3c4970b56 0x1a443574b6981e6) (w 0x2da60758b6896d7 0x1ad25b6c4d30a2d 0x9143004b6f85a2 0x2dce54c892116e3)) (q (w 0x222a5accaa916b1 0x103c007488b8d1e 0x171426488a696eb 0x2de604380a496ef) (w 0x2dee2fb830d0dc5 0x180a5bec081013d 0x1845874b7f876a 0xd7c1d18516961f))) (q (q (w 0x2e0e15288129703 0x27fa5c0c3c71701 0x16d42a04b8581ae 0xe441994b87862a) (w 0xd7c02d83449713 0x2e361d1835e9717 0xd7a5c7cae70a2d 0x2e2c1b34b918672)) (q (w 0x16d418f887a9717 0x2cfe59f8518863f 0xa5a5c9c1e103e5 0x1c5c53f8b95838e) (w 0x15825cbc75b0e26 0x2e3c5ccc3a1073a 0x204034800e971f 0x3a5cdc0a70152))))) (q (q (q (q (w 0xd7a5cec06300ca 0x1f0c2f54b9f866a 0x2e8e19f81c89743 0x2e9605380210149) (w 0x113a5d3c5a90d69 0x83c0d44ba989f6 0xc8c06d84209757 0xa7614e85748647)) (q (w 0x2eb633786cf0ae6 0xdd25d7c3bb06a1 0x2ece25e8bb18962 0x1f25b0c19516c1) (w 0x8605280a70042 0x6140c182430121 0x24632f843080fb 0x1b0a121c67b1371))) (q (q (w 0x12fc2164bb58dfa 0x2ee62df86c2976f 0xd8a5ddc3b1069d 0x11c5174bbd8632) (w 0x28be2e08550808f 0xd425dfc5a90a81 0x11545e0c4530772 0x15825e1c673081e)) (q (w 0x153a5e2c5dd0672 0x15d25e3c5c30376 0x153a5e4c57300da 0x14d44c04bcb8a6a) (w 0x101c22a4bcd8b2e 0x29de18c8a76979f 0x19c42cb85351791 0x2f4615c82fc9793)))) (q (q (q (w 0x2b525e9c5e10da9 0x40c1644bd5841e 0xdb452c8bd781fe 0xe9c1d74bd98f26) (w 0xebe2f08337074f 0x10aa5edc7410f25 0x19bc53e4bdd8622 0xa6014809e97bf)) (q (w 0x28d23aec45b0eb9 0x12fc3644be180c2 0x2f9618c841e97c7 0x107a4fcc06113f1) (w 0x16042a143998732 0x5dc0ae4be78a62 0x135428a417182e2 0x11d420e41778916))) (q (q (w 0x37420f4be988da 0x2fb629a865897d7 0xbc2174bef8cba 0x2fce32f8bf18856) (w 0x14625fac1910249 0x3540924bf78322 0x2fee09b82f297f3 0x6225fec5f70dcd)) (q (w 0xfac2944bff848e 0x23c0c44c018dfa 0x19dc2f786e09807 0x301e33e8454980b) (w 0x300a604c54b0865 0x141c3734c0389ee 0x13343654c0b8bea 0x1d040d54c0d8cca))))))) (q (q (q (q (q (q (w 0x304634182ac981f 0xca609c6651499 0x1a6c5bd407b80f6 0x3056030812a96f7) (w 0xee422a4c1781ae 0x11742294c1988a6 0x117c4694c1b8ce6 0x2f7e3768bde983b)) (q (w 0x222260fc6710d15 0x11845264c218322 0xe3c2184c238cb6 0x1a3c4fe4c25885e) (w 0x19c42cd868a984f 0x30ae2cb8c1e9853 0x30b6227805108a5 0x30be08a834908a1))) (q (q (w 0x19cc203845d1859 0x7741df86029863 0x1162619c5790ae6 0x1bfc3454c35822a) (w 0x30cc61bc67308be 0x28dc22a84510c82 0xd2c2bc804f08be 0x16fc2a7404f8ce6)) (q (w 0x30ce0cd8526946f 0x2edc32485490d15 0x17141994bb79142 0x2dc43724c398b7e) (w 0x30f63378c3b8dc2 0x23da1a4c34908b1 0x198c5dc48f78c9e 0x19143278c2c9773)))) (q (q (q (w 0x3106205842e987f 0x1752621c2390c4d 0x14d42a94c45843e 0x31262748906988f) (w 0x1212514c6631451 0x1b0a625c4eb0d42 0xe1c1c5842b0c9e 0x8742ea4c4d8cca)) (q (w 0x31462068c2c989f 0x2a24dac68f1369 0x2dea629c3e900e2 0x1bbc5904b7b8dde) (w 0x31560d085509643 0x113a62bc5f90c45 0x3ec14b4c5986a2 0x103427e845298b7))) (q (q (w 0x317e206845298bb 0xa8a630c3c50a51 0x1bbc3614c638d02 0x3196331869b0b7e) (w 0x271a633c22f0bd5 0x199421549c78cf6 0x1bc44534c69897e 0x121c3654c6b897e)) (q (w 0x1d363a681c898db 0x31be33d830b0545 0x4144054c718cae 0x31d644d829698e7) (w 0x25844d183050131 0x96c12a80998406 0x114c1a58b7498ef 0x237a5bac67d08a2))))) (q (q (q (q (w 0x180a46fc34b0102 0x94c3114c798476 0x31ee36489410be6 0x15ca63ec3f90885) (w 0x11b41b64c7f8cee 0x19fc4a14c818706 0x17bc33b857a9287 0xbe417d87289907)) (q (w 0x230e23088c2990b 0x722643c2ef0fd1 0x32262b08565045e 0xd7a645c5350f75) (w 0x16c41e786af06fe 0xd940908516991b 0x2f162c48bc4991f 0x2cce10189411665))) (q (q (w 0x324606880e30591 0x3122649c4971351 0x218a624c4b3081a 0x90a64ac58b0b26) (w 0x226c14a42438606 0xafc1014c97820a 0x326636386c3043a 0x2ea23dbc7b70501)) (q (w 0x244a5d4c679081a 0xb6c35949138d1e 0x6bc12b81f29937 0x16646454c9d80ca) (w 0x303e60787129917 0x180264fc20f0d69 0x9fa650c2470782 0x110a64fc2db193e)))) (q (q (q (w 0x328e08482970082 0x245a652c3f91459 0x134c2204ca7890e 0x285e0ed8a169953) (w 0x27246ac8d50881 0x19dc4dc4cab8376 0xb443654cad8bde 0x237e03188de995f)) (q (w 0x15b632c856d08b1 0x144a658c38106bd 0x1e3c3cb4cb3890e 0x32de2d48bca996b) (w 0x116265cc3910661 0x27f265dc6eb0c9e 0x136c36a4cbd89a6 0x74c5a04cbf8d1e))) (q (q (w 0xfdc07d84589683 0x330e0c7812a9983 0x33162ba83bb069d 0x17bc5d64cc78f76) (w 0xe5c10f85d29993 0x2ae624a8ab89997 0x27ea666c64f0865 0xecc29649fb84a2)) (q (w 0x334634a8638999f 0x285a669c1130311 0x166c6644a178cfe 0x335624b89d09993) (w 0xcc266bc33513c5 0xf943154cd98062 0x116c5264cdb8b8a 0x246a526c4070cca)))))) (q (q (q (q (q (w 0xe5c6224cdd89a6 0x2d4e32f8b52988b 0x32b260dc4071835 0x19b458b4cad8dde) (w 0x291e2c18a46962f 0x2d2257fc58315fd 0xe246264b498cee 0x30763398c1c989b)) (q (w 0x237a5f7c67117dd 0x16745a048df822a 0x1df625b877c9683 0x2cf2556c5811559) (w 0x128418f4b3d8cda 0x2f0e0068bc2863f 0x2dca5acc69b16b1 0x163455f4b738cf2))) (q (q (w 0x29b63228a6c99bf 0x24b25a1c6671685 0x6645cd492d840e 0xebe27083ae9737) (w 0x2c4a2b6c67d0ad9 0x167463d4b138cee 0xfd41b783f298f7 0x3dc00580f887e7)) (q (w 0x15dc323857a81ef 0xfd62058b3c81f3 0x2b8a2bbc6ed16b1 0xf241d7457b8942) (w 0x2b8e33c8b20875f 0xdb2504c0b71411 0x2aaa590c489092a 0x193c6044aab81a6)))) (q (q (q (w 0x133436386c915ee 0x2e2259ec0f105de 0x1b2432784330062 0x3c417788ed15ee) (w 0x202a018c665099a 0x332c0b24b59822e 0xa0a670c6c91813 0x1bc44904ce3834e)) (q (w 0x339e26387e899cb 0xd92674c3910d91 0xe3c66c4ceb878a 0x100407f844299db) (w 0x149a678c33b19df 0x19ec56d4cf388ca 0xac4159829295b7 0x89c49f856299eb))) (q (q (w 0xcec2b0493f8452 0x29aa67cc53119ef 0x10fc1af8a6b87ee 0x33f6082812699f7) (w 0x1b225bfc23b16fd 0x1072176c5c705da 0x1eac2724cff8c66 0x16b42a04d018eb2)) (q (w 0xa5a681c633062a 0x106a682c10704d2 0x17b2683c4a11326 0x64c28c4d09845e) (w 0x216a685c49f07ae 0x1baa686c5930b22 0x83c2dd4d0f8bfa 0x16ee31985450a82))))) (q (q (q (q (w 0x2482667cccf0a4d 0x125c2894d118dda 0x345626386ca9a27 0x345e33c84f108b1) (w 0x34661f284c50a51 0x346e23784750a25 0x3476112822f0c1d 0x31a25e9c62f17a5)) (q (w 0x82c5454d1f88b6 0x1e5a690c60b0c1e 0x137c36a479788ea 0x6740c14d238d2a) (w 0x349e44a86d69a4b 0x1ca2190c321083d 0xd7a694c4df09c2 0x98c3664d2b8b22))) (q (q (w 0xf9c1f083748d9b 0x34be3788ada9a5b 0x34c631f86530865 0x34ce28b837b0a29) (w 0x230633986f91181 0x73269ac3c70e51 0x1e9a69bc7170e9e 0x16642ba4d398f1e)) (q (w 0x72269dc53503ae 0x344269ec7130e96 0xf543074d118cde 0x19bc33888689a7f) (w 0xf1c19b835e9a83 0xa5c31a85629a87 0x71417d891e9a8b 0x33a61c78ce89a8f)))) (q (q (q (w 0x1faa488c6511221 0x5926a4c0dd01aa 0x12a26a5c21f043a 0x11cc6a6c7550f46) (w 0xa0400d855688e7 0xe7c3054d4f84fe 0x10fa6a8c5e10daa 0x1e726a9c4e1066e)) (q (w 0x355619d833d1922 0x355e0fe820105e5 0x35660ec834b0af1 0x13543c94d5b8cfa) (w 0x3844e84d5d89b2 0xc4c4914d5f894a 0x19b407984329ac3 0x98408282949ac7))) (q (q (w 0x359e66c854e9acb 0xd3a6b4c67f1a75 0x16542ba4d6b8092 0x30d61a58c349adb) (w 0x24ca6b7c34f0af9 0x3740934d7187f2 0x24f649e85509ae7 0x19cc618840718b1)) (q (w 0x35de2d987289aeb 0x1b8a6bcc33b06bd 0xcd407c4d7b8cee 0x35fe0828c749afb) (w 0x253e1518335129d 0x22426c0c67f0afa 0x41c2204d83818e 0x361e1cf89229b0b))))))))) (q (q (q (q (q (q (q (q (w 0x36260828a9d0d75 0x2fc268fc4071a3d 0x362e25f8665080e 0x24326c6c33b13ed) (w 0x6c0d44d8f81ba 0x83410885429b23 0xd0c0848a149b27 0x1a4424786ae942b)) (q (w 0x365e1d687ca9b2b 0x1ca26ccc05306a1 0x1a3c3584d9b8bbe 0x37418c88d89b3b) (w 0x162464784449b3f 0x1d3a647c3d50676 0x284a3a7cc890e2e 0x6841424da18916))) (q (q (w 0x21d43198cf69b47 0xf5426d85129b4b 0x16bc2d687289b4f 0x36ae02683509b53) (w 0x28926d6c0dd17c9 0xbdc6b24daf820a 0x3640658b969b63 0x36d616882809b67)) (q (w 0x144a6dbc4db1b5d 0x3f40924db98916 0x15145d585409b77 0x36f606589229757) (w 0x1b526dfc26304fd 0x2b26e0c4dd0bca 0xc6448640ad803a 0x116c2924dc381ba)))) (q (q (q (w 0x371e2608dc589e6 0xc64598c48f1661 0xffc26f843e9b93 0x1c543de4dcb8676) (w 0x373613287268f7b 0x23f21eec79b07b9 0x1e6e2058271021a 0xf341b3837f0a31)) (q (w 0x373e11783ac91fb 0x1aba588cb110e4d 0x41443c4dd18942 0x1a4423686ae9ba7) (w 0x1a4c16a86b09bab 0x376610487289baf 0x27a6edc31919bd 0x14c46ed417982f2))) (q (q (w 0x3776105860a9bb7 0x127c2b74ddf8c1e 0x378619e83648adf 0x14626f1c31506bd) (w 0xe44a84de5892a 0x23c26f3c1050076 0xae40984de988ce 0x37ae3a987488573)) (q (w 0x16c4357837b0c15 0x2e361cf8b8c9bdb 0x7326f7c11713c9 0x1a046f74deb9bd6) (w 0x341e1fc8d069be3 0x369a6f9c1c10531 0x18b42b14df5890e 0x37e62ed89fd1bef))))) (q (q (q (q (w 0x1c426fdc2330c1d 0x71c50a4dfd8212 0x8ac1198562942b 0x380618d84209bff) (w 0x2332701c2110c21 0x9f42a248cd8632 0x381649989790c66 0x183a703c0e30e21)) (q (w 0x3402704c3a9073e 0x13e46974e0b9baa 0x38363788a7c9a5f 0x2f5c16483430885) (w 0x11c623886389c1f 0x10fc708c3a511a1 0x1e9c2554e1389c2 0x1ea425547a78f1e))) (q (q (w 0x110c21f8bd717d2 0xfe420e841f06fe 0x385e1b584aa9c2b 0x1aca70cc30b1959) (w 0x38762478e1b8d22 0x208c4058d2f105d 0x12d426283749c3f 0x1e8c1d187549c43)) (q (w 0xdfc5f484ab1c2a 0x12ae1fc841d083e 0x13640928bd71641 0x38561fc841d0a1e) (w 0x388e4058adb105d 0x110c712c359024d 0x143c00b812a9c4f 0xfe420f841d1c2a)))) (q (q (q (w 0xfe4713841e9c2b 0xdb419e82c89c4f 0xb840fa82fe9c53 0x1c3c38b87730ede) (w 0xbfe356828485c3 0x1db617181fb0ed9 0xdb2715c1510509 0x137c270868f1a0e)) (q (w 0x38be37b8cf29c5b 0x38c618d83371245 0x15e2719c2c91641 0xf141b34e3583be) (w 0x1f9c378890e9c6f 0x182a71cc69b1022 0xdb271dc39d074a 0x1b641d28e3d8d2a))) (q (q (w 0x35546684e3f8db6 0xfe418c83131c62 0x20402a4cd181a2 0x1a5c15886d880ab) (w 0x17bc29a8c7e9aab 0xf941ba4e418b2a 0x14a4722c3df1c87 0x39263c8879e9c8f)) (q (w 0x1e4a725c67b0545 0x392a726c4a1091e 0x131c3f84e4f8606 0x339c4114e51909e) (w 0x36fe16a8dbe99cf 0x20b21b4c3691c2d 0x25c2577c7fd15de 0x16fc47382d11b46)))))) (q (q (q (q (q (w 0xc4c19e8e3092e3 0x385e56d88109b47 0x1842718c6fd1045 0x385c42b4e538702) (w 0x2a04729836c9c2f 0x39561c08a8a9ca7 0x395e41786f11045 0xa0272ccadb1015)) (q (w 0x41c05a4caf995e 0x397633185529cb7 0x19dc29a85ef1ad9 0x215472b8e169adb) (w 0x385e26984d909c2 0x205a72fc64d0a99 0x3392730c8110dfa 0x398e49486770bfa))) (q (q (w 0x2a32732c5950a99 0x398c4134a8d820e 0x3992731c66711c2 0x8a42f64e658a6a) (w 0x3402733c60b0c22 0x32146804e698746 0x39b613e86b49cd7 0x1ff4737c0dd0839)) (q (w 0x328e1308ca29ce3 0x3754680839f1575 0x328c6484abb8b56 0x39b67368a729ce7) (w 0x153a73ac24d0eb5 0x39de2d181b10b86 0x154202cc05906c9 0x39e62d181b10b86)))) (q (q (q (w 0x209a73dcc9f0e51 0x39f64128599145a 0x19542d48b6f0515 0xc4473e85530aa2) (w 0xa9440581050836 0x19ac0da882d018e 0x35c441283f91ce2 0x368c35d4b6f9152)) (q (w 0x334152880b0836 0xfe473884d51152 0x243c54487e89ae3 0x39c46b88e571046) (w 0x2dbc417869b07f2 0x2a261868bfc921f 0xfe47394b6f9252 0x35c65728c8897fb))) (q (q (w 0x9fa738c0690065 0x16646234e738c62 0x39f62ae81cc988f 0x1ffa73fc0dd100d) (w 0xcf422147ff81ba 0x14c42a24e818212 0x3a1606e88049d07 0x1f441c5819b0a51)) (q (w 0x1c42e94e878d86 0x3a260b286cb00de 0x343e33b830d1a1d 0x4cc1018073001d) (w 0x3a2e0b2815f026a 0x2bd2746c5d90dcd 0x41406d81291bce 0x143c24b846d1016))))) (q (q (q (q (w 0x2bd648784d9092a 0x2c9e3778b6f164d 0x2bd61528af51c29 0x11b468083a3135d) (w 0x26be416890f0942 0x2aca5b7ce6912d1 0x1b0c40b839f0752 0x128c3788b271a02)) (q (w 0x11b42698e391022 0x121c4d786670d36 0x3a043884e39921e 0x1eb420f80db019a) (w 0xe8c3d384e506fe 0x243c23683f912d2 0x128c5b747ad8d52 0x243c2368e390f5a))) (q (q (w 0xd7a3d6caf5135e 0x6d462349af8636 0xa943d64af58cd6 0x125c2508d008f5b) (w 0x25a41d1890f08da 0x2504128809e96df 0x1a40ae816502e6 0x39a6043809e9c73)) (q (w 0x208a3d6c7ad0ff9 0x80a747c90f092e 0x396a748c25304b2 0x7c3888a8d0572) (w 0x9845fe8283083e 0xae639883f91946 0x2ff63d680dd1c29 0x340270ac1051c4d)))) (q (q (q (w 0x107c1bf8e151c2e 0x11b41fc8bfd0ffe 0x3a3c3d68277121e 0x385e4a08e8a97fb) (w 0x1bc745c1350405 0x3a3e4a0816502be 0xdfc3d98c91083d 0x3a4e2368d0109ca)) (q (w 0xda43d482b90f49 0xfe4651846d1d26 0x31bc0f485508573 0xa04142825f0342) (w 0x182c41285a90d5a 0xea41cf88291576 0x38bc285846d1a02 0x37420f83110336))) (q (q (w 0x1a0c1fc8437082a 0x2ff43d6848709a6 0x202c3f4890f0942 0xe8c1fc844301f6) (w 0x243c23684a11a02 0xb8a3d2cbfd0a16 0x65c13180970412 0xa0c14287710e76)) (q (w 0x7c00c87a90256 0xe7c1d58369002e 0x12ac0008e93083e 0x1eb448783f901ba) (w 0x663d28bfd0a16 0x25e2858e1f1059 0x243c00c84a517fa 0xda664588268033))))))) (q (q (q (q (q (q (w 0x18e21d5cb6f0031 0xeac15c44ab9cfa 0x645fe850b121e 0x14f40d542b98f5a) (w 0xfbc34c873d0c72 0x51c16c8e5b0592 0xa0420f801f05a6 0xae407084a511c6)) (q (w 0x1eb400c8ca304c2 0x66487846d07f2 0x51e18383010405 0x20ba15cc5311911) (w 0xa9440540198032 0x1f621d5c7fd0603 0x368c21f4699832a 0x21e406e80ff083e))) (q (q (w 0x641fc870b0912 0x1dc600c8dd30756 0x1b823d2c7490571 0xf6c3ec47ad8776) (w 0x13fc283837487b7 0x2aee6a586ca921f 0xeaa5b7c2170d91 0x322600c8bfd9ba6)) (q (w 0x213a717c0ff1b45 0xcec18c88511916 0x204420f843f066a 0x641fc87ff1ba6) (w 0x1dc63b88c8904ee 0x107c20e848f1c5d 0x3741fc801910f2 0x10fc3b880971912)))) (q (q (q (w 0x646e9801907f2 0x25e726841a8033 0x80a3b8c4990ff1 0x732513c941144e) (w 0x34145468c898456 0x396e18d83629c5f 0x34cc5eb839d06d9 0x47406d8517152a)) (q (w 0x24c426d887909b6 0x368a73ec3f90032 0x107424483ab020e 0x21e44988e7d083e) (w 0x39f600c83f909b6 0xb22749cbd71c59 0x3a5606680db1d02 0x385274bc0b7001d))) (q (q (w 0xfe41d58e2d1d2a 0xf840534e2d8032 0x3a560d681eb00f2 0xa5c36882fb0955) (w 0x22ac74a44ab852a 0x234255825f0516 0xdb43a4837706ea 0x3c01a82c90e1e)) (q (w 0xa5417b8188811b 0xdd4101825f011e 0x1d4039811b0516 0x4cc04680090366) (w 0x5940af8135026e 0x1fa46438ce70336 0x35c06680db0cce 0x3854411882d018e))))) (q (q (q (q (w 0xfe421b810512d2 0x6427084df09a6 0x38b41d587fd051a 0xd8a03acbfd1cfa) (w 0x23618d841f0026 0x3a255c31b1ac1 0xb22368c10d0226 0xa2a455c0cd01b6)) (q (w 0xdec1af49699346 0x35862f186d697fb 0xcf4221803706c5 0x39f61bd83669c5b) (w 0x19fc6458a111a75 0x1d41fc8bea9d2b 0x74c0ec8e1697d7 0x3a6630a80f89c2f))) (q (q (w 0x1bf474dc3df0a51 0x51c4c782029d3b 0x3a8637e882c9d3f 0x1fa2751c5e30c19) (w 0x2347494ea58336 0x641fc8e27087a 0x2722046c07501ba 0x2f5c00b801f1c56)) (q (w 0xdb420c80751c4e 0x6427084df06fe 0x137c26d837f0f4e 0x2345f5801909c2) (w 0xfe403a8e6f011b 0x51c4a08aba9c57 0x18fc32a82a3060e 0xc1c5ff4abb8c9a)))) (q (q (q (w 0x2ffe3dd85751422 0x168c2df86631cbd 0x63c3ec4e5f9772 0x1d4c3b982fc9cdf) (w 0x8cc13182fc9d27 0x38fc3ce87750c72 0x2f5c38886951a46 0xc6c18c8da30676)) (q (w 0x6408180ff07f2 0x10fc43c8beb06fe 0x1c2c71583f900ea 0x8340d5470b80ea) (w 0x2346e9870a8eeb 0x38ac66888be811b 0x984046841b083a 0x1d400c83f91946))) (q (q (w 0x3ec63740198e16 0x33142bc4075824a 0x28442ba408d8b3e 0x1e761088ac28e17) (w 0x1cc0ad48bf8466 0x2fae0d8809c80e7 0x622662c5f30ae9 0x13dc74e4cd1847a)) (q (w 0x1b0c1c585289b47 0x1a6c37884f90fa2 0x3a9e26d88789c57 0x2ee255bc063156d) (w 0x168c2a74ea98dfa 0x17341014eab8b7e 0x8e611c81889d5b 0x2eb2757c99f12f5)))))) (q (q (q (q (q (w 0x1752758c59f0bfa 0x153a759c54f0722 0xf345ea4eb59972 0x283617b8a0c9d6f) (w 0xdb275ccad11d45 0x178c69b4ebb9156 0x32e275ec6d700be 0x32e62a9854f005e)) (q (w 0x3a9a55bc257156d 0x7142b14ea7820a 0x16c46bb4ebf8bbe 0x6fe00481be9aef) (w 0x34da760c5d91565 0xaac4154ec39a3a 0x1bd43454ec58032 0xcc44934ec78cde))) (q (q (w 0x3b2e09183669d93 0x30ca766c2451281 0x3b143fe4ecf898e 0x2d365a68a5a9d8b) (w 0x3b462fd867719c9 0x3312769c06106c9 0x193434f8203132e 0x12cc26183749dab)) (q (w 0xc644cf8a1a9daf 0x16c093499f8b56 0x3b6e2ec80f89db3 0x184276ec33b1559) (w 0xd3a76fc3c50496 0x32843754ee18bf6 0x29440f94ee38312 0x9dc1564a518362)))) (q (q (q (w 0x3b9e3a181aa9dcb 0x154a774c01f1219 0xa5a775c63b0c8e 0x176c6c64eed8382) (w 0x128424787289b1b 0x3bc629e841e9ddf 0xa5c779c22b158d 0x16e277bcd651deb)) (q (w 0xaa440547bd8f7a 0x263e182898e9df3 0x3a5477dc3070545 0xf942964efd83ae) (w 0x3c0610d815c9dff 0x226a781c3111b1d 0x6340924f0589a6 0x30ce27c8c329e0f))) (q (q (w 0x232784c13702b9 0xf7c302408d8ce2 0x24960e389249e17 0xa5276dc3351db5) (w 0xdb2786c26101f6 0xc4c3d34f0f879e 0x3bf2788c41f083a 0xf2c28b4efd8cfe)) (q (w 0x17f418689b88797 0x25044704f138cee 0x19347554f15898e 0x237278bc6631d52) (w 0x11947674f198b9a 0x3c6e232852c9d9f 0x19541378cc50405 0x3c7633f81470546))))) (q (q (q (q (w 0x3aa43e3869d1c89 0x3c86106876c9e3f 0xf5c1b24f238562 0x2d044a08b389e4b) (w 0x1e9e1e787a69673 0x1b1a486c3111219 0x36c43724b419282 0x1a6c337887909a6)) (q (w 0x32966398ca490f3 0x241984f278552 0x70462382cb011a 0x3ca64cd82970342) (w 0x167c6cf88250a6a 0x10dc20a8f27104e 0x202c1308c730cb6 0xd9a762cec50552))) (q (q (w 0xf0409c4f27879a 0x239a795c5ff077e 0x29f2796c2d1090e 0x3cbe34d86e3077e) (w 0x296a43cc10510f1 0x29f418689291e32 0x3cc62c488269e33 0x3a9e1548ea71015)) (q (w 0x20bc4d588791df1 0x21e63548ea71172 0xaac3fe80dd141d 0x3ca245cc3f90a6e) (w 0x14d432d8437082a 0x1ff44058c7304c2 0x22e441282ab0552 0x22a2753cec50afe)))) (q (q (q (w 0x202c06e887f1e5a 0x20a415582a90ffa 0x209475388270b12 0x3b1443c88af1172) (w 0x22a6045820290f3 0x28da240c2470901 0x17f42ba48b98cc6 0x3a9e3858578946f)) (q (w 0x221c10184810af1 0x21fa14dc26f0536 0x1f1a240c99b0eea 0xcc41c3838f18f6) (w 0x14d4755854d036e 0x209441385bf0cc6 0x164c2c8858b1052 0x265c51b47c78afe))) (q (q (w 0x1f1a51bc6770406 0x21e44158019082a 0x20ac2c880188f8f 0x162c4134ec590f2) (w 0x6d42a785351e53 0x15fc76288250b7e 0x199c43c882b0032 0x15d23e3c7c71e5b)) (q (w 0xdd410189970bfe 0x17fe322869d0d3e 0x1f1c799c5931051 0x1f1e43c882b0032) (w 0x2ccc2f982530c49 0x6dc198838f070e 0x14d45f58eab0a9a 0x162c4a688270fd2)))))))) (q (q (q (q (q (q (q (w 0x15fc20a8e310b7e 0x1f1c43c882b0032 0x3b1441286630ffa 0x21e441580191e66) (w 0x20ac00c8f331e5a 0x12ec36347c790f2 0x21e62e382028977 0x193434f8b2b0d92)) (q (w 0x84c311494d8d8e 0x44c1a74b2b8b8e 0x76c6d180f91e3a 0x1882755c9410336) (w 0x70476d46218bf2 0x231618288c49d8b 0x250417885f31d55 0x153c6748cd89d57))) (q (q (w 0x196c514864d1302 0x26062d085bf0df2 0x2f2a796c1470311 0x51c5834bcb8b2a) (w 0x90e2fe8242960f 0x2b6a4dcc6011371 0x195414d4f3589a6 0x1a7c756429b828e)) (q (w 0x172c26786c29d5b 0x3cde1c587d0899f 0x25043638ead0d91 0x26e679789b89d5b) (w 0x1b0a15fc2bf05e5 0x76c77d4f379e6e 0x17345b7809c9df7 0x2dbe2638eac813b)))) (q (q (q (w 0x366a79cc5fd142d 0xa6c5834d9b8bba 0x14d4331809d1d5a 0x19fc77d429b8cfe) (w 0x22c1238d6e960f 0xac551408b811e 0x15de32d85769547 0x30aa6b7c45b1b15)) (q (w 0x163c6814c2b8cba 0x2cf63358b3c9a07 0x371a66dc6fd19b5 0x198c2674d8b8336) (w 0x2b8e2828ae2899f 0x35d22c3c587147d 0x19f45b24a3f88ba 0x35d63318eac96cb))) (q (q (w 0x3caa5b7c66316dd 0x8fc0454dc78bf6 0x8fe0e2893e8117 0x2c7a49fc0051c5d) (w 0x19342ff4e2f85f2 0xb8615882e08bff 0x2ce255dc6471575 0x2cf40184b398b3a)) (q (w 0x2cf62c28cf88063 0x357a67cc199156d 0x66471c4d5f85ba 0x3ab627c8f189c73) (w 0x21e277dc1510841 0x250436386c90d3e 0x75c33f8bfe90f3 0x191432882a297ff))))) (q (q (q (q (w 0x3cae108860c9e33 0x28f60a38a3d1d3d 0x17b2554caa911b9 0x17ec5d645ed9b2e) (w 0x14a25d6c5350b2e 0x8e409c4d9787c2 0x3cee37c8c288473 0x231e32d866f118d)) (q (w 0x3cf674885c9146d 0x216279fc13f0909 0xbdc36d48598b16 0x3e432a85d90546) (w 0x110419a80fb0af2 0x24c626d867f1262 0x1bf42df84c718f5 0x3d0e2c588509e83))) (q (q (w 0x2052401c58b1005 0x164442748158b16 0x24a455082029e8b 0x164442c4aa18cce) (w 0x193431f86c690b3 0x19541378a369e8f 0x3d2e1228e949e93 0x20127a6c593102d)) (q (w 0x3aac4a648058b26 0x3d3e13282829d57 0x2d127a8c6fb1185 0x102c4784f53866a) (w 0x17cc3144f5581d2 0x20e470c883e9eaf 0x1a6c3e788a69eb3 0xc2c41747cf8cca)))) (q (q (q (w 0x3d6e12f82a2914f 0x3d7603480ef02c9 0x4dc0b98d2d0141 0x13dc04481889ebf) (w 0x6241d980a69ec3 0xc9c2aa4f638112 0x18427b2c6650b96 0x20aa7b3c20f040e)) (q (w 0x31e40f94f698552 0x3db67b4880a9ed7 0x15d43dd8b071421 0x19fc3638f470ca2) (w 0x19fc6634a1183ae 0xf3c3054cc783ae 0x3dc602f89c89edf 0x594365802b1999))) (q (q (w 0x12fc0cd80ef1812 0x3dd60778e389ee7 0x14527bbc7c7103d 0x136c24384cd02f6) (w 0x19fc411882f129a 0x24c27bcce191eee 0x1ff4411882f1232 0x38647bc82d11ef7)) (q (w 0x32cc7a34f7983ae 0x178c1d685751502 0xa0c36a820d0bb2 0x355431b862f07fe) (w 0x20bc7bd84db1262 0x32ce3fe88230cfe 0x229e1ba88a71e5d 0x23743638395096e)))))) (q (q (q (q (q (w 0x19fc65986cf0d36 0x132445343959eee 0x3c12264c6cf096e 0xc0c72786e501f6) (w 0x1a6c12f84c90f9e 0xe541688f7b0502 0x3ddc7bc87fd1052 0x15d21cac1d70cfe)) (q (w 0x19343468f19164a 0x19fc78e85c70d96 0x8544e286ca8993 0x28dc2fd81a103e6) (w 0x195413788870506 0x31bc34d81d704be 0x6dc49c48a783ae 0x221c4a74cb38a6a))) (q (q (w 0x1b5417b85d901f2 0x136c498862f10fa 0xf6c47249318cfe 0x7cc2c6824b04ae) (w 0x28dc0d08beb104a 0x97c32a826f0506 0x4ac07d805718de 0x1a6c3548afb024a)) (q (w 0xf6e0eb8931105e 0x229e47f8b9d114d 0x4340078b9d1ee9 0x1334453894f8226) (w 0xf6c0ca817b0fb2 0x24c441787c7103e 0x94451043db83ae 0x5ec3ec89410bfa)))) (q (q (q (w 0xa0412f8075032a 0x24c441783db05a2 0x3db41ca87fd1046 0x199440f407583ae) (w 0x1d63e38075072b 0xf6e25f84c70fd5 0x1eec0d083bb1ed5 0x97c32a88870506)) (q (w 0x13b467948a783ae 0x193464c4cf386ea 0x3e430c8b7e9e0b 0x134c19a81f30a52) (w 0x49c44d844300ae 0xe0469446198c6e 0x7fc6b085450a86 0x9e6318863504f2))) (q (q (w 0x19544538047198d 0xe5c05045458cfe 0x4fc0b985d31a5a 0x5ce34f82cf0d96) (w 0x944043802903e5 0x35a2014c1730406 0x55c21941739e96 0x91c2b581810722)) (q (w 0x195c44389110f76 0x25040a38b070caa 0x12fc0eb819b05e2 0xa8c5928b2a82af) (w 0x18620c0c67f1e3a 0x60407d8125031a 0xa1412f86310342 0x1bf44a682d10502))))) (q (q (q (q (w 0x60669781d70cfe 0x3c14167c70b14d9 0x9e22b5c2f71932 0x9e6142828304c6) (w 0x182a167c64d059d 0x12407c85d907b2 0x65c47f8f73001e 0x20a428581d70fd2)) (q (w 0x186604483748ba7 0x2e428d84850306 0x102c199843318d2 0x63c3ec8c9d173a) (w 0x40c38787350ba6 0x4ac093818d01fe 0x8542e881f300ae 0x12fc0eb86cb0b52))) (q (q (w 0x1eda05cc7c7103e 0x15c6b081270206 0x84c14081f30c62 0x69c16780b905a2) (w 0x8142b582790342 0x209417b81470b1a 0x19fc77e82a3160e 0x6042a2882903ae)) (q (w 0x34bc3e3881f097e 0xa43ec40b9886e 0x12fc7b987e9031e 0x32747374029831a) (w 0xa67b980290fd2 0xd6c1258a9f01f1 0x68422181f3066a 0xb4414082850c6e)))) (q (q (q (w 0x32cc412858d0052 0x49c0078057053e 0x3ec089810d024a 0x60441485450172) (w 0x75c21b8d2f1c3e 0x1f1c40f84bf0a16 0x3c543e782428053 0x1ff205cc4bf0de2)) (q (w 0xa603a8f6d0052 0x1bf463d85c519e5 0xa203ac19b1dae 0x2442014c7c7072a) (w 0x606328865714ce 0x582121cb890d95 0x7c44a0806f02f2 0xa8c583814703de))) (q (q (w 0x3d7a0bcc1d70cfe 0x28f213cc0690336 0xa7e67c8c690a36 0x83405a82b505c5) (w 0x1c3c14082830802 0x5e439a825f0ed6 0x16c03087d9032e 0x1aa4092812700be)) (q (w 0x1f1c40f84bf0a16 0x3a167c7e90336 0x34543638b89053e 0x195c14082d11ee6) (w 0x16740bc825f0ca2 0x66c25f86650b32 0x2f4423c429f91fe 0x12bc34a8d230466))))))) (q (q (q (q (q (q (w 0x1ea41b687731c7e 0x2f5c387843d0876 0xf6418a831d06ca 0xa7c3ec8061146a) (w 0x1aa416780ff0206 0x20942ce88290afe 0x2e4417850b0b32 0x1f1c40f86650fd2)) (q (w 0x3bc71c87d8853f 0x49c007805700c2 0xa7c07d8113021a 0x1fa43e3881f097e) (w 0x1fa405c882f075e 0x207c332859d1052 0xf3c1c2429f8f8e 0x11e2167c5ad062a))) (q (q (w 0xe5626f83ff0d2a 0x348c1b685ad1edd 0xb4c16c875a8877 0xa140d287b688f3) (w 0x1c5c21d85e308f2 0x12be08180ff17ae 0x69c671831d11d5 0x100413280b48a8b)) (q (w 0xb3c1ca836d0592 0x5160a8814f028a 0xb243db85e30875 0xa041428265034a) (w 0x494093805b028a 0xa7c70f83af095e 0x15142ce88290a16 0x5162bf8599104a)))) (q (q (q (w 0x29641ff8d030f25 0xe1c199414f8882 0x2fc42158b9b053f 0x16640bc865703de) (w 0x12be7aa84cd0cca 0x12bc0898f75001d 0x6340ca80570fb2 0x3d542668125024e)) (q (w 0x1f62257c7c7103e 0x2d840c0818d02f2 0x1b3c26d87071236 0x167441485990d06) (w 0x207c26688230cca 0xb4412141798f8e 0x195c1408bf10856 0x20bc34d8c6f04be))) (q (q (w 0x133425780fb02f2 0x1f1c40f866503ae 0x248a0bcc8230b32 0x40c26c84d5093a) (w 0x49448d895d01fe 0x208c0bc87e902f6 0x20942a2814508ce 0x16742cc87fd1052)) (q (w 0x1a0c21b80290afe 0x3d0478f40299eda 0x3db40148c10828b 0xc0c13782a28053) (w 0x606131828082f3 0x33f2121ca1d087d 0xcf414c8a8d1d7a 0x12be08288951b12))))) (q (q (q (q (w 0x349c2ec8d7d1b11 0x15ae0828df3020a 0x8ac02d820d1bd5 0xa5c67e88910562) (w 0x41413088e3052a 0xa42ac87fd0ba3 0x174e2008d368053 0x31d4385cec511a9)) (q (w 0x3a44e5476b92da 0x1ede3388f508f53 0x31d422082fb0ba5 0x23522e9c105192e) (w 0xa34156489b9db6 0x136c082876a914f 0x23ae02084448ed7 0x23fe33284cd1681))) (q (q (w 0xe1c1d88d2d07e1 0x74c43c87e69397 0x35ac07c4a1d83ae 0x3a7430f861503e6) (w 0x336a536c59d0a52 0x15d42f883751d22 0x1914326869f0d3a 0x3ec4494a8d8b3a)) (q (w 0x1f9c0ce8f1d0faa 0x15f23eac19b031a 0x272c4cb8375076a 0x338429482f1070e) (w 0x10cc3f4819b1397 0x1934327869f0d3a 0x134c33280d50c8a 0x2a7e29b80c7097e)))) (q (q (q (w 0x2a7c79b8ea50a51 0x12fc269866501aa 0x6fc1a74a9f8a6e 0x14a474c8e9d14da) (w 0x8743ea81bf8b3a 0x287454686c70d86 0x35421b8a9f0b3a 0x14dc25f84d30cca)) (q (w 0x1a744e584328fab 0x3cdc174864d0c9e 0x12fc294866519c2 0x1fc433f89cb8336) (w 0xec41ba4a6d9026 0x265c1938579153f 0x193c34f869d0866 0x166429a86650c8a))) (q (q (w 0x1f9c6ab8e94964b 0x199436881569683 0x55e40c85991966 0x322c663805117fd) (w 0x182a40cc5990a6a 0x206440b4b7f8b26 0x17646b482ac97a3 0x2d040ab8bd116fe)) (q (w 0x2c9436386c30b52 0x19943678529078a 0x166425f8535013a 0x15d41dd837482af) (w 0x10cc4cb83270af2 0x1914327869f0d3a 0x2c962cc85350cca 0x2c94363819b1681)))))) (q (q (q (q (q (w 0x14d42cc809d02ae 0x12fc33286cf14da 0x1fc433f8eaa82af 0x55c2ce81451026) (w 0xa406a80c7086e 0x1f5425f84d30cca 0x1f4c45041458052 0x133433288f1085a)) (q (w 0x2eea3e9c43708ce 0x17cc78e86290226 0x2ce443c82f104a6 0x19fc332859d129a) (w 0xa6a3eac4cd03ae 0x1b441238a1102aa 0x32cc6b48e9502e6 0x13343ea87d30b32))) (q (q (w 0x134c0a288110fde 0x35436780c7086e 0x36020a2c6650052 0x1934328868d166e) (w 0x34c41378d8082ab 0xdbc1c882f30c06 0x1b0c3e8821d1aae 0x199436781550d8e)) (q (w 0x1b643468c988537 0x75c14d82f7060e 0x272a14dc6650fce 0x12fc3328e870c8a) (w 0x1a3458c81549027 0x17641ff824282ab 0xebc1bb86d517b2 0x55440b84f706ea)))) (q (q (q (w 0x1914326868d0d3a 0x5f4151880a8487 0x5c40ae86490cae 0x1f441c883970866) (w 0xba44cb82430d86 0x204c28e8ce105e2 0x223425f866501b2 0x14dc14d817d818e)) (q (w 0x90e25f80d5018e 0x5f606a817d0fe1 0x19945a08b250d8d 0x166425f8535013a) (w 0xcd42ec88d68537 0x2262174cc8b1ad2 0x2740ab8b25099e 0xa6c2cc84bf0a6a))) (q (q (w 0x1b3c06a824302fa 0x27621b8029018e 0x3c7407d889b0889 0x1f9c0aa86c30b8e) (w 0x368c44b81be82af 0x171436382f10336 0x199425f8a8d0d86 0x28740ab8f41086e)) (q (w 0x35425f809d0b3a 0x1f4a04ec6650052 0x20443f787d505d2 0x3540638437013a) (w 0x300204ec1450052 0xc9c1ba4145833a 0x24440b88b0682af 0x250478d838b071a))))) (q (q (q (q (w 0x5541ba84cf19c2 0x3b3c26984f709da 0x5560eb819b086e 0x10dc0aa8da300e9) (w 0x20cc3f583db0336 0x31c3e3809d101a 0x1f4a03ac02901aa 0x142c0eb89310b32)) (q (w 0x24c204ec7e91016 0x1674156815583ae 0xa406a80c7013a 0x16740aa407580ea) (w 0x1f1c03a881e813b 0x147c4b2836680eb 0x34c43dd4171878a 0xd9c1b28311066a))) (q (q (w 0xd8c1888d3082fb 0xb2401a833d198e 0x10dc0be83cf06da 0xd9418a8e2882fb) (w 0x29ac1b141bf86ce 0xa6e06a87e88487 0x1dc68a83331999 0x289c7b98c0902ca)) (q (w 0x14760cd86651282 0x1fc0e5833d0085 0xdb438f87510592 0x27ec3ef81bf079e) (w 0x5f40f8851d0446 0x1fe0b8819b0ab2 0x48c03f83d9037d 0x32c06c80c7023a)))) (q (q (q (w 0x1fe3e380d507b6 0x94451085d90875 0x18402d87d90592 0x6fc5eb8f0e82e3) (w 0x147403f81710252 0x20646868829104a 0x36436780c7086e 0x1f1c06a83db0196)) (q (w 0x134c14d819b03ae 0x2c6a03fc4e109be 0x111446a8a59074a 0x62428d8c1282e3) (w 0x2aec583808b0cae 0x2094183814f01f6 0x20a41d782e90a3a 0xf6c06c843700fe))) (q (q (w 0x75c33f87c701aa 0xab4063829b0336 0xa403a86cf0e0e 0x1fe3e3881f1056) (w 0x331c4a081130991 0x119c4788653198a 0x167426686650cfe 0x1f1c419843703ae)) (q (w 0x181c37e8e610fde 0xa406a80c700fe 0x184c365407f80ea 0x194c66285751282) (w 0x5f66f4808b8c9e 0x22c3eb81991c2d 0x119c4788b610c92 0x1334332859d0a16)))))))))) (q (q (q (q (q (w 0x31c21b809d0fce 0x142c38384db01aa 0x554406408b8d9e 0x1c1c3e3859d0116) (w 0x1d403f86cf0a16 0x31840df40758052 0x22e3bf832480ff 0x1ff204ec37906c5)) (q (w 0x8cc43e407580ea 0x5c60b888d50882 0x25b203ac8a700e9 0x41463a85d30082) (w 0x3a0469b41cb89b6 0x362464b84390532 0x23ac2e942e9820a 0x2042264c10518ea))) (q (q (w 0x146e2cf87b70552 0x167c28d81551015 0x244ed415580ea 0x277c69883b10666) (w 0x94c66285c50b7e 0x554154880c8a37 0x22320aac0750f8e 0x174e37d84611856)) (q (w 0xa406380751046 0x3642ac81ca8e3f 0x5560aa80290e3e 0x31ec59c81d30a35) (w 0x21e42f9859b0ce2 0x1fa432d86f9099a 0x35403a80c702aa 0x1d63e3881f0052)))) (q (q (q (w 0x174a0aac4bb06e9 0x72e32d84611e76 0x10b203ac0750ff9 0x147c1f380690666) (w 0x94404389fb013e 0xf9e0cf84cd0a3a 0x208c3f480b9105d 0xa406a80751016)) (q (w 0xcf412140b98cca 0x1bc45068d648487 0x208c41786770d36 0x30ca05cc0b900ea) (w 0x20cc23286f107b6 0x10dc05c883f0fd6 0xa406a80750f8e 0x1a6c78988fe8173))) (q (q (w 0x1f0c6408e6687b7 0x1c3c164844112ba 0x350c716811f0246 0x10b41fb831114f2) (w 0x164c1ea846711e2 0x32c06c80c7086e 0x12ee41484cd0a16 0x944043830d0491)) (q (w 0x3a3c28dc5fd03a6 0x12ec415451d8332 0x1d405c829b0ab2 0x1f5214dcf770052) (w 0x19942ce81d702fa 0x3543fc84cd0cfe 0xa406380b90a16 0x1d414d8e19086e))))) (q (q (q (q (w 0x3d6440640b9855a 0x301417b84d3192e 0x20fc34d86ef195a 0x1f1c14d86070172) (w 0x1d441740b980ea 0xa6e1ed87ee82fb 0x12ee3e78b6d14b5 0x166e2fd85071a21)) (q (w 0xf544e2817b0975 0xf6c78980d50fea 0x72c376829b0ce2 0x72e2cd80d5018e) (w 0x72c65689c51931 0x1a6c32d8f130b36 0x2e4014817d0dda 0x25042bb815482fb))) (q (q (w 0x1a6c32d8f130b36 0x5f441f87eb0dda 0xa406a80750f8e 0x1d63fe80298172) (w 0xccc01580250141 0x1661ec80588173 0x137c0aac3ff0881 0x72e2008d8482fb)) (q (w 0x2bc214dc1991d1d 0xf6e69985171526 0x2ca225dc0810141 0xccc6344577875a) (w 0x166e3318bca8667 0x22222e9c2d9158d 0x3545fa471f81aa 0xbca3ddc1050f6f)))) (q (q (w 0x12143e786c7027e 0x1b941ba8649096e 0x2a2447f86651816 0x1f3e34d8b77121e) (w 0x189c18883c51af1 0x224406384310426 0x223c59582d10afe 0xdd42e385f511ba)) (q (w 0x326418284b70406 0x209c4878a890f9e 0x2ddc34d82770cca 0x202c18587ce8427) (w 0x243a109c2770426 0x84c34d8c0516ee 0x427 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(12,66527433515093),(16,515044718053547161499015979150),(20,1139537711398051893),(24,1153060607123431581),(35,9076843046387410083975),(39,75264192600716641195188359),(42,7305658333200229924999),(44,508963937195270151),(54,1121523314164293729),(57,56825896815999337094086789),(58,139103724535895),(61,4138096883630202113681146359382149),(62,67102983767830900373586054),(63,23386535333336580227482879474884085336175571697668),(69,14315123807345938309124),(70,9187519004480455884934),(72,9187451443338951557268),(75,14610384303066133938244),(76,1148517422460141725),(78,468418896635412488),(81,7674638251220450508936),(86,25389988096791959916683270),(92,68916446482411162749247630),(96,100067639189659),(98,968371786755506323),(114,25389360799403214108672004),(123,116560313417877),(124,1071984270166769830),(140,118209782145156),(156,76774980719648480066453646),(162,9335137992517187502225),(163,12819292332),(167,34155881069802362478182404),(170,51683154124822),(171,1031444175731146949),(182,999917878961684551),(184,38387527302855832113430532),(185,9372026980363983642807),(187,563003285842878496),(188,77078097640790622163222678),(189,10469777441),(190,69825095983126),(192,32989308690452),(223,2109620689871750406034878000857092),(229,51682885427219),(253,220455974060076),(255,69825297104947),(265,633902378470253120927019229237),(278,30239925592079),(284,76774980719650129333895310),(287,468430989786751023),(289,4949452701289053749911102081269767),(316,68007870329103000978653317),(333,9335043388883103547537),(334,616568497283720817802066059390),(335,125358352932996),(339,2147647493),(347,37782916774036839080493084),(348,88859885128368867582066694),(351,860291444757594268),(356,224851335888900),(357,9335097462319832735908),(358,9076897086833086128283),(359,508962289404715020),(368,311979932732311739251640287236),(372,30830818412895285970878468),(374,9445872508950931742893),(383,4612176961917619044372),(384,1482806),(385,140200551833772),(388,495453140528439334),(391,436895898602283028),(399,68726255427661),(400,382851053470777349),(401,55531511914501),(409,626466576952128180762808254596),(420,74357129229057803783684231),(436,125907370434662),(438,224306412503116),(458,572007736318550042),(460,3984965149813551693844),(467,38387453479846891496267846),(469,442420),(470,224854020571180),(471,69826572378191),(485,508960090515693600),(493,14610393316863263375389),(494,33853465129440271045066768),(499,42706581408500282220346812492143534216),(503,213856219611140),(505,131956429430928),(506,1026939476591943827),(514,14351972260597132320786),(520,9445872508951737270445),(534,990910679573102740),(538,9261364524272049627284),(541,1010197459621102682592735060046),(547,436900846605959197),(552,999917878962077846),(555,126456656355462),(568,441403896880578610),(569,29017651143494064922656795),(572,1819487788119474205),(576,10773348945742050795524),(597,3320796782121629925382),(599,38387564196340129564385300),(605,7674566190327542120583),(612,4685932413567103328260),(615,9445872513899338244253),(627,4649007398023202455628),(644,74357940935341591244529842),(653,140203236122769),(654,77078356093386377659580561),(665,213861857525859),(669,37782953708079925550268453),(674,468429890140667909),(680,1062977070777794724),(683,3689546993467687747588),(693,8560329651539981877303),(694,5071206587893929989214439466221718),(695,68725987065885),(699,33854018585804027250196524),(701,563007134804648013),(707,4686017992406793510960),(717,9335137998565105508516),(733,901257829432703996034072281156),(740,633898146676441616215547707565),(744,459414994439020564),(745,4648863266889993142301),(758,38085258954455229361668140),(767,9335183032362355753132),(780,119860458823823),(784,77380144848956864553672879),(844,9664471073),(853,4612172464368527114300),(861,47834259308599),(868,1153060608667254972),(870,46733271195701),(872,12282159236),(883,1153061708313116862),(884,1153058409375523029),(901,574473998380395573308752715798),(902,563003285574426677),(903,216055242866692),(904,218254266122244),(905,217707194990636),(906,213858904293420),(907,222652312633348),(908,3318039),(909,3984965149814021595204),(910,130300517498972),(911,391843407708028957),(912,14967038078),(913,3186967),(914,3252503),(915,3173083187703512612868),(916,3320765255823988736044),(919,3318043),(920,3350811),(924,3318049),(925,3350817),(927,3219749),(928,3252517),(930,3350821),(931,3186983),(933,3252519),(934,1805973140476846086),(935,257522661627091293989276532740),(936,3350823),(937,216057927548972),(938,213861052039244),(939,563009333223923732),(940,216060075294796),(941,222105241501740),(942,9003024538847128756372),(947,3350833),(949,8560329651540653170743),(950,4575067281746162974748),(952,9371648620262064889941),(954,1315106070867517444),(957,3350847),(958,9445872508950864920789),(960,3252549),(961,3318085),(963,3187015),(965,3252551),(967,220458121805900),(968,222657145061452),(969,217709342736460),(970,14647120165776485146642),(971,14757823148216879308818),(972,218259904036963),(973,117110270566547),(974,4021664959535279095836),(975,222108194734179),(976,3318111),(978,118478567708927282362368006),(979,307043285439372167850207330332),(980,8117526762517664342163),(982,77380661420849020725223623),(983,72544293892951421138469045),(984,54429382639636),(986,567041827846159126976353247292),(987,53329870954518),(988,8560329705973257527462),(989,436896996302168093),(990,33853944789819433645621292),(991,33853944789827131569438764),(995,16979255381),(998,77380144857964065217847501),(999,77380661434357070224146612),(1000,633901773896676373164203933900),(1010,98966516178965),(1023,1008905279020638229),(1025,1035926878462746676),(1026,1080962874736451636),(1034,1035927977974374454),(1068,126459139006569),(1082,56631157776466),(1083,69827377741886),(1084,77380587606848379209236637),(1085,563009333223923780),(1086,69825297276990),(1087,46733271162933),(1088,9408812373322977894598),(1089,3837386676579804168214),(1090,46732801212438),(1091,1071984270166614182),(1092,47832447057940),(1093,572025879736934462),(1094,633901773527669425848832401556),(1095,1153061708313116883),(1096,32989040254996),(1097,2147663889),(1098,67624126308374),(1102,959353042293014660),(1103,68723168157725),(1105,34088551882774),(1106,1148557009912430812),(1108,102266125279367),(1109,224855832305670),(1110,8744711522236567945300),(1111,141304224751712),(1112,141303955292256),(1113,9445872512251077689564),(1114,495453140528439366),(1115,141304358969468),(1116,9335137996365948010660),(1117,192970331111500),(1118,9408979022454189686972),(1119,33551713168274343802077212),(1120,9335174030110970544343),(1121,9445854497302006997205),(1122,17114325164),(1123,1148557009912398040),(1124,4464621033075656753200),(1125,54432134520902),(1126,468429892288667684),(1127,15637348452),(1128,69827377872990),(1129,9076811512942943682710),(1130,572017632124526614),(1132,47834460618772),(1133,69827377872958),(1135,127008022601863),(1136,9408979022453115945148),(1137,30240126828564),(1138,42041906573270440252408935167459459104),(1139,9445872508951536042172),(1140,7305734894393693896839),(1142,9445872513898734067869),(1143,572019281996005438),(1144,9335025395928627650708),(1145,995415378712182941),(1146,121510330744989),(1147,1153060607593439420),(1148,9445872508949925167261),(1149,86322065752196),(1150,468427692728123400),(1151,9445872513898264248477),(1152,1071984270166769847),(1153,1153060607593250925),(1154,69825498669118),(1155,9335052421375286984858),(1156,77380587521269540660576461),(1157,139103053660317),(1158,887255859863134228),(1159,17114587340),(1160,1153060608667254963),(1161,572025878662783005),(1162,72845455256526777146785932),(1163,69827377725500),(1164,45633759518740),(1165,62128917299232),(1166,33854018585810625662386222),(1167,34088551882790),(1168,9445881522749001547998),(1169,3320765255821304053764),(1170,255033179546521786635035754500),(1171,623995533130310267332200071364),(1172,139100905971886),(1173,32989040255012),(1174,563007134804353069),(1175,103912238432364),(1176,70126220757660545743331415),(1177,55531511914578),(1178,108308070047826),(1179,139102919516317),(1180,8560320698775009263749),(1181,46732801359908),(1182,71335183677927803335647252),(1183,1324114371378864147),(1184,139100905914525),(1185,75566866777478066511241399),(1186,69827377856604),(1187,62128917299292),(1188,54431530385428),(1189,76473634987712128990462130),(1191,76472675617385063984062609),(1192,391851654179504150),(1193,9445881521099734106327),(1194,15301517381),(1195,73753035317191154129739940),(1196,9445854497302007029976),(1197,508963939007643716),(1198,62128917282848),(1199,9445818464106941382829),(1200,140204578291884),(1201,572025879736918108),(1203,56631627538470),(1204,73751153519583464705466516),(1205,9002984003701568995476),(1206,572010484829044791),(1207,47833453879334),(1208,633901773564567414845756317716),(1209,30240126844950),(1210,9002984002601855197205),(1211,10133700616),(1212,55531511914516),(1213,563017031214735452),(1214,604184865318429912086009036892),(1215,125350500278292),(1216,9335174030110769184956),(1217,55531511914549),(1218,563005485268770869),(1219,103909553528885),(1220,414377898519330836),(1221,62128917282833),(1222,604184865318429912086008791125),(1223,9408839379524223475862),(1224,8892402627796626964589),(1225,563017029805252677),(1226,81919790981188),(1227,127006076666023),(1228,105011884277870),(1229,46732935602212),(1230,125350500278325),(1231,4612194982366664106044),(1232,10804690952),(1233,103915996954781),(1234,103915996954652),(1235,68725651431484),(1236,563000536661000252),(1237,2039860),(1238,50583239688245),(1239,468421095859994629),(1240,508962288934977606),(1241,436900845532217353),(1242,572025877857476637),(1243,7896026205001935413382),(1244,633902378470275652120437309614),(1245,105007051751446),(1246,9224371956933029675165),(1247,1148538865957093533),(1248,1139532216055480524),(1249,131947905663008),(1250,139103053717710),(1251,1148555359906676919),(1252,29139205685253),(1254,62870636653085369849487502),(1255,68725651243059),(1256,563000534983155732),(1257,563003285104230429),(1258,1148553160883421371),(1259,68723033915421),(1260,15503515702),(1262,594278926303732231058777817224),(1264,8117553784115428565140),(1265,75323526479942),(1266,9076811516241478590614),(1267,563017031214342189),(1268,1135011022027194523),(1269,563003285440167968),(1270,85770296074293),(1271,486445941139071012),(1272,9445818464106941358256),(1273,8523404687681584226503),(1274,495453140528291910),(1275,4058752127208035762198),(1276,62129386864657),(1278,572024230469492830),(1279,562996688168656916),(1280,1121523316177813670),(1281,66497856833787026402869393),(1282,74357239914028594649227462),(1283,9076811514592278274246),(1284,9076770979995400183955),(1285,972895730301067411),(1287,125350030491668),(1289,38387490413869084560539692),(1290,468430991934283783),(1291,8781695141208258961583),(1292,77380144799408473029337248),(1293,563017031214735420),(1295,4612194982366663966756),(1296,8781474434586324025489),(1297,9076843046387409543207),(1298,56631157776406),(1300,9445872513900143747260),(1301,8855473099851636269140),(1302,56630687973398),(1303,8892375604549394137252),(1304,73753035317191151377784965),(1305,108308875313160),(1306,508963937061052424),(1307,9408884439714182414508),(1308,8892371100950437871782),(1309,495453140528324646),(1310,67102135271650004267352209),(1311,9187514498681872752846),(1312,544997684566949905),(1313,72846082459336082153635976),(1314,66497856797758229383905413),(1315,544992186539229222),(1316,1787976885586771972),(1317,8781650092566125265041),(1318,1139534415213011092),(1319,9076870068535266418886),(1320,73753035317191151982002312),(1321,77380661402831873436532908),(1322,77380661402821421431185430),(1323,9445881516150925017260),(1325,9445881518899099713708),(1326,1144039658134085701),(1327,1144039658134380649),(1328,1026920778719633462),(1329,1026937271394050132),(1330,77380144799411771899838671),(1331,348491185633614272747359012979740235178194),(1332,1135032458745421929),(1335,604171565363247440832281976853),(1336,7047444454062500708488),(1337,4612172464368527310884),(1338,3136320334185749331972),(1339,55531511914525),(1340,508963939007627272),(1341,53332018757661),(1342,9445881522749001416894),(1343,218256749289476),(1344,1837530776884428881),(1345,4169459613798752714829),(1346,9445881521099733065823),(1347,118209647976595),(1348,1153061708514443439),(1349,37480722248671019093557292),(1351,4161200147),(1352,53332421550148),(1353,572010485097168925),(1354,572010485097603104),(1355,1153061709319692478),(1356,9445881522747390746814),(1357,4501460462632102674469),(1358,45633893752854),(1359,119860794851527),(1360,9445872497403442348204),(1361,108313439338637),(1362,10804756496),(1363,9335025395928627847325),(1364,77380661434362020106969276),(1365,222653050953734),(1366,572019281996062790),(1367,34155991781788153232621605),(1368,69822679752751),(1369,1067415241476603984),(1370,53199119357155448965939336),(1371,779210707002597511),(1372,508960089911697440),(1374,4685981960860727042128),(1375,4612194982366664212548),(1376,572025879736918076),(1377,2250764014361342476316),(1378,567488191557648428),(1379,567488191758975020),(1380,564567156693471044646867304605),(1381,68725651243067),(1382,68725651234845),(1383,9408965508355497582782),(1384,69827176046639),(1385,69825296998447),(1386,37480832969667857997201452),(1387,109408386940936),(1388,9408979023553701462238),(1389,1153061709319749815),(1390,1139542110049312935),(1391,167681563672652),(1392,30239858483222),(1393,1148557009375387829),(1394,468430992672219143),(1395,468430992672809039),(1396,1153061709319692471),(1397,77380661380308928101482672),(1398,486445941273698372),(1399,6567824606745649446964),(1401,37480832969669508069965868),(1402,127008962543797),(1403,77380587498732848476881044),(1404,141304359002224),(1405,141295700902000),(1406,3837377684776262672452),(1407,544992186538844167),(1408,9003002018100078477460),(1409,9445872513900345000045),(1410,572024229395554336),(1412,468427692862652424),(1413,108312969494662),(1414,37782769240639187515318308),(1415,57181114761233),(1416,27808467073952805745115140),(1417,631425591586668718407550746814),(1418,9003002018100078084165),(1419,8117535783463230546077),(1422,572024229395554366),(1423,69826370846779),(1424,1837521980522930254),(1425,8892262985418631422092),(1427,9408979020803647176885),(1430,9408947493957323702462),(1431,9076798001594171441302),(1432,68725584339012),(1433,76473561164703735578198173),(1434,468429891281420293),(1437,73752887684684622807072900),(1438,60480052568151),(1439,53332488609824),(1441,77380587633869974691815598),(1442,108308875231240),(1443,73752518749803148616515732),(1444,9408961006405741690977),(1445,633902378211985201893505482950),(1446,9445881518900375175340),(1447,1824027674583752780),(1448,1783495277937418316),(1449,1121517267924459668),(1450,9408961006405808742613),(1451,14967038156),(1452,14429642806),(1453,4612194982366664065072),(1454,77078245480477032680317118),(1455,1080987069898653895),(1456,6510329873),(1457,9076798001593969074199),(1458,70126220933327874010955926),(1459,37783101295547713162223684),(1460,117110136283270),(1461,68726725247067),(1463,9445872502354197463197),(1464,1080995317645164735),(1465,633902378470248625024578281678),(1466,8523395679932774531204),(1467,9445881522748665798861),(1468,7674638264415596716172),(1469,1148557009711145135),(1470,6493974569610130817159),(1471,544997684701659216),(1472,468427692862636064),(1473,125356473090102),(1474,68725181661213),(1475,563007134804754509),(1476,130307430326404),(1477,98531291680774055686422596),(1478,57180980633668),(1479,3837386691975785865248),(1480,468430991464718404),(1481,574473698178451860763951825030),(1482,463901001544548359),(1483,255033179546539802133392408580),(1484,468430992672694351),(1485,7674638254519052542088),(1486,9799082121),(1487,109408386940996),(1488,14462814868921438027822),(1489,10847149425139122552871),(1490,7674638256168252850309),(1491,130300517253180),(1492,1148538315999994054),(1493,88255422209552704338296836),(1494,1148554809681158351),(1495,131407076188294),(1496,1013431426489106636),(1497,123709890928846),(1498,76473782561672966145056988),(1499,348491185613331859818718580726797480648852),(1500,9445872513900143747292),(1502,468429892288561160),(1503,1067410293070250052),(1504,609136020532996765652402487430),(1505,9187514495383337353363),(1506,62129319985231),(1507,73753367372096930460377261),(1508,1121527164602982497),(1509,9003096605238333579428),(1510,1121526065091354820),(1511,9076770979996407218326),(1513,572019281391935567),(1514,37480832969667857997201445),(1515,224855966539780),(1516,3468393257657849970692),(1517,161084493905996),(1518,9003002018649834405957),(1519,1148557009912316094),(1520,62129386848273),(1521,9445872506202488479932),(1522,55531042127892),(1523,508966138433806372),(1524,52232909922324),(1525,1139538264443338925),(1526,75566940623003906559590578),(1527,9224493560170953719986),(1528,9003002018649834406021),(1529,9187469459386929922181),(1531,53332488618013),(1532,29139205857302),(1533,8080525186881019019419),(1534,468425493705179204),(1536,76473450434700800018350225),(1537,8301967182757513920662),(1538,9445881521099398504670),(1539,8523368657784919343254),(1540,594282856124500891624589729940),(1541,1153061708514320574),(1542,9335178530960543547549),(1543,3689610048812018343940),(1545,9335065929974743187604),(1546,2147647505),(1547,46731391901713),(1548,9076770979996205965462),(1549,1121518367436087446),(1550,1121520016703504534),(1551,9445854496202495418584),(1552,436896996301971476),(1553,9335174021313602404500),(1554,9002984002601856114836),(1555,572025879736934494),(1556,9445854496203099398360),(1557,1153058409308528856),(1558,9076798002144061571207),(1559,999917878962151559),(1560,1121518367436087431),(1561,9445881507354093748381),(1562,9076838537839242788999),(1563,9187577559523157352663),(1564,1139543212782297220),(1565,633902378359595187678180262094),(1566,633902378359608698477062373582),(1567,1130525566757953671),(1568,9003002018649833898131),(1569,77380144857966262831538351),(1570,138554573168781),(1571,1099005318040944804),(1572,1139534415481462938),(1573,9408852908469007302810),(1574,9445872495206566863053),(1575,1135039063399170237),(1576,9076798003793396162695),(1577,72845344589573134576918664),(1578,1062977070777794597),(1579,77380144848956864486310063),(1580,609136020754362200886062203014),(1581,83016819294246),(1582,1108005919353659542),(1583,9076798003793396162710),(1585,7932955736241568268438),(1586,1148557009375502556),(1587,13503584177088541343783),(1588,9335065929974743187652),(1589,1148557009039925461),(1590,9335178535360133562461),(1591,1148518522240155798),(1592,1148533915738488982),(1593,12214525975),(1594,423386197419933718),(1595,9408924944619749482641),(1596,1144046262788145329),(1598,47834460635158),(1599,9408911461862038323398),(1600,1837528577726980174),(1601,9408924972660920205478),(1602,38386715538020300621275180),(1603,139100905971740),(1604,1324114369768120326),(1605,127008962560183),(1606,4612235519711314026566),(1607,508963389252026455),(1608,1842018980395655174),(1609,563003285440069692),(1610,131956831363177),(1611,51682885484599),(1612,77380587633871626241040558),(1613,563017029805056045),(1615,563000534513369133),(1616,131957436235919),(1617,391858251249393671),(1618,100062471053397),(1619,121504558719036),(1620,122601385639958),(1621,9335097462319832539309),(1623,626473226745202411854532853780),(1624,490949539357368390),(1625,1044962122512638085),(1626,27204004159657838140555282),(1627,9003056070092773425261),(1628,73753035317191154599231637),(1629,631423777755100336306609701014),(1630,1004372544080191591),(1631,572025879535558743),(1632,9076798001593163866135),(1633,15944260919304),(1634,74357830281905344559308966),(1635,8560329705974331269254),(1636,1148554810352263394),(1637,131957302001805),(1639,9445746396616225054880),(1640,8191142590481790320782),(1641,8191210153272293834887),(1642,4612122914324513988628),(1643,109410601730128),(1644,116561924366501),(1645,9335137996365679403184),(1646,122603130593312),(1647,4612231016111485501508),(1649,454892702778163205),(1650,9408979023553500029150),(1651,139103052759068),(1652,1153060606586691772),(1653,114905944997896),(1654,121510263562405),(1655,5839044627),(1656,6912925715),(1658,33539064520742),(1659,495453140528414807),(1660,95118293082247),(1661,4949452701289053749914950640992326),(1662,47832446959624),(1663,54432000286740),(1664,4649011904371877331020),(1665,62129185644621),(1666,47832447107091),(1667,563017029469773901),(1668,13503584176538181550119),(1669,68725986533393),(1670,131956697145449),(1671,1148555359436914863),(1672,1148557009912447198),(1673,563003286044188752),(1674,76473782561670216627486877),(1675,9408852905719624155286),(1676,77380144799411770892746909),(1677,53332421533776),(1678,508963937866604583),(1679,1139534415213011140),(1680,2515298598550983041090666382344268),(1681,69826371084375),(1682,8302034716959037333646),(1683,572017629976780822),(1685,544991085618315332),(1686,123709689569425),(1688,1022438075987951764),(1689,53332622811168),(1690,29319771904421380357472300),(1691,3763342978061292322820),(1692,191870819483724),(1693,1108016365720871095),(1694,2140065532221906542598),(1695,508967238012510256),(1696,136905774579814),(1698,4058752127205888016406),(1699,572013781216305199),(1700,116558701961237),(1701,8744747577974843482260),(1702,29017651170518961356374044),(1703,30225359338372845508116486),(1704,4686022496006420889679),(1705,69824827506767),(1706,69825297096763),(1707,103915929854108),(1708,9076843046387410722951),(1709,1044962122311327879),(1710,1783478785128718412),(1711,68725181423645),(1712,572024230469156911),(1713,8117526774614708363397),(1714,47832917008437),(1715,604186074354943536047022768325),(1716,130857387729079),(1717,117661570228361),(1718,1148550411634647206),(1719,1139534415213011077),(1720,88859885128367218314625047),(1721,46732801130504),(1722,9445872502353861918877),(1723,37783101318059662709833774),(1724,468430991934488644),(1725,9445881521099197178046),(1727,51682885427238),(1729,81917643251765),(1731,28715308994614063085436932),(1732,47833453936695),(1733,1013428127954239645),(1734,4685981958661636546582),(1735,46733808074805),(1736,1315079681447600149),(1737,468429893160902701),(1738,68726725238869),(1739,77379554490089513927573649),(1740,126457663250599),(1741,34156250045217882449068076),(1742,69827377856572),(1743,55531176370229),(1744,2576175538225075449395465706487852),(1746,495453140528382039),(1747,572019281593335895),(1748,34156176249234388490338350),(1749,126457663250575),(1750,55531042127925),(1751,56631157776439),(1752,105009199374389),(1753,255033179546553315131432206357),(1754,103907406004244),(1755,572013784035156023),(1756,563003286044237904),(1757,30238717411347),(1758,27203708975707365268570116),(1759,68723436593188),(1760,572024229798355023),(1761,55531041947701),(1762,8302025743299115614368),(1763,8818584112558756855958),(1764,68726255476821),(1765,69825901322327),(1766,25993897608793307228454916),(1767,1842033274382549031),(1768,563017030879060045),(1769,51682885673015),(1770,68726725271643),(1771,68726724976693),(1772,27203708975711765798461486),(1773,4612231016111619743829),(1774,4169459613797343174701),(1775,508967238012370989),(1776,468422195371114503),(1777,468429891953074246),(1778,436895898468458528),(1779,47832446869511),(1781,3763397025106856566790),(1782,4612235519711716900941),(1783,9076811516241478590647),(1784,1013431976379195575),(1786,995365344221339735),(1787,554003234286264358),(1788,4685981958661636603942),(1789,4169432579004298559535),(1790,14647106637931078631428),(1791,468430992672546863),(1792,50583239294981),(1793,4169432579004164341805),(1794,31435797966661147397955637),(1795,14647097629632178044934),(1796,508963938873499696),(1797,38085775490320789081276492),(1798,9408979023552627589310),(1799,15089900570890291265540),(1800,572025878461669447),(1801,572025877991931983),(1802,47834460512276),(1805,68725651497020),(1806,68725584339004),(1807,139096677417014),(1808,123709890871453),(1809,1153060607726960694),(1810,39037293477908),(1811,47834460241940),(1813,631425893596726662734110490784),(1815,69826370822199),(1816,141304224686176),(1817,29319882602901317951209476),(1818,74357498236005667501957255),(1819,114905944981512),(1821,508966138500735047),(1822,1837538475210555468),(1824,1148550411634647238),(1825,1085491219885859022),(1826,132506252427473),(1827,77380144799411771899855008),(1828,3763586205431351590988),(1829,9408695262138332397718),(1830,1783494178157273166),(1831,9408663734191759081622),(1832,9335079443514820132892),(1833,1010193228048634083570570797104),(1834,37480722248671019093499948),(1835,141304223744096),(1836,1153061709319749686),(1837,468421095188398085),(1838,9335097462319832662180),(1839,9445872508951536042180),(1841,77078356066365883635114086),(1842,9003096605238333579460),(1844,6494042131851214160008),(1845,237713202851774116047855476780),(1846,37782916828106975730901013),(1848,59243416400319521383055493),(1849,67623992074276),(1850,14905478150204336472081),(1851,1099010815599329453),(1852,132506520682669),(1853,2535529008627396288674104045092910),(1854,468425493705162760),(1855,1135006070466060309),(1856,47834259185671),(1857,468430992873914404),(1858,1080962874132307989),(1860,344407298648360227072717044857660658319505),(1861,95669055627419),(1862,1153061707239112815),(1863,76472675441732034132869265),(1864,16174760113),(1865,283758665985802284),(1866,9372026980363983577262),(1867,83023128215684),(1869,77380144799411771899764896),(1870,76473450434700800018735264),(1871,67102135280663800793243798),(1872,141303419248764),(1873,4685981960860726591535),(1874,15100813340),(1875,628947897750361596845895303334),(1876,9335178533710396661980),(1878,633902378470275654319393743029),(1879,37783101313563761207640132),(1880,1148554809681133743),(1881,5111771407403501709985382514655396),(1882,604184865318429938479120285828),(1883,307042983687550624507871477797),(1884,4686022496006420889647),(1885,3320796782122099712006),(1887,4169432591651031146543),(1888,1076490610653593680),(1889,279805884713302022934367354884),(1891,9408961008055076266200),(1892,5111771407403501709985383521550468),(1893,468418346275315733),(1894,1139542110183596189),(1896,9408979015306290381007),(1897,57179973926929),(1898,76473819464168312550514860),(1899,139103322218702),(1900,1476558855),(1901,1044962118283944007),(1902,572019281996062807),(1903,941349636483678312),(1904,9408915964910768808070),(1905,5172633493308612027649046307143830),(1906,16644489269),(1907,1819509227992162308),(1908,3136216737647807332357),(1909,1112516666678870180),(1910,91812912316438),(1911,37782363340203724858834988),(1912,3726688205987186515988),(1913,567488191758958631),(1914,38083487882363923601915926),(1915,311987186287242951571613777942),(1916,2039862),(1917,3136252770842604445716),(1918,76775645023141753464963222),(1919,77380144799410672119685280),(1920,66497893727275173822021780),(1921,108307600080949),(1923,10804707348),(1924,8117553768722064375948),(1925,76775681952659250477670574),(1926,83017289097269),(1927,1837530776414593102),(1928,307038147283241843596432998420),(1931,9335137994716412084388),(1932,1130507972356915350),(1934,72846340961463739788607638),(1936,4575067281746162917404),(1937,4575076290594685100060),(1938,468427692258238472),(1939,468427692728418312),(1940,15436030057),(1941,4169459613796068098093),(1942,8191178622027588354190),(1944,15435964521),(1945,16107118697),(1946,1153061709319430239),(1947,633901773896676373164203933905),(1948,9408884439714383716527),(1949,9335174031760842088664),(1950,42540468476325277691030001389921689786),(1951,9224371956933029675195),(1953,1035951067718557792),(1954,1026943868463816800),(1955,1153060608063275196),(1956,9408884439711296676012),(1958,1080963974248079414),(1959,29139474219027),(1960,9335174032859749687509),(1961,109414628261896),(1962,1139529467276009619),(1963,77380144830941916288123055),(1965,9076653868810755031091),(1966,66498779238544706290983045),(1968,8301967182756507205777),(1969,62568921720526574835605640),(1970,9335083949870810767524),(1971,508963937866588197),(1972,1499256),(1974,983094),(1976,3557031941)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720983,get4 s2720983 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720983 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x302a3e9c3cd1bc5 0x1f565a18375060a 0x1f5e34d830d1931 0x1b0c5f98b890855) (w 0x193451448138cca 0x192434388129033 0x1a740ab46878c8a 0x3c92409cbb91cbe)) (q (w 0x193c215489780c2 0x226e2758c049133 0x2fac7488c570405 0x168c2df864d0d3e) (w 0x229e0c788929143 0x13b424282c317f5 0x10245da86c70b8e 0x235e25f86650d3a))) (q (q (w 0x14c446ecd37052d 0x10cc18885410c6a 0x31c06980c91bce 0x23ae08281250252) (w 0x16742ec8b3d104d 0x3a444a6ccdb0c4e 0x17141f28bb50d3e 0x12fc33288d706ea)) (q (w 0x30043ec48d7904a 0xc024b2c18d031e 0x16a4276896511d6 0x199434e8409176a) (w 0x2a8411180310fd2 0x20942c884bf05da 0x17141f2894c91d7 0x94c41288eb06ea)))) (q (q (q (w 0x12fc46b82ed1542 0x19945f8833291d7 0x30543ec4333897e 0x3a940ce80d5129b) (w 0x1ff427b8e9d031a 0x22844094965897e 0xfdc6548a7c9027 0xbdc06384330c92)) (q (w 0x4143328d651122 0x28b42698e629143 0xe4421983f70882 0x199434d84bf0fa2) (w 0x63471549cb98d6 0x19944e580c7024a 0x1b3c70f49cb897e 0x27dc17b8e8c93b7))) (q (q (w 0x3d24efc1051b12 0x13343f749fb816e 0xcce32783328fdf 0x2f72506c64f18d1) (w 0x31341994a1187ee 0x287625f86651e6e 0x308a513c6451ea1 0x118425f8665176e)) (q (w 0x1b1c2a48a0c94b3 0x289c25f866517c6 0x118425f86650d8e 0x283679888288a93) (w 0x4a2513c4f51da1 0xbb45504a6b820a 0x277c269844494db 0x78c50049df820a))))) (q (q (q (q (w 0x2a3617c875a94fb 0x82550c27700e9 0x146212ac1fd04aa 0x2bc61e68abb893a) (w 0x2c1e5bb890f164d 0x12dc4878a890fa9 0x1f565bb869b160e 0x1f9a010c0890041)) (q (w 0x1ff2544c7f915b6 0xaec17e4adb990e 0x2c0a15dc8ef13fa 0x18bc43a4b038d1a) (w 0x22643634b0793fa 0x2c0c2c348998cca 0xf4c55d4b0393fa 0x12b669c84ac9577))) (q (q (w 0x2c662668c091819 0x2c6e2ee83411169 0x952592c08119a5 0x8ac15d4255810e) (w 0x17a215dcdf911de 0x21f4593c6d50466 0x1c4439b4b298c5e 0xfdc5ee83628e6f)) (q (w 0x1552595c8750676 0x3b7c25d45558ca6 0x18cc6b88444966f 0x26ea59cc8750676) (w 0x123454049bb8382 0x15125a0c5170a2a 0x37043c940df81be 0x2ce431783ff0e96)))) (q (q (q (w 0xcdc0a7487590ea 0x2ce615287fc829f 0x1f3a1b4c3691015 0x1f3e33286ef0fae) (w 0x1c423ebc1071bf9 0x224406781bf0072 0xa5c14a822b0ba6 0x136c5788d5d0fae)) (q (w 0x37c13084d509b2 0x1d641178ba0819f 0xc922e9cb3d12ce 0x1f5e1b2835f002e) (w 0x10f419d8d09052d 0x1e043e18d210fae 0x136426d8d5d0eb2 0x39625a1c3d509aa))) (q (q (w 0x3bb25b6c4d30dde 0x19342be4ba181f6 0x2bec10988288afb 0x2d0a109c6cf0d52) (w 0xf5413080cf15e2 0xcec41340cf9236 0x33c256837f06be 0x246c26c84d50a32)) (q (w 0x9dc03a87c70d52 0x1a0c233821307aa 0x277a067c50b086e 0x28441af4b438676) (w 0x41419d84cd145a 0x33c0c888270fd2 0x10dc233821307aa 0x1d428586830cca)))))) (q (q (q (q (q (w 0xe0c25640cf84ee 0x32c16442138c16 0xd6c2224a1181b2 0x1c445788d5d0a2e) (w 0x1f625dbc0130192 0x121c41387e90a3a 0x33c4030835b0a32 0x2edc07284010886)) (q (w 0x4a406380131bce 0x100608287c7024a 0x33f43ac801d1e4d 0x34dc0e6805f0e92) (w 0x1476020833b066e 0x133455387af0859 0x303445e846701e2 0x2b6c3f487fd099a))) (q (q (w 0x10dc06784010322 0x1a6c28586830cca 0x84e1098518819f 0x1472200c4db105d) (w 0x1114220822b07fe 0x41464b8c750396 0x1582067c0cf0802 0x20a20e5c6330872)) (q (w 0x121c48d84018f9e 0x21d441744398a2a 0x10e621c8d33019e 0x10e621c8075104d) (w 0x147657c8f35102d 0x2f5c00a87b11ae1 0x1ec6092812b087a 0xdb4256874b01aa)))) (q (q (q (w 0x1f3e26a84d91aba 0x21d634d89c71015 0x14641098abb0f9d 0x1ec2109c4d509b2) (w 0x32c70747b18ea2 0x84a3d8c7b101b2 0x72c3d884d51502 0x2db428e88750bb2)) (q (w 0x134c06787c70d52 0x10e426d87fd105e 0x33c1808075104e 0x10e6067880a8427) (w 0x1fa42668c8f0801 0x2caa200c2130322 0x176423388d50242 0x97421b81cf1442))) (q (q (w 0x33e430e8b32839f 0x3a40078b9d1736 0x73c747887901de 0x1f6441484cd04ba) (w 0x1a0c33287e9105e 0x6540c8818d0a16 0x73e20084390426 0x2b4c3bb803d0e99)) (q (w 0x2c0c15d8df911aa 0x20bc38384cd0bb6 0x10040e786070fd2 0x33c28586830cca) (w 0x388a0e7c2130322 0x3b8a15dc6a915f6 0xc2c26687d9129e 0x63434d867b0fd2))))) (q (q (q (q (w 0x136c15d8607105e 0x73c41342bb89a6 0x64406780750576 0xa9421c8213032a) (w 0x73e2c580cf8872 0x2092109c59310dd 0x73c41342bb8b22 0x33a21cc0750803)) (q (w 0x3434067451d992a 0xe2c1c3854c8c3b 0x1f523d8c3ed0e9b 0x15fc3b547cf8dde) (w 0x202c413882f019e 0x73e0e784390f9e 0xb9c13587af0cb1 0x21bc34d8677146e))) (q (q (w 0x153c3b585930cca 0x147457a85351956 0x15fc332861d036a 0x10e40e78f4d019e) (w 0x16443f840cf819e 0x10e62c987f4839f 0x147653682531ead 0x33c20082a500e9)) (q (w 0x10062c58868819f 0x26fa30ecbd70f09 0x44c15147af8812 0x38c44b288d68f9f) (w 0x3b7441747d5819e 0x22f6067882290eb 0x277c51286d3105d 0x235e19d81051b12)))) (q (q (q (w 0x23ac04783070491 0x29b412988d71016 0x259c2ec81c10faa 0x12fc0678e31167a) (w 0x23e4128859117a 0x238416888a113b5 0x33c41184bf0cca 0x202c08289ca860f)) (q (w 0xe4418387fd054a 0x199434d8c6b0fa2 0xc1e0678823097e 0x1f46412882910ea) (w 0x20943e88edd1cad 0x23e067808f1052 0x161a3e8ca9d1459 0x17c59a47d5840e))) (q (q (w 0x40c1a1844490eb 0xcec678874e9143 0x40c1a189f68e9f 0x20065c1880091af) (w 0x204e25f88131d51 0x253e4fb82910acd 0x20ba409c6fd1025 0x33c70f496593be)) (q (w 0x259e0678e5712ca 0x272e51286d313ed 0x276e19d81051aca 0x1c3c1e7805f06c9) (w 0x8ac0e487490eb2 0x33dc2b3862d0dae 0x176c1d788d71a46 0x33c44b389db1052))))))) (q (q (q (q (q (q (w 0x72645e88130676 0xa94405833b12c9 0x7240678e570ffa 0x272c6c44965811e) (w 0xcec1d58967820a 0x325404789650392 0x23e04788bd1026 0xc5c0e4c05f06c5)) (q (w 0x139468087ab0e1e 0x27dc22283ff0752 0xcec0828a150d76 0x193c564431799e2) (w 0x23c41344e59632 0x53e0a78444811f 0x1c5a4b2c075011d 0x1f3a153caab054e))) (q (q (w 0x80453647cf83be 0x23ac1ef851c9397 0x23c2ce8965097e 0x20ba475c8bd0dfa) (w 0x33c72b88eb060e 0x1b4c2f182e8819f 0x379c26482c90876 0x49409480130192)) (q (w 0x1fa174c105075e 0x324264839509a6 0x48c069814d0286 0x36a41e28b7e80ff) (w 0x134c26f86d30a52 0xbec17c805f0992 0xba403f84af024e 0x1fa445387d9033a)))) (q (q (q (w 0x12fc04785590062 0x1f6203fc105075e 0x15c03087e907ce 0x23c2ac812905d2) (w 0x2094414807f020a 0x22f44b280cf11d6 0xb241218e8085d3 0x3241ca82cf06da)) (q (w 0x34c0a681490286 0x24fc16441438246 0x1324369843b0ea2 0x12bc0938de700be) (w 0x13920a4c105075e 0x5240a187e9190e 0x199403f852105d2 0xebc25f808f0ab2))) (q (q (w 0x22f44b28829104a 0x2c6203fc0cf11d6 0x304c3f48c870c9e 0x52403f818d0286) (w 0x20a41d7830105d2 0x23c2ac8665104a 0x23ac4b288bd097e 0x524180407f819e)) (q (w 0x1fc06388251052 0x23c2ac88eb019e 0xa240f9407f92ca 0xf7c07c8d6b019f) (w 0x29b428e8e910be6 0xbb44e589970b3a 0x19142ba41438dfa 0x50c2f986c71e8e))))) (q (q (q (q (w 0xbb44e5899714da 0x10dc68686fd00ea 0x22f425f808f0cca 0xa2a03fc07f0afe) (w 0x38da0a1c6cb0a96 0x21c06780a500ae 0x229c3ec8251033a 0x321c49489971546)) (q (w 0x33e18882e705de 0x221c0a4c23b03e5 0x3c4cb8203008e 0x11e325826d04d6) (w 0x50c4058105019d 0x14d42cc8beb054a 0x2cdc0f940cf95ea 0x22243ec8057031a))) (q (q (w 0x202c08288a719fa 0x2a8c32c81d90cfe 0x3c4212800f0fd2 0x11c06780c701d6) (w 0x204c4148f330bfe 0x12fc57a8beb1966 0x6d42a785a91eca 0x25942cc86650a6a)) (q (w 0x11e047807f117a 0x20a203fc6f91055 0x23e26d8827160e 0x72a067c6870d15) (w 0x134c6888a2d0bb2 0xbe436c4143888a 0xeec30041cb8d2e 0x3c6422c82410ae2)))) (q (q (q (w 0x19ec37286e70c9e 0x163c18c8b668477 0xa2622f8ec68487 0x113a167c4970d65) (w 0x293a173c40708b6 0x190422742e98be2 0xc061fb845885db 0x1c42183c9190839)) (q (w 0x12c429243e781b2 0xe7c465442589da 0x714184443b9732 0x13963788b72895f) (w 0xdc41b9877d07e1 0x2efa290c83b0a3b 0x17fe18c85850a62 0x19f442e86c310ca))) (q (q (w 0xfc462f8ea90c76 0x1f1c4248c4902ce 0x1a741b883730a42 0x12cc293819d0a46) (w 0xc642c28aec8a43 0x230442288430c03 0xfc479d8ea90c36 0x1b0c2d4837106e6)) (q (w 0x1df634e84b30cb6 0x186c460851d1061 0xdc41b983f10efa 0x1a74259865b0d86) (w 0x161419d83648c37 0x1f6c03088ad106e 0xfc428e86071e76 0xf14354837106e6)))))) (q (q (q (q (q (w 0x1b0c30d87c70cb6 0x148c34e85210cb6 0x14862598527033a 0x34c1b28337037d) (w 0x20d4531812b0192 0x1f6c1f88ea900c2 0xdcc3e380470fd6 0x12cc34e837108d6)) (q (w 0x2b5c2284585878a 0x1845318c4902ce 0x147475487db1062 0x1a741b8837307e2) (w 0x6742908585078a 0x148c293818d0336 0x305c3f6451d8966 0x366412482028c37))) (q (q (w 0xdcc62f84510cfa 0x186e30d87dc8efb 0xfc430f86150efa 0x4fc0b3816b02d2) (w 0x14842c2837106e6 0x67428e818d0336 0x1b1c10e85230a4e 0x5a634e84b30d86)) (q (w 0x16140b48c490c35 0x14740c6819b0a42 0x12cc2918527033a 0x59c229861a82d3) (w 0x5a431d8641090a 0x67429085850a3a 0x634291869d0336 0xd420b3c4b30a4e)))) (q (q (q (w 0x11c4104169985a 0xd92290c81f0a3b 0x37322c2c12916c6 0xa0401b805f04c2) (w 0x207a30ac1250256 0x14c151461b808e 0x1df603087da8c3f 0x116c6b780f51825)) (q (w 0x9c03c47db880e 0x113a013c16102be 0x198c2a98eeb0ca6 0x1f7633c8ce480f3) (w 0x59a409c63b1165 0x18ec176416789d2 0x21762f086da85db 0x12e43d7486589ba))) (q (q (w 0x22b62c48d788f5f 0xfb45af83b518fd 0xd1c63f48b3870e 0x3b6c21f48bd8bf6) (w 0xd0c4b748cb91a2 0x270c4114343838e 0x45c0f28c6291d7 0x13c47064147828e)) (q (w 0x1a6c38349198cf2 0x7ca4b2c6c90d96 0x25be0db8553004a 0x19c429a85970ae5) (w 0x39040298d6c9387 0x55c25e842a80a7 0x276e2ce8ed49397 0x277e32186571849))))) (q (q (q (q (w 0x107401b801714e9 0x2856092812b0842 0x4a401c803b0ac9 0x3c43ae4a2195fe) (w 0x64410475d8cda 0x16f2531c521149f 0x2a0a536c3ad0f82 0x165c2a943d387a6)) (q (w 0x1a4c3488d769503 0x27dc54284449507 0x2a7637f8c28950b 0x10fa2cdc5bf0b35) (w 0x2ff2551c3ff08da 0xe0c6a64aa786fe 0x22ee45d84e295af 0x2e423eec4f10fb9))) (q (q (w 0x1bbc5144af99732 0xe8c3944aff8d36 0xef41e08cba9607 0x381a1e0c1890cf2) (w 0xcfc2b34b1981a2 0xff420e4b2b838e 0x274a59bc0d1166b 0xec41a849d387aa)) (q (w 0x2d9e19b8444967b 0x31c0918a331601 0x1d4c3b0824e9467 0xc4c2d8887a96db) (w 0x2dae2458b6a90f7 0x27be0d389ef19c5 0x22625b9c4f113c9 0x14b40ac8be31712)))) (q (q (q (w 0x12fc4468a1d01ea 0x2e4625885269707 0x27fe25289a713fd 0x29d25ccc11718dd) (w 0x13043ae4bb78792 0x2eee22d8b828ebb 0x240e24389030a81 0x28f25e8c1011145)) (q (w 0x123c3594a3d822e 0x2a0e2d98a830e52 0x1c5a43dc4a110f5 0x10c25eec0cd01b6) (w 0x180a5fac45b0cd2 0x2fee2bc85730482 0x11425fec45d0121 0x13042154bff88d2))) (q (q (w 0x6947394c018cbe 0x249a604c9e705b6 0x9f435549278b4a 0x302e18c8be50a8e) (w 0x2742606c4870d5d 0x33da608c2dd01aa 0x3ae43944c178bb6 0x129c24982d705be)) (q (w 0xffc6ea843e85af 0x31262748c2c9847 0x1a843518f3d18fd 0x30142f7859d0c9a) (w 0x18bc2214c4d8dee 0x35dc16f86b098af 0xb5c50d4c61875a 0x16ac34789451aa2)))))))) (q (q (q (q (q (q (q (w 0x31a6065870e85af 0x1102619c6f51865 0x31ae38881051aba 0x223263dc49710e5) (w 0x106a52cc46114b2 0x16c3a748cd919a 0x126c28c474f80be 0xd1c1744c7f879a)) (q (w 0x2a41db809e85d3 0x321e26c8444876f 0x3a5fec40717f9 0x55a64bc10f022a) (w 0x2dd422a847b0772 0x113a23dc67d080e 0x327633e8573077e 0x32a61dd83bf08a1))) (q (q (w 0x32ae02d803d0251 0x28121f3c0cb07cd 0x3bfa502c67d068e 0x4040944cad897a) (w 0x14d43dc4cbb80b6 0x35416e82848f73 0xb7c2d986b4999b 0x5744f4816499a7)) (q (w 0x338677a829493d3 0x2e0a679c3790649 0x1ba42d3859f1786 0xab66b782ad0df6) (w 0x101c156868111a5 0x1e9e1e487a6855b 0x148a469c4e918bd 0x2a025c1c3df0dfe)))) (q (q (q (w 0x55a540c65d0a6a 0x12e42174bc389fa 0x34261968e7099f3 0x19b420580eb085d) (w 0x82410382849a23 0x350414e89c29a53 0x1bdc575429d8a6a 0x35fc51184449387)) (q (w 0x2c8c3024a23820a 0x2bae02b89768c0b 0x3d25bacc9716e9 0x3a44fd40f58012) (w 0x35bc1568a591776 0x149a156c45f0df6 0x13a47224bbb89e6 0x3322697c5270a5a))) (q (q (w 0x2ec2614cc290c7e 0x116c6978a19195a 0x161c1038be69433 0xbec56142078b5e) (w 0x16dc6424be785f2 0x34e626d88769a5f 0xb3432c84830d4d 0x120e09a815a859b)) (q (w 0x1a9e33489cb06e9 0x2ec229847f0cb1 0x2fc32c40b7816e 0x10bc218847d08f6) (w 0x19f43348407016e 0x19f417440b78a6a 0x55c2e08e648177 0x2fc474b42e986ea))))) (q (q (q (q (w 0x12c44698c49085e 0x19a42038a050d4e 0x31441a844318cfa 0x1a0422c447b9752) (w 0x16c388447d822e 0x14c1a7447f80be 0x1d2464444b19c82 0x1082353c297052a)) (q (w 0xce425548d38626 0xec444788809397 0x101c227488f876a 0x13445d4c67308ba) (w 0xfb45af837309a3 0xec42684b5f8712 0x2e52268c38906e6 0x9bc0a34b9595ca))) (q (q (w 0x13920a3ce9104b2 0x19e456c44e589e2 0x2ea56cc5f50a02 0x2c9c36c40bb8b2a) (w 0x1b541d2835e964f 0x28f2628c4dd078e 0xf1c2894a3d8332 0x23426a1c4dd1a83)) (q (w 0x245c15886af117e 0x356a45fc68f10ee 0x106a6adc5350b32 0x32d26b8c0db14ea) (w 0x301a057c475015e 0x3bc44e44758696 0x30c474b8c1a913b 0x11d608a8474980f)))) (q (q (q (w 0x151a062c13d0189 0x64445f4547841a 0x37fc36b48bf8a2a 0x8cc6aa82fc9af3) (w 0x1de434786d911a2 0x12e44de46d98f22 0x3d600680f48ef3 0x26f62ce81d703e5)) (q (w 0x224a6bec4b91e11 0x2d441ed4893832a 0x361604080a49b03 0x2c026ccc6a11875) (w 0x2dda6d1c669065a 0x9144904b778dde 0x36a634d86e51932 0x11745f98c0716a5))) (q (q (w 0x67c2924dcd880e 0x19943778da88a4b 0xd2608a83489bc7 0x180a6f4c47f0f25) (w 0x16645f54df3848a 0xe4c1984dfd8a6a 0x16ac1cc4e078056 0x2f40ae43998632)) (q (w 0x2f62078a0908aa 0x10ea22ac0d918d1 0x54471443b873a 0x27264e48a0981b2) (w 0x2d761a783b916b9 0x31a620f86370505 0x76c50b82450545 0x87414541db8cfe)))))) (q (q (q (q (q (w 0x285e33581bb0a9e 0x3a5e3c66b178d 0x6f600781bd1272 0x24e633f834b1c69) (w 0x3c1a4a5c40d1295 0x26842944e0d818e 0x34924d0c3c506ba 0x1f3a692c13709da)) (q (w 0x3b400747cf8cfe 0x1b7c15140e781ce 0x55c2a64e178cb2 0x6c40bc82029c33) (w 0x19fc2cc8c471e72 0x311e3348e1882f3 0x277c21584cb01e9 0x55c0bc49df8cae))) (q (q (w 0x6c451b4e198cd2 0x385c1c8826f0a9e 0x166429a867f02f2 0x190c63741799ad2) (w 0x14470c841302f2 0x3c1ba81df0696 0xe5c1c98bcc82f3 0xe4e18c871a83bf)) (q (w 0x104e35982b10f39 0x166a38dc0d51985 0x1e762df8e6519da 0xa72637c6ff1855) (w 0x3134414429d8b2e 0x319c45a4cc39046 0x19a45f64c67948e 0x2dce33c8b7297db)))) (q (q (q (w 0x145428b848b1a69 0x322414b4ced9a66 0xff45f24c89852a 0x1cf43a183ef17ba) (w 0x36a269ac05b00be 0x385e26386630de2 0x33026b8cd710841 0x330620f84f30cf2)) (q (w 0x2a9c4a2837d1961 0x21dc11988d09963 0x387e09a81869c33 0x32ca711c65b1e75) (w 0x156414e4cb38b32 0x30a63798c28853b 0x3126f8c4f31be1 0x6747b040c584e6))) (q (q (w 0x152637d85489c53 0x3002624c40d1891 0x1bec52c4c0188c2 0x2fd62038bf494b3) (w 0x1de2447c501111d 0x16445de47798812 0xf0628383c0977b 0x34224edc64513b5)) (q (w 0xd1c64e4d0981de 0x305e2c48c16993b 0x1a1a1d9c3b309a1 0xcdc64344d18d0a) (w 0x1a1e18c88cc8d0b 0x3d3a466c6671d59 0x163416b4c878196 0x28862c18a2085af))))) (q (q (q (q (w 0x27a2715c58b10cd 0x18e26a5cc451a96 0x31f417b80fb1eb6 0x38b61fc868f11b6) (w 0xc4407d8e791e39 0x642bf88d918fa 0x38c6645833503ae 0x1a3c7168d071c91)) (q (w 0xfe421f84e11a46 0x1bdc350889a9c6b 0x25e38880969137 0x39fa71bc30314a5) (w 0x19ec71b4e39854a 0x258411b85749c6f 0x257a11bc6770c9a 0x15fc2f7889b1c8a))) (q (q (w 0xa843724e3f8dee 0x13ac0f981e108ae 0x241ba80250d42 0x18ac1ef83e50662) (w 0x9642e18e790362 0x15fc0fe8e3f10b2 0x13e471b41e18dee 0x105400c81e10dee)) (q (w 0x1bdc46286e68543 0x6420a81e109f2 0x38de2c587f288af 0x6420a81e11189) (w 0x238c0708e369c7f 0x200c09f8c4b096a 0x205442c81a1036a 0xdd42fb82030542)))) (q (q (q (w 0x192462684570bea 0x10540f08e3f14a6 0x312e37b801909f2 0x9430b80091725) (w 0x312c775854f0662 0x38fc529863b0c8e 0x216415086f70afe 0x10540f084f9189a)) (q (w 0x78622b85f70032 0x10dc34184650a45 0x13e40f086f707ca 0x3844714457882a) (w 0x15440d081b51006 0x115c262838f1c6e 0x216440a81e10b82 0x15fc15084f9189a))) (q (q (w 0x164c43641e18032 0x164c0f088288543 0x24d457a41e18032 0x32546868d5f100a) (w 0x26ec2ba438f894a 0x25a222bc6770dce 0x201433581b501ce 0x1196686825f04c2)) (q (w 0x1e44726812d0729 0xbe43cf87990e5e 0x341423282930c72 0x14dc1fc81c103a6) (w 0x3d3421c868f0ab2 0x14d42bf8437198e 0x1f1c1508c951a1a 0x392431c412d8032))))))) (q (q (q (q (q (q (w 0x2bd40da8eb2872b 0x119440281fd0cd6 0x232c26f839504c2 0x10dc6638f4d025a) (w 0x343429a85370afe 0xe3c21c8c950ab2 0xa84709868f1a0e 0x4b61fc80190f8e)) (q (w 0x19ac57a81b51d69 0x44c77e438f8a6a 0xe5412f82611e9a 0x232c26f838f100a) (w 0x384c096800903b2 0x14dc2ac868f1a0e 0x343464a82a10426 0x15fc1fc87c7082a))) (q (q (w 0x1764716412d8032 0x322c6b4867f066a 0x12ac64888d888cb 0x341c70984df06da) (w 0x642bf83f91196 0x38c2262c2650c62 0x131440d86179c72 0x13160ec80350f8e)) (q (w 0xcd42ec8e350c2d 0x1f1c6458d690cfe 0x1e4230bc5370ab2 0x1e7c6a988cb09be) (w 0x206c3478d070c72 0x1f1c41784c50c2e 0x4b400c857f07f2 0x13160ec85370ab2)))) (q (q (q (w 0x78426280dd0ba1 0x22ac46c44c58ab2 0x11943fd82690956 0x1e441ca836d0f3e) (w 0x341c4658d5309be 0x131440488070d1e 0x1f1c20a81d9071e 0x78400c857f07f2)) (q (w 0x14dc01a80090ab2 0x2415d80188013 0xe5405884aa8013 0x10741ab848f18fa) (w 0x164468383f911b2 0x137c59340b18032 0x2c21c7c7cb06da 0x384c1cac38f1156))) (q (q (w 0x29a43478d0707f2 0x156400c8a5f0f8e 0x11960f0812d0c0e 0x131619e810318f9) (w 0x1a3c058446588ca 0xe52058c3f91c26 0x341c1fc8e130ab2 0x3aec09343958d1e)) (q (w 0x4b430383948c2f 0x25a1cac4c503c2 0xcdc1ab80db019a 0x331c40e86bb1c2a) (w 0x15fc1fc8437072a 0x14d400481e10032 0xe3a004c4c508ca 0x2441640979c7a))))) (q (q (q (q (w 0x22ac05840098f8e 0x1a3c68380971d02 0x1f1c71583f91c26 0x642c580090802) (w 0xd5e0f0812d0c0e 0x37471381030161 0xd5c40a82a51006 0x10043e38e2b0b16)) (q (w 0x260f080190012 0xb6c6ce820f1255 0x318425489448163 0x1e8c1b6868f1aee) (w 0x11b435941e18eaa 0x1f1c41a42a58d22 0x4a408088aa86af 0xf346f2438f8256))) (q (q (w 0xb244558dba872b 0xe3e1c7805f00b6 0x119626382ef02c9 0x12a640f80091041) (w 0xac414a44c59056 0x1184619472f8566 0x13c4616479f8982 0x1bf45f147a38cf2)) (q (w 0x200e0748c408ff7 0x20da2d0c5a1186d 0x182a402c7c7008e 0x2fa445d480794da) (w 0x131c0cd8bba9013 0xdbc61f8c58902b 0x384241ac64f0c8a 0x53448b48cb8746)))) (q (q (q (w 0xe7c468414b8296 0x8cc2b3414d8742 0x33cc1b143a18456 0x13b45c848d986ca) (w 0x14ae447852a926b 0x206a0b4c16905d9 0x169c61b49699be2 0x4dc25a84849377)) (q (w 0x294e2af88d4896b 0x2e4635084ff0dc9 0x153c70381b113d1 0x14d432e8d4b179a) (w 0x3e402682489727 0x2d020eec59503ba 0x39438882c91aba 0x2d065c084e681cb))) (q (q (w 0x10741fd83fd0955 0x2aac6dd4bbb8842 0x2bb62c18aec9557 0x10845f2838314e9) (w 0xe5c2eb4be38632 0x364c6ce421f843e 0x136c70c43978b6e 0x30ce6e787ca8baf)) (q (w 0x1d6423f809d06c9 0x2762f587c30f8a 0x248a2f5c351140d 0x16d46e849239846) (w 0x2c2619b8b08986f 0x148a620c3290859 0x19742d04c4b89e6 0x5a632081688b43)))))) (q (q (q (q (q (w 0x3032630c4a514ed 0x32e42a78b930b52 0x1aa40cd8b75036e 0x14d432e845f0b4a) (w 0x30365ee875a9727 0x145a648c38f06d9 0x16e46ca4cc7878e 0x25122dcc7c106da)) (q (w 0x2f2a209c68f0826 0x221c1514cf38cd2 0x245603789149a0b 0x2fda683cad71b39) (w 0x354e1ea8bf7893e 0x250e10189611285 0x1baa2e7c5cf188d 0x1c222b8c4590ae2))) (q (q (w 0x381c1104dbb8d36 0x89411485669b9f 0x144c1be86ae9ba3 0x2d8c2b24de58936) (w 0x18dc1fb8633052e 0x2f9419a830096c7 0x17c1b343019362 0x384e0808ed89c23)) (q (w 0x2372292c4c10a49 0x2b8431b8de700be 0x38242218cef06ca 0x3662221c105066e) (w 0x82c5b648dd86e6 0x492105c60b0c1e 0x107a04ac127012a 0xef46d54b6d94ea)))) (q (q (q (w 0x366627a8e9a99df 0xdd21bfc37f1325 0x36ae275899389ea 0x2f1a70ac18d0309) (w 0xaf25e3c5350b2a 0x38b634b826705f2 0x2422718c4991079 0x11c1ab49098dfa)) (q (w 0x12e625c89e086af 0x27864628507030d 0x266a71ac37f0e51 0x2f4c6424e398342) (w 0x444151487d90fa 0x19fc6ad800f04e2 0xba633482e88223 0x3a5e9c75f049d))) (q (q (w 0x34463368d1117e2 0x23722afc55f12d9 0x37466a4e3d89f6 0xa762f7829c99ab) (w 0x12d271fcf0b0c45 0x8fc11a44b589da 0xbec11685e7038a 0x39164e48a7e89db)) (q (w 0x2b2a11acab10469 0x8ac7904acb85aa 0x392614b82950e5e 0x24922bec57d0dd5) (w 0x98445182970456 0xde40808d86924b 0x4ac1fe83fb002e 0x29ec22381250a32))))) (q (q (q (q (w 0x64424c80d7061e 0xb7424f89ce861f 0xb746ce437993ae 0x262606e8988939f) (w 0x361e4268009107d 0x16a462ac31118a9 0x39666eb87289caf 0x367472fc20f0509)) (q (w 0x127c3f54e6185b6 0x20144224e63892e 0xd5e1ab8842900b 0x2ee26d0c49b1b41) (w 0x399e6fe89db0f3a 0x353a6dec0d91b79 0xfb26a7c2810196 0x173c1ba4e6f876a))) (q (q (w 0x59a2e7c9610d42 0xdd2739c6fb08be 0x1ea4007432b8656 0x3644f747a99eba) (w 0xe3473749ef8b1e 0x1fac3e387ec871b 0x2c2658481be9cdf 0x47c23f86850f25)) (q (w 0x13345a94e798196 0x17bc3268d7a9cff 0x23d45f84d7b9992 0x17c41a380f89d0f) (w 0x1f1c386882c9d1b 0x3a5e06e8e269d1f 0x3a6613680eb0515 0x2ea20aac4d502a9)))) (q (q (q (w 0x3aba74dc3470a06 0x11742154ea98b56 0x2c22755c65f080e 0x1cc409880b508fe) (w 0x64426c8d5d06da 0x9f418a862f0a26 0x375c5b5897b0d6a 0x163c4f78a731d52)) (q (w 0x98408283d50b56 0x27c448746b59df2 0x1cc62f78b4904ba 0xaac3fe86b51052) (w 0x6543ec859f0d12 0x1964160816092f7 0x352c1018423026a 0x2bd40ef84cb0432))) (q (q (w 0x55c1ba8c471502 0xa745d68eb10b9e 0x197c2cf86710a6a 0x2f6210cc82f0f5e) (w 0x16ac4f7829d96ce 0x167c37987308583 0x122c28782c08847 0x864412897b0936)) (q (w 0xaac3fe8075105a 0x6543ec84231052 0x3be4082818d02f6 0x142c21b8463105e) (w 0x41473c812480eb 0x126c18a8ea88583 0x5dc2c78a6b0582 0x2a9410c41779df2))))))))) (q (q (q (q (q (q (q (q (w 0x209428c849f0fd2 0x9dc014882d02ee 0x1d4285843708c6 0x1f64211882907aa) (w 0x41444989ab105e 0x5ec38f40759df2 0x7ac05441778fd2 0x311c0ab8c451502)) (q (w 0x209429a8bad0f62 0x1f6455286b500ae 0x167c4498125024e 0x50432f81050a16) (w 0x207c0bb88290f5e 0x1ff44168ef90e1a 0x30a42cf88c70556 0xa7210cc82f00ea))) (q (q (w 0x494093850f00be 0x41410c848b0936 0x3be42cf88c7105a 0x31aa10cc82f00ea) (w 0x126c21783f71d02 0x352a14ec0c7090e 0x2a9462383750996 0x14d45d681410f5e)) (q (w 0xa744ae86b5104a 0x197c41481051126 0x20b40bb870d103e 0x31c77c88c71852) (w 0x8643fe80d90196 0x20bc2cf80750556 0xdd447a8c4080eb 0x5940b581628433)))) (q (q (q (w 0x2ad203bc4cb00ee 0xcf4222416b8112 0x3bc00741098212 0x11d414ece7f1eaa) (w 0xb062828b748557 0x1784211c9e71cb1 0x122c24d8cbf0bc6 0x136c34783d50a26)) (q (w 0xb1c5ef44638b56 0xb1e32d84fb1296 0x9ce34f827317dd 0x15d2005c00b0661) (w 0x1ad64cb82030292 0x3aa41cc84171815 0x14b220bc58f0b56 0x33e2386c4bf143a))) (q (q (w 0x255c54047318812 0x145c23684ac92af 0x25ee3768da8895b 0x61e043830d030d) (w 0x61c0ad806f0131 0x180c12380a482b7 0x21743c940a598f2 0x1a5445d485d96a2)) (q (w 0x165c29a895693df 0x207c3e3882092af 0x208c22f882093e3 0x29ae2f08d76943b) (w 0x26ac13b80291041 0x14d46b38bcc94e7 0xeec53e4ab58b2e 0x102434e8bec9613))))) (q (q (q (q (w 0x17344cb8a008d3b 0xdc44838ab50892 0x195c539845d0cb6 0xa344d582770182) (w 0x11240c549079df2 0x180c6f98bfb048e 0x241c1ba85cb114a 0x19c40608275017e)) (q (w 0x3be44d58277051a 0x2f242cb853514e6 0x4cc53d87e884eb 0x1124007818b103e) (w 0x2fec6ad82470896 0xc4419586031be6 0xdd42e58bcd114a 0x117433882751296))) (q (q (w 0x165c29a865b1792 0x5ec4ae424794e6 0x91c243890b1052 0x196c37c8e66848f) (w 0x208a13aca7308ba 0x29cc22f8275048e 0x180c5e48822848f 0x14d422f8671058e)) (q (w 0x29cc13a82470402 0x3c207827284eb 0x9d41ba8957036e 0x29cc32d82471ab6) (w 0x250409a8162848f 0x80c40f8a7b0fd2 0xdbc55a85cd0482 0x208c703865b1972)))) (q (q (q (w 0x3c0db8a810622 0x15cc5008d5b081e 0x14d4338845f13e6 0x91c539845d0b2e) (w 0x9ce4d6881e8483 0x2a041888241090e 0x356c207800f036e 0x90653989ab08ba)) (q (w 0xefc1208c5b08b1 0x27cc50085730382 0x19c429a8597048e 0x117c77c89ab04c2) (w 0x207a120ca7308ba 0x276a123ca7308ba 0xb4436386c90b8e 0x9844bc8281090e))) (q (q (w 0x1be4123865b01ba 0x90441289ab1df2 0x2214722885c84eb 0x3744bc8489092a) (w 0x17842d7860a858f 0x22121dfc7930e26 0xbec7b883bf14fe 0x125424482c705f2)) (q (w 0x163c1ea80dd12f2 0xbec7908dc2858f 0x4841b343bf85f2 0xf5453d83bf052a) (w 0x3742c78283058e 0x20944aa882904c2 0x9041238275058f 0x208c77c89ab0d52)))))) (q (q (q (q (q (w 0x26aa123ca7308be 0x25e213acef910fe 0x9d416886c7090e 0x20bc376869b0cb6) (w 0x20944d580dd048e 0x29cc22e881f0482 0x196c2cf8c1e8483 0x101c15542478482)) (q (w 0x26ac13b80291042 0x373213ac81f0482 0x20a474d89c519ba 0x9dc014817b1042) (w 0x9d44d582411c46 0x22c41234275903e 0x9d635482750557 0xd1c6548ba11401))) (q (q (w 0x9044d58ef904c2 0x2c71c8956877f 0x31e44b7800f082a 0xefc5fd806d0cb6) (w 0x19c446382751792 0x3be46ad85350b2e 0x2e1208e231356 0xdd45f780bf18b9)) (q (w 0x2c5e685cb0d6e 0x1b44b7800f081e 0x356c1df8bfb18f2 0x14d4711865b0ce2) (w 0x30ac2cb88c71792 0x88c753400b8482 0x1b62ac81c11bd6 0x9dc014800b1041)))) (q (q (q (w 0xb1c4d5400b9356 0x90471186a91df2 0x2e417800b04ea 0x2e00586ed048d) (w 0x2e00586a90555 0xa64d5889f1df1 0x101c5028bb31b99 0xa441640bf89e6)) (q (w 0x3a6c74340298016 0x906203845d0cbe 0x9ca123c00b1059 0x2c4d589270622) (w 0x263a139c5350cba 0x3c101818d021e 0x255c0db81b1110a 0x125c20a8d5b04e6))) (q (q (w 0x1c8432e8bc90bfa 0x29213ac6cf1356 0x3b2458481df0f62 0x20bc347897d036e) (w 0x6340ca82750fb2 0x1054285800b13d6 0x14d42cb865d092e 0x9d61ea86071792)) (q (w 0x29451b8505131d 0x9cc4ab81df0362 0x371c3d881950fb2 0x2f2477c828d031a) (w 0x142c2cb85350cba 0x3ec4f58607082a 0x29624b83d504ea 0x1a3c4be81a10505))))) (q (q (q (q (w 0x2944148cc9105e 0x98432e85350b2e 0x26ac24b80dd1df2 0x37424b87e912fe) (w 0x3a052c2471356 0x197c59d80e908ea 0x77e22e8241080e 0x3c05b88f31005)) (q (w 0x14d42cb8c9d1ab6 0x1174203824103be 0x29440f87e90cbe 0x3a9429340a58052) (w 0x19042798a051c42 0x1fa422f8a9d0dfe 0x20a44aa8416816f 0x20b405b8825103e))) (q (q (w 0x117c05f89ab0016 0x2fe0e08c82816f 0x3a05bc0b71045 0x2e4a0efccb31006) (w 0x9dc22f8c6f09e6 0xa24417868f1356 0x77a120c65d0b2e 0x13c3f482410982)) (q (w 0x14d42cb882308be 0x29441680b70cba 0xa641080290016 0x49402d84550d4d) (w 0x13e08282610252 0x26ac77c80290ab2 0x22e3aa808a814b 0x3be42cb876b00e9)))) (q (q (q (w 0x23205bc8250052 0x3a5c40f4035806a 0x19c441786f51186 0x26ac77c8029020a) (w 0x6242698a2283bf 0x234028804d048a 0x3bb45008ea70aea 0x19c441181df0d9e)) (q (w 0x3be4082843704c2 0x165c29a80291356 0x63430380b7104a 0x118c03a404d814a) (w 0x207a046c0291356 0x1344d580291b3e 0x20bc560804c814b 0x2de32f84611d8e))) (q (q (w 0x19c40e0803500d9 0xb5414b8029086e 0x118476380b705b6 0x23441180a50cbe) (w 0x3be408289ab04c2 0xd602680290c0e 0x1ac2036c58f157d 0xc4460087e905ba)) (q (w 0x3b1c417868f00da 0x1342d589ab08c2 0xd429786530c7e 0xa40268d9f103e) (w 0x13404688231356 0xd6005882d0b3e 0xa477c859f0ed5 0xd3c53e8a80809b))))))) (q (q (q (q (q (q (w 0x17c4703821f0102 0x18a431580a9014e 0x2c3be825d07d6 0x1bfc4618029086e) (w 0x63471380570ce2 0x3be40828127024a 0x37440f400b8052 0x230c4d5800b00db)) (q (w 0x13441186710dfe 0x167c01a8829105e 0x2c36780748017 0x36c46bd404d8052) (w 0x2c77c89ab0de6 0x3a5c41c40758052 0x1d442986f51186 0x414338859f009a))) (q (q (w 0x26ac01a8ef90052 0x1eb40b4400b8016 0x366a014c63d05da 0xd6306861106f6) (w 0x136207810f08a5 0x1d632d86fb0d15 0x3cfa046c673140d 0x1ff2052c40d09fa)) (q (w 0x100c38840b795c6 0x55c21541698c72 0x19bc27588dc83bf 0x2b4430742418016) (w 0x16ac2d887d6848f 0x9d63a1848084e7 0x132c75542898e2e 0xb1e65e8dcc8557)))) (q (q (q (w 0x140444083bb1241 0x1a3438e42ed8cf2 0x37ea1bdc6e10c4e 0x36409343bf95c2) (w 0x71c606440f80be 0x35344b141c5838a 0x138417d81e08893 0x234446d8e2f1bda)) (q (w 0x24ea225c68f1a46 0x37431a86331de2 0x178c569860e88c7 0x27c0248b3c88eb) (w 0x13ae677806f139a 0x2c041948d7d06e9 0x14060cc88f500d2 0x1ff22cbc75d0ff9))) (q (q (w 0x13bc5c140f181e2 0x180e1f289088b3f 0x189e2fb8c430dc5 0x37a2314c5051699) (w 0x54c0c4467199e2 0x13ec23d41538316 0x9b43fe418b86e6 0x11ee678847e84db)) (q (w 0x91a353c30b1721 0x2b046a742478bc6 0x1a3c4f382d504c6 0xcec2c589668d6f) (w 0x161e10785868dc7 0x1d761bf83cf06cd 0x1ff2175c2eb0ff9 0x6b43fe41b98372))))) (q (q (q (q (w 0xa2e14587fc835b 0x1ff2076c0ed0ff9 0x3cc3fe40eb81d6 0x198633087fc81e7) (w 0x1ff2333c6670ff9 0x19ac3fe466d8cda 0x6ce0d987fc8cd7 0x1ff2179c27705e5)) (q (w 0x9ac3fe4287850e 0xb9617287fc84d7 0x1ff20dac1b50ff9 0x9dc17a41bb8376) (w 0xbbe17787fc85eb 0x1ff23bec8ed0ff9 0x268c3fe47ad934a 0x30613b80c08f63))) (q (q (w 0x1ff242ec9290ff9 0x29bc3fe4881950e 0x231e58b87fc914b 0x1ff246ecac90ff9) (w 0x2bdc3fe43f587ea 0x23ce56e87fc91db 0x1ff2483cc770ff9 0x2da43fe40318062)) (q (w 0x3de13b80f69213 0x355a490cd630ff9 0x9dc3ff492784ee 0x1f9613b87e48fff) (w 0x1ff2494caf50ff9 0x9dc74240998132 0x233646687fc9297 0x27ea15fc277057d)))) (q (q (q (w 0x9dc3ed495784ee 0x259e13b89e88fb7 0x277a156c2770559 0x6f43fe497d84ee) (w 0x265e50b87fc837b 0x3d2073c0e70ff9 0x11943fe40f584ee 0x119668887fc84ef)) (q (w 0x1ff24d1ce990ff9 0x56c3fe49a5978e 0x5c00a8c6882b7 0x20ec0058836802f) (w 0x26b63c88ee68ffb 0x1b5c43b83a91175 0x232c1b249db8d1e 0x3ba414249df829a))) (q (q (w 0x18438d49e981c6 0x52e0a581288e37 0x3762067c65b019d 0x18346ea82b115a2) (w 0x234446d8d9d1aa2 0x1b9a4f9c68f1bda 0x27ee33b86eb1b76 0x24061a385fb1201)) (q (w 0x1ff63fe87c71089 0x2806351826b0cb1 0x2663d88a030131 0xb9613582e50515) (w 0x116c203866903bd 0x281e33c8b2e9407 0x56e0ad81870f61 0x11120c3c19b1a31)))))) (q (q (q (q (q (w 0x15ac3698c750e16 0x32fc225470b820a 0x285e64288da8897 0x19e435084fb0dc1) (w 0x35bc61c8d1e9447 0x34cc3c947fb8ff6 0x28de06c811d0e22 0x20f442a89691095)) (q (w 0x207c6f8852092d3 0x29be4b488231016 0x29bc30dc61b1059 0x29ce3e3882c94df) (w 0x14a43ec8e291dad 0x164c30783c507b2 0x3d8c03d4a7b9052 0x130c76b800f065e))) (q (q (w 0x391c02581e303ce 0x4f407b8a2918c6 0x1a7c13782c3027e 0x62459c82031d3e) (w 0x51c2798117030a 0x38fc208404b93e2 0x202c63189d903d2 0xef476b407b8b8e)) (q (w 0x1ec32b891108b2 0x29ec0a3804b0b8e 0x13cc0c486810d9e 0x12e40589f1022e) (w 0x97c3288643195d 0x209c4048df880f7 0x37403d8c6313b2 0xf643ec8e291dae)))) (q (q (q (w 0x183c2d483c906fa 0x3a8441485930c1a 0x2ce44118a730096 0x105441689f1022e) (w 0x1f944a6404b9016 0x12c0c6819b033a 0x29bc40588231672 0xbec113822b0466)) (q (w 0x2afa025c2f70446 0x2d6207bc82512aa 0x19f46f7413d851a 0x3bc4df8218827f) (w 0x227c3f484c116ea 0x228c17b8919105a 0x101c502813f1016 0x19f44f280fb08b6))) (q (q (w 0x51e22d8b74827f 0x37ac6c5805b19d5 0x227c17d82f90fd2 0x2c42c888a312e6) (w 0x35bc659882d104a 0x3ec2ac880b028e 0x19f4173833513ca 0x4fc417800b1056)) (q (w 0x4fe33e89e5027a 0x164c41282e91051 0x51e005882b0b22 0x30b45d9813f08c9) (w 0x101c22d8a0509e6 0x3ec6b9413f8cfa 0x190c35a81db00ae 0x7f4100896f036e))))) (q (q (q (q (w 0x5cc74a8c790222 0x14d42cc8b391ad2 0x2662088c1d70cfa 0x2d6418082a30c12) (w 0x18bc24385a900f6 0x283c2108541105a 0x19f406e8463082e 0x2c4158593051a)) (q (w 0x2ce403dc955104a 0x1b3c27981d70222 0x446414813f103e 0x2ce44ec836900f5) (w 0x207c2ac8111068e 0x20a414684f3027e 0x6c45188a5080f7 0x190c1388f49001e))) (q (q (w 0xf246f441118a6a 0xd7c24783fd02e7 0x76e210841f06c6 0xc444d08ab30aa1) (w 0x21ec3f48e2103b6 0x37f40d8882d1abe 0x4441518e4f0dba 0x20ac2c98d690bb2)) (q (w 0xcd459c80dd0016 0xfec68181728223 0x283c1808bbd07fa 0xcd41a58111104a) (w 0x13cc33e890116ca 0x4fc40f8b3901ba 0x1f72088c00b1056 0xfdc41684590ad2)))) (q (q (q (w 0x16644128a0f0732 0x276459c80dd0222 0x1ec4178593027a 0x4fc40f867d051a) (w 0x20a4279800b1056 0x26c46818bb680f7 0x4464128a0f10ea 0xf3c53a84ab0391)) (q (w 0x4f61fd83fd0792 0xc4418d82891251 0x14dc1fe813d06be 0xfbc07e8c88827b) (w 0x984240873d0e8e 0x107c188831b1252 0x164c7098559027a 0x44429b800b1056))) (q (q (w 0x2c41585931c26 0xc4449489548223 0x1c413b413d81ba 0x3934235882d06ea) (w 0xf3c0cf8d7106da 0x2f841af87d90792 0xd1c4558711027a 0x36c06e80c70b26)) (q (w 0x44406b87e9019a 0xcd4414800b1056 0x4f609f881f1016 0xd8c41283111251) (w 0x37409e805b177a 0x202c09f881f0222 0x20ac4148593066a 0x13c429541118016)))))))) (q (q (q (q (q (q (q (w 0xc645868686827b 0x7265a78cec82e7 0x76e1178233123d 0x1ac20f1ca751b59) (w 0x26fc3f441e98c62 0x14430f420186ea 0x170c0dd85508467 0x25b452984c88377)) (q (w 0x9be26d81051afe 0x191c59642a381b2 0xda65d38550865f 0x21721becde50db1) (w 0x10fa1dec6bf0c42 0x13642ee834113ea 0x10fe26d88d48823 0x1dec220810505f9))) (q (q (w 0x25e48e809707fe 0xa2a232c03b0591 0x2c8a0dcc2eb0372 0x1b5a264c90700d2) (w 0x19bc4bd452b83b6 0x1ca47778e1a8ad3 0x1a8420684b48b8f 0x187e5418d9c8c13)) (q (w 0x188603480ed02c9 0x2dfa35ac3d51a25 0xf2430546bf87aa 0x37417f89888db3) (w 0xc440d08c6885ff 0x1b7606e854d0a9e 0xd423f2c7891715 0x19cc22f808d1892)))) (q (q (q (w 0x91c68e8df6811b 0x20d454f48d58bb6 0x20d6327844f0a46 0x240656882251bed) (w 0xe7e1cf8ddd1c11 0x23600583730119 0x2f6a483ccef0311 0x7c0d583fb0626)) (q (w 0x3744c4841d0842 0xa640e18ac29223 0x2eea0e1c1010e5e 0x265414549299632) (w 0x1d663ac87e4929b 0x1e4a3d3c3d50f4d 0x3b3436447e598a2 0x131c37887dd1232))) (q (q (w 0x25ee5c68d4092df 0x1a343168bbf0d95 0x151e1088546932b 0xe761b3839d1779) (w 0xdd24ccc6ad0841 0x12cc5dd89a18736 0x365a259c4870986 0x2bf40f144c389ee)) (q (w 0xc6423181a71c0a 0x26c63e38520834f 0x169c4468e0d0e19 0x118437d80cf18e6) (w 0x27c44158821097e 0x2be40d340cf851a 0x2e5418c8dc31336 0x2ef20d3c2610a62))))) (q (q (q (q (w 0x298a446c0390082 0x33e06783570b22 0x22643638ce90665 0x3632199c665097e) (w 0x249c3634357820a 0x18a2363c69b1372 0xbec29546298cf2 0x140607785008a57)) (q (w 0x5342f284e1074d 0x8e011896a874f 0x226629a86691ced 0x1aca4dcccb1169d) (w 0x121c1bd497592ea 0x26fe2788c4c86f7 0xd9c1af801308c9 0x119624b87568027))) (q (q (w 0xfba226c44d1c95 0x32223abc0fd0202 0x1d5c4b98d730072 0xe6240873d0e8e) (w 0x1d1e17d80b11519 0x27967318e310fed 0x1f1e41f87c71099 0x15e62ba8ee10af1)) (q (w 0x330a4fac1111045 0x28ba514c82309e2 0x202a195c3750656 0x98401c4a2f80f6) (w 0x17c53f8d809463 0x2946095812515e2 0x1b0a529c53f0c15 0x34fa537c69b0de2)))) (q (q (q (w 0x29ee41f88391456 0x29f6270814d19f5 0x2242533ca670d85 0x7044a8497592ea) (w 0x4142b98575066a 0x2fe19a80be92a3 0xcbc17b8d890532 0x19dc2f7810512a2)) (q (w 0xcbe1588b1e8533 0x254e34d867912a5 0x3582540c3a90aed 0x35c4ff4a838096) (w 0xf542d58abc93ff 0x16c455e4a878b12 0x2a760738164951b 0x12ea474c08111d1))) (q (q (w 0xdfc5764a9f80e2 0x2fa42714ab58b6a 0x2aa634d8aa8957f 0x33fc1068bc51221) (w 0x3744c4830712f2 0x11fc57281269593 0xff418987931776 0x10742108be9178a)) (q (w 0x65a569c59319fe 0x169c4604add8e72 0x2b865f186009183 0x268a571c65b1059) (w 0x1a9405249a38cda 0x90637a8240814b 0x1ff257ac503185d 0x19ec35347fd900a)))))) (q (q (q (q (q (w 0x20160058a3e8d4f 0x38f251fc5811635 0x1bdc6cc4af78cf2 0x866077821895fb) (w 0x15a20c5c6790315 0x67426145698cb6 0x2c260058c3c8987 0x7723cec6630f39)) (q (w 0x2c58941dd8be6 0x233637888cc961b 0xe4a257c5e7095d 0x190c4be43938b22) (w 0x1ea60cc87a88c87 0xa22c7c58f133d 0x8a448040298c76 0x240600589fa8c77))) (q (q (w 0x15e24bec5e314d5 0x160c63345798cee 0x15c633b85708b07 0x2620adc19902b5) (w 0x1b041de40998332 0xe762c8839c877b 0x299a1a0c341074d 0x36c00b43a78cca)) (q (w 0x1b063228834802f 0x112a41ac5311441 0x6d42a9444b8032 0x3740d4499f8cd6) (w 0x151c19189790e8a 0x324c24b836d02e6 0x5ce2c88b310af6 0x267a4fdc5e71af1)))) (q (q (q (w 0x9f44bc4a218b46 0xc6424b86871926 0x18044cc8dc284fb 0x363a533c0dd0632) (w 0x37417f853f1332 0x2dac4a284e685ff 0xffc70787ca9333 0x33c419d85d30b06)) (q (w 0x72c1d2809694d7 0x175c65f896d1bca 0x25e34784db1a72 0x9741d2c19f1485) (w 0xcec2078d368baf 0x54141496d8082 0x26f2521c0d9024e 0x1ee47154b1384ba))) (q (q (w 0x6c40f94b1794d2 0x3c7458dc2591633 0x2c5c0288049163f 0xa840ea8a691c56) (w 0x75608b8b1e80a3 0x381c6c782d10441 0x33cc2a8883d0622 0x7b478e82590b86)) (q (w 0xeec1a781d5022e 0x19fc59c85350aea 0xa845348e2b162e 0xd3e19c8ae083ab) (w 0x2cd2570c0171cb5 0xfbc0928e4902a2 0x2a258bce130eae 0x2cb6035825700ca))))) (q (q (q (q (w 0x752597c66d0515 0x7560eb805180a2 0x194431e80ed0371 0xc342fe89008373) (w 0x5d417580728bfb 0x1ce076816f118a 0x209a0bac5a30c49 0x137459042eb8016)) (q (w 0x1ca2598c5190a2e 0x126c26e850d048e 0x117c2cf450d8d1e 0x170419385508b3f) (w 0x2d263c288d8966b 0x1f5a36cc5dd0db1 0xb243c987850792 0x1e1602f805b08fe))) (q (q (w 0x25ca3ebc25116f1 0x18cc08286bb0aba 0x14d42cc854e8abb 0x11c3fe4b4d8cd2) (w 0x6aa3fec4371542 0x98c6df82810036 0x2a8639f875305aa 0x49a5b3c13f104d)) (q (w 0x301a01dc03b007e 0xc9c2164b6981de 0x2f045e74b798996 0x2e465f8895696ff) (w 0x11425c9c32d12d5 0x9746294907920e 0x2dfe2038b7e972b 0x8a5d0c049179d)))) (q (q (q (w 0x1145d04023804a 0x4d4454800e808b 0x22a60c281890266 0x7600f801d11c5) (w 0x39aa0c0c2d50301 0x18c5be4ba1991a 0x23446ff8b0296fb 0x14c450986d7116a)) (q (w 0x136c4504b038d1e 0x21741c486269143 0x1a6c2e28aa90d86 0x17dc51145c58cce) (w 0x19e42e2885d06ea 0x168c49e45f795b2 0xafc07082170c4f 0x13ec25b8a99103e))) (q (q (w 0x242c3f484870b7e 0x2bfc2fb8ad918ca 0x189c0f5862a842f 0xe2440f80e10b46) (w 0x16fc10b837516ee 0x319448587e9090e 0x7ae57f85f715b2 0x85e1a88a0717fd)) (q (w 0x18047418af917a9 0x17bc4a942bf8a62 0xe2618d855686a3 0x12de2ce81d31989) (w 0x153445c8cdb19b1 0x2ee4162864d1d22 0x168c33185bf11ce 0x155e2778a64858b))))))) (q (q (q (q (q (w 0x27d44058f0d08b1 0x3c0a2fbc50b00f6 0x374473897105a2 0x2be42a38af28c4f) (w 0x370c300842107f6 0x20944aa8a0f0a62 0x181c35480dd0c4e 0x29dc48846278b16)) (q (w 0x1b0e06b830705b2 0x154240cc8191171 0x3162473c5a3036a 0x24f633c84f10f46) (w 0x35c4446833f148d 0x2094298857b15f2 0x29aa2bdc58b12aa 0x2e1c43a83650876))) (q (q (w 0x14c42c5833b0e9e 0x22d461985828877 0x16543e64583948e 0x270c4af82368e9f) (w 0xeec49e42378bde 0x101c22d82e70dce 0x30945d847cd89e2 0x1fca43ac909085e)) (q (w 0x17aa433c867113e 0x13dc1ba45eb9892 0x27a27bccad126a 0x232412580a7071a) (w 0x88249ac5d91942 0x257e0d8806f04ae 0x195c1dd8233042d 0xc2c22989c708a2)))) (q (q (q (w 0x11a434d867b0a0a 0x1a0c38481170d06 0x1c2464a8a631016 0x293c40f467b8d06) (w 0xc2c08b823a92e3 0x202c33d823b8a0a 0x19ec64a89708cf7 0x34420c80128cf7)) (q (w 0x10661048e0281a3 0x541fd87a706cd 0x744718421083e 0x2bac49a401581c6) (w 0x1cf2071c6eb1dc6 0x544e1c481162e 0x37449d81a7092e 0x20a443f8ac9061e))) (q (q (w 0x3254130881f104e 0xa2a0d3c8230cf6 0x39c007825f0366 0x220407d8115052a) (w 0x95c27584508367 0x27d617b88c50366 0xe7c36c83190b79 0x139c3e08b810752)) (q (w 0xe3c28c89eb08da 0x6441388eb072a 0x16f664a882907aa 0x24d4475c065192d) (w 0x20a441386eb1dc6 0x2b6c4fa86eb8cf2 0x27d63f4869b0cce 0xcfc16882e11149))))) (q (q (q (q (w 0x48c52a83650d66 0x6d408e80cd01b6 0x125c35a857b15a6 0x27d4384882d0052) (w 0x16f40c681950fb2 0xf5418786790e42 0x207c413882912e2 0x11a433d8c950d9e)) (q (w 0x113a014c1a70d06 0x1b9c3278c3f175e 0x208a06dc6790dca 0x184c56740298052) (w 0x6ec3268629118a 0x168c282899f11ce 0x6ee2378470834f 0x134c07d816d1e49))) (q (q (w 0x5b65b0889300c2 0xcac1f48d85001d 0x69c7038b2306ea 0xb8612e85a3036a) (w 0xddc1ba84690315 0x25544128a91057e 0x1aa43778ad903d6 0x25c401486070d06)) (q (w 0x7ae40f88270b16 0x26242328e570841 0xb82195c49701ba 0x1fa43ec8881154a) (w 0x2ce4405830f02da 0x62c2bd85a30656 0x7ac416849708d2 0x207c413858b12e2)))) (q (q (q (w 0xa641180290d06 0x1bc470b84cf1b55 0xd64660418b8d36 0x7ae19a812b024a) (w 0x2092170c6411b51 0x25bc0c585a90c02 0x20d415c418b8cf2 0x1d2c412838f03d6)) (q (w 0x1e4c1b68663031a 0x128c2488da90a52 0x62c3f486c3090e 0x13943ee839b076a) (w 0x209c33c84f10de2 0x2f144d6418b81ba 0xa14318863513ce 0x21ec4f48e1d0502))) (q (q (w 0x1b643568cfe83d7 0x25242b142b9978a 0x182c1128dd106aa 0x1ab47778d9b006a) (w 0xb6c15c8911091e 0x376c43d818103d6 0x20a406e818b105a 0xa434184c5104e)) (q (w 0x23347284035992a 0x16a4259860101ae 0x23842ec86c51656 0x1bc434d87dd0cce) (w 0xdd20c5c6790a16 0x36140538071010a 0xf5cd2d010b 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,220453289377796),(4,123703179010133),(5,2040039),(9,15089905070640688439314),(10,307043285734484024989208248325),(11,46732801024005),(12,66527433515093),(14,37936842579973),(16,515045625780947561594479673489),(17,9002984003701568512133),(19,544755279439118145865691381904),(20,1148544363850793081),(24,1153060607123234868),(26,77077876473532461120921653),(28,30831298131823994318766084),(29,4764893191),(34,9076770979996406718599),(35,139102516093015),(37,4686031507602916499503),(38,1108007568621101203),(39,459414994439020576),(40,76170886749221838834835561),(41,1148550411634647175),(42,7305658333200229924999),(44,508963937195270151),(54,14227513365),(57,9408699751442496397364),(58,9335174032859749687512),(59,64382863919840119001161876),(60,5132024103121295533908185363021988),(61,1080990919263183031),(62,67102983767830900373586054),(63,141304224686200),(66,539804727765020336780639010951),(69,30226466282644251840389124),(70,136904298946775),(71,1080990362929733719),(72,9187451443338951557268),(74,26939511439377),(75,38388006963242143553609783),(76,77077138351537698848776244),(78,2555860942180439221039074365521938),(81,7674638251220450508936),(82,120960977658043),(86,25389988096791959916683270),(87,28715161434176124608938005),(88,572025875844210733),(91,1148557009375387700),(92,68916446482411162749247630),(93,1085494519158989007),(94,4990017521405523742554347659223180),(95,9408924972660919164967),(96,100067571884085),(98,118210050556051),(103,1139536065151549495),(104,123616502397244664659222549),(109,77380661330763833635692734),(111,468429890140741637),(113,1563332546366049067582500535821303259451308514476502417440),(114,153823748502490710006208730177713314250756),(115,86321663098932),(117,117107988783156),(118,86321663090740),(120,117108525670452),(121,117107988668468),(122,85771907293237),(123,8412278309694363942997),(124,1071984270166769830),(132,51682885427207),(136,8855477610603995521206),(140,118209782145156),(150,1144046254868324437),(156,76774980719648480066453646),(158,77380661308242536896782496),(159,127008694264021),(161,631425893780581545193144631318),(162,9335137992517187502225),(163,1040451374985887849),(164,8818588598565124472968),(165,4686035960620042592264),(166,69827377635407),(167,4169419075903608242180),(169,8191210138977971642510),(170,53332421566486),(171,1031444175731146949),(173,77077212061951150754242612),(179,9445872500154771898583),(180,119990389043708725337047044),(181,62568405198181712555810952),(182,972895723992129553),(184,38387527302855832113430532),(185,37783396429939893804318788),(186,8892402629997059768496),(187,702614874022666293),(188,5172586446448372684998147017162884),(189,10469777441),(190,69825095983126),(192,68723436593172),(195,9445818456959444689053),(197,42374274372411921699095721430349176884),(211,9408924971010579005492),(214,11611185204),(217,604179725870752780342490751028),(218,15369281588),(220,1130498624762978356),(221,53882311630898),(222,70126147164364874680680500),(223,2109620689871750406034878000857092),(225,18740600954530314533961735),(226,31132976062808249782820885),(228,8214690364031415881901383115702304),(229,69825297080375),(231,1026906485068472348),(234,76170886965403966797455465),(237,61026586763311),(238,72846304058972241673969799),(239,604183958291987807583545737422),(240,21104030014089462360109902238228889646),(241,30528513243084473218678788),(244,68726724984883),(245,557138910629564697202163515527),(253,220455974060076),(255,69825297104947),(256,9408830384972439846940),(259,4686017992406457950253),(261,34156213156227835891138576),(265,1144046255204147305),(267,5172628536712161275826427070169222),(268,8043753310768690602117),(271,138554371768461),(278,30239925592079),(281,9076694405056833142919),(282,38387453335714109019439118),(283,633902378396466153429483135184),(284,76774980719650129333895310),(285,1153061708447277239),(287,468430989786751023),(288,1148554810285105371),(289,563012082607071317),(291,4686022496006152257583),(298,72845455396146612939227281),(309,12550823988),(310,12013690932),(311,572010484828921860),(313,802222928558244485494326558790),(314,14905419618252990357508),(315,76472859846120726573711412),(316,68007870329103000978653317),(318,4612154448320481894453),(323,12685041716),(324,30226281684585377762951172),(325,9002857882567748780084),(332,77077913376038259933241399),(333,9335043388883103547537),(334,76473745542069733964357766),(335,125358352932996),(336,1135039055815188585),(337,4685909891718528278549),(338,68725852823612),(339,1823975443217399814),(341,9187446939738988642461),(342,626472924366137529570195841077),(347,37782916774036839080493084),(348,309519165813135866826718683156),(349,15301812329),(351,2515296120857478851923625365831748),(352,1148544913069760644),(354,77380587593330983593279700),(355,616560638417257469747286384743),(356,224851335888900),(357,9335097462319832735908),(358,628949711360505988119847649435),(359,563017030140862524),(363,4686036011203685031965),(368,77380661434359819607441619),(370,9002853371271070253108),(371,9076811516241478590662),(372,8892371100950639321294),(373,2039910),(374,77380661434343326463181007),(375,139100905775156),(377,851282595698409525),(378,1135011022429847605),(383,563009883583717429),(384,4990022472861050969603798968434708),(385,140200551833772),(387,414377898989232148),(388,495453140528439334),(391,53332018651165),(395,4649047937567345532983),(399,68726255427661),(400,382851053470777349),(401,55531511914501),(405,8560320643241886785589),(407,69826370838587),(409,77380587534781988810170556),(416,572025879065714767),(417,56630687752199),(420,9076798001593970188423),(423,31133566480224592909615108),(424,9445881522748665946327),(427,4685981958661636546615),(436,70126147029229946415054908),(438,224306412503116),(444,68725986730013),(445,42540468488705584999568908849211900029),(446,2576175541549400078894363406999606),(447,68727664648261),(452,30226281747630826018979846),(454,1080995317242536077),(455,224855832584224),(457,544994935318478933),(458,53332018831392),(459,4686036001857030864941),(460,4612194982366664106004),(462,4464566976134622248968),(463,4169459613798350053421),(464,468430990793498671),(466,72846082459334432886194312),(467,5192923331761425220960975106777298),(469,442420),(470,224854020571180),(471,69826572378191),(473,76171514123198172359172303),(475,7637744768020833730696),(478,626470506219318860588716105780),(479,34155991687203214269472790),(480,9408807865323961450646),(485,508960090515693600),(489,4169459613798752854093),(493,14610393316863263375389),(494,33853465129440271045066768),(499,218256615055366),(503,213856219611140),(505,131956429430928),(506,1026939476591665204),(512,1144040757646008425),(514,14351972260597132320786),(519,3556950021),(520,4169432591650964299855),(521,38388006873148707509223452),(523,4612194980716322783285),(524,508963937866719277),(529,2535603291982183741980529763196974),(530,8302021240249244057760),(534,990910679573102740),(536,8523427210078036091093),(538,9261364524272049627284),(540,1080949680596918300),(541,311998673296395312063893397558),(543,572017632325853206),(545,279805884713369603321218326583),(547,436900846605959197),(548,21104030014090973738772374305645363228),(549,314474553374970580061811040311),(550,631414407583770546413858341030),(552,999917878962077846),(554,216057591799814),(555,5192928279894509769247105644683286),(561,55531981676597),(562,563009333559468052),(569,29017651143494064922656795),(570,4685981958661032509487),(572,1819487788119474205),(573,218259971039241),(574,999917328870719671),(575,26642366473),(576,10773348945742050795524),(577,6936818032816577216652),(596,123709421158521),(597,3320796782121629925382),(598,2515258979331053215718157349814300),(599,4685941425715099918383),(600,9408924972111030304974),(602,1126023616599310493),(603,1108018014988288175),(604,8080633274370245238932),(605,7674566190327542120583),(609,1153045214430617745),(610,136354543091924),(612,631422265453848430383857705012),(615,9445872513899338244253),(616,9335174033409237024981),(627,4649007398023202455628),(629,69520577224711166858862737),(630,4685941425712012869679),(635,77380144799412321387192480),(640,73752408055824055629127813),(644,74357940935341591244529842),(646,21104030014091880470053096371689832492),(653,140203236122769),(654,139102583955577),(656,139102583201876),(658,68010268680586249578455185),(661,572024226576769071),(665,213861857525859),(669,37782953708079925550268453),(674,468429890140667909),(675,468429891147636781),(676,9335174023513430991036),(680,1062977070777794724),(682,9003074083390563582116),(683,77380144799410672119767247),(686,463925193283657781),(687,38387490413872933589409831),(692,1148557009912316124),(693,8560329651539981877303),(694,5071206587893929989214439466221718),(695,68725987065885),(696,5172633488774476053746941877870742),(699,33854018585804027250196524),(700,77077581330138584218648710),(701,8412278314092343296085),(702,631423777755140872551546732710),(705,20937795382504471522075606384950853676),(706,609133602644441471966393925640),(707,38387859393793699971702821),(711,563012082606972988),(715,1013428127953821748),(717,1139543212379906212),(719,9187564039927376830671),(720,1121528813736173783),(732,1010196855121254340687550840876),(733,901257829432703996034072281156),(738,77380661434359820882386996),(739,309510702373046261654355296300),(740,633898146676441616215547707565),(743,631425288691045456954275774638),(744,459414994439020564),(745,311994743623349231121865490508),(747,8892344039765556953224),(757,74357424422003927817052366),(758,38085258954455229361668140),(763,4990067043540936024318308403101749),(766,9408920468511067455663),(767,130299040931925),(768,59380540940373),(769,9335137992517187469517),(770,5152328798668263857952305454391436),(772,1148541614736203933),(778,387342556859727892),(779,27203967239144240907878406),(780,119860458823823),(781,68177841807444),(782,178676478173188),(783,2576175538828874190838386907365422),(784,66497856775238581174181940),(787,633901773564526828017043546165),(788,1153061708514386092),(797,572014334193311791),(801,65289853495511063467188277),(816,16712114228),(819,16980549684),(821,16443547700),(822,16443416628),(824,3800434650984621899785),(834,53332153065494),(835,468429892758446116),(844,9664471073),(846,76473634929166983102111922),(851,140754602909879),(853,4612172464368527114300),(859,4686036006802014248966),(861,47834259308599),(863,544997684701659233),(864,5192918373956085552022920720220375),(865,414377900197191709),(867,348491518001465400756475900810715597078581),(868,1153060608667254972),(870,46733271195701),(872,12282159236),(878,73753182904656193364074549),(881,572023680042459191),(883,1153061708313116862),(884,1153058409375523029),(885,2843685335061080771429824441476516205403512912),(901,8560329651541592694839),(902,633901773527669425848832401568),(903,216055242866692),(904,218254266122244),(905,217707194990636),(906,213858904293420),(907,222652312633348),(908,3318039),(909,3557007377),(910,130300517498972),(911,391843407708028957),(912,14967038078),(913,3186967),(914,3252503),(915,3173083187703512612868),(916,3320765255823988736044),(919,33539064520726),(920,9002997515050206601364),(923,158880638222340),(924,3318049),(925,3350817),(927,3219749),(928,3252517),(930,3350821),(931,14905541237433698803765),(933,3252519),(934,9003056068993060839629),(935,77380144857963515462033613),(936,3350823),(937,216057927548972),(938,213861052039244),(939,213858702778372),(940,257522359100560557044346224708),(941,222105241501740),(942,4612235519711314026504),(947,3350833),(949,8560329651540653170743),(950,4575067281746162974748),(952,9371648620262064889941),(954,1315106070867517444),(956,1126021967331893405),(957,3350847),(958,9445872513898733871156),(960,3252549),(961,3318085),(962,2292169806967276399646370338848777),(963,3187015),(965,3252551),(967,220458121805900),(968,222657145061452),(969,217709342736460),(970,14647120165776485146642),(971,14757823148216879308818),(972,218259904036963),(973,117110270566547),(974,9335137995816192155860),(975,1148554809278374045),(976,3318111),(977,9408852906269715611783),(978,118478567708927282362368006),(979,4575301488171192819740),(980,8117526762517462917254),(982,103915526193180),(983,140202431127709),(984,103915527053364),(986,567041827846159126976353247292),(987,53329870954518),(988,8560329707622524969126),(989,436896996302168093),(990,33853944789819433645621292),(991,33853944789827131569438764),(995,1144053407936053374),(998,633902378211949169247122006206),(999,1040435979809603719),(1000,463918594536169494),(1001,468429893093924934),(1002,38387859393796452441759781),(1003,936844940499099788),(1005,76472860093849492941586485),(1006,1148557009174143191),(1010,980486899010267923875134799940),(1015,9335061429123893952540),(1021,9335137992516717682876),(1022,1139477233024032821),(1023,1008859098793811989),(1024,125351036895284),(1025,9003002018649833971859),(1026,1121518367436087502),(1027,20605326119329653072569700807524859948),(1028,29017724939481407440912404),(1033,1153060609405583580),(1034,9445872500154570563741),(1036,77380587593332633128894628),(1068,126459139006569),(1070,139100905914420),(1074,572019281593229374),(1075,9298194926832661749813),(1082,604182749218571719067552497716),(1083,69827377741886),(1084,77380587606848379209236637),(1085,68727060734029),(1086,314470925601283958557255327788),(1087,46733271162933),(1088,118208037281844),(1089,3837386676579804168214),(1090,46732801212438),(1091,1071984270166614182),(1092,47832447057940),(1093,572025879736934462),(1094,544991085953605639),(1095,9445881502405955821775),(1096,32989040254996),(1097,6509740049),(1098,67624126308374),(1099,57181114777617),(1100,1085494519158972589),(1101,1148550411634614491),(1102,117108525670534),(1103,68723168157725),(1104,572013784035155975),(1105,34088551882774),(1107,1946337297),(1108,67102393526067036201074820),(1109,224855832305670),(1110,508963388580823108),(1111,141304224751712),(1112,141303955292256),(1113,631421964145050523924038295749),(1114,495453140528439366),(1115,141304358969468),(1116,9335137996365948010660),(1117,3542202753600629358668),(1118,9408884439714182652111),(1119,4686035998008270356532),(1120,1139547611097399511),(1121,9445854497302006997205),(1122,17114325164),(1123,8117535783463230349364),(1124,4464621033075656753200),(1125,69827377619015),(1127,15637348452),(1128,69827377872990),(1129,50583239761940),(1130,4685981958661636489263),(1131,495453140528324615),(1132,97926828761958441661038596),(1133,69827377872958),(1134,564567156693471044645457993780),(1135,127008022601863),(1137,30240126828564),(1138,42041906573270440252408935167459459104),(1139,1085497267937902644),(1140,7305734894393895223431),(1141,118207634612361),(1142,77380587498732847335899188),(1143,572019281996005438),(1144,9335025395928627650708),(1145,1139542110049198132),(1146,121510330744989),(1147,1153060607593439420),(1148,9445872508949925167261),(1149,86322065752196),(1150,468427692728123400),(1151,9445872513898264248477),(1152,77077876509571710413684926),(1153,633901771608649527651604340804),(1154,69825498669118),(1155,69521425955105634350530710),(1156,117107988676660),(1157,139103053660317),(1158,887255859863134228),(1159,17114587340),(1160,3689763192642107514924),(1161,572025878662783005),(1162,72845455256526777952116878),(1163,69827377725500),(1164,1148557008301646014),(1165,62128917299232),(1166,33854018585810625662386222),(1167,34088551882790),(1168,8117526774614707970100),(1169,2535568621801959056138523656634372),(1170,255033179546553311831286497284),(1171,103915594154037),(1172,14647129172425581174790),(1173,32989040255012),(1174,563007134804353069),(1175,103912238432364),(1176,70126220757660545743331415),(1177,55531511914578),(1178,326710787595983853626409625164066079957072),(1179,139102919516317),(1180,8560329705974398378119),(1181,46732801359908),(1182,77077507516135194125549774),(1183,1324114371378864147),(1184,139100905914525),(1185,631423173033954123608812273836),(1186,69827377856604),(1187,62128917299292),(1189,1080925488924762133),(1190,604171565252566992884712636468),(1191,33249297426088228964261943),(1192,74357719601440902301278263),(1193,1153061709319880919),(1194,15301517381),(1195,702644564997996597),(1196,9445854497302007029976),(1197,508963939007643716),(1198,62128917282848),(1199,8707894630471280337041),(1200,140204578291884),(1201,572025879736918108),(1202,626472622282310627746025013436),(1203,623988277066311086771828523061),(1204,9297717512285738139702),(1205,9002984003701568995476),(1206,26296756252992722941689874),(1208,117661972242536),(1209,30240126844950),(1210,4949442797771026957728874957824053),(1211,10133700616),(1212,55531511914516),(1213,468427693735141444),(1214,38388006967750691788636218),(1215,125350500278292),(1216,9335174030110769184956),(1217,55531511914549),(1218,563005485268770869),(1219,103909553528885),(1220,50583239565348),(1221,62128917282833),(1222,604184865318429912086008791125),(1223,9408839379524223475862),(1224,8892402627796626964589),(1225,1148541615004664012),(1226,626471412470813048267707555908),(1227,70126147164345635039248436),(1228,309517654397570906560058212428),(1229,46732935602212),(1230,125350500278325),(1231,1044961022799544372),(1232,14631403599),(1233,959370085729984564),(1234,1085494519158644788),(1235,68725651431484),(1236,563000536661000252),(1237,2039860),(1239,468421095859994629),(1240,139102583201879),(1241,436900845532217353),(1242,572025877857476637),(1243,7896026205001935413382),(1244,122408425271983060701405254),(1245,1121530463808921815),(1246,8892371075659052908680),(1247,1148550411634614487),(1248,1139532216055480524),(1249,20605062386094806023695740365814530052),(1250,139103053717710),(1251,1148555359906676919),(1252,30240126795781),(1253,31133160651854974587912198),(1254,62870636653085369849487502),(1255,572025879400980509),(1256,563000534983155732),(1257,563012082338103325),(1258,1148553160883421371),(1259,68723033915421),(1260,15503515702),(1261,38388006891177951707627582),(1262,594278926303732231058777817224),(1263,572025879132758024),(1264,9408771817283475685518),(1265,75323526479942),(1266,1135023664799686749),(1267,563017031214342189),(1269,563003285440167968),(1270,85770296074293),(1271,38387933104204405648506956),(1272,16980295892),(1273,4686036006805437251688),(1275,4058752127208035762198),(1276,62129386864657),(1277,4686022491058282971183),(1278,572024230469492830),(1279,68725181480989),(1280,77078097897519442973646900),(1281,69219305198682468769243342),(1282,8523409190731657134287),(1283,9408839394920943370390),(1284,30240126607365),(1285,972895730301067411),(1286,16108011625),(1287,125350030491668),(1288,224853684822022),(1289,38387490413869084560539692),(1290,3394583758416938008596),(1291,314474552969038610054706028588),(1292,9445818456958974992544),(1293,563017031214735420),(1294,136903761068118),(1295,4612194982366663966756),(1296,1085493419445878836),(1297,1153061708313092311),(1298,56631157776406),(1299,1148557008704381135),(1300,1148544913001807968),(1301,8855473099851636269140),(1302,56630687973398),(1303,1080990919263182902),(1304,3763586197732421181444),(1305,604181238024403654351092195349),(1306,508963937061052424),(1307,1967626491485306554722645574828038),(1308,8892371100950437871782),(1309,495453140528324646),(1310,8191322743263783526545),(1311,508963389520404559),(1312,544997684566949905),(1313,29140413759493),(1314,66497856797758229383905413),(1316,1787976885586771972),(1317,8781650092566125265041),(1318,1139534415213011092),(1320,4685909874124798533652),(1321,34156213156239382239813669),(1323,9445881516150925017260),(1324,9335174029560744943764),(1325,9445881518899099713708),(1326,1144039658134085701),(1327,1144039658134380649),(1328,1026920778719633462),(1331,563006585048834101),(1332,1135032458745421929),(1334,37480722248663321169739820),(1335,9408979022453854183644),(1336,7047444454062500708488),(1337,8322211925),(1338,3136320334185749331972),(1339,55531511914525),(1340,508963939007627272),(1341,628946083992607151607748657200),(1342,40545916528959929167993123976415666246),(1343,218256749289476),(1344,33854018585813373099032620),(1345,38387970114800438842490927),(1346,5192928283521803164900275335512086),(1347,4686036006804967432289),(1348,77380587507722451853688860),(1349,37480722248671019093557292),(1350,38388006967746843095203917),(1351,4161200147),(1352,53332421550148),(1353,572010485097168925),(1354,572010485097603104),(1355,1153061709319692478),(1357,4501460462632102674469),(1358,66497856775238580838645812),(1359,62871706505693199774843015),(1360,14499703846868267417644),(1361,51133398310982),(1362,10804756496),(1363,57180846399558),(1365,14942110415278374543366),(1366,572019281996062790),(1367,34155991781788153232621605),(1368,69822679752751),(1369,1067415241476603984),(1370,4612235524109293625421),(1371,779210707002597511),(1372,508960089911697440),(1373,508960089374457885),(1374,4685981960860727042128),(1375,105784551419031454325784596),(1376,572025879736918076),(1377,2250764014361342476316),(1378,567488191557648428),(1379,567488191758975020),(1381,68725651234869),(1382,68725651234845),(1383,9408965508355497582782),(1384,69827176046639),(1385,36574175471426185489719316),(1386,37480832969667857997201452),(1387,32946770778245046251143196),(1388,1148557009375387855),(1389,139100904914972),(1390,1824010627858006032),(1391,167681563672652),(1392,468421095188766725),(1393,16712114300),(1394,468430992672219143),(1395,468430992672809039),(1396,1153061709319692471),(1398,544994935452770372),(1399,6567824606745649446964),(1400,53331481591837),(1402,118761685901447),(1403,9445881515601102069975),(1404,468430992672677956),(1405,141295700902000),(1406,9408924968811891384480),(1408,9003002018100078477460),(1409,2576175536109455283082613892792364),(1410,572024229395554336),(1411,572019281996005463),(1412,77380661420850671200747726),(1413,108312969494662),(1414,77078319285472674971369662),(1415,57181114761233),(1416,27808467073952805745115140),(1417,8892371075658247446664),(1418,9003002018100078084165),(1420,8560320671284534231176),(1421,8892375604547246407816),(1422,572024229395554366),(1423,596757225156518127978446766216),(1424,1837521980522930254),(1425,8892262985418631422092),(1426,8191210153272293859463),(1427,110621398517234025747955790),(1428,110621398472192531379150926),(1429,495453140528062471),(1430,936843840987472005),(1431,7859159749997756579892),(1432,15053115174631689027616),(1433,76473561164703735578198173),(1434,8892375604549931081892),(1435,50583239565331),(1436,1499188),(1437,73752887684684622807072900),(1438,126457864577158),(1439,53332488609824),(1440,2555841130908238244914545545478176),(1441,9445881440825787473975),(1442,108308875231240),(1443,73752518749803148616515732),(1444,123314270973865654329868292),(1445,633902378211985201893505482950),(1446,1062976521022120100),(1447,1824027674583752780),(1448,1783495277937418316),(1449,1121517267924459668),(1450,9408961006405808742613),(1451,14967038156),(1452,14429642806),(1453,4612194982366664065072),(1454,77078245480472634096861318),(1455,623997044287548752973023338705),(1456,6510329873),(1457,609133602643964089856338354214),(1458,70126220933327874010955926),(1459,123709488275558),(1460,9187478466036428415125),(1461,68726725288027),(1462,25692551701197325070286852),(1463,9445872502354197463197),(1464,1080995317645164735),(1465,1148541614467752086),(1466,1040453574210543748),(1467,1148557009375371469),(1468,8449581680390233628820),(1469,1148557009711145135),(1470,792721505079361671),(1471,74357424381469331945603206),(1472,468427692862636064),(1473,75264524615086170844102863),(1474,68725181661213),(1475,563007134804754509),(1476,130307430326404),(1477,98531291680774055686422596),(1478,57180980633668),(1479,3837386691975785865248),(1480,4949452702198146668771154420998197),(1481,73752924578173869939130501),(1482,8892253969423082332296),(1483,255033179546539802133392408580),(1484,1148536114761842854),(1485,7674638254519052542088),(1486,9799082121),(1487,109408386940996),(1488,1393962651480676413090071849113427286925172780),(1489,10847149425139122552871),(1490,7674638256168252850309),(1492,1121518367436087494),(1493,88255422209552704338296836),(1498,76473782561672966145056988),(1500,9445872513900143747292),(1501,414377900196921350),(1505,8449613206687674122437),(1506,62129319985231),(1509,9003096605238333579428),(1511,9076770979996407218326),(1512,34088551882759),(1513,1747423596542001168),(1515,224855966539780),(1516,3468393257657849970692),(1518,222656809050118),(1520,62129386848273),(1521,32946955209650384962371588),(1522,55531042127892),(1523,38385719337267581029810204),(1524,52232909922324),(1525,1139538264443338925),(1526,75566940564456010818404530),(1529,9187469459386929922181),(1530,8449622213886928781460),(1531,68725986951197),(1532,29139205857302),(1534,1121514519011033236),(1536,9187491975735597891741),(1537,8301967182757513920662),(1538,9445881521099398504670),(1540,563012082606710829),(1543,3689610048812018343940),(1544,68725651185693),(1545,9335065929974743187604),(1546,2147647505),(1547,572019281996038231),(1548,9076770979996205965462),(1549,1121518367436087446),(1550,1121520016703504534),(1552,436896996301971476),(1553,563009333156831302),(1555,572025879736934494),(1558,9076798002144061571207),(1560,1121518367436087431),(1562,9076838537839242788999),(1563,563017030409297997),(1565,633902378359595187678180262094),(1570,138554573168781),(1573,9445746396616225120464),(1575,1135039063399170237),(1576,4686022491057880162372),(1577,72845344589573134576918664),(1578,1062977070776754213),(1579,67625804152854),(1582,1108005919353659542),(1583,9076798003793396162710),(1584,68726255427613),(1590,9335178535360133562461),(1592,1148533915738488982),(1594,423386197419933718),(1597,9372080965826292457557),(1598,47834460635158),(1599,68725986926624),(1600,1837528577726980174),(1601,9408924972660920205478),(1602,38386715538020300621275180),(1603,3557064723),(1605,127008962560183),(1606,4612235519711314026566),(1607,508963389252026455),(1608,3320796782122099990560),(1610,131956831363177),(1611,14429642884),(1612,77380587633871626241040558),(1613,563017029805056045),(1614,70126220951342823417462991),(1615,563000534513369133),(1616,131957436235919),(1617,391858251249393671),(1618,100062471053397),(1619,121504558719036),(1621,2617507847),(1624,572025879132741702),(1625,127008962683013),(1626,27204004159657838140555282),(1627,9003056070092773425261),(1628,73753035317191154599231637),(1629,3691249671),(1632,631417430045888974244764901396),(1634,74357830281905344559308966),(1635,53332622827552),(1637,131957302001805),(1638,68723033800733),(1639,9445746396616225054880),(1640,8191142590481790320782),(1641,563012082002665501),(1642,563003285440004149),(1643,109410601730128),(1647,4612231016111485501508),(1648,4648854256392002174998),(1649,454892702778163205),(1650,9408979023553500029150),(1651,139103052759068),(1655,15436669071),(1656,6912925715),(1657,8892393620049025999012),(1658,33539064520742),(1659,495453140528414807),(1662,47832446959624),(1663,54432000286740),(1664,4649011904371877331020),(1665,62129185644621),(1666,609138438975003851867305590934),(1667,2576175533691234659428987050623004),(1668,69218862224589580804358277),(1669,68725986533393),(1670,131956697145449),(1671,1148555359436914863),(1674,76473782561670216627486877),(1675,9408852905719624155286),(1677,53332421533776),(1678,508963937866604583),(1679,1139534415213011140),(1680,2515298598550983041090666382344268),(1682,8302021207809422663822),(1683,572017629976780822),(1684,29140346839060),(1685,544991085618315332),(1686,123709689569425),(1687,2576175537620538721078412552167479),(1688,1022438075987951764),(1690,161085232160777),(1691,3763342978061292322820),(1692,572025878663061566),(1693,1108016365720871095),(1694,2140065532221906542598),(1695,508967238012510256),(1697,69825498677327),(1698,4058752127205888016406),(1699,572013781216305199),(1700,116558701961237),(1702,29017651170518961356374044),(1703,3689619059859966492678),(1704,4686022496006420889679),(1705,68727060832285),(1706,69825297096763),(1708,9076843046387410722951),(1710,1783478785128718412),(1711,68725181423645),(1714,47832917008437),(1716,130857387729079),(1717,117661570228361),(1718,1148550411634647206),(1719,1139534415213011077),(1722,9445872502353861918877),(1723,37783101318059662709833774),(1726,8080633258976881049740),(1727,51682885427238),(1728,14610393316862055415837),(1729,81917643251765),(1730,7674638256168252833927),(1731,9371959417022582866041),(1732,47833453936695),(1735,46733808074805),(1736,1315079681447600149),(1737,468429893160902701),(1738,68726725238869),(1741,34156250045217882449068076),(1742,69827377856572),(1744,314474553005990655443782287404),(1745,8449599695888791535749),(1746,495453140528382039),(1747,572019281593335895),(1748,77380661434359821083853020),(1751,56631157776439),(1753,255033179546553315131432206357),(1754,103907406004244),(1755,572013784035156023),(1756,563003286044237904),(1758,3320765255823652986886),(1759,68723436593188),(1760,572024229798355023),(1762,8302025743299115614368),(1764,68726255476821),(1765,69825901322327),(1766,1121518367771648213),(1767,71334445664062866655125668),(1769,51682885673015),(1770,68726725271643),(1771,68726724976693),(1773,4612231016111619743829),(1775,508967238012370989),(1776,468422195371114503),(1777,77078356160951921304895701),(1779,47832446869511),(1781,3763397025106856566790),(1782,4612235519711716900941),(1784,123709488275639),(1786,995365344221339735),(1787,554003234286264358),(1790,139103724937389),(1791,468430992672546863),(1792,50583239294981),(1795,14228693133),(1796,508963938873499696),(1797,38085775490320789081276492),(1799,15089900570890291265540),(1800,57179973910533),(1801,3691151367),(1802,999903581216882721),(1804,69827377741871),(1806,68725584339004),(1807,8191210155471317213326),(1808,123709890871453),(1810,39037293477908),(1813,1135033558257049705),(1814,571990141984759834),(1815,69826370822199),(1817,29319882602901317951209476),(1818,309521885379608566890307633196),(1819,1035913684323213340),(1820,90715413995573),(1821,508966138500735047),(1824,1148550411634647238),(1825,1085491219885859022),(1826,1787959292192882711),(1828,37478951158555966760517654),(1829,9408695262138332397718),(1830,1783494178157273166),(1833,1010193228048634083570570797104),(1834,37480722248671019093499948),(1837,468421095188398085),(1838,9335097462319832662180),(1839,490925348289355796),(1840,572025875709927444),(1841,954848891298914397),(1842,9003096605238333579460),(1844,6494042131851214160008),(1845,237713202851774116047855476780),(1846,37782916828106975730901013),(1847,1139528367697264668),(1848,59243416400319521383055493),(1849,1139547610023682263),(1850,14905478150204336472081),(1853,2535529008627396288674104045092910),(1854,468425493705162760),(1855,9335174015816043831444),(1857,468430992873914404),(1860,344407298648360227072717044857660658319505),(1861,95669055627419),(1862,8892375605649576943782),(1863,53332153114677),(1864,16174760113),(1865,283758665985802284),(1870,76473450434700800018735264),(1871,67102135280663800793243798),(1872,141303419248764),(1873,4685981960860726591535),(1874,15100813340),(1875,628947897750361596845895303334),(1876,4612194982366664163396),(1877,1121517267924459716),(1883,307042983687550624507871477797),(1884,4686022496006420889647),(1887,4169432591651031146543),(1888,1076490610653593680),(1889,279805884713302022934367354884),(1891,9408961008055076266200),(1893,468418346275315733),(1897,57179973926929),(1899,139103322218702),(1902,572019281996062807),(1905,5172633493308612027649046307143830),(1906,16644489269),(1909,1112516666678870180),(1911,37782363340203724858834988),(1913,567488191758958631),(1915,311987186287242951571613777942),(1916,2039862),(1917,3136252770842604445716),(1920,66497893727275173822021780),(1927,1837530776414593102),(1928,307038147283241843596432998420),(1931,9335137994716412084388),(1932,1130507972356915350),(1934,72846340961463739788607638),(1936,4575067281746162917404),(1937,4575076290594685100060),(1940,15436030057),(1941,4169459613796068098093),(1942,8191178622027588354190),(1945,16107118697),(1947,633901773896676373164203933905),(1948,9408884439714383716527),(1953,1035951067718557792),(1954,1026943868463816800),(1961,109414628261896),(1962,1139529467276009619),(1971,508963937866588197),(1972,1499256),(1974,983094)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720983 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6243278cef1a2d 0x89633c84f11dc6 0x29c03780830405 0x2bdc2f5851f1b0a) (w 0x19e403181eb06e6 0x56c03282788107 0x22042788115001e 0x7ae08a822482b7)) (q (w 0x183a13cc0e70336 0x38746cd85c70792 0x56c112437390f6 0x2cb213cc19b04f2) (w 0x2a740078e2107c2 0x95c04143e180de 0x9e4462830507c2 0x62a041c19b1102))) (q (q (w 0x2ce4122880b10ba 0xdca0c5c9190fba 0x12aa122c71517a6 0x49c19f8339019a) (w 0xf640308be106ca 0x3ec073815b0fb2 0xbdc752822503d6 0x20b44ff87e91c3a)) (q (w 0x20a44138c950316 0xce41e489ae819b 0x404396878f000e 0x99c15e8295025e) (w 0xd92003ca8f0d26 0xf640308be11396 0x20c11187ac84cf 0x2cac13387d9048a)))) (q (q (q (w 0x3340038a8f1b36 0x27fc3f48b391016 0x62c416887b1c3a 0x1e64a88271052) (w 0x1ac411280fb1129 0x1c10285b3118a 0x2ce440580cd1d4a 0x32540c5882d13fe)) (q (w 0x3bca003c8271052 0x97c1ec82970832 0x3ec0ad828b0fb2 0x66c0f5822501ce) (w 0xbdc16888290d9e 0x384c15c8bba819b 0x3320adc4a501ae 0x56c3f4866b036a))) (q (q (w 0x376c4128b391016 0x20a4003818b105a 0x1f62066cc95104e 0x155468b40838106) (w 0xc446ca83350b52 0x1845f0826706ca 0x8140e1808307b2 0x3a940d98225118a)) (q (w 0x56c3f480cd151e 0x6d43358b391016 0x62c4168ddb104a 0x209c414800705a2) (w 0x32540148683098a 0x69a003c81f006a 0x6b412c85c31b9e 0x17d41bd8afc806b))))) (q (q (q (q (w 0x61c304837507be 0x19e427886f70336 0x33676b8da88107 0x189a0adc22f1a79) (w 0x1bdc56c80b71dae 0x2de40f8683098a 0x1fa431482590105 0x15ea0c5c6f71abe)) (q (w 0x27fc25282d1006a 0x18a412c80830fd2 0x209c05b882d0316 0x1c37b881f098a) (w 0x1082003c6830052 0x9844e14029803a 0x28d201ac99b10fe 0x282453c405d80ba))) (q (q (w 0xdfc3384083803a 0xf5420888ad06ca 0x391409240b78676 0x6ce384823a8317) (w 0x25920f5c5cd12bd 0x122427383a91566 0x92c5be4225890e 0x16a466580e70c22)) (q (w 0x121c28889651d12 0x63433386070d06 0xc4432a894c8477 0x91633585510a9e) (w 0xc441b442678b52 0xb4413342799352 0x60416d8c0e84cf 0x2aea15cc89111c6)))) (q (q (q (w 0x89428c43058322 0x8963418ab90a2e 0xedc110838b07d9 0xb02110c06f0152) (w 0x3ec18042c18022 0xf5418785051c92 0x3434414882301ee 0xb04518853708c6)) (q (w 0x202c471826110fe 0x156434180dd08d2 0x25c207bc0070cee 0x3dc160c8290b26) (w 0x250c32b844c81ef 0x14d43318beb0606 0x75c2cc87b91e72 0x2d6463884528603))) (q (q (w 0x1b3c34184690e42 0x3dc0eb828d0cee 0x290a07bc2c1000e 0x24ec518801f1982) (w 0x156429b811101ba 0x17da088c80b04c2 0x289c17b8ed705c2 0x105c41686f11232)) (q (w 0x20a40888955104a 0x3dc003867709e2 0x44607b8683098a 0x1c088807b01ed) (w 0x1ee34180f7098a 0x3de0eb88871731 0x25840d885c31795 0xbdc3908acf0c7a)))))) (q (q (q (q (q (w 0x7044ec82610526 0x1b3c29a8d6d096e 0x1c03d85ef0cee 0x20b457d83508223) (w 0x164413e86070d9e 0x1ec4118111104a 0xb242dc4111800e 0xc6c1898107193e)) (q (w 0x984651841b18fa 0x12c419a89d90736 0x16444128e411ada 0x125c41083f90c0e) (w 0x208c4b889f1105a 0x41e03d80070222 0x193411b88bd1c85 0x226c37b84f1180a))) (q (q (w 0x167408384c50223 0x1ee003868300f6 0x41e04183d51d85 0xe213ec319082d) (w 0x119421085ab003a 0x211c130849701ba 0xb8612188248073 0x14d40da866b1319)) (q (w 0x171451183748607 0xeaa1a8cad90dde 0x48c67f436980f6 0x34d41128bab0476) (w 0x2b6c3f487d900be 0xc3c58783d514f2 0x1b3c414882512aa 0x16642bf8225886e)))) (q (q (q (w 0x20b441186670d36 0x28042fe82028477 0xb2c1ba84fb081a 0x14d40da8beb117a) (w 0x892165c6670cee 0x208c68686670d36 0x1ec1b4823b0596 0xdd2112c82d000e)) (q (w 0x95c054423b926e 0xc0a165c19900de 0x90c41283038b32 0x1ec0038829092e) (w 0x2d2a112c823044a 0xd4441643738cee 0x343a1a8c6770bde 0xdee33b84b70c9a))) (q (q (w 0x25542c8897b02e5 0xd4424b8303104a 0x208c003822500f6 0x5cc539882082e7) (w 0xd460b982c0844b 0x125c4b883030575 0x5cc03d8007044a 0x374c2698298844b)) (q (w 0x8944208b391022 0x1c0b983510b3a 0x289c066417380f6 0x13c433b86f10cce) (w 0x1ec0b9882d019b 0xe743aa4225800e 0x6c0d4873d1a6a 0xbdc07d857086a3))))) (q (q (q (q (w 0x195c0e08293052e 0xa2c0f9825f0ca2 0x85410e8331004a 0x154c65c83910baa) (w 0x16640da866b0a9e 0xd4210ec0070a6a 0x37241cc8a1f0a8e 0x20944aa887b0b1e)) (q (w 0x874686850b1452 0x13c4066822506d2 0x12a40b9807b000e 0x444254407b82e6) (w 0x5cc003807b0b3a 0x1ee12b816a800f 0x93a003c007103d 0x2d6c604860b0452))) (q (q (w 0x1d945c583250b56 0x1e4c3c887810f16 0xcf402c40cd87aa 0x1d2c49f87108223) (w 0x31fc6ae891a82d7 0x16742f780f682e7 0xdcc74885c881ef 0x19dc27c89d514ae)) (q (w 0x1bdc44d859d0bde 0x8961c88c4e843b 0xd461418c550841 0x2b1a1b4cd9b100d) (w 0x6cc40543738832 0x198c2e58a6e8717 0xe7650082028733 0xeae0768a450515)))) (q (q (q (w 0xf8600784691859 0x1aba1f4c26b0a11 0x2621fcce3b1a9a 0x8443574411861a) (w 0x1d3c1ba42118d66 0x105e2f786f71136 0x196220dc6831dc9 0x139c5e2852f050e)) (q (w 0x182c2d4838312ca 0xf5464a86830bb2 0x281a143c46d090e 0x113619a835b12ee) (w 0x23943b1823f049d 0x2a3c42e820508fe 0x2b3c17b830d118a 0x134c2c28061050e))) (q (q (w 0x10dc367891b12ba 0x199434d84070cf2 0x1c24405841b000e 0x20a41ea88270d06) (w 0x1baa11fcc951046 0x1f6407884cd0822 0x6340ca817b0e42 0x20a441183d5047e)) (q (w 0x1a0c384869b0836 0x273211fc0070d9e 0x2241da88c504ae 0xa1e61d86e50dc2) (w 0x1fa446383111681 0x36a44168c7f093e 0x11b4243841b0cda 0x1b3c48d895d09a6))))))) (q (q (q (q (q (q (w 0x8fc0038679086e 0xc3664a88231052 0x328449a88eb0311 0x20a41ea88270dce) (w 0x228c03943b59046 0x13ac50380fb192e 0xed417b88c504ae 0x6540bd87210fb2)) (q (w 0x208c405830d031a 0x1ce00386cf047e 0x8fe580831112b5 0x256c10b80f51629) (w 0x38c19a83bb0332 0x2d64185847d138e 0x161424380610fb2 0x101c33c868312ba))) (q (q (w 0x208c41483d5051a 0x38e64a8007104e 0x6543ec830b0dd5 0x199459c80e3031a) (w 0x208c41483d50d36 0x1a0c1c5800700e6 0x1b3c3908073051a 0x2b644e08de280e7)) (q (w 0x572071c67916ee 0x1c4031806511f6 0x57612e8c530996 0xdd4007807116f9) (w 0x168c0f9430d8a02 0x664186438b836a 0x279c7798974876b 0xbdc567863d0d1a)))) (q (q (q (w 0x1b3c40588a312e6 0x33944168b7301f6 0x24f433c82e70776 0x1c039845b080e) (w 0x1cc0038df11052 0x1f7c0ce80b88823 0x3aa4087800f065a 0x25ac1888be1105a)) (q (w 0x101c22d842f090e 0x24244148c950cda 0xec41dd8ce50822 0x1e8c173836f19de) (w 0x1cc5b9845b127a 0x1ce00384070cf2 0x8fa173c1b71a11 0x8fe33683351212))) (q (q (w 0x41a1ddc1951829 0x1046547891f17a2 0x16ac41285990b9d 0x19342ec85fb0c16) (w 0x104417b8b0d1202 0x1c1ea882d0bfa 0x7042be44538ab2 0x3ec451897305ee)) (q (w 0x19e42fd834708b2 0x39ea232c007080e 0x9c4007446f9a9a 0x46422c8e4b0696) (w 0xc2c238c1d70cf2 0xca410044a9880e 0x101c0a080ef1602 0x321a100c9c50cca))))) (q (q (q (q (w 0x139c39383a914a6 0x3ec22c833506be 0x1614092848d00b6 0x35455d895d1236) (w 0x4410087e902f6 0x1b3c41283d50952 0x10dc14684070cf2 0x1c039841b0602)) (q (w 0xc0623f83628403 0x1a0c0d982011045 0x14620d9c8290836 0xd1c23e4201895a) (w 0x1c03984070366 0x1c20d8df10836 0x1b7c138856c8367 0x11c449c8575001e))) (q (q (w 0x32cc33485350232 0x75c0d9857f1a1a 0x1cc20386790836 0x6b41014119800e) (w 0x31607580c51346 0x92c1f680a30fb1 0xca401580251126 0x3c07d86111242)) (q (w 0x259406284590b52 0x17f461a885d047e 0x2714414882307aa 0x1cc20386790d06) (w 0x28e00381190cda 0x231c007832906e9 0x31644087af11ea 0x3143f4817b13a5)))) (q (q (q (w 0x20a4411882d186a 0x1cc20386790146 0x27a051c0070232 0xfcc032806b04ae) (w 0x231408783c3001e 0x17ec1a4816f02fe 0x240433c834708b2 0x1cc20380a30bf6)) (q (w 0x281443a40a3800e 0x19b4203845b0f46 0x9b46ac800e818b 0x154c0ab86a117da) (w 0x32cc0da8535117a 0x314051857f1a1a 0x19e403981190cda 0x2e52039c007080e))) (q (q (w 0x28e3f487d9154a 0x116419a8049112e 0x19e41a4811506ea 0x1fa43d78073080e) (w 0x28c4d04049800e 0x122c02b806109ce 0x10dc28c85850a2e 0x19405140c598fe)) (q (w 0x1f6410b8375192e 0x325c46283c081d7 0x3ac0448ba5139a 0xf5c3ec8aa504ba) (w 0x29a08cc7e9078a 0x17d404483c319ae 0x1f64075825d07c6 0x464062818d032a)))))) (q (q (q (q (q (w 0xde43f487af0092 0x19e43678683105a 0x1cc0718823080e 0x1ebc3f4417f800e) (w 0x85e53f89728367 0x6543ec84c901d5 0x46400780c5031a 0x50444087af0092)) (q (w 0x101c33c86cf0d06 0x1c03980e3105a 0x5d42fa81568093 0x16a42c18825034e) (w 0x11ac3488dd50422 0xf1c226825d09ce 0x15bc56687d9078a 0x127c6858af117ee))) (q (q (w 0x20b402487e902f6 0x1b3c21b8823104e 0x1c03980e30c0e 0x2aac15340498836) (w 0x22f403b8374818b 0x2cbc0dc8655161a 0x22043d787b1001e 0x3c433c8407186a)) (q (w 0xf1c4c8899880ef 0x2bc45fb856f078a 0x20b43f4817b093e 0x6b403b8e91086e) (w 0x17bc33c89d50406 0x106c024859d06f6 0x126003807301c6 0x208a03bccbb0189)))) (q (q (q (w 0x3ae79480498092 0x11941bc81b3028d 0x226453080e314d2 0x17bc33c89d50406) (w 0x3ac024807306f6 0x80c44c8f45000e 0x12433c837b13aa 0x1c07580730bde)) (q (w 0x26940e9839c81c7 0xaec08ccd6d0a6a 0x12407580e30cda 0x1c03984070cf2) (w 0x7dc3df8dd68093 0x1cc07b817e81c7 0x3de79480eb8092 0x3dc0eb8d6d0575))) (q (q (w 0x2ce4024807301d6 0x5bc3e640498092 0x1bdc5b98a19137e 0x1c33c80730092) (w 0x1ce3348b928093 0x2b12075c4eb08f9 0x141402440f7877e 0x5fe5a7891a8093)) (q (w 0x20fa0d3c93710e5 0xcfc1a741ad8ee2 0x93c18c8aad00ba 0x235469f8ddf1a42) (w 0x1fcc3b380d10bb6 0xf541ca84991642 0xc247178ba281a3 0x2a2c3948751155a))))) (q (q (q (q (w 0x1afc6ef849d1902 0x20dc51587eb0c76 0x6b426e80d114f6 0x3461ea891b0a32) (w 0x6ce43781ad12b9 0x139c439839b0475 0x246c55c89eb0912 0x21bc41f83d512ba)) (q (w 0x321a0dcc049086e 0x106423f81e30356 0x2d443a2801700b6 0x2ae4598812b0c2a) (w 0x246c26e83d501ba 0x161402d86b68477 0x1a3c4f386450a1a 0x24dc09b883d090a))) (q (q (w 0x134c24383d5081a 0x8ec4ae891b08da 0x5b4127423f886e 0x1afc6ef8c810ece) (w 0x29ec41b8a2b0c76 0x13744ae83d50092 0xa9e21b823b1236 0x32c02d810712e5)) (q (w 0x45c09281291016 0x15641a3845101f6 0x134c11f8375054e 0x142c34184691236) (w 0x1dd464341078372 0x2d440f1874108fe 0x78e02d801709ba 0x145c1e3835d16d9)))) (q (q (q (w 0x5c02d81e3047f 0xe5400bc12b0c2a 0x6e408388391296 0x317c1ba4107886e) (w 0x344228867d068e 0x246c73184d308da 0x49407d804912ba 0x78c30a40d19a92)) (q (w 0x1fd41ca84470373 0x4ac0d980d11072 0x1a0c23481071a92 0x3462858049086e) (w 0x21c6778dfd1665 0x6644ee86630b96 0x2e043f1824b14ba 0x15c03084511c12))) (q (q (w 0x4ac07d84e710e6 0x20fc06e888513d6 0xddc1b78049086e 0x142c341846901a2) (w 0x11b424384d307aa 0x332083c91b12ba 0x8045ba816d0022 0xa9c11d84dd0ab2)) (q (w 0x2574269846d020e 0xddc21b83d51236 0x1a0c234814101a2 0x252c00b40cd8a16) (w 0x10dc066883910de 0x5e06883770092 0x6cc21b823b103d 0x2c42066c049002e)))))))) (q (q (q (q (q (q (q (w 0x20e43fa830f0932 0x4ac02f805b019a 0x5c21b8d49024a 0x238c7908890802f) (w 0x34630c80a6819b 0xf1c1ba89eb034d 0x139c4d941078736 0x285453a8489083e)) (q (w 0x9740cc8c53020e 0x37402484370fc6 0x18402f8057072a 0x10dc0dc410780b6) (w 0x8fc06e812b072a 0x17c02d810702db 0x207c06e83950256 0x66462980d0820f))) (q (q (w 0x5e083801681a3 0x5b40d68b3f1775 0x4ac02f805b072a 0x207c00b80491a92) (w 0x3441f18374802f 0x282a068c25d18a6 0x1941b2800f066a 0x41e068805700c6)) (q (w 0x5b617d81db0db5 0xa020d3cd550d99 0x1ca417e841903fe 0x122406e8b210ef6) (w 0x178423a81a7092a 0x69e0d384750416 0x143c0d381071051 0x1240c6882f0a22)))) (q (q (q (w 0x1a0462e81950fb2 0x2442083cb591016 0x26241838979041a 0x20bc06e81071a86) (w 0x1a0c23480170092 0xc6401a41078a16 0x392409083670636 0x98406e8511092e)) (q (w 0xe2201ac99b10fe 0x69e59b842112f2 0x266c709820d006a 0x50400b810710fe) (w 0x176c208403581ba 0x6b671782f9020f 0x82a083c6d3020d 0x6b4083860f1562))) (q (q (w 0xd601a881e820f 0x5e01a817b002d 0x198c2df8beb1665 0x75c58f8828806b) (w 0x15fc15d8f290b26 0x20b40f6859a8367 0x164c19581b31052 0x15fc15d8f2916b2)) (q (w 0xd20d9c0171016 0x31ec0d340359216 0x84c52f8e130b36 0x8340d080dd0802) (w 0x6e643f82611276 0x18bc0e5852b0ed9 0x108420f850f092e 0x83406e801d1392))))) (q (q (q (q (w 0x78e43f82611276 0x78c2c8858b1461 0x5c02481410372 0x68472e41b98366) (w 0x108447182a10622 0x14d424c80e11abe 0x15fc64a8d0d0872 0xd442df8e2a83c7)) (q (w 0x38dc24c80e11abe 0x73a070c57f10b2 0x279401441cf861e 0x73c29b859b1462) (w 0x15646a4893b0342 0x9840dc81e301c2 0x5e40f80170366 0x321a014c32f0ed9))) (q (q (w 0x140c79640e18342 0x45c1f18089122a 0x3c8c14141178332 0x13741e541b38502) (w 0x73e572810a8373 0x15c0f1c19901a1 0x22146718a7e8427 0xdd211fc0dd04c2)) (q (w 0x188c32685f90e9a 0x45c1da424b8c56 0x23a208bc79b04ba 0x16fc0ba42a780c6) (w 0x255c07a8b7e82eb 0x11745a98bf301eb 0x373c2a8432b880e 0xd2612c85c30362)))) (q (q (q (w 0x1b721a7c5031785 0xd7629a85950b7e 0xcae339800b0655 0x2c221bdc08d1c85) (w 0x13c4291888f0d82 0x7aa1c4c6f50482 0x15400741eb85e2 0x277405380690762)) (q (w 0x6240998b9d14e2 0x21c12881990306 0x3c0db81f280ab 0x1540878115173a) (w 0x882053c5a504a2 0x4cc5ce800f005a 0x66414d816116fa 0x1bc12b82f103fa))) (q (q (w 0x13f40758a3c805b 0x54a075c199081a 0x259c10188c5010e 0xe22087c199131e) (w 0xdea0a9c45f0016 0x13c40a985231706 0x1f9a0a9c45f0dea 0x56450c41618552)) (q (w 0xa6e52687fb0dfa 0x66c0c38e9d06e9 0xdd20c3c6fd09e6 0x1bf430181670aae) (w 0xbc65c8842e82cf 0x208c5ab83bb0145 0x31c0078673008a 0x2fcc32f832b1006)))))) (q (q (q (q (q (w 0x207c243840716a6 0xcac4f28832808b 0x230424380450282 0x208c24b882c808b) (w 0x11646080450147 0x9845ab8db511f1 0x3743f482a91016 0x1fc411881f0932)) (q (w 0x207a1bdc04508ba 0x11741bd83898146 0x16fc1254045808a 0x17fc364424b9772) (w 0x92c412828105a2 0xaa44058261126e 0x1fa443c85a704a6 0x207c413849901ba))) (q (q (w 0x196c00584871046 0x121c0228dcd00fe 0x121c0228dcd0712 0x325c5cf8bce808b) (w 0x1604411831107aa 0x209c1a7807f904a 0x3734339800b1052 0x121c2038bf31d56)) (q (w 0x1542125c04508ba 0x9441c3809f03da 0x1c459987d7010e 0x6340ca87d903d6) (w 0x16945ab85cb1236 0x34820f6c65b09a6 0x125424486a90372 0xdee2c483d50bb6)))) (q (q (q (w 0x1521cec58906c9 0x4e402ac189047a 0x8f6005845119de 0x2866778b3d0141) (w 0xbc2a786bd02c9 0x28422780790ca6 0x325c08a8069036e 0x6543ec8b9d047a)) (q (w 0xaa4026837b031a 0x14dc0f685a50d16 0x20a432d8673090e 0x1fa4367800b104e) (w 0x2e72017c8230932 0x2df404f8b3d017a 0x2ccc12880870fae 0x1f645ab802d00e2))) (q (q (w 0x134c48d818d032a 0x20a4411865b0ce6 0x8fc40540798016 0x125448d8b510552) (w 0x1a41db89dc8143 0x2ccc64b8251010e 0x134016823d173a 0x6340ca82a90fb2)) (q (w 0x15042d480790142 0xbc4aa88250a62 0x196c33984870b12 0x20a400588270d9e) (w 0x207c41184990fd2 0xe1c71c8550805f 0x7ac0388b330fae 0x246c0c681950fb2))))) (q (q (q (q (w 0x2d5c15485cb1016 0x1e62d2865b09a6 0x2860438cd1014d 0x2ccc09c85cb0c31) (w 0x7ac49b865b0142 0x29e1288e688143 0x1a403286891aea 0x6543ec80a1192e)) (q (w 0x1e4154837b031a 0x1b3c41384870a6e 0x20a400584990fd2 0xcfc71940799046) (w 0x2e741ce80ab0672 0x98404f8ce300ae 0x2ccc4058251010e 0x1f6401680710552))) (q (q (w 0x2d5c48d818d032a 0x37432d848709a6 0x15042d484990fd2 0x283441183d50a62) (w 0x286414800b104e 0x150465d81b917c5 0x3741308ce30a62 0x21c0cc8054817b)) (q (w 0x1a4032809e80ab 0x9440438055192e 0x196c01681991666 0xaa440580bd0d32) (w 0x12643f484870142 0x208c29885410b52 0x20a40058827141a 0xbc03c8955104a)))) (q (q (q (w 0xb6022824b103e 0xe24017c68f058d 0x121c4168829104e 0xb6022802d0016) (w 0x121c41787210ad1 0xe243908dcc808b 0xcfc6de4055890e 0x11402a40798672)) (q (w 0x7c192402d805a 0x11fc53f8128808b 0x21e33e8c3480ab 0xc9402280d90505) (w 0xb6016882a813f 0x28627484ef1405 0x60c05eccef08b1 0x103425a81370c8a))) (q (q (w 0x2f605e818882cb 0x3cda0dcc31b1c21 0x169427985230d82 0x22c45718e7300ea) (w 0x1fa440f84a5105a 0x19cc005850b0656 0x205203ac48708be 0x117c285882d1162)) (q (w 0x1d6016882b00ea 0xf2430586ad0501 0x202c1308c271176 0x176c28584370552) (w 0x54c417800b104e 0x207c06e84a1091e 0x20a450684871b9a 0x20ac03a84f30016))))))) (q (q (q (q (q (q (w 0xf946254075805a 0x167c37f808d06ea 0xb4415845f00ea 0x347411a402d890e) (w 0x257203ac2fb045a 0x3a2c013408d805a 0xb5416d8712804f 0x14641e68b5082a7)) (q (w 0x7ae65d87110a2a 0x7b63328937022d 0x1abc1fd83130f7d 0xd92116c41d0842) (w 0x1ce43a142358082 0x290c0928481032e 0xa22092c26101ba 0x384c09280fd1c02))) (q (q (w 0x2840b3412581ba 0x77a11ec45b097e 0x101c60c8c5d138a 0xe9c17689c483bf) (w 0x25042418202847f 0x6bc110424b814e 0x29c125894104ae 0xb546bb406980d2)) (q (w 0x234c5a782748443 0x6e4154880b0a26 0x14dc125c0dd07aa 0x283441480dd12fe) (w 0x208c22e800b103e 0x20ac016882f08be 0x351c3a0815284eb 0xa1c0bd42898902)))) (q (q (q (w 0x6340ca87210fb2 0x1a6c36786730016 0xe6c5dd42c78dda 0x32ec54b895316e2) (w 0x205a176c00b0dda 0x1bb440f82ed15d2 0xb1c046c08d058e 0x9d4415845d005a)) (q (w 0x325c46288a885db 0x2aca0dbc1b70362 0xc4c1fd85511b36 0x6dc210841d0622) (w 0x20940dbc2d505b6 0x28341218cd5119e 0x209c416872102f6 0x1b3c005895d031a))) (q (q (w 0x20ac22e8275103e 0x20a41ea82ed005a 0x2874415845d00da 0x77a121c82b086e) (w 0x25740bd829d022a 0x19cc32d802d103e 0x39fc40f41df9056 0x1fc21542758fd2)) (q (w 0x5ec13a84cd01de 0x142c339895d0322 0x77c40f84070cb6 0x90c175882b005a) (w 0x92c417407f9056 0x162403f899d0a6e 0x20a4016882b05d6 0x3be2d2895880ff))))) (q (q (q (q (w 0x20bc4168a871049 0x1fc38280ef1052 0x90c415867305d6 0x101c11f407f8a16) (w 0x1b404641df8d36 0x1bb416380ef03be 0x90c4158673005a 0x1cc007408d80fe)) (q (w 0x1c845b48c31009a 0x1b3c4ae867302f6 0x20b40db8cd4809b 0x25740c6817b0e42) (w 0x1624026881f01ba 0x1b3c01685a5104e 0x20ac005824300fe 0x242026c3d5011a))) (q (q (w 0x132c5af8cef0172 0x1f646e68ba916d2 0x6340ca817b0e42 0x101c285800b12ba) (w 0xb8440f40918d9e 0xb40268091105a 0x23403f82431056 0x22bc077404d9052)) (q (w 0xab4411407f8ce6 0x267440f408d80fe 0xb4046807f0123 0x1fe4158243009a) (w 0x130403989ed1b05 0x13cc60e8dcd192e 0xaa4382880b080e 0x20ba046c67301de)))) (q (q (q (w 0x2340dbc82512c6 0x36a046c829105a 0x13c437a813d02de 0x2c4118b73127a) (w 0x1fc046882b080e 0x20ac0168243009a 0x4941ec81b8811b 0x3744da88910512)) (q (w 0x20bc4058589103e 0x2c29b82a9104e 0x1fc016882d036e 0x20a4046882b009a) (w 0x1974763882280ff 0x23403f80910b4a 0x134121882b005a 0x3741688306809b))) (q (q (w 0x230422e881f1302 0x54c709892880ff 0x351c40f80dd19aa 0x306a046c68f1b82) (w 0x1cc5fe8c97069e 0xaac5ab409188ba 0x2340488b69069e 0x1fc41689130fd2)) (q (w 0x20bc77c800b104e 0x207a03fc5a11046 0x2304412845d1306 0x24603f882d011b) (w 0x6340ca80d10fb1 0x2cec39881eb0046 0x101c06380cb01b2 0x22440c581528047)))))) (q (q (q (q (q (w 0x2e45fe40d19a8e 0x37345b483b30112 0xc3205ccb57100a 0xdbc1b8815d01d2) (w 0x6543ec825d0172 0x197c01180d1031a 0x244c40f87e908ba 0x142c016882f130a)) (q (w 0x234415804d05d6 0xb403f8091104a 0x20ac77c882b009a 0x10dc50e88c08047) (w 0x1ba4533881e811b 0x209c41188250dfe 0x20b403f85a70016 0x1340168023011a))) (q (q (w 0x261c1a440239056 0x207c06e862912fe 0x1bcc2d38b551df2 0x134415802d0046) (w 0xb606082cc8047 0x333413280450601 0x129c3c9878113ae 0x22440c082fc808b)) (q (w 0x386443b8bd901b2 0x49a026c78f0eee 0x3864749407f887a 0x3782046c4df10ee) (w 0xdb40658a1108fe 0x143c3428d5d1112 0xdb2048c10507aa 0x22440848a110d0a)))) (q (q (q (w 0x98477b40b9820a 0x10d2060c2db020a 0x126c04840d18c7a 0x19345ae40db89aa) (w 0x320c2ba88870466 0xbd2074c1d70616 0x35f425c86a50436 0x247446841098ef2)) (q (w 0x4f60eb8f1c824b 0x5be0eb8f191619 0xfb20dbc3111dd5 0x6bc1db80330652) (w 0xce12b8b2d00d6 0x20ba010c3e30041 0x16241ab41df811e 0x214c42b88511022))) (q (q (w 0x2c011882103be 0x7ae41582a91056 0x8c410871f1015 0x8ce29888248437) (w 0x1b1a10dcf690435 0x86a11fc507138a 0x19bc542421b8322 0x162419d81428487)) (q (w 0x2a24185823e8287 0x1b3c0a181050fce 0x39bc376865b0cde 0x208400587f30fea) (w 0x7ac10d882b0046 0x354c42541439046 0x50c3dd8023108e 0x205c6a9881a83d7))))) (q (q (q (q (w 0x7ae7b4814303d6 0xf5451280db0a31 0x2c3f98589020a 0x8c3f6816102f6) (w 0x7ac3fb87f51056 0x208206dc8230286 0x385438f41438046 0xbcc58382c309a6)) (q (w 0x2fac178882f1932 0x191c324866f124e 0x3bc2a485a50c8a 0x2c4058827019e) (w 0x12fc32d80231162 0x50c539881f08c2 0x20ac06d850b105a 0x227c40540db9052))) (q (q (w 0x36e41582a901b6 0x5862ed894f1115 0x208a06dc0db0fd1 0x7ae410800b03be) (w 0x86e34d833b0485 0x283410d81051df1 0xbac0f588b7105a 0x8c41588210016)) (q (w 0x35d412881f283d7 0xe34042421b8b4a 0x1ea412880a70dce 0x1ebc17a8a5b118a) (w 0xe1c219423f8332 0xedc5be8375113a 0x8fc03782cb04ae 0x1ebc143864f0d46)))) (q (q (q (w 0xe34124423f8332 0x80c12880a7010a 0x2040cc88c51c3e 0x43a121c199156e) (w 0x46c216802b0066 0x22740cc8803001e 0xce04d8e1e8057 0x26e19981590e19)) (q (w 0xfc42a58b9d0435 0x333c29684cf1802 0x74432286491026 0x15245b780ef02b2) (w 0x3d5437d84c70136 0x36c52c889d08c2 0x26e0f5882b105a 0x9042b483991325))) (q (q (w 0x20341ab80cf0f8e 0x131c41c82a90b12 0x20b406d800b104e 0x2084539809b03d6) (w 0x224204dc0231056 0x135c26e84230442 0x351c1ea8589151a 0x9ca067cc270d1e)) (q (w 0x2d4403c8abd0f02 0xf542c48a8d09ae 0x582067c0cf184e 0xbd2077c5890676) (w 0x22743d481331e02 0x8fc3518063173a 0x90c015410f850e 0xae3d78803173a))))))))) (q (q (q (q (q (q (q (q (w 0xce101803312cd 0x8c08786890055 0x26c35480db0016 0xae415866f0cbe) (w 0x23144f089b70311 0x278c044824300f6 0x23d4015407b851a 0x7043ec8aa500f6)) (q (w 0xcec1ea82971da6 0x4140ef8a0d0f5e 0x2c011828d04c2 0x20ac06d82eb0282) (w 0xae7b6814309a6 0xbac0158daf1df1 0x20a4411882b0286 0x3bc3cf882e8057))) (q (q (w 0xac415809b05d6 0x3da4405814301b6 0x3a3c42b402b9052 0xac40f407b907e) (w 0x20ac65282ea8057 0xaa4015809b8286 0x1be4416402b9056 0x209c6db880a81b7)) (q (w 0xaa40a1800b1046 0x2dec47f40ef9056 0x19bc0a1802b02ee 0x202c417869b1056) (w 0x36c1548823105a 0x20ac015881f01de 0x10fc2af8c74821f 0x2ee4268411b89b6)))) (q (q (q (w 0x207c46184bf0c8a 0x169c06d810f105a 0x1f6206dc82b0056 0x1ebc44981270426) (w 0x1f62087c105105e 0x4ce02b806103c6 0xd4c2fa83e31495 0x574031890f06ea)) (q (w 0x6340ca87d903c6 0xac415800b0046 0x1ebc09981290f5e 0x43c0638105105e) (w 0xac0a187bb0fd2 0xaa440f88231016 0x149a011c0ef1056 0x1fa475284c109ee))) (q (q (w 0x230c33a880b113e 0x8c37f881f08c2 0x20ac01585a701b6 0x8e41582a90136) (w 0x188a015c011001d 0x96c2e1806f0c0a 0x8bc2b2409b83fa 0x135426c85d281b7)) (q (w 0x16640e98b6481df 0xdd44138c97068e 0x13346ba8937069e 0x13342198da3064e) (w 0x20b433484070fd2 0x119c06380d5104a 0x8c13082810d06 0x101c47887e8821f))))) (q (q (q (q (w 0x29e4091895c8287 0x121c0a1886d0542 0x101c4b5842f0622 0x21520a1c669018e) (w 0x19a40a1842f0fde 0x31c01180d5104a 0xa040878821080e 0x28cc48d410f84c2)) (q (w 0x21a458783d5020e 0xc440118c9510c6 0x41e20380c70866 0x50e01186830e0d) (w 0x219c6ce8599196d 0x1aa449581a10ff2 0x21a4653810682b3 0x58a083c2610502))) (q (q (w 0x109c1938c45189e 0x14d401685530a9e 0x19a4203867d0b32 0xb40838850805b) (w 0x684146866902b2 0x98414080c71256 0x227c34184670d52 0xbec607402d8046)) (q (w 0x6b420880b102bb 0x216c4308d0d109e 0x24ac00d802d02c3 0xb601182610502) (w 0x58e2cc85351939 0x41e3348407020e 0x29e4058805b1a9d 0x41c423884d0b26)))) (q (q (q (w 0x24ac0d087b50622 0x8c1308281018e 0x21442038162820f 0x1cc40ab81071082) (w 0x31c33487b502b2 0xb444f82610502 0x50c087892b0342 0x6c0a1810f02c2)) (q (w 0x8c130892b0502 0x21cc6fa8854805b 0xfdc4ba842f10da 0x34dc0208ca318ae) (w 0x359423382970456 0xb421b87fd020a 0x6c34185370cd2 0xa0406580c71256))) (q (q (w 0x213a083c02304c2 0x6c016886104de 0x41c13082811256 0x1c4411a8296805b) (w 0xbec3898a7f08fe 0x9840d683d50822 0x6c414882f021f 0x98414080cb1256)) (q (w 0x1f920a1c0231a1a 0x122c29d853f0f2a 0x245c6ce868f0936 0x50a0acc92b04c2) (w 0xb4083892b034a 0x6b40ae402d9046 0x20e41484110106 0x20a083c19114a1)))))) (q (q (q (q (q (w 0x984141820d1e66 0x106408740838046 0x43e06580d907aa 0x8c04188290b26) (w 0x50e15185d08107 0x20e4118083105d 0x1d240fc81cd19e9 0x3f43b4870f05c6)) (q (w 0x5761068e490eae 0x54c0b0cdeb042d 0x58e34782d50a56 0x338c106810702ba) (w 0x5de1308e130506 0x16440bb810f1051 0x34fa0c4c0230106 0x10441b981db044e))) (q (q (w 0x16440c4886f07aa 0x1c4a041c0230106 0x16b445d416182c2 0x2ac423b8e091d46) (w 0xb4c0b08a8302da 0x834011826102ba 0xa0c671820d02c6 0x164413085d11c26)) (q (w 0x20c411415d8046 0x58e578817e8107 0x1d613081db00e9 0x9ba016c0830059) (w 0xa04418883f0036 0x20e130887f1256 0xe418780750365 0x164c1ea8411021e)))) (q (q (q (w 0x9840a188471062 0x213201cc023002e 0x5c041803900f6 0x21f201cc02d0046) (w 0x107c1e784d307f6 0x4400e81b916ea 0x574420820d1462 0x164c096887f1276)) (q (w 0x20cc42b87ff10a2 0x11a4130803910a6 0xb60118683005a 0x6b42ed8ddf172d) (w 0x6c2c584ed07aa 0x98414080cb1256 0x29fc39540398046 0xaf426b88a3025e))) (q (q (w 0x6c34b81cb05f2 0xa0406580d51256 0xe4414407584c2 0x82c38d876c8073) (w 0xf540d685db0832 0x9842c584ed019e 0x354083407b8046 0x105403d88288107)) (q (w 0x5c16040398072 0xe641780230072 0x32c5cb820f0fa9 0x98449582810036) (w 0x1a540b4407b8046 0x29b43948ce30a62 0x93c1e483cf0c1a 0x2cac066871b0416))))) (q (q (q (q (w 0x13b438a875f0e26 0x176c71782610b16 0x2b4c04f40cd8046 0x37b42d586ad17c2) (w 0x1a3c61389f3032e 0x1ec0c580cd113e 0x1d6c39c87130f02 0x162c27685db1c5e)) (q (w 0x1c4c1f3802304c2 0x162c595826109da 0x27e01185db1c5e 0x27c066c2091e55) (w 0x176c2768e2f00f6 0x98401c885310ae 0xb6011802d0b16 0x49c1b2803b0215))) (q (q (w 0x9940ff847f09b6 0xe639283d50502 0x654067c24f1ca5 0x32c23f88fd14f2) (w 0x241443287910072 0xeb438a8e930ebe 0x184201cc7130eb6 0x1c9c29f8893049e)) (q (w 0x1e243b083d51716 0x1ff4416410f8e1e 0x353a097c023025b 0x32c13f801b021e) (w 0x346c20241698502 0x6ac39e85330c72 0x93c68d8ade82db 0x14fc29e86110c72)))) (q (q (q (w 0xd9401f8893062a 0x5b40b4805b14f2 0x9fc140801b0196 0xe434b82630d9a) (w 0x137436a416987aa 0x126c026417f8bc2 0x136c6d3812f1b72 0xe434b817f02d2)) (q (w 0xf4c1b6416987aa 0x9fc00d82c91a9e 0x395200dc2810196 0x6c02d8a790a7e) (w 0x1374318868f04fe 0x11d412386bf09ae 0xf5401181690bc6 0x48c553895c82d3))) (q (q (w 0xd14482836506da 0xb243b9878905fa 0x1f9a0bfc3d50e1e 0x6263f987f11ad2) (w 0x20b433284cd1465 0x8c0c48821002e 0x16bc2a1418981aa 0xd9401f81290312)) (q (w 0x279c097817f00b6 0xa14318863501b2 0x17847b38c8704fe 0x7dc0fa8ddf0bb2) (w 0x58a01fc3d502d2 0x58e3ad876d0322 0x6ac1a287870e79 0x2574100805f154e))))))) (q (q (q (q (q (q (w 0x29e20b4c3d50256 0x2e2a0bfc05f003e 0x1e1c3b18195019e 0x1cf43a2874102d2) (w 0x10540b681ab000a 0x178c1ea8821002e 0x8c141817f0bc2 0x93c3b3878c800b)) (q (w 0x16b43e98611068a 0xf5411d8c150402 0x2a6a067c5e10bc6 0x2ce0938a790166) (w 0x1e2c1278aaf1715 0x340c3c887930eca 0x6540598121016a 0x178c1ea810f019e))) (q (q (w 0x2ce141817f0bc2 0xee02d803b06c9 0xad448280b30009 0x1a5c15882d30566) (w 0xfc20c812f02c6 0x162f183d50076 0x241469c8e351715 0xb540a98e930f16)) (q (w 0x178c2f080050d1e 0x161ea803f0832 0xe0439e87871715 0x1d6201dca8b0356) (w 0x5fc01d83d30a7e 0x135c26e86310506 0x4bc0b18475048e 0xcbc35f83d50832)))) (q (q (q (w 0x91c749403b8046 0xec059c68f11b6 0xfc20c8005065e 0x1d8c127400587aa) (w 0xe0c030847f0c22 0xf544ae820111fa 0x93c29c86108077 0x1e4405787650c72)) (q (w 0x6540c48a79062a 0x3554482803b0246 0x4bc0b186970562 0x35406e83d50832) (w 0xfc002827b0196 0xee2f085e30bb2 0x11fc482875d0e51 0x1a3c16a81531d26))) (q (q (w 0x10642f185e10076 0x1406583d5007e 0x1e1c1c08b8a8077 0x1da43b784dd169e) (w 0x4bc0b182e308ea 0xcbc05983d50832 0x1406a803b0d7e 0x8c1ea803f0832)) (q (w 0x8c799802d1052 0x2d842698584800b 0x16002882e8077 0xfe19f805b06c9) (w 0x27f46e084d70035 0x235401c869704c6 0xf5401f85db1bbe 0x222a00dc0230b16))))) (q (q (q (q (w 0x6c19781631d26 0xf542ed88d51bbe 0x20bc41480230b16 0x16411802d000a) (w 0x6e06a8efb1b1d 0x4e5c580130f19 0x8c00380490a39 0x203a016c005105a)) (q (w 0x164c024884508a6 0x8c48d84d30d52 0x31fc2c980908073 0x8c4ae848b1236) (w 0x1401680391016 0x8c02488208073 0x41464f80f68123 0xf542c982610822))) (q (q (w 0x143c40580231596 0xb401c80910d9e 0x30405c4039800a 0x202c4a3848b0936) (w 0xb436780910072 0x44c44e4039800a 0x1fa4586816f01a2 0x119c003830b104e)) (q (w 0x1aa434180050092 0x246c269803906f2 0xb4011895d090e 0x17ec10c800e815f) (w 0x5ec3538113021a 0x134c384816f1202 0xc2c35480070d06 0x90c44e80d08167)))) (q (q (q (w 0x22ca05cc7af161a 0x12ec32a864303de 0x86400787cf16fa 0x2e4487850700e2) (w 0x1e6c3d787d9173a 0x2cc4a384870fd2 0x1c185882703ae 0x1a0c002804908ce)) (q (w 0x8c01683790d52 0x2bc0ca818d0072 0x11c41640399052 0x315a057c82100e3) (w 0x11ec05b81730242 0xf54647836509aa 0x2ce19d80230b16 0x20a205bc4d90139))) (q (q (w 0x12401688210166 0x160118039000a 0xb6001810b081d 0xf241e783ff1a01) (w 0x25b41b286bb088a 0x32c09189730456 0x164c2e881051aca 0x1441140398046)) (q (w 0x2ce39b8196800b 0x2f141ff89e71741 0x157435d8a2518ae 0x8c2c981051aca) (w 0xa9c00740b98676 0x304424980448183 0x3465b38004819f 0x374518815d10fd)))))) (q (q (q (q (q (w 0x3de285881f105e 0x28bc413410b9392 0x344002810b021b 0x7400d80148217) (w 0x8c2c9881f01ee 0x42c002810d000a 0x2a7c1ba401581a2 0x3b042a640d19a5a)) (q (w 0x19fc29a85991a76 0x5600a882081ef 0x272429586b702c1 0x42e34789e71976) (w 0x1ce400e805d032d 0x604709875b02c2 0x14ac058889f0b26 0x2b7202ec0230d1e))) (q (q (w 0x34dc3a3804100b2 0x32c08e8973052a 0x1a3c295805d01b2 0x8c44f82610b26) (w 0x2b4470488ba80b3 0x276c4be8e9311a2 0x30440c085b10926 0x17634780d5139e)) (q (w 0x224470982db02c1 0x4be5b38820821f 0x54002810b0219 0x17c518810c8217) (w 0x20fc06e827d0256 0x1400a812f0216 0x42c02c810c8217 0x20bc00a80050a16)))) (q (q (q (w 0x2ac3ed40159042 0x16c02f89690e4e 0x3545fc812b013e 0x2ae20a850b0282) (w 0x42e2ed80290c29 0x31c526809f12d1 0x105428580ab0216 0x25a40638a4c8157)) (q (w 0x7dc066807b0c2a 0x8c2c9850b0156 0x23ba03dc4150bb6 0x2a0c1e483cf13de) (w 0x12e2c988d50096 0x82c69e835b0acd 0x42c1698479018a 0x164c30a8c150bb6))) (q (q (w 0x334011812b00b6 0x1ec40f80dd0c2a 0x8c2c9850b0096 0x161c142407b8bb6) (w 0x1492055c0231a52 0x217c3f084c10142 0x31c06a8a4d0fee 0x3341e283d90156)) (q (w 0x8c2c98ddf040e 0x2082050c45b0bb6 0x1ee00a800500f6 0x35bc405868101e9) (w 0x116c20389691826 0xa12085c50b082a 0x82a086c6cd181e 0x54419789110792))))) (q (q (q (q (w 0x6c18d8319021a 0x1c6c04f810b103e 0x176c2ac85930282 0x6e011850b0096) (w 0x18c41318e930dad 0x176c04f80290502 0x8c285804b0036 0x207c52689688037)) (q (w 0x31c06e850b013e 0x1b4055401b8036 0x164c00d80cd0142 0x1441085db0046) (w 0x2aa00dc07b002a 0x6c4174029819a 0x23541ad83a08037 0x604095809f1d26))) (q (q (w 0x1a3c4f3888b0b26 0x1e141b2407b8046 0x309c45d8079029a 0x27cc2d5868f1bda) (w 0x37401185930bb6 0x1c9c09440a18196 0x23541d0833f06b6 0x28415282d51d26)) (q (w 0x1ec06c80cb013e 0x279c613888b0b26 0x6aa03dc0230d1e 0x1cfc391802d805a) (w 0x65c14187350e66 0xe841ec8635067e 0x3a4c02e88d51bfe 0x1a3c4f3888b013e)))) (q (q (q (w 0x1ec2ed89f30b56 0x2ae01181810b26 0xe841ec833f0165 0xa9416a8e9311aa) (w 0x17406c80cb0142 0x279c03d809f0156 0x164c4458c270d1e 0x6c285882f0046)) (q (w 0xa200ac015000a 0x293440f401b8bb6 0x24400a40299042 0x20469280d0802b) (w 0x8c096801480bb 0x26c4371887280f7 0x11c4394091886e 0x34f204fc4371b0e))) (q (q (w 0x18b41408a83065e 0x6c51d88d70c6a 0x24404f85db182e 0x164c002850b00f6) (w 0x1fa00dc023002a 0x1e4c026804508fe 0xa042d882651a9a 0x6448b8d9d1582)) (q (w 0x11601183af0b26 0x91c3ae8d7707f1 0x164c1ec806113f2 0x172026c68f0046) (w 0x2e7426187a90226 0x1f6438084c10f36 0x1344058aa50fd2 0x23402282d105ba)))))))) (q (q (q (q (w 0x142c34183af1cc2 0x60435485930032 0x207c2e8882f0046 0x11601185930032) (w 0x222c73083a11d25 0x164c19d882f0302 0x142c02280b90046 0x6e00a80050036)) (q (w 0x27dc508811f1691 0xcec2ed8edd11ae 0x64002809f00f6 0x3640118593002a) (w 0x16402740458036 0x1e4c5248362809b 0x40c35b40598116 0x1a3c4f3817d011a))) (q (q (w 0x643ae805880bb 0x3ae203dc0230b26 0x1adc3c987130b62 0x279c2c9805b08fe) (w 0x1ea03fc0230d1e 0x17403f875d0892 0x1a3c2c98019009a 0x35406c8023075e)) (q (w 0xe4027404d8196 0x142c026882e8073 0x5400d8045000a 0x32c43c2807a809b) (w 0x1a3c1d78edd1b96 0x8c19d85930032 0xd3436880c0809f 0x1c045ce84c305ce)))) (q (q (q (w 0x1a0c43084c10f36 0x10dc6c385590d52 0x1f8c28580b9103a 0x164c19d89f9009e) (w 0x308c6a6405d8046 0x16ac51f8b871cda 0xcec2c980190a62 0x187446c407b8046)) (q (w 0x1fe403d805c80ff 0x32c022804d009e 0x142c00d80d901aa 0x1a00dc015000a) (w 0x5400d802300e2 0x209c5a68824808b 0x68450d86b10b52 0x27b414082850c62))) (q (w 0x19a418880f6809b 0x1f6441283d917c2 0x1760118593009f 0x182c19b824d0bd9) (w 0x1f641ec89f91482 0x202c02e85ab1812 0x17440c08593104e 0x5d8046))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,16107962421),(3,17114497145),(4,123703179010133),(5,2040039),(9,257522358952959581756722421778),(10,131948979339317),(11,968390476238168117),(12,66527433515093),(13,139654083780661),(14,37936842579973),(16,596749668373782659737821872273),(17,983093),(19,544755279439127159662217240720),(20,1139534410715676756),(21,9798991877),(22,5923151929154449008795368588353542),(23,616560638417257469747487711335),(24,1153060607123234868),(25,2810196102314308289382304827818814396829933621),(26,626470506219354899281272488093),(28,38085332741441421750755381),(29,4990005140187646527237740166258696),(31,57181517512711),(34,131949717758005),(35,139102516093015),(36,17114521721),(37,314474251143515672555689787439),(38,64381055841642083607027732),(39,69823325219958139338424420),(40,76170886749221838834835561),(41,1148550411634647175),(42,1787959290783481860),(44,17281992409019775822141281111954751492),(46,4320509810394895502662020687634452),(52,5132043908648479163459942084575365),(54,14227513365),(56,117106310848599),(57,8449581681490282053765),(58,4685909876875389755445),(59,222654795874333),(60,3800434644936837996565),(61,2535581006038903828708520731312149),(62,67102983767830900373586054),(63,257521754526961272586997137412),(65,572010482681421853),(66,539804727765020336780639010951),(67,1040453574143393927),(69,30226466282644251840389124),(70,38388006868658302424105004),(71,1080990362929733719),(74,26939511439377),(75,38388006963242143553609783),(76,77077138351537698848776244),(77,42540448193913860576834142863864602769),(78,2555860942180439221039074365521938),(81,138553498247253),(82,120960977658043),(83,788217905451991176),(86,25389988096791959916683270),(87,117662039375993),(88,572025875844210733),(91,171520924371698961261224644000341232566290),(92,37783101291041364084449333),(93,1085494519158989007),(94,609136020754357694536313208982),(95,9408924972660919164967),(98,1823988087802535942),(103,309516445582382209079584399389),(109,4095645615356193062959),(111,468429890140741637),(112,11073396755),(113,309518863434048459936100737077),(114,153823748502490710006208730177713314250756),(115,86321663098932),(116,631423777865852867690968563895),(117,69521315270119999340257425),(118,86321663090740),(119,311994743623349234970693132364),(120,117108525670452),(121,117107988668468),(122,4990042280206309517711640492015669),(124,1071984270166769830),(131,572010482681225236),(132,623988883263453529445235851317),(135,309515839569815281438694735876),(136,508963938336120839),(139,604187584995646162726068396177),(140,631423777976546842382217920564),(141,4685936918815998140438),(146,2576175538527269997298527565873198),(150,558512881093238837),(151,123709353148502),(153,132505782165513),(156,76774980719648480066453646),(158,8892375605647429173398),(159,127008694264021),(161,4685932415216370769973),(162,9335137992517187502225),(163,1040451374985887849),(164,8818588598565124472968),(165,4686035960620042592264),(166,69827377635407),(167,4169419075903608242180),(169,1783494176009527342),(170,53332421566486),(171,1031444175731146949),(172,172884213692891570737242137437492157521938),(173,4095438422831675006982),(176,252557299467982552382476173316),(178,569520428339969024598348112022),(179,76473450434700800018809047),(181,14647174209519822618628),(182,1360484308933389308520851645801663812128096260),(184,38387527302855832113430532),(186,9335137999664482746544),(187,314467601313565948460312993812),(188,5172586446448372684998147017162884),(189,10469777441),(190,69825095983126),(192,68723436593172),(195,76473450434699700372955293),(197,1787959292192882708),(211,27808430036343973631655942),(218,15369281588),(219,1112516666678607941),(220,57180309553157),(221,53882311630898),(222,70126147164364874680680500),(223,2109620689871750406034878000857092),(225,18740600954530314533961735),(226,31132976062808249782820885),(228,8214690364031415881901383115702304),(229,69825297080375),(231,688326097714452092432729432082),(234,76170886965403966797455465),(238,72846304058972241673969799),(240,21104030014089462360109902238228889646),(241,1085487367500996744),(244,68726724984883),(246,76473450389659853459267729),(253,220455974060076),(259,4686017992406457950253),(261,34156213156227835891138576),(264,68727664771117),(270,140203907670241),(271,138554371768461),(274,1135039063399112893),(278,2535603291679657148182740796276756),(281,15301664867),(283,633902378396466153429483135184),(284,76774980719650129333895310),(286,9335137994716412043477),(290,584377824689692690899568074804),(291,4686022496006152257583),(298,72845455396146612939227281),(307,574473395282612384192801513524),(309,12550823988),(310,12013690932),(315,76472859846120726573711412),(316,70126146885093315647807548),(325,9002857882567748780084),(332,77077913376038259933241399),(333,9335137992516717682845),(335,125358352932996),(338,68725852823612),(347,37782916774036839080493084),(348,37782621459499023270576132),(349,15301812329),(351,2515296120857478851923625365831748),(354,77380587593330983593279700),(356,224851335888900),(357,936843840786145416),(358,628949711360505988119847649435),(359,563017030140862524),(363,4686036011203685031965),(370,9002853371271070253108),(372,8892371100950639321294),(375,139100905775156),(383,563009883583717429),(384,1787986231368908818),(385,8523427155094132138036),(386,62128917159965),(388,495453140528439334),(391,53332018651165),(395,4649047937567345532983),(399,68726255427661),(400,382851053470777349),(401,55531511914501),(416,572025879065714767),(417,56630687752199),(420,8892375604549863833773),(423,1031446924644491461),(424,584377824689260301902013677588),(430,76473561187227784719278133),(436,168798831447851584468871348616779457216556),(438,224306412503116),(444,68725986730013),(446,2576175541549400078894363406999606),(447,68727664648261),(452,138553499222109),(453,8892362064610836152372),(455,224855832584224),(457,544994935318478933),(458,53332018831392),(459,4686036001857030864941),(463,4169459613798350053421),(464,468430990793498671),(466,72846082459334432886194312),(469,604181237028121879175312220212),(470,224854020571180),(477,6509723665),(478,626470506219318860588716105780),(493,14610393316863263375389),(494,33853465129440271045066768),(496,5030646715912979893412611723772036),(500,74357940935341591244529716),(503,213856219611140),(506,1026939476591665204),(512,1144040757646008425),(519,3556950021),(521,38388006873148707509223452),(523,9408924972111030395086),(525,12214804533),(530,8302021240249244057760),(536,8523427210078036091093),(541,311998673296395312063893397558),(545,279805884713369603321218326583),(549,314474553374970580061811040311),(552,999917878962077846),(554,216057591799814),(555,5192928279894509769247105644683286),(561,55531981676597),(567,170157136022043512554270080264434698534940),(569,29017651143494064922656795),(573,218259971039241),(575,26642366473),(599,4685941425715099918383),(600,9408924972111030304974),(603,1108018014988288175),(610,136354543091924),(630,4685941425712012869679),(653,140203236122769),(656,139102583201876),(661,572024226576769071),(669,37782953708079925550268453),(674,468429890140667909),(675,468429891147636781),(680,1062977070777794724),(686,463925193283657781),(693,8560329651539981877303),(695,68725987065885),(699,33854018585804027250196524),(700,77077581330138584218648710),(715,1013428127953821748),(717,1139543212379906212),(720,1121528813736173783),(733,901257829432703996034072281156),(744,459414994439020564),(747,8892344039765556953224),(768,59380540940373),(778,387342556859727892),(779,27203967239144240907878406),(781,68177841807444),(783,2576175538828874190838386907365422),(784,66497856775238581174181940),(787,633901773564526828017043546165),(816,16712114228),(819,16980549684),(821,16443547700),(822,16443416628),(835,468429892758446116),(846,76473634929166983102111922),(853,4612172464368527114300),(861,47834259308599),(865,414377900197191709),(881,572023680042459191),(901,8560329651541592694839),(903,216055242866692),(904,218254266122244),(905,217707194990636),(906,213858904293420),(907,222652312633348),(908,3318039),(909,3557007377),(910,130300517498972),(915,3173083187703512612868),(916,3320765255823988736044),(919,33539064520726),(920,9002997515050206601364),(924,3318049),(925,3350817),(928,3252517),(931,14905541237433698803765),(937,216057927548972),(938,213861052039244),(939,213858702778372),(941,222105241501740),(949,8560329651540653170743),(950,4575067281746162974748),(958,9445872513898733871156),(961,3318085),(968,222657145061452),(969,217709342736460),(970,14647120165776485146642),(971,14757823148216879308818),(972,218259904036963),(973,117110270566547),(974,9335137995816192155860),(976,3318111),(978,118478567708927282362368006),(979,4575301488171192819740),(980,8117526762517462917254),(983,140202431127709),(984,103915527053364),(987,53329870954518),(990,33853944789819433645621292),(991,33853944789827131569438764),(1000,463918594536169494),(1024,125351036895284),(1028,29017724939481407440912404),(1036,77380587593332633128894628),(1070,139100905914420),(1083,69827377741886),(1086,314470925601283958557255327788),(1087,46733271162933),(1088,118208037281844),(1089,3837386676579804168214),(1092,47832447057940),(1093,572025879736934462),(1094,544991085953605639),(1096,32989040254996),(1097,6509740049),(1100,1085494519158972589),(1103,68723168157725),(1104,572013784035155975),(1105,34088551882774),(1107,1946337297),(1109,224855832305670),(1114,495453140528439366),(1116,9335137996365948010660),(1117,3542202753600629358668),(1119,4686035998008270356532),(1124,4464621033075656753200),(1125,69827377619015),(1128,69827377872990),(1130,4685981958661636489263),(1132,97926828761958441661038596),(1133,69827377872958),(1134,564567156693471044645457993780),(1135,127008022601863),(1137,30240126828564),(1139,1085497267937902644),(1142,77380587498732847335899188),(1143,572019281996005438),(1145,1139542110049198132),(1146,121510330744989),(1147,1153060607593439420),(1153,633901771608649527651604340804),(1154,69825498669118),(1155,69521425955105634350530710),(1157,139103053660317),(1158,887255859863134228),(1159,17114587340),(1161,572025878662783005),(1163,69827377725500),(1165,62128917299232),(1169,2535568621801959056138523656634372),(1170,255033179546553311831286497284),(1173,32989040255012),(1174,563007134804353069),(1175,103912238432364),(1176,70126220757660545743331415),(1177,55531511914578),(1179,139102919516317),(1180,8560329705974398378119),(1185,631423173033954123608812273836),(1186,69827377856604),(1187,62128917299292),(1191,33249297426088228964261943),(1192,74357719601440902301278263),(1194,15301517381),(1201,572025879736918108),(1202,626472622282310627746025013436),(1206,26296756252992722941689874),(1209,30240126844950),(1212,55531511914516),(1214,38388006967750691788636218),(1221,62128917282833),(1226,626471412470813048267707555908),(1227,70126147164345635039248436),(1229,46732935602212),(1231,1044961022799544372),(1233,959370085729984564),(1234,1085494519158644788),(1235,68725651431484),(1237,2039860),(1244,122408425271983060701405254),(1245,1121530463808921815),(1246,8892371075659052908680),(1252,30240126795781),(1256,563000534983155732),(1259,68723033915421),(1260,15503515702),(1261,38388006891177951707627582),(1263,572025879132758024),(1270,85770296074293),(1272,16980295892),(1273,4686036006805437251688),(1275,4058752127208035762198),(1276,62129386864657),(1277,4686022491058282971183),(1278,572024230469492830),(1287,125350030491668),(1288,224853684822022),(1289,38387490413869084560539692),(1291,314474552969038610054706028588),(1293,563017031214735420),(1296,1085493419445878836),(1298,56631157776406),(1302,56630687973398),(1304,3763586197732421181444),(1307,1967626491485306554722645574828038),(1308,8892371100950437871782),(1311,508963389520404559),(1312,544997684566949905),(1320,4685909874124798533652),(1331,563006585048834101),(1332,1135032458745421929),(1337,8322211925),(1338,3136320334185749331972),(1339,55531511914525),(1342,40545916528959929167993123976415666246),(1343,218256749289476),(1344,33854018585813373099032620),(1351,4161200147),(1352,53332421550148),(1353,572010485097168925),(1354,572010485097603104),(1360,14499703846868267417644),(1361,51133398310982),(1362,10804756496),(1363,57180846399558),(1366,572019281996062790),(1370,4612235524109293625421),(1375,105784551419031454325784596),(1376,572025879736918076),(1377,2250764014361342476316),(1381,68725651234869),(1382,68725651234845),(1385,36574175471426185489719316),(1386,37480832969667857997201452),(1387,32946770778245046251143196),(1389,139100904914972),(1392,468421095188766725),(1395,468430992672809039),(1398,544994935452770372),(1399,6567824606745649446964),(1400,53331481591837),(1402,118761685901447),(1404,468430992672677956),(1408,9003002018100078477460),(1409,2576175536109455283082613892792364),(1410,572024229395554336),(1413,108312969494662),(1415,57181114761233),(1417,8892371075658247446664),(1420,8560320671284534231176),(1421,8892375604547246407816),(1422,572024229395554366),(1425,8892262985418631422092),(1426,8191210153272293859463),(1427,110621398517234025747955790),(1428,110621398472192531379150926),(1429,495453140528062471),(1431,7859159749997756579892),(1434,8892375604549931081892),(1436,1499188),(1441,9445881440825787473975),(1442,108308875231240),(1443,73752518749803148616515732),(1446,1062976521022120100),(1447,1824027674583752780),(1451,14967038156),(1452,14429642806),(1453,4612194982366664065072),(1457,609133602643964089856338354214),(1458,70126220933327874010955926),(1459,123709488275558),(1461,68726725288027),(1468,8449581680390233628820),(1472,468427692862636064),(1474,68725181661213),(1475,563007134804754509),(1476,130307430326404),(1478,57180980633668),(1479,3837386691975785865248),(1483,255033179546539802133392408580),(1485,7674638254519052542088),(1486,9799082121),(1498,76473782561672966145056988),(1506,62129319985231),(1509,9003096605238333579428),(1515,224855966539780),(1518,222656809050118),(1520,62129386848273),(1522,55531042127892),(1523,38385719337267581029810204),(1524,52232909922324),(1525,1139538264443338925),(1526,75566940564456010818404530),(1530,8449622213886928781460),(1531,68725986951197),(1537,8301967182757513920662),(1538,9445881521099398504670),(1540,563012082606710829),(1552,436896996301971476),(1555,572025879736934494),(1563,563017030409297997),(1576,4686022491057880162372),(1577,72845344589573134576918664),(1579,67625804152854),(1584,68726255427613),(1590,9335178535360133562461),(1599,68725986926624),(1602,38386715538020300621275180),(1603,3557064723),(1605,127008962560183),(1606,4612235519711314026566),(1608,3320796782122099990560),(1610,131956831363177),(1611,14429642884),(1613,563017029805056045),(1615,563000534513369133),(1621,2617507847),(1624,572025879132741702),(1625,127008962683013),(1626,27204004159657838140555282),(1628,73753035317191154599231637),(1629,3691249671),(1634,74357830281905344559308966),(1635,53332622827552),(1638,68723033800733),(1641,563012082002665501),(1647,4612231016111485501508),(1648,4648854256392002174998),(1649,454892702778163205),(1651,139103052759068),(1656,6912925715),(1657,8892393620049025999012),(1659,495453140528414807),(1662,47832446959624),(1664,4649011904371877331020),(1666,609138438975003851867305590934),(1667,2576175533691234659428987050623004),(1670,131956697145449),(1674,76473782561670216627486877),(1679,1139534415213011140),(1683,572017629976780822),(1685,544991085618315332),(1686,123709689569425),(1687,2576175537620538721078412552167479),(1688,1022438075987951764),(1693,1108016365720871095),(1697,69825498677327),(1698,4058752127205888016406),(1702,29017651170518961356374044),(1704,4686022496006420889679),(1705,68727060832285),(1708,9076843046387410722951),(1711,68725181423645),(1714,47832917008437),(1717,117661570228361),(1719,1139534415213011077),(1727,51682885427238),(1728,14610393316862055415837),(1732,47833453936695),(1735,46733808074805),(1736,1315079681447600149),(1737,468429893160902701),(1738,68726725238869),(1742,69827377856572),(1744,314474553005990655443782287404),(1746,495453140528382039),(1753,255033179546553315131432206357),(1759,68723436593188),(1760,572024229798355023),(1762,8302025743299115614368),(1764,68726255476821),(1765,69825901322327),(1770,68726725271643),(1771,68726724976693),(1775,508967238012370989),(1779,47832446869511),(1781,3763397025106856566790),(1784,123709488275639),(1787,554003234286264358),(1791,468430992672546863),(1795,14228693133),(1797,38085775490320789081276492),(1799,15089900570890291265540),(1801,3691151367),(1804,69827377741871),(1806,68725584339004),(1810,39037293477908),(1814,571990141984759834),(1815,69826370822199),(1824,1148550411634647238),(1830,1783494178157273166),(1837,468421095188398085),(1839,490925348289355796),(1840,572025875709927444),(1842,9003096605238333579460),(1845,237713202851774116047855476780),(1848,59243416400319521383055493),(1850,14905478150204336472081),(1854,468425493705162760),(1857,468430992873914404),(1862,8892375605649576943782),(1864,16174760113),(1865,283758665985802284),(1871,67102135280663800793243798),(1872,141303419248764),(1874,15100813340),(1875,628947897750361596845895303334),(1883,307042983687550624507871477797),(1884,4686022496006420889647),(1887,4169432591651031146543),(1893,468418346275315733),(1899,139103322218702),(1911,37782363340203724858834988),(1927,1837530776414593102),(1928,307038147283241843596432998420),(1931,9335137994716412084388),(1940,15436030057),(1948,9408884439714383716527),(1953,1035951067718557792),(1961,109414628261896)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720983 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x10244a182571631 0x17ec6b5800d02f2 0x34ec64585791e72 0x14d43348cb30b32) (w 0xa02006c1d70cee 0x2c943d4409183d2 0x67c26084f90616 0x16ac048809f85a2)) (q (w 0x209c405800d104a 0x142e8804d00ba 0x1c3678015086e 0x3602280230036) (w 0x1c5c6eb8e751481 0x13c08885ab1812 0x209c01185930fb2 0x8c01c80071016))) (q (q (w 0x202a026c50b0d9e 0xe628586cf0072 0x2e7416580331735 0x1ebc185879b1a5a) (w 0x67c26084f90a36 0x8c00380c7008e 0x13401c87e9104e 0x3406c80d50196)) (q (w 0x11400a801b000a 0xcec4fc87d8801b 0x3532019c0230b26 0x32346a64039978a) (w 0x315c15289a70bba 0x645128a2d13ee 0x136011833b0b26 0x202a027c11f00fd)))) (q (q (q (w 0x2f14067405d8172 0x275c04886350b56 0xcec2c9801901aa 0x1fe4f687e90046) (w 0x18d45518aa70071 0x164c00c828113a2 0x17404f80230676 0x11ba01cc1410a16)) (q (w 0x17742ef8c8d05aa 0x315c026863707fe 0x164c00c8a2d13ee 0x13a026c0230676) (w 0x13401c80d900f6 0x8c2c980190a16 0xcc03f81410676 0x6c0038015000a))) (q (q (w 0x20a400680450046 0x36043800e800b 0x5623182ff0a81 0x3a4c43b8a8111b5) (w 0x65c1e883608037 0x32c43c9403386fe 0x23470c84e1087a 0xe8446d40398e26)) (q (w 0x32c47308a130e52 0xcec2c583411b96 0x2c0a022c0230302 0x16431b8acb193e) (w 0x35423d8e0f1a9a 0x1143c9836d01b2 0x162c1a08dcb1962 0x1360118cf10676))))) (q (q (q (q (w 0xee0ca83d70075 0x208c41084070cfa 0x106c011405980c2 0x20cc00b883080bb) (w 0x118c481407b8046 0x207c4aa88250842 0x27e49b818680ff 0x28643480491089)) (q (w 0x8c055c049105d 0x2ac41040b39042 0x1c9c0708b128157 0x37c095803700ae) (w 0x1fa441280d50f6e 0x4f40f6889902f6 0x208c02c8b590fb2 0x20b4413859d051a))) (q (q (w 0x208a01bc05d000a 0x20840118037002e 0x363c168807e806f 0x1fe40f895501ba) (w 0x3a3437e8ed7058a 0x20b4002859d03ae 0x17401b88271be2 0x12dc01a40379042)) (q (w 0x20c05d85350fd2 0x8c40588230576 0xdc413867d0afe 0x2941744035800a) (w 0x17625b88f50406 0x2ec29a88990fee 0x215440d8a690106 0x209c33e8023006a)))) (q (q (q (w 0x399201ac005006e 0x166c13889391616 0xaec34e85350b7e 0x199433e857f028e) (w 0xd40eb80511d1a 0xdc41380230afe 0xd7201ac821000a 0x215442780518cc6)) (q (w 0x212c02888428107 0xd403d8083002e 0xdc41380230b22 0x1a7c7484035800a) (w 0x2e2414f8bb50c56 0x347c25f8d6f047a 0x15fc41086650dfa 0x20e22d843080a3))) (q (q (w 0x29a2052c1d51035 0x8c028884b0106 0x1bf43ce82c480a3 0x1db2041c0230576) (w 0x544101852b055e 0x107c21083490c5e 0x272400e81a305a2 0x15fc518887f1336)) (q (w 0x29406e80230b22 0x29a433e8535096e 0x144041884b107a 0x140118827006a) (w 0x390201ac0370afe 0x210c60284b10772 0x20bc024869b0dde 0x21cc024884a80a3)))))) (q (q (q (q (q (w 0x284011859100a2 0x1401b80350046 0x5c201ac023025a 0x135c50b4037881e) (w 0x31fc5828b270bd2 0x14440b640518d1e 0x24ac48b80d90196 0x2c4130868f1122)) (q (w 0x1e5c1b58b288107 0x32c08740a18f2a 0x1e6431c80a10006 0x20c16a815303f6) (w 0x98455087c300a2 0xe347852b0162 0x1f0c3e284550315 0x14ac05880511976))) (q (q (w 0x5dc0ac40518d1e 0x8c2c880fd023a 0x2d3c0a68b268107 0x48c0208cb106ca) (w 0xeb408781610f96 0x228c4b982f90e8e 0x16440288083081e 0x1054058852b0006)) (q (w 0x69a001c68f0046 0x3744cd84971c26 0xe058800300f6 0x2ec29a889900b9) (w 0x11b44ed40418cfa 0x2b2c17c81cb0b6a 0x151408740519bae 0x208a02ec0230b22)))) (q (q (q (w 0x1430380350006 0x20e65a853a8007 0x28616d85b71b39 0x2092001c0031015) (w 0x10641087e90082 0x3c0d780651379 0x1e6c3ec825911be 0x2d643f48059027a)) (q (w 0x1644410859d051a 0x25e411640418082 0x37424b8e611a86 0x181c413804100f6) (w 0x208c01189130d1e 0xe01a80050006 0x6e4570814d0689 0x207c06e8a311c26))) (q (q (w 0x14ac0588aa10f12 0x172020c0350d1e 0x142c020805100da 0xd4001868f0a56) (w 0xd444f87e88083 0x4d4043807c80a3 0x107c101809307ee 0x12dc1a48c97032e)) (q (w 0xb4400889c9003a 0x21fc51880bb0a6a 0x13cc40f882501ba 0x2a8439a80510336) (w 0x19f45b380410b22 0x14ac058889f0a16 0x8c413859d0d1e 0x208400280350006))))) (q (q (q (q (w 0x2d142a840119016 0x2c6c0d885c300ae 0x20944aa80148083 0x24342a840158082) (w 0xd240d885c305a2 0x2d9419a80150576 0x27640118b59027a 0x207c06e859d051a)) (q (w 0x20844138b6709e6 0x440018035000a 0x1ce402d80328007 0x32ac4b684e11cd6) (w 0x25cc01b87470e2e 0x14ac06c80cb02fa 0x174405881051aca 0x202c3478143113e))) (q (q (w 0xc01a80050c0e 0x39840c0801a8023 0x27642ce8930802b 0xc14688271046) (w 0x6fa00dc011000a 0xf7402b85910a8a 0x129c12e89bd0f7e 0x36743ec82650342)) (q (w 0x1c6c4eb8ccd122e 0x604046860705ba 0xce0118e61051a 0xaec2a287110071) (w 0x3fc09e8899104a 0x167414680fb0206 0xe601181811cc2 0x1f641f5825d1735)))) (q (q (q (w 0xe4093805700c2 0x138401987e90f36 0x142c14680151c32 0x1a0c21b84c5104e) (w 0x2b2a00ac6070046 0x236a019cdd715ae 0x84201cce930aee 0xcc01c82db1a0e)) (q (w 0xce34784df09c2 0x176417b80fb1a09 0x19fc4688877006e 0x3e47a98d30806f) (w 0x2f5c02140398aea 0xddc1b68a11067a 0x236c1ba822b0462 0x10606c85d90be2))) (q (q (w 0x10469d82bb0071 0x138401981090266 0x130401b84d309be 0x31c06a87e91d4a) (w 0x13142ce867f002a 0x142c004882713b2 0x1a0c008828d0036 0x10dc01180350d52)) (q (w 0xe00286070006 0x2ca008c0610075 0x194c5a340158006 0x31c28384ff0c7e) (w 0x1c2e8829912a2 0x17bc33b859d0046 0x6c074880a8037 0x209c2ce86770bde))))))) (q (q (q (q (q (q (w 0x8c002868308ce 0x209a00ac015086e 0x144178015043a 0xa3420d40038006) (w 0x168c40c40158046 0xd6456a8aec8037 0x162c29888b5171e 0x1d045a783da8067)) (q (w 0x321c01981ab0e86 0xb6416987271426 0x4ac30a805b00be 0x3543db8af11526) (w 0x1f640f687e902f6 0x5c20386810022 0x181c410882d1016 0x8c001858b000a))) (q (q (w 0x59a00ac823002a 0xd622d8033897e 0x168c2df848706a1 0x207c03f80dd0c4e) (w 0x8c13084f3006a 0x1b0a01ac82d1d42 0x121c76b8ce70736 0xde28580230c4e)) (q (w 0x116c14d8d6f01e9 0x1a0401b881f0052 0x3a8441680351016 0x156400280151042) (w 0x2ac01180030b16 0xb5403a40158046 0xd61308db28053 0x2e1c31c84031605)))) (q (q (q (w 0x103c49282b90a62 0x13b4058868f006a 0xde01182610b16 0xf3428887bd1289) (w 0x48400e8ce306ce 0xd40c5803714fe 0x9842c584ed0e26 0xa601180290162)) (q (w 0x2514468855b0375 0xf443c887bd1baa 0x338c1b183670672 0x29fc0908197003a) (w 0x1c4c01b87390316 0x162c27681810eb6 0x8c44f80b104c2 0xe0c2f28472803b))) (q (q (w 0x375c5658e2f1c5a 0x7406e803505aa 0x16d401f802c803b 0x36845a78945079a) (w 0x1c643a088db10ee 0x162c3ad87131d26 0xb60118e610302 0x1c6423f81cf024d)) (q (w 0x18d44fd875b0e26 0x8c2c58c870506 0x21dc19f89b8806b 0x162c3ad8e930e2e) (w 0x31fc1bf8eca806f 0x135c03c4039879a 0x179c46d88d10742 0x8c2c5868f0072))))) (q (q (q (q (w 0x122c04180e28077 0x98c6df8dd71596 0x1e4c04583008083 0x28464d848b00f2) (w 0x32c06c80dd1b82 0x8c2c5868f0072 0x370401d8041006e 0xe406580d901ba)) (q (w 0xde011858b0d1e 0x2c444f80290039 0x8c2c5826109da 0x27ec3348232803b) (w 0x974075802d022e 0xeec3f487d9006a 0x162c2ac8379002e 0x7440588210d1e))) (q (q (w 0x8c73081810c0e 0x1e842f28abe802f 0x3a4c3ad88db10ee 0xb4431a82808053) (w 0x3a7c46d83491bfe 0x168c01482230bce 0x299c3f48ea5104a 0x13cc6f8881f1abe)) (q (w 0x202c410858b16b2 0x39840c08607003a 0x5e00b88230046 0xdc40f8df11045) (w 0x74405801701ba 0xc00286071042 0x5601180ab002a 0x162c00c80450c35)))) (q (q (q (w 0x179451b40178046 0x136c4508da5144a 0x8c6e58cf10b16 0xa630d8022803b) (w 0x6400b801d009a 0x236200bc0230b16 0x1d0c1f7878300b6 0xf40ad401d8e7a)) (q (w 0x18dc67b8565145a 0x162c0d582830c6a 0xa2016c0230676 0xa6011858b0032) (w 0x2244207820d1249 0x604678810511c6 0x33dc0ad8564806b 0xa1414182db0c6a))) (q (q (w 0x402f8363003e 0x8c0c0833b0b16 0xb6c72f80908003 0x10ec000801d005a) (w 0x6419d8181006a 0xa40118cf10b16 0x272000c0170c0e 0x27dc1d083ff15ce)) (q (w 0x35942ae86bb144a 0x33c419d858b020a 0x36c04e401d8046 0x27dc31983ff0752) (w 0xcec2c58a25145a 0x1e9200fc02319e2 0x7c081804f08aa 0x5c00080d9003a)))))) (q (q (q (q (q (w 0x162c00c833b0c0e 0xc00280150046 0xe34a84e28003 0x2a4c5a78cc70f21) (w 0x1c41f400595e2 0x5e1fe80b4802b 0x34aa00cc2371809 0x6200ec8cb029a)) (q (w 0x1bdc20b83df09ea 0x160c980048033 0x7e4308cf310d1 0x8e101800107d1) (w 0x2ec25b8a2102ae 0x19ac33e8535134a 0x102c00740298002 0x19dc3358cb30232))) (q (q (w 0x82a016c00100a6 0x38bc6ef875b000a 0x161ea85db11aa 0x2fb201ac429165d) (w 0xde13689a30d72 0xd600080350d95 0xcd43bf847f11b1 0x32422c87550f26)) (q (w 0x2be45498af101a6 0x644083834f192e 0x2b6c79488271046 0x8f420384150a6e) (w 0xc4429786470052 0x193432a8035065a 0x16fc47385a31172 0xe6000866b036a)))) (q (q (q (w 0x15841e285d902e9 0x325c22c833506be 0xe400f8401069e 0xcb401a885d04a6) (w 0x193432a852f0622 0xa445c88e70c8e 0x19ac29b85bf0b46 0x40248407036a)) (q (w 0xd60008036803f 0x2d3401a8d590379 0x15fc64a867d0a6a 0xd60008407036a) (w 0x32426e808b0025 0x14549891b01a6 0x1fa40bd8305020e 0x20a438383d50062))) (q (q (w 0x142c0238683082a 0xd402485370002 0x82c1e28dc4800b 0x38bc3ec804b033a) (w 0x20a418885db17c2 0x208c25f8d1f16ce 0x7c01a8047000a 0x20b402380ab105a)) (q (w 0x4e0008b38800b 0x94c0e880630715 0x4c405401f8002 0x160578005006b) (w 0x101c196834f0019 0xde00089aa801b 0x3c5a01cc0f300e5 0x20aa01dc001036a))))) (q (q (q (q (w 0x208a002c037000a 0x232c53e403d811e 0x2d3411285528083 0x14354866b0b32) (w 0x32021c001036a 0x36021899f1346 0x4600881b7161d 0x3c19680651ce1)) (q (w 0x66404d8203003e 0x19ac078888105ca 0x7e00085a3036a 0x3241b680d30591) (w 0x2a4c63f8cbb14a2 0x1f6400f817b0fd2 0x101c2d180110d9e 0x1c0c00081b5000a))) (q (q (w 0x20a436780050d52 0x1564002868f1b82 0x209a008c8211046 0x208441480110052) (w 0x20a40148f288023 0x4605580111042 0x2c3c44980ad0775 0xbe4105801f8002)) (q (w 0x2fdc44585db007e 0x1a3c2c983d5048e 0x14d42cc800c8053 0x6d420a8029104e) (w 0x208c0008607000a 0x3605580111042 0x46082811b012d 0x2da01fc0051046)))) (q (q (q (w 0x1f44512894f0742 0x3ca4413833b19e2 0x5544178829005a 0x116006803f020a) (w 0xb47a1831710a1 0xfc022885710a6 0x379c072402d801a 0x308406981290192)) (q (w 0x40828191060a 0xf42cc876a807f 0x16642fd8456807b 0x2d0c48788270a6a) (w 0x2de41ba803d105e 0x1c243f480f10e62 0x41400286a90cd6 0x164c000843708ce))) (q (q (w 0x181c0068415007e 0x2fd2006c823005a 0x3ec06384511ea6 0x116c03088a70256) (w 0x1ac64b8138805b 0xdd459180890042 0xfac0ce8255084a 0x2d5c2cb845b04ba)) (q (w 0x63c01640218002 0x1fa45ab80210fb2 0x165c2d18b351e52 0x2084414813f0d9e) (w 0x340da828d0156 0x401c402d8002 0x3a440ee82028073 0x22240a887e8807b)))))))) (q (q (q (q (q (q (q (w 0x9ac59780c701e2 0xb444d1800f007a 0x16a417b89451b3a 0x2d3465988990ad6) (w 0x6d400286e3104e 0x209a01ec0010b46 0x6437b8f291686 0x20a42d1803d105e)) (q (w 0x208200cc00d005a 0xb63f480010b2e 0x1d6c483818d0189 0x27cc01c85b3192e) (w 0x164c002882108b6 0xbec59584d3005a 0x176c61382f705f2 0x164c00285591116))) (q (q (w 0x1c2a016c0ab025e 0x1b8c22588270b32 0xe6002802d0b26 0x7640f98b9d0fb1) (w 0x17540de8be1042a 0x267c1c889a30622 0x14d42cc8b4d0086 0x181c0da80050d52)) (q (w 0x1774680403d8002 0x253c62b8c8d07fe 0xcec51287d1145a 0xf44138593020a) (w 0x6401680390b26 0x20ac002800d0a16 0x4140a58cfc800b 0x35341bf8e7c801b)))) (q (q (q (w 0x4c002880a8033 0x31b41224005806e 0x2512016c0010cd6 0x413c803984ce) (w 0xe601c82ce807b 0x22e4177864d0059 0x42d181b50b7e 0xdd428183e0805b)) (q (w 0x23b432285cb01da 0xbbc3be896511ee 0x143358881126e 0x1440f40438002) (w 0x20b401687e8808b 0x11e02284970932 0xe6000868f0071 0x20b4016830f0fd1))) (q (q (w 0x6d42d180470072 0x1c4178001008a 0x209a016c80b000a 0x16cc5f3888b0606) (w 0x20a41878917128a 0x142c41780a3105a 0x1140008005000e 0x10c3f44039805a)) (q (w 0x10e00289f10e0e 0x1c28584870932 0x11e00081b5000a 0x2bd40738069001d) (w 0x242c4408b9d08d2 0x10c3f487d9154a 0x27c4414830f1316 0x6d400280070a16))))) (q (q (q (q (w 0x3242021c0470002 0x10c01c4047952a 0xb6405802d008a 0xb44000871d0489) (w 0xdc016882a8073 0x10e12e87d8805b 0x3c2025c0010515 0x40d4404d8002)) (q (w 0x1460008660809f 0x19b2029c0010ccd 0x4335405d8002 0x1a6000826a80cb) (w 0x1ec2035c00105dd 0x4440406d8002 0x1d600088dc80e7 0x23ca03cc00107e9))) (q (q (w 0x4400407b8002 0xc6000803080fb 0x2bba03fc00115b5 0x456140838002) (w 0x2260008596810f 0x2f9a045c001056d 0x44cb408d8002 0x24600088be811f)) (q (w 0x104a049c00104ed 0x44d240978002 0x27600080ec8137 0x262050c0010c41) (w 0x41de40998002 0x29600081c28147 0x6d2056c001133d 0x451040af8002)))) (q (q (q (w 0x2ce0008d908163 0xe2a05ac0010755 0x30c16640018002 0x1a405a815f001e) (w 0x33141a5820300da 0x26c29a80651472 0x208a05ac67d0b2a 0xf7c05140b7805a)) (q (w 0x1bf401d801b1dae 0x12a00dc5a3015e 0x153c65c85a9125e 0x1403286470c96) (w 0x1c5c23f8e5a8077 0x3bbc3ad87130672 0xd2c04e800e8147 0x387205aca39016a))) (q (q (w 0x185a01cc48f0072 0x10c00040b993be 0xa4405c805700c2 0x1a3c01c81c1038e) (w 0x2bc2d1803d0942 0x300c2e083748003 0x81429782030a9e 0x5940518639026a)) (q (w 0x3f4080828f030a 0x168c057806501f6 0x66c17b84f30ab2 0x393423f80b88087) (w 0xa5c2f2833f04d2 0x2d8c0218d451106 0xe401d8f290002 0x168c01e84a10d1e)))))) (q (q (q (q (q (w 0x6c4168045015e 0xbec17c84f30ab2 0x10dc01689db0fd2 0x1284252868f0072) (w 0x11405785a3007a 0x605b801b105a 0x1b40138e070749 0x79c0f280b10b82)) (q (w 0x14d404d8bcb096e 0x1cc0cd8827016a 0x6c057800500ca 0x121c25280010fd2) (w 0x2bc347803b007a 0x1c41680450b46 0x2ac05b801b000a 0x2dc2d0882b086e))) (q (q (w 0x1401b84c48003 0x12a000c0b70002 0x194323864b1972 0x1954056401b800a) (w 0x194049804b1c0e 0x9e03580af000a 0x49201cc03710d5 0xee250848f1176)) (q (w 0x640580011051 0x18dc1fe831b172d 0x12945c2842119a6 0x10e1cf8368807b) (w 0x1ecc38788ab0641 0xe8c45d84e30f56 0x18b431786950ac2 0x1b5c54788ef0202)))) (q (q (q (w 0x9a049c5db1a4e 0x5040cd8f11018e 0x26e0168005103e 0x1fa406b8e25083d) (w 0x2f14148809b0157 0x18bc34a8df70ac2 0x207c00085db0c5a 0x2f204dc0b7000a)) (q (w 0x27465c8c970ca6 0x1ac0cd801b004e 0x13cc057800500ca 0x20241e480428037) (w 0x2fa456984a3004f 0x27f400d87e901ae 0x38bc29b882d0136 0xbec17b80b70bb6))) (q (q (w 0x3254002881f0126 0xb400084370c0e 0x22ac787860a8037 0x1ac68a8f110b52) (w 0x2f1414880ab0282 0x18bc34a8df70ac2 0x176c595868d0c5a 0xc4c5f0820a8137)) (q (w 0x2e6c3ec409d879e 0x7bc6ef83c507b2 0x2ae5ee875b03e2 0x2b4c40487a70085) (w 0x50403980ab17d2 0x9a021c09d086e 0x10c3f480d717d2 0x2cac04d89fd013a))))) (q (q (q (q (w 0x24c17d801b105a 0xb40328537103e 0x142ed8e2f016e 0x10dc0008607192a) (w 0x3f413480168037 0x2b4c01e80a30262 0x1d6c5958bdd17d2 0x27cc2d981fb0e5a)) (q (w 0xbec2ed88d11c5e 0x325400d80451116 0x65a00bc0010c0e 0x1cec1c782df1482) (w 0x32141b6861f0412 0xbec17c85e112fa 0x5e00b88268037 0x20aa013c0810471))) (q (q (w 0x12a00bc037002e 0x20a016c20300d2 0x2fac053820300d2 0x2f8441687d9033a) (w 0x381c1888cb90b26 0x153c1c88331004a 0x2dc0028065015e 0x14d42cc80ad0002)) (q (w 0x8c1ba403d802e 0x15cc2ba834703a6 0x74c01640238cfa 0x524753402d80f6) (w 0x21c45f58023005a 0x32e433e8037007a 0x153c1c88331004a 0x1b3c0028065015e)))) (q (q (q (w 0x166405680010c0e 0xa4a011c0170a6a 0x123c2c98d51190a 0x144a2881f0942) (w 0x70441580010d1e 0x8140478ea704be 0x8c35485d503fa 0x153c05685a90722)) (q (w 0x14d433e85991972 0x1940578037002e 0x1b3c0008607000a 0x2dc00284c48003) (w 0x20ea000c0370002 0x1c4174015802a 0xdc4158001000a 0x45401380848003))) (q (q (w 0x131c69680a1001e 0x1cc5ce893700d6 0x202a002c19d09e6 0x78a000c0130002) (w 0x2040318183026e 0x1d6a007c199022a 0x360200bcc7f0392 0x41c57880d300aa)) (q (w 0x9655280748047 0x1fa403f801f099a 0x9e00082bb103e 0x9c08380c90045) (w 0x9e40f84071976 0x134c388800f0055 0x2a3c48288770f26 0x24bc03a400f80e6))))))) (q (q (q (q (q (q (w 0x25c00b84870b6e 0x2a9400782f905f6 0x32ec63f801f0fb2 0x207c20387e90576) (w 0x9c416868f160a 0x8a00bc001104a 0x25142da8c85151e 0x5c24f8a930422)) (q (w 0x9c416868f160a 0x5e000882b104a 0x403f84cd00e9 0x16d4052800e803f) (w 0x143c1088945122e 0x1a3c0c88877163a 0x7469786aa801f 0x2c0403a831105a2))) (q (q (w 0x25c243849b0916 0x7c416800f05f6 0x65402687d90576 0x5c0c6819102f6) (w 0x2084414805d080e 0x2094405881f1056 0x3e00988230002 0x121c16880590049)) (q (w 0x258c50d87e9104e 0x20943478d530052 0x207c20386071a1a 0x5e00088231042) (w 0x20b4013803102f5 0x20ac4118821002e 0x181c383880b103e 0x3e00986cf001e)))) (q (q (q (w 0x276a00bcb9d03c5 0x2c9a00fcdc9063e 0x14c03587c9132a 0x125c1c48791057e) (w 0xe5428a8b81090e 0x209441184151236 0x29d450740238002 0x2654091805b18a2)) (q (w 0x14c03581b906ce 0x121c1c484950a22 0x25544118825082a 0x24475b40258002) (w 0xe4c3438d43128e 0xaec01180250a26 0x209441189551522 0x143c02340238002))) (q (q (w 0xa5a012c4dd092a 0x1cf43ab83ef111a 0x83c027863707fa 0xc8c1c986871266) (w 0x1fa415d8023004a 0x202c4158823061e 0x4c000800f104a 0x29cc30d400f806e)) (q (w 0x46007882b0022 0xd2011c00100f9 0x20aa008c0370022 0x136c2b7402580e2) (w 0x207c012800e804f 0x232014c00f14e6 0x11046ce86331b26 0x9c2d5858d10ee))))) (q (q (q (q (w 0x136c08288251056 0x40148011001e 0x2b045b5837c804f 0x1a3c26d858d1aa2) (w 0x9c011882b0b56 0xdc0148011001e 0x151c043400f9046 0x26ea008c1e106fe)) (q (w 0x4412402380a2 0xa6263809e804f 0x116c41684f30065 0xe3a015c00f103e) (w 0x5143e087d9031e 0x283c24384a30b76 0xa43f480d714ee 0x42798319105a))) (q (q (w 0xa6013800f0056 0x142c4ed82f91605 0xe5c3478ab5001e 0x12f46e2402b8a62) (w 0x63c3ec802107d6 0x2243f486cf031a 0x124c5664021801e 0x8403b802b0eb6)) (q (w 0x14c425787e9072e 0x3c40f812f0112 0x2243f44021851a 0x4bc40f402d903e) (w 0xa401080268063 0xec63080968043 0x372417d801d0056 0x3c285801f0632)))) (q (q (q (w 0x16440148021004e 0x20a44108035004e 0x8601b8848803b 0x80c1ba813b02bd) (w 0x18942f985f100da 0x175c629821f00de 0x67c12e83eb0b3a 0x7441540298002)) (q (w 0x82011c00f0046 0xe2010c023003a 0x1f6200ec021003a 0x6402b80610052) (w 0x16742b582fb012e 0x13043718041104e 0x14842858141009a 0x1740078009086e))) (q (q (w 0x66082817d0d1e 0xa5c1cb894f1bd5 0xbe431b86330da6 0x362435d844505f6) (w 0x8600e8105004e 0x19c2da84a70709 0x9740ce80a90f26 0xd6c3ec816b07d6)) (q (w 0x1b8c453805f06b2 0x15c6f380211196 0x5f400c87e9001a 0x13144058025020a) (w 0x9c00e8437001e 0x3600082bb0026 0x660048025103d 0x20a401b800d1055)))))) (q (q (q (q (q (w 0x1b5c1d18002801b 0x176c007850b11de 0x63c03b4003801a 0x71404a401d805a) (w 0x1d843ad824f003a 0x2cc093401d8ea6 0x23241aa835b1d06 0x2ab42ed8821003a)) (q (w 0x14c475f87150e7a 0x9c00682070b02 0x1e840018291001e 0x14c475f8e2f0eb6) (w 0x16041848aad040e 0x202c00685db004e 0x21f45c688088007 0x2f9431985410b5e))) (q (q (w 0x29dc06b84910946 0x2f843ec80050fd2 0x2084416803112aa 0x142c013800d0b1a) (w 0xc00086cf001e 0xdc009882b1016 0x30dc00d801e8007 0x27cc16b802d1b2a)) (q (w 0x2094686880b0b56 0x1a3c303800f0a16 0x160008003001a 0x207a00dc02f0019) (w 0x258c243801b0c02 0x16ac415800b104e 0xc002800d004e 0x3a001c8210026)))) (q (q (q (w 0x1634180030032 0x2428582d70021 0x1a3c75c8d51001e 0x163400180050b56) (w 0x4140be872f001a 0x1400685ab1b3a 0x4c013880b0006 0x262001c0371056)) (q (w 0x2fc22240058a36 0x167414c84d31afe 0xc4174009820a 0x224c00b87d88017) (w 0x119c08280790e62 0x4026850b00ba 0x124410880b1052 0xf34077400d8016))) (q (q (w 0x245fb856f104e 0x400188251052 0x202c012800d0fd2 0x20ac00580491042) (w 0x121c00287d8801b 0x22c4498827009a 0xfc0828b430fd2 0x24b42d5860b0452)) (q (w 0x20842c983d516b6 0x1c2400088250092 0x208440580250a42 0x5400686070a16) (w 0x20ac001800b0092 0x2d0c0048826800b 0x1bdc00082bb1016 0x12441088231052))))) (q (q (w 0x2641580050016 0xcec5c3831d1245 0x28fc6788aed0686 0x362d585930a62) (w 0x337c2a3863519c1 0x3e00185ab0d56 0x382a008c3c90885 0xc740a78011062a)) (q (w 0x16ac082800d001e 0x20844058825004a 0x2c0248005002a 0x400180090b26) (w 0x20aa000c0131056 0x2c0008415000e 0x6e 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h20 h28 h32 h36 h44 h58 h59 h64 h79 h92 h96 h100 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u84 := (R (R (R Z4019 u20 20) u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u53 := (R (R Z4073 u32 32) u96 96)
  have u117 := (R (R Z4074 u32 32) u96 96)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2720983 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4042,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1066 85),(R u57 Z2080 57),(R Z2855 u117 117)⟩,⟨(R u79 Z331 79),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 Z2317 101),(R u121 Z3041 121)⟩,⟨(R u12 Z520 12),(R u79 Z1591 79),Z2425,(R Z3312 u96 96)⟩,⟨(R u79 Z771 79),(R u37 Z1911 37),Z2648,Z3635⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4069 u32 32) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1128,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2906⟩,⟨Z401,(R u92 Z1376 92),Z2346,(R u121 Z3143 121)⟩,⟨(R u12 Z570 12),Z1730,Z2480,Z3417⟩,⟨Z883,(R u37 Z1961 37),Z2684,Z3703⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4124,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1168 85),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2933 121)⟩,⟨(R u65 Z449 65),(R u85 Z1478 85),Z2368,Z3204⟩,⟨Z671,Z1782,(R (R Z2562 u58 58) u178 178),Z3491⟩,⟨Z936,(R u101 Z2000 101),Z2791,Z3817⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z4147,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,(R u57 Z1239 57),Z2261,(R u121 Z2976 121)⟩,⟨Z478,(R Z1521 u32 32),Z2399,Z3258⟩,⟨Z721,(R (R (R u36 Z1840 36) u44 44) u164 164),(R (R Z2615 u59 59) u179 179),Z3546⟩,⟨(R Z988 u81 81),Z2046,Z2814,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4049,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1078 21),(R u121 Z2096 121),Z2862⟩,⟨(R u79 Z335 79),(R u92 Z1325 92),Z2330,(R u92 Z3097 92)⟩,⟨Z532,Z1597,Z2429,(R Z3316 u96 96)⟩,⟨(R u79 Z775 79),(R u101 Z1933 101),(R u36 Z2653 36),Z3644⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4075 u32 32) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1133 21),Z2161,Z2910⟩,⟨Z405,(R u92 (R u84 Z1429 84) 92),Z2351,Z3158⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1756,Z2485,Z3428⟩,⟨(R (R Z904 u17 17) u20 20),(R u37 Z1972 37),Z2753,Z3749⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4130,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1180,Z2201,(R u121 Z2937 121)⟩,⟨(R u12 Z460 12),(R u85 Z1487 85),Z2372,Z3208⟩,⟨Z682,Z1809,Z2579,Z3500⟩,⟨(R (R Z957 u17 17) u20 20),(R u36 Z2017 36),Z2795,Z3824⟩⟩,⟨⟨⟨Z284,Z4153,Z284,Z284⟩,(R u57 Z1251 57),(R (R Z2275 u76 76) u100 100),(R u121 Z2980 121)⟩,⟨Z492,Z1536,Z2409,Z3262⟩,⟨(R u79 Z752 79),(R u37 Z1873 37),Z2626,Z3598⟩,⟨(R u92 (R u84 Z1024 84) 92),Z2053,(R Z2829 u53 53),(R (R Z3946 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4056,Z35,Z35⟩,(R u21 Z1085 21),(R u121 Z2109 121),(R (R Z2885 u64 64) u184 184)⟩,⟨(R Z349 u69 69),Z1358,Z2336,(R u57 Z3111 57)⟩,⟨Z554,Z1712,Z2450,Z3321⟩,⟨(R u12 Z790 12),(R u101 Z1937 101),(R u36 Z2661 36),Z3663⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4114,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1143 21),Z2167,(R u57 Z2925 57)⟩,⟨(R u1 Z420 1),(R u21 Z1449 21),Z2356,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R (R Z642 u5 5) u15 15),(R (R Z1760 u97 97) u100 100),(R u57 Z2490 57),Z3449⟩,⟨(R u84 Z922 84),(R u101 Z1985 101),Z2767,Z3756⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4134,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u84 Z1214 84),Z2218,(R u121 Z2941 121)⟩,⟨Z469,Z1500,Z2376,Z3227⟩,⟨Z687,(R (R Z1814 u97 97) u100 100),Z2590,Z3506⟩,⟨(R u84 Z968 84),(R u36 Z2024 36),Z2799,Z3868⟩⟩,⟨⟨⟨Z288,Z4165,Z288,Z288⟩,(R u121 Z1277 121),(R u37 Z2284 37),(R u121 Z3027 121)⟩,⟨Z504,Z1546,Z2414,Z3293⟩,⟨(R u79 Z757 79),(R u101 Z1891 101),Z2639,Z3604⟩,⟨(R u92 (R u84 Z1035 84) 92),(R Z2060 u100 100),Z2838,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4062,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1109 85),Z2135,Z2895⟩,⟨Z381,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2342,(R Z3129 u53 53)⟩,⟨Z558,(R u36 Z1726 36),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3326⟩,⟨(R u79 Z805 79),Z1957,(R u84 Z2677 84),Z3670⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4120,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1157 85),Z2181,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u65 Z437 65),(R u21 Z1461 21),Z2362,Z3193⟩,⟨Z651,(R u36 Z1771 36),Z2547,Z3473⟩,⟨Z926,(R u101 Z1995 101),(R Z2776 u53 53),Z3773⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4141,(R u36 Z148 36),(R u36 Z148 36)⟩,(R u84 Z1221 84),Z2222,(R u121 Z2945 121)⟩,⟨(R u12 Z473 12),Z1517,Z2387,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z709,(R u36 Z1822 36),Z2594,Z3522⟩,⟨(R u84 Z972 84),(R u36 Z2030 36),Z2806,(R (R Z3903 u32 32) u96 96)⟩⟩,⟨⟨(R Z296 u69 69),Z1293,(R Z2299 u173 173),(R u121 Z3037 121)⟩,⟨(R Z511 u76 76),Z1566,(R u79 Z2418 79),Z3301⟩,⟨(R u79 Z764 79),(R u37 Z1906 37),Z2644,Z3611⟩,⟨(R u21 Z1050 21),(R u57 Z2067 57),Z2842,Z3960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4043,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u57 Z2083 57),(R Z2856 u117 117)⟩,⟨Z332,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2322 101),Z3052⟩,⟨(R u12 Z521 12),Z1592,(R u79 Z2426 79),(R Z3313 u96 96)⟩,⟨(R u79 Z772 79),(R u37 Z1913 37),Z2649,Z3639⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4070 u32 32) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1129,Z2147,Z2907⟩,⟨Z402,Z1393,Z2347,(R u121 Z3144 121)⟩,⟨(R u12 Z576 12),Z1732,Z2482,Z3422⟩,⟨Z900,(R u37 Z1969 37),(R u84 Z2686 84),Z3742⟩⟩,⟨⟨⟨(R Z113 u131 131),Z4125,(R Z113 u131 131),(R Z113 u131 131)⟩,(R u85 Z1169 85),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2934 121)⟩,⟨(R u65 Z450 65),(R u85 Z1481 85),Z2369,Z3205⟩,⟨Z672,Z1785,(R (R Z2563 u58 58) u178 178),Z3495⟩,⟨Z953,Z2009,Z2792,Z3820⟩⟩,⟨⟨⟨(R u84 Z173 84),Z4150,(R u84 Z173 84),(R u84 Z173 84)⟩,(R u57 Z1242 57),(R (R Z2271 u76 76) u100 100),(R u121 Z2977 121)⟩,⟨Z479,(R Z1524 u32 32),(R Z2404 u15 15),Z3259⟩,⟨Z722,(R (R (R u36 Z1842 36) u44 44) u164 164),(R (R Z2616 u59 59) u179 179),Z3547⟩,⟨(R u92 (R u84 Z1017 84) 92),Z2047,Z2815,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4050 u32 32) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1080 21),(R u121 Z2100 121),(R (R Z2880 u64 64) u184 184)⟩,⟨(R u79 Z343 79),Z1339,Z2332,Z3099⟩,⟨(R Z538 u15 15),(R u79 Z1598 79),Z2435,Z3317⟩,⟨(R u79 Z776 79),(R u101 Z1934 101),(R u36 Z2655 36),Z3645⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4076 u32 32) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1140 21),Z2164,Z2911⟩,⟨Z406,(R u92 (R u84 Z1435 84) 92),Z2353,Z3166⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1757,Z2486,Z3445⟩,⟨(R (R Z906 u17 17) u20 20),(R u37 Z1973 37),Z2764,Z3752⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4131,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1182,Z2205,(R u121 Z2938 121)⟩,⟨(R u12 Z462 12),(R u85 Z1490 85),Z2373,Z3209⟩,⟨Z683,Z1811,Z2586,Z3501⟩,⟨(R (R Z958 u17 17) u20 20),Z2019,Z2796,Z3825⟩⟩,⟨⟨⟨Z285,Z4162,Z285,Z285⟩,(R u121 Z1268 121),Z2276,(R u121 Z2981 121)⟩,⟨Z495,Z1543,Z2411,Z3263⟩,⟨(R u79 Z753 79),(R u37 Z1879 37),Z2630,Z3599⟩,⟨(R u92 (R u84 Z1026 84) 92),Z2057,(R Z2830 u53 53),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4057,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1104 85),(R Z2112 u97 97),Z2887⟩,⟨Z353,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2339,(R u57 Z3112 57)⟩,⟨(R u79 Z555 79),(R u36 Z1723 36),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3322⟩,⟨Z792,(R u101 Z1938 101),(R u36 Z2664 36),Z3665⟩⟩,⟨⟨⟨Z87,Z4115,Z87,Z87⟩,(R u21 Z1144 21),Z2168,(R u57 Z2926 57)⟩,⟨(R u1 Z421 1),(R u21 Z1452 21),Z2358,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z645 79),(R (R Z1761 u97 97) u100 100),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3469⟩,⟨(R u84 Z923 84),(R u101 Z1986 101),Z2768,Z3757⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4137,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u84 Z1215 84),Z2219,(R u121 Z2942 121)⟩,⟨(R u12 Z470 12),Z1506,Z2382,Z3231⟩,⟨Z698,(R (R Z1815 u97 97) u100 100),Z2591,Z3517⟩,⟨(R u84 Z969 84),Z2025,(R Z2802 u117 117),Z3872⟩⟩,⟨⟨⟨Z290,Z4167,Z290,Z290⟩,(R u121 Z1280 121),(R u37 Z2285 37),(R u121 Z3028 121)⟩,⟨Z505,(R Z1547 u96 96),(R u79 Z2415 79),Z3295⟩,⟨(R u79 Z761 79),(R u101 Z1895 101),Z2641,Z3608⟩,⟨(R u84 Z1038 84),(R Z2062 u100 100),Z2839,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4063,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1110 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2897⟩,⟨Z382,(R u92 Z1369 92),Z2343,(R u121 Z3132 121)⟩,⟨(R Z562 u76 76),(R u36 Z1727 36),Z2467,Z3327⟩,⟨(R u79 Z807 79),Z1958,Z2678,Z3689⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4121,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1159 85),Z2185,(R u121 Z2930 121)⟩,⟨(R u65 Z440 65),(R u21 Z1462 21),Z2365,Z3198⟩,⟨Z654,(R u36 Z1773 36),Z2548,Z3475⟩,⟨Z927,(R u101 Z1996 101),(R Z2777 u53 53),Z3774⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z4144,(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,Z1224,Z2250,(R u121 Z2973 121)⟩,⟨(R u12 Z474 12),Z1518,Z2388,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z718,(R u36 Z1825 36),Z2606,Z3524⟩,⟨Z980,Z2031,Z2811,Z3907⟩⟩,⟨⟨(R Z297 u69 69),Z1294,(R u101 Z2304 101),(R u121 Z3038 121)⟩,⟨Z512,Z1571,Z2420,Z3302⟩,⟨(R u79 Z765 79),(R u37 Z1907 37),Z2645,Z3612⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u57 Z2070 57),Z2849,Z4034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4046,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1076,(R Z2086 u33 33),(R Z2858 u117 117)⟩,⟨Z333,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2325,(R u92 Z3085 92)⟩,⟨(R u12 Z522 12),(R u79 Z1595 79),(R u79 Z2427 79),(R Z3314 u96 96)⟩,⟨(R u79 Z773 79),(R Z1931 u166 166),(R u36 Z2650 36),Z3641⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4071 u32 32) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1130 21),Z2152,Z2908⟩,⟨Z403,(R u92 (R u84 Z1422 84) 92),Z2348,(R u121 Z3150 121)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R Z1737 u33 33),Z2483,Z3425⟩,⟨Z901,(R u37 Z1970 37),(R u84 Z2688 84),Z3745⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4126,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1170 85),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2935 121)⟩,⟨Z455,(R u85 Z1482 85),Z2370,Z3206⟩,⟨Z674,(R Z1791 u33 33),(R (R Z2565 u58 58) u178 178),Z3496⟩,⟨Z954,Z2011,Z2793,Z3821⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4151,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u57 Z1245 57),(R (R Z2273 u76 76) u100 100),(R u121 Z2978 121)⟩,⟨Z484,Z1532,(R Z2406 u15 15),Z3260⟩,⟨Z723,(R (R (R u36 Z1843 36) u44 44) u164 164),(R (R Z2618 u59 59) u179 179),Z3550⟩,⟨(R u92 (R u84 Z1020 84) 92),Z2051,Z2823,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4054,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1081 21),(R u121 Z2102 121),(R (R Z2881 u64 64) u184 184)⟩,⟨(R u79 Z344 79),Z1341,Z2333,Z3105⟩,⟨(R u79 Z550 79),(R u79 Z1599 79),Z2437,Z3318⟩,⟨Z777,(R u101 Z1935 101),Z2658,Z3651⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4077 u32 32) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1141 21),Z2165,(R u57 Z2923 57)⟩,⟨(R u1 Z408 1),(R (R u92 (R Z1443 u76 76) 92) u96 96),Z2354,Z3178⟩,⟨(R (R Z639 u5 5) u15 15),Z1758,Z2487,Z3446⟩,⟨(R u84 Z920 84),(R u37 Z1974 37),Z2765,Z3753⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4132,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1192,Z2211,(R u121 Z2939 121)⟩,⟨(R u12 Z463 12),(R u85 Z1493 85),Z2374,Z3210⟩,⟨Z684,(R (R Z1812 u97 97) u100 100),Z2588,Z3503⟩,⟨(R (R Z959 u17 17) u20 20),(R u36 Z2022 36),Z2797,Z3854⟩⟩,⟨⟨⟨Z286,Z4163,Z286,Z286⟩,(R u121 Z1271 121),(R u37 Z2278 37),(R u121 Z2982 121)⟩,⟨Z502,Z1544,(R u79 Z2412 79),Z3291⟩,⟨(R u79 Z755 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2632,Z3602⟩,⟨(R u92 (R u84 Z1029 84) 92),(R Z2058 u100 100),(R Z2832 u53 53),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4058,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1106 85),Z2117,Z2888⟩,⟨Z370,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2340,(R u57 Z3117 57)⟩,⟨(R u79 Z556 79),(R u36 Z1724 36),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3323⟩,⟨(R u12 Z795 12),(R u101 Z1939 101),Z2674,Z3666⟩⟩,⟨⟨⟨Z88,Z4116,Z88,Z88⟩,(R Z1154 u151 151),Z2169,(R u57 Z2927 57)⟩,⟨(R Z429 u137 137),(R u21 Z1455 21),Z2359,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z647 79),Z1765,(R u121 Z2516 121),Z3470⟩,⟨(R u84 Z924 84),(R u101 Z1987 101),Z2770,Z3765⟩⟩,⟨⟨⟨Z139,Z4139,Z139,Z139⟩,Z1218,Z2220,(R u121 Z2943 121)⟩,⟨(R u12 Z471 12),Z1507,Z2383,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z700,(R u36 Z1819 36),Z2592,Z3519⟩,⟨(R u84 Z970 84),(R u36 Z2028 36),(R Z2803 u117 117),Z3896⟩⟩,⟨⟨Z291,(R Z1282 u81 81),(R u37 Z2287 37),(R u121 Z3029 121)⟩,⟨(R Z506 u76 76),(R Z1548 u96 96),Z2416,Z3296⟩,⟨(R u79 Z762 79),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2642,Z3609⟩,⟨(R u21 Z1044 21),(R Z2063 u100 100),Z2840,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4064,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1111 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2899⟩,⟨Z389,(R u92 Z1372 92),Z2344,(R u121 Z3137 121)⟩,⟨(R u12 Z566 12),(R u36 Z1728 36),Z2468,Z3328⟩,⟨(R u79 Z812 79),(R u37 Z1959 37),(R u84 Z2680 84),Z3697⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4122,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1166 85),Z2188,(R u121 Z2931 121)⟩,⟨(R u65 Z443 65),(R Z1470 u157 157),Z2366,Z3199⟩,⟨(R u79 Z656 79),(R u36 Z1774 36),Z2551,Z3488⟩,⟨Z929,(R u101 Z1997 101),(R Z2778 u53 53),Z3810⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4145,(R u36 Z154 36),(R u36 Z154 36)⟩,(R u84 Z1227 84),Z2252,(R u121 Z2974 121)⟩,⟨(R u12 Z475 12),Z1519,Z2390,Z3246⟩,⟨Z719,(R u36 Z1831 36),Z2610,Z3525⟩,⟨Z981,Z2035,Z2812,Z3908⟩⟩,⟨⟨(R Z298 u69 69),Z1305,(R u101 Z2310 101),(R u121 Z3039 121)⟩,⟨(R u12 Z515 12),(R (R Z1574 u15 15) u32 32),(R u79 Z2421 79),Z3304⟩,⟨(R u79 Z766 79),(R u37 Z1908 37),Z2646,Z3613⟩,⟨(R u85 Z1060 85),(R u57 Z2074 57),Z2850,(R (R Z4035 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4048,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u21 Z1077 21),(R u121 Z2093 121),Z2859⟩,⟨(R u79 Z334 79),(R u92 Z1315 92),Z2329,(R u92 Z3088 92)⟩,⟨Z528,(R u79 Z1596 79),(R u79 Z2428 79),(R Z3315 u96 96)⟩,⟨(R u79 Z774 79),(R u101 Z1932 101),Z2652,Z3642⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4072 u32 32) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1131 21),Z2154,Z2909⟩,⟨Z404,(R u92 Z1424 92),Z2349,(R Z3155 u117 117)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1755,Z2484,Z3427⟩,⟨Z903,(R u37 Z1971 37),(R u84 Z2691 84),Z3746⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4129,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1171 85),Z2198,(R u121 Z2936 121)⟩,⟨Z459,(R u85 Z1484 85),Z2371,Z3207⟩,⟨Z681,Z1808,(R (R Z2567 u58 58) u178 178),Z3498⟩,⟨Z956,(R u36 Z2016 36),Z2794,Z3823⟩⟩,⟨⟨⟨Z247,Z4152,Z247,Z247⟩,(R u57 Z1248 57),(R (R Z2274 u76 76) u100 100),(R u121 Z2979 121)⟩,⟨Z491,Z1533,(R Z2408 u15 15),Z3261⟩,⟨(R u79 Z751 79),(R (R (R u36 Z1844 36) u44 44) u164 164),(R (R Z2619 u59 59) u179 179),Z3551⟩,⟨(R u92 (R u84 Z1023 84) 92),Z2052,Z2824,Z3945⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4055,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u21 Z1083 21),(R u121 Z2106 121),(R (R Z2884 u64 64) u184 184)⟩,⟨(R u79 Z346 79),Z1353,Z2335,(R u57 Z3106 57)⟩,⟨(R u79 Z551 79),(R Z1601 u96 96),Z2439,Z3319⟩,⟨(R u12 Z788 12),(R u101 Z1936 101),(R u36 Z2659 36),Z3661⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4078 u32 32) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1142 21),Z2166,(R u57 Z2924 57)⟩,⟨(R u1 Z415 1),Z1447,Z2355,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R (R Z640 u5 5) u15 15),(R (R Z1759 u97 97) u100 100),Z2488,Z3447⟩,⟨(R u84 Z921 84),(R Z1983 u167 167),Z2766,Z3755⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4133,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1203 u20 20) u32 32),Z2217,(R u121 Z2940 121)⟩,⟨Z465,Z1496,Z2375,Z3211⟩,⟨Z685,(R (R Z1813 u97 97) u100 100),Z2589,Z3505⟩,⟨(R u84 Z967 84),(R u36 Z2023 36),Z2798,Z3866⟩⟩,⟨⟨⟨Z287,Z4164,Z287,Z287⟩,(R u121 Z1274 121),(R u37 Z2281 37),(R u121 Z3026 121)⟩,⟨Z503,Z1545,Z2413,Z3292⟩,⟨(R u79 Z756 79),(R u101 Z1889 101),Z2636,Z3603⟩,⟨(R u92 (R u84 Z1033 84) 92),(R Z2059 u100 100),Z2837,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4061,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1107 85),Z2124,Z2889⟩,⟨(R Z376 u136 136),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2341,(R u57 Z3118 57)⟩,⟨(R u79 Z557 79),(R u36 Z1725 36),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3325⟩,⟨(R (R Z801 u15 15) u32 32),(R u101 Z1941 101),Z2675,Z3668⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4117,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1156 85),Z2170,(R u57 Z2928 57)⟩,⟨(R u65 Z434 65),(R u21 Z1456 21),Z2361,Z3186⟩,⟨(R u79 Z648 79),(R u36 Z1770 36),Z2541,Z3471⟩,⟨(R u84 Z925 84),(R u101 Z1988 101),Z2771,Z3769⟩⟩,⟨⟨⟨Z141,Z4140,Z141,Z141⟩,(R u84 Z1220 84),Z2221,(R u121 Z2944 121)⟩,⟨(R u12 Z472 12),Z1510,Z2385,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z703,(R u36 Z1821 36),Z2593,Z3521⟩,⟨(R u84 Z971 84),(R u36 Z2029 36),(R Z2804 u117 117),Z3902⟩⟩,⟨⟨Z293,Z1288,(R u37 Z2290 37),(R u121 Z3036 121)⟩,⟨(R Z508 u76 76),Z1553,(R u79 Z2417 79),Z3298⟩,⟨(R u79 Z763 79),Z1905,Z2643,Z3610⟩,⟨(R u21 Z1046 21),Z2064,Z2841,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z4068 u32 32) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1112 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2901⟩,⟨Z400,(R u92 Z1373 92),Z2345,(R u121 Z3138 121)⟩,⟨(R u12 Z567 12),Z1729,Z2478,Z3390⟩,⟨Z818,(R u37 Z1960 37),(R u84 Z2682 84),Z3701⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4123,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1167 85),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2932 121)⟩,⟨(R u65 Z446 65),(R u85 Z1475 85),Z2367,Z3200⟩,⟨(R u79 Z660 79),(R u36 Z1775 36),Z2560,Z3489⟩,⟨(R Z934 u81 81),(R u101 Z1998 101),Z2790,Z3816⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),Z4146,(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,Z1235,Z2255,(R u121 Z2975 121)⟩,⟨Z476,Z1520,Z2394,Z3252⟩,⟨Z720,(R (R (R u36 Z1839 36) u44 44) u164 164),Z2613,Z3545⟩,⟨Z982,Z2045,Z2813,Z3910⟩⟩,⟨⟨(R (R Z324 u5 5) u15 15),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 Z2316 101),(R u121 Z3040 121)⟩,⟨(R u12 Z516 12),(R (R Z1577 u15 15) u32 32),(R u79 Z2424 79),Z3307⟩,⟨(R u79 Z767 79),(R u37 Z1910 37),Z2647,Z3632⟩,⟨(R u85 Z1062 85),(R u57 Z2076 57),Z2851,Z4041⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
