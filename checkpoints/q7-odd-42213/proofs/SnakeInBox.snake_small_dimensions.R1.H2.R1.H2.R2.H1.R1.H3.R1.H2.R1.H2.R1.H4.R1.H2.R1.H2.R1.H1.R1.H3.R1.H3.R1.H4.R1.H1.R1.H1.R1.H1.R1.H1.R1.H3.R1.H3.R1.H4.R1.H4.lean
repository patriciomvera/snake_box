import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s1885733 : Store4 := (node (node (node (node (node (lf 155655) (lf 16510730471) (lf 155655) (lf 155655)) (node (lf 29140078370853) (lf 17249050817) (lf 29140078370853) (lf 29140078370853)) (node (lf 35738221977645) (lf 1474612) (lf 35738221977645) (lf 35738221977645)) (lf 1712273)) (node (node (lf 1220629) (lf 16040911055) (lf 1220629) (lf 1220629)) (node (lf 7315234853) (lf 3162411) (lf 7315234853) (lf 7315234853)) (node (lf 69823350956079) (lf 125356540198966) (lf 69823350956079) (lf 69823350956079)) (lf 1108007568553951430)) (node (node (lf 12282175639) (lf 16577781943) (lf 12282175639) (lf 12282175639)) (node (lf 32988906012708) (lf 3293521) (lf 32988906012708) (lf 32988906012708)) (lf 1679557) (lf 15101304989)) (node (node (lf 1318945) (lf 1153060609606779068) (lf 1318945) (lf 1318945)) (node (lf 135252682399894) (lf 126453501706256) (lf 135252682399894) (lf 135252682399894)) (lf 7315628109) (lf 17114587343))) (node (node (node (lf 4764803079) (lf 135255904018630) (lf 4764803079) (lf 4764803079)) (node (lf 10773348923201055662084) (lf 3227907) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 68723839311901) (lf 1835104) (lf 68723839311901) (lf 68723839311901)) (lf 1761491)) (node (node (lf 29138736029701) (lf 140753461969072) (lf 29138736029701) (lf 29138736029701)) (node (lf 7449468967) (lf 3326251) (lf 7449468967) (lf 7449468967)) (node (lf 12953575607) (lf 138551351017536) (lf 12953575607) (lf 12953575607)) (lf 1810525)) (node (node (lf 13745439023113) (lf 8523833435) (lf 13745439023113) (lf 13745439023113)) (node (lf 12617973941) (lf 3178861) (lf 12617973941) (lf 12617973941)) (lf 1468229558850871302) (lf 53332690034775)) (node (node (lf 53330676293661) (lf 69827176546366) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115288719513) (lf 100065759117336) (lf 106115288719513) (lf 106115288719513)) (lf 7449747535) (lf 1153045214564942032))) (node (node (node (lf 13745036271621) (lf 1639370194458083372) (lf 13745036271621) (lf 13745036271621)) (node (lf 1384489) (lf 3326211) (lf 1384489) (lf 1384489)) (node (lf 106115557138589) (lf 2080894) (lf 106115557138589) (lf 106115557138589)) (lf 14765670548)) (node (node (lf 12147990677) (lf 679987) (lf 12147990677) (lf 12147990677)) (node (lf 12953460905) (lf 3342663) (lf 12953460905) (lf 12953460905)) (node (lf 35738289143856) (lf 139654889193596) (lf 35738289143856) (lf 35738289143856)) (lf 53332555702301)) (node (node (lf 17593863946248) (lf 2072701) (lf 17593863946248) (lf 17593863946248)) (node (lf 1499191) (lf 3285391) (lf 1499191) (lf 1499191)) (lf 126458200178887) (lf 69825498701903)) (node (node (lf 53330676293649) (lf 9445881521099734106302) (lf 53330676293649) (lf 53330676293649)) (node (lf 101716973658265) (lf 139648178307096) (lf 101716973658265) (lf 101716973658265)) (lf 13893165199) (lf 1153045214430625952))) (node (node (node (lf 11342651529) (lf 138554371768524) (lf 11342651529) (lf 11342651529)) (node (lf 12349415560) (lf 3293467) (lf 12349415560) (lf 12349415560)) (node (lf 138551351550108) (lf 105565196386356) (lf 138551351550108) (lf 138551351550108)) (lf 51682885648454)) (node (node (lf 47830433718279) (lf 16779231442) (lf 47830433718279) (lf 47830433718279)) (node (lf 3959857203) (lf 3260747) (lf 3959857203) (lf 3959857203)) (lf 7121298999747529801888) (lf 139103322218715)) (node (node (lf 2213753419977885646860) (lf 68727664771132) (lf 2213753419977885646860) (lf 2213753419977885646860)) (node (lf 104465954168982) (lf 3187075) (lf 104465954168982) (lf 104465954168982)) (lf 181425459019852) (lf 15101321435)) (node (node (lf 12953329809) (lf 17249067261) (lf 12953329809) (lf 12953329809)) (node (lf 4228358203) (lf 105563585773596) (lf 4228358203) (lf 4228358203)) (lf 1513254010252525584) (lf 1876164)))) (node (node (node (node (lf 141838207991812) (lf 15973802182) (lf 141838207991812) (lf 141838207991812)) (node (lf 55528894308389) (lf 141304224555201) (lf 55528894308389) (lf 55528894308389)) (node (lf 35738221977629) (lf 1490998) (lf 35738221977629) (lf 35738221977629)) (lf 1728595)) (node (node (lf 15944596496403) (lf 17114718415) (lf 15944596496403) (lf 15944596496403)) (node (lf 4228259887) (lf 3195179) (lf 4228259887) (lf 4228259887)) (node (lf 69823216705591) (lf 126456051843126) (lf 69823216705591) (lf 69823216705591)) (lf 6241869907)) (node (node (lf 118209782161559) (lf 16577650871) (lf 118209782161559) (lf 118209782161559)) (node (lf 32988906012692) (lf 3277149) (lf 32988906012692) (lf 32988906012692)) (lf 1876165) (lf 16980353229)) (node (node (lf 18143888220177) (lf 1153060608667254972) (lf 18143888220177) (lf 18143888220177)) (node (lf 106115288719541) (lf 85772107743256) (lf 106115288719541) (lf 106115288719541)) (lf 14832738501) (lf 53332622934048))) (node (node (node (lf 4764917767) (lf 843877) (lf 4764917767) (lf 4764917767)) (node (lf 30239321546759) (lf 3252619) (lf 30239321546759) (lf 30239321546759)) (node (lf 68723570810925) (lf 1867876) (lf 68723570810925) (lf 68723570810925)) (lf 1794259)) (node (node (lf 10182836931262867980292) (lf 140753327751344) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 7449600047) (lf 3211583) (lf 7449600047) (lf 7449600047)) (node (lf 140200686117047) (lf 139650862661696) (lf 140200686117047) (lf 140200686117047)) (lf 68725987057755)) (node (node (lf 144128933447761928) (lf 8523833403) (lf 144128933447761928) (lf 144128933447761928)) (node (lf 103366442524820) (lf 3309933) (lf 103366442524820) (lf 103366442524820)) (lf 15503843527) (lf 69825498701915)) (node (node (lf 35736342700049) (lf 69827176415294) (lf 35736342700049) (lf 35736342700049)) (node (lf 101717107875993) (lf 105563317338136) (lf 101717107875993) (lf 101717107875993)) (lf 7449731143) (lf 1013431976714698912))) (node (node (node (lf 22541666230281) (lf 16980484325) (lf 22541666230281) (lf 22541666230281)) (node (lf 22542605918217) (lf 3350935) (lf 22542605918217) (lf 22542605918217)) (node (lf 139101174472885) (lf 105564391079976) (lf 139101174472885) (lf 139101174472885)) (lf 14094467220)) (node (node (lf 98966516727957) (lf 2056439) (lf 98966516727957) (lf 98966516727957)) (node (lf 11879653521) (lf 3162443) (lf 11879653521) (lf 11879653521)) (lf 35738289143840) (lf 68725987057693)) (node (node (lf 17593863929864) (lf 68727732019293) (lf 17593863929864) (lf 17593863929864)) (node (lf 34088551858214) (lf 3309935) (lf 34088551858214) (lf 34088551858214)) (lf 13960265924) (lf 69825364451415)) (node (node (lf 12953329821) (lf 9445881521099733975230) (lf 12953329821) (lf 12953329821)) (node (lf 106115288604825) (lf 1277980) (lf 106115288604825) (lf 106115288604825)) (lf 16040845519) (lf 1876069))) (node (node (node (lf 15944059559941) (lf 1957999) (lf 15944059559941) (lf 15944059559941)) (node (lf 163831125229612) (lf 3227941) (lf 163831125229612) (lf 163831125229612)) (node (lf 1564735) (lf 123157382692916) (lf 1564735) (lf 1564735)) (lf 51682885648406)) (node (node (lf 47832447000599) (lf 17114783975) (lf 47832447000599) (lf 47832447000599)) (node (lf 3557187603) (lf 3293515) (lf 3557187603) (lf 3557187603)) (lf 9445602264933595545760) (lf 16980353243)) (node (node (lf 3394471143134332092428) (lf 68726725247036) (lf 3394471143134332092428) (lf 3394471143134332092428)) (node (lf 135252682408119) (lf 3219847) (lf 135252682408119) (lf 135252682408119)) (lf 14631420108) (lf 123710025162959)) (node (node (lf 15100813457) (lf 17249067233) (lf 15100813457) (lf 15100813457)) (node (lf 1548349) (lf 123155772080156) (lf 1548349) (lf 1548349)) (lf 15101206735) (lf 15839568068)))) (node (node (node (node (lf 1409359877) (lf 16510673094) (lf 1409359877) (lf 1409359877)) (node (lf 55528894341157) (lf 17248821441) (lf 55528894341157) (lf 55528894341157)) (node (lf 68723839311925) (lf 1572928) (lf 68723839311925) (lf 68723839311925)) (lf 6107619411)) (node (node (lf 29138736029715) (lf 140753462198480) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449485359) (lf 3244331) (lf 7449485359) (lf 7449485359)) (node (lf 69823216672815) (lf 123158187999296) (lf 69823216672815) (lf 69823216672815)) (lf 6241869851)) (node (node (lf 14429905047) (lf 8523849851) (lf 14429905047) (lf 14429905047)) (node (lf 29140413874196) (lf 3342685) (lf 29140413874196) (lf 29140413874196)) (lf 1630279) (lf 16980353181)) (node (node (lf 35736342732825) (lf 2089087) (lf 35736342732825) (lf 35736342732825)) (node (lf 101717107974313) (lf 1245208) (lf 101717107974313) (lf 101717107974313)) (lf 15906480325) (lf 53332622835744))) (node (node (node (lf 4765048839) (lf 827433) (lf 4765048839) (lf 4765048839)) (node (lf 56628540137479) (lf 3260675) (lf 56628540137479) (lf 56628540137479)) (node (lf 68723570810909) (lf 1884262) (lf 68723570810909) (lf 68723570810909)) (lf 14698602707)) (node (node (lf 10537345173) (lf 1007699) (lf 10537345173) (lf 10537345173)) (node (lf 1450033) (lf 3227975) (lf 1450033) (lf 1450033)) (node (lf 17114341567) (lf 139653278580836) (lf 17114341567) (lf 17114341567)) (lf 53332555816989)) (node (node (lf 17593863946260) (lf 17114833147) (lf 17593863946260) (lf 17593863946260)) (node (lf 12349513876) (lf 3211631) (lf 12349513876) (lf 12349513876)) (lf 15503909063) (lf 53332690001999)) (node (node (lf 53328528744465) (lf 69826371108926) (lf 53328528744465) (lf 53328528744465)) (node (lf 106115288703145) (lf 125354526933016) (lf 106115288703145) (lf 106115288703145)) (lf 14966989007) (lf 1153045214564941984))) (node (node (node (lf 9740061023700435124228) (lf 15906676941) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12349472937) (lf 3211529) (lf 12349472937) (lf 12349472937)) (node (lf 139101174472861) (lf 117659019165736) (lf 139101174472861) (lf 139101174472861)) (lf 14765555860)) (node (node (lf 1237015) (lf 2023635) (lf 1237015) (lf 1237015)) (node (lf 12953460881) (lf 3195211) (lf 12953460881) (lf 12953460881)) (lf 35738289045536) (lf 12839492372788972978204)) (node (node (lf 828750302635278472) (lf 68727664902236) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 34088551858198) (lf 3342703) (lf 34088551858198) (lf 34088551858198)) (lf 13960265864) (lf 69825364418639)) (node (node (lf 15100813469) (lf 9445881521099197104318) (lf 15100813469) (lf 15100813469)) (node (lf 864792845495992472) (lf 92369446043676) (lf 864792845495992472) (lf 864792845495992472)) (lf 1712209) (lf 7315693605))) (node (node (node (lf 26939175837705) (lf 1648378493358686254) (lf 26939175837705) (lf 26939175837705)) (node (lf 7315267629) (lf 3211559) (lf 7315267629) (lf 7315267629)) (node (lf 69823350956091) (lf 139650057355316) (lf 69823350956091) (lf 69823350956091)) (lf 47834259308566)) (node (node (lf 47832446984211) (lf 17114783927) (lf 47832446984211) (lf 47832446984211)) (node (lf 3691405331) (lf 3342667) (lf 3691405331) (lf 3691405331)) (lf 9445602264933595480224) (lf 15101305037)) (node (node (lf 14966595735) (lf 1153060609606910172) (lf 14966595735) (lf 14966595735)) (node (lf 1107989974287310998) (lf 1179664) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 6241787981) (lf 15101321423)) (node (node (lf 15101075617) (lf 17249067201) (lf 15101075617) (lf 15101075617)) (node (lf 68723839311931) (lf 139648446742556) (lf 68723839311931) (lf 68723839311931)) (lf 1843409) (lf 1892455)))) (node (node (node (node (lf 2617319431) (lf 135255904018630) (lf 2617319431) (lf 2617319431)) (node (lf 55528894275589) (lf 3195139) (lf 55528894275589) (lf 55528894275589)) (node (lf 68723839311917) (lf 1753174) (lf 68723839311917) (lf 68723839311917)) (lf 5839151123)) (node (node (lf 29139004497941) (lf 130857723101360) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243495) (lf 3309867) (lf 4228243495) (lf 4228243495)) (node (lf 11732417495893935570990) (lf 125357211287616) (lf 11732417495893935570990) (lf 11732417495893935570990)) (lf 14967087323)) (node (node (lf 1253401) (lf 8389615675) (lf 1253401) (lf 1253401)) (node (lf 32988905898004) (lf 3318163) (lf 32988905898004) (lf 32988905898004)) (lf 56630687883271) (lf 1826911)) (node (node (lf 53328528777241) (lf 69827176546398) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115288719529) (lf 92369177608216) (lf 106115288719529) (lf 106115288719529)) (lf 5436465223) (lf 53332488618016))) (node (node (node (lf 1122313) (lf 1941613) (lf 1122313) (lf 1122313)) (node (lf 10847144907794660253702) (lf 3293443) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 68723570745373) (lf 2064508) (lf 68723570745373) (lf 68723570745373)) (lf 14765670596)) (node (node (lf 12147957909) (lf 1007667) (lf 12147957909) (lf 12147957909)) (node (lf 35737416605713) (lf 3293511) (lf 35737416605713) (lf 35737416605713)) (node (lf 17114325175) (lf 139653412798566) (lf 17114325175) (lf 17114325175)) (lf 68725987057741)) (node (node (lf 13745371906056) (lf 16980599003) (lf 13745371906056) (lf 13745371906056)) (node (lf 12617949332) (lf 3244399) (lf 12617949332) (lf 12617949332)) (lf 127008023109831) (lf 69825498701911)) (node (node (lf 53330676293657) (lf 9445881521099734106334) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115288703129) (lf 126454038577176) (lf 106115288703129) (lf 106115288703129)) (lf 14966972615) (lf 1153045214564843680))) (node (node (node (lf 92919001391241) (lf 16980484301) (lf 92919001391241) (lf 92919001391241)) (node (lf 11812544648) (lf 3277077) (lf 11812544648) (lf 11812544648)) (node (lf 139100905971869) (lf 139649252048936) (lf 139100905971869) (lf 139100905971869)) (lf 1761367)) (node (node (lf 47830433718291) (lf 2056403) (lf 47830433718291) (lf 47830433718291)) (node (lf 3691421747) (lf 3244363) (lf 3691421747) (lf 3691421747)) (lf 35738154827808) (lf 15101305051)) (node (node (lf 1270064576834265106) (lf 68727664902204) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 30239925518358) (lf 3252619) (lf 30239925518358) (lf 30239925518358)) (lf 13960249480) (lf 123710025195735)) (node (node (lf 15100813465) (lf 9445881518900173848766) (lf 15100813465) (lf 15100813465)) (node (lf 833265998702641304) (lf 98966515908636) (lf 833265998702641304) (lf 833265998702641304)) (lf 53331750395921) (lf 15839568068))) (node (node (node (lf 7674638256168252850312) (lf 17114718439) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4094009381) (lf 3309863) (lf 4094009381) (lf 4094009381)) (node (lf 69823350956087) (lf 105565330604086) (lf 69823350956087) (lf 69823350956087)) (lf 51682885550102)) (node (node (lf 47832446984199) (lf 16577781975) (lf 47832446984199) (lf 47832446984199)) (node (lf 1482805) (lf 3178833) (lf 1482805) (lf 1482805)) (lf 9445602264933327044768) (lf 16980386013)) (node (node (lf 14966841495) (lf 1153060609606910140) (lf 14966841495) (lf 14966841495)) (node (lf 135252279746710) (lf 125353990062096) (lf 135252279746710) (lf 135252279746710)) (lf 7315529805) (lf 17114603743)) (node (node (lf 123708011454621) (lf 17249050849) (lf 123708011454621) (lf 123708011454621)) (node (lf 68723570860085) (lf 1376296) (lf 68723570860085) (lf 68723570860085)) (lf 15101206673) (lf 61029808136231)))))
set_option maxRecDepth 65536 in
private def p1885733 : Prog := (q (q (q (q (q (q (q (q (w 0x9aa199c24504d5 0x8c40cd4335845a 0xce605b80d4866f 0x30a19dc24d04b9) (w 0x3bc189433d804e 0xb6c15a40ef81e2 0x7a60be81e8856b 0xc4e11e812f01b9)) (q (w 0x50c0fbc21303ed 0xd061168266867f 0x3bc17380ed05d5 0x3be0a0818e81db) (w 0x7c2017c02f05ed 0x2dc06242e782fa 0xa9c16382ba818b 0xaa2175c09b02b2))) (q (q (w 0xba154c09b0526 0x7140c8402f805a 0xd0e124826a85ef 0x892153c2a70135) (w 0x58c0ad434582ca 0x7bc0f8816f034e 0xd1e19a819a834f 0xd26181824301bd)) (q (w 0x7e21a5c24504b1 0x8c4061434d8286 0x56415a82cc869f 0xa2215ac121043a) (w 0xb3600182a505ae 0x6621a8c0b70181 0xa4c1484353839e 0x89610c82248523)))) (q (q (q (w 0xa2614582890005 0x26a145c2a905a9 0xa9404d4293859a 0xaa615b8158854b) (w 0x78a15bc22f04d5 0xd40cf42cd80ce 0x9c6126827085ab 0x2ac10e811d0515)) (q (w 0x35a145c26704d6 0x8bc12c4355816e 0x89a1acc0c306af 0x73c18b4227815a) (w 0x5c00f4315862a 0x19409b40178166 0x76c0d0401f8212 0x6340eb81a08167))) (q (q (w 0x10e0218348831b 0x68611e812b01b5 0xa0ebc21304bd 0x8fc10241db8522) (w 0xa460be815484bf 0x642021c0d10085 0x4a406c4191837e 0x9d4119827681b3)) (q (w 0x9d614780028467 0xa13bc2870005 0xa8404d4003851a 0x26e151809a850f) (w 0x562146c2b302b1 0xaec0ac428f8572 0x56615e81588543 0xa32143c2d9050d))))) (q (q (q (q (w 0xb6c13b428d85b2 0x26e16d809a84ef 0xab214dc2d70535 0xb4400142a385ae) (w 0xa3e168828e8007 0xaba14cc2c70531 0xb1c16042ad858e 0x9d61638274855f)) (q (w 0xa4a150c2c70541 0x802159c0bb0172 0x72c1a14201843e 0xaee05e80d48573) (w 0x38c022812901b9 0x72c0f140458486 0x72e11880d481bb 0x372001c003052d))) (q (q (w 0x22c06b40dd835a 0x90e096813c8117 0x28e05180a504d1 0xafa052c27d0485) (w 0x32a121c179051a 0xc015428d81c6 0xae03980a48007 0x322052c14d04bd)) (q (w 0x6d212fc0e30226 0xa3c14482c30046 0x92c13542978552 0xa04195424b823a) (w 0x9f4198426b84f2 0x99a15ec26b0652 0x5a60e881e502d2 0x35a08ec11d0265)))) (q (q (q (w 0x83418540938126 0x3f607e811c857f 0x1e605a80790279 0x2d6110814b040d) (w 0x32208ec03105e5 0x99a088c2f30222 0x70c19d414b848a 0x3c04b41c3842e)) (q (w 0x2be0578136801f 0x542103c10504ad 0x6fc0ca415182e2 0x116022831482e3) (w 0x672110c17d0455 0x87c13742c18076 0x784119426f8476 0x7040f641e18446))) (q (q (w 0x8ce05b80c28447 0x7aa163c22f01a9 0x47c09841dd83ba 0x2dc08f80d485a3) (w 0x84c13c825c85af 0x640ab425d849a 0x6fc0c7415782fa 0x15600c805485b3)) (q (w 0x35216dc33701ad 0x30a18ac03b066e 0x6f407742b38566 0xfc045808881df) (w 0xa9c15282750536 0x35c006819c8113 0x59c0a4408b807e 0x47c0e78346833b)))))) (q (q (q (q (q (w 0xb3e15182ce8537 0x14a18bc3410335 0x8ec13843298026 0x5141a94271843e) (w 0x5b60b681f08663 0x78a19dc15d0369 0xd4a1a0c1cf00de 0xd0e0b48167045a)) (q (w 0x9c21a3c17503c9 0x8ec100427184f2 0xb7c10582e08403 0xabe15782ca8477) (w 0x13a0b2c16504c5 0x1fc0f8404f8076 0x7c6142817d0382 0x2f601e80bd01ad))) (q (q (w 0x2ba0b6c16d03d9 0x5340c6406b80d6 0x74c13340af847e 0xb1c134414d8492) (w 0x9261588148831b 0x74e0e981d505d5 0x5760f2815d03c5 0x8ae05681750455)) (q (w 0x9d613a829f011d 0xb1e190820b0645 0x592147c28f0585 0x394064416382c6) (w 0x7340e482a882cb 0x37e12080de8393 0x35605b803b01a9 0x522161c1450405)))) (q (q (q (w 0xb6a151c2a90546 0xec0cf42a98076 0x9260ed82488597 0xb5212ac24504a9) (w 0x82610480e1028a 0xb5606b82310581 0xb0216fc03d0335 0xb620e5c03b0396)) (q (w 0xd407042d98312 0x91412b40358236 0xb8604180c081c3 0x302165c1cf0595) (w 0xa1c16443218172 0xdc01c81da850f 0x91c07f82568593 0x2400382d48693))) (q (q (w 0x26c14e42d58076 0x5ac0a5429d811e 0x9c20eac1d50332 0x214063412f825e) (w 0x5f40a9435b8202 0x3fe07f832082a7 0xc8613f82810649 0x4ae11e812b04e5)) (q (w 0x22a01ec03d0575 0x1f417d408b816e 0x8bc060423d80e6 0x64148427384b2) (w 0x40608082ea8523 0x23a15dc3130605 0xf605e803d014e 0x302047c25f061d))))) (q (q (q (q (w 0x28c09840bd8142 0x4c601d804c8147 0x28a047c08f0609 0x86c10140a38242) (w 0xa1e14382108407 0x5f414881a702ad 0x236046829282af 0xca20d3c1450405)) (q (w 0xcfc185420380da 0xa4e17f820d0523 0x3cc04cc0190131 0x36a194c2e50627) (w 0xcfc19340db8252 0x37e07280de864f 0x32a000c0010079 0x87201ec1170062))) (q (q (w 0x19402640cb859e 0xd4c0d3826c822f 0x5ec0ee42cf839e 0x77608f82ce82f7) (w 0xb3e196820b065d 0x81203bc07702ad 0x5161208353028a 0x55e176820b05dd)) (q (w 0xc2c102c20b0619 0xcb6100831085db 0xcd413381690569 0xde01b804c856b) (w 0xaca1aec0390099 0xace1ad80c7010e 0xa840ce81a30331 0x85c0ad41a3855a)))) (q (q (q (w 0x93c1318241016a 0x6141a9421784c2 0x9860e282f2849f 0x922131c34303c9) (w 0x1740f442a18012 0x484080405d85ce 0x61419a80c302d2 0x92c0ae8231045a)) (q (w 0x85a080c1cf028a 0x85e08181e984c2 0x19408b80350265 0xc0410b81e9006b) (w 0x3a08bc3050482 0x3e09b8053015a 0x4ce007806f0611 0xc94195834f0289))) (q (q (w 0x45c07d81330632 0x40418841178402 0xd2080c30900de 0x9e408040358206) (w 0x8b40c282b48203 0x1bc0e7815d028a 0x9e4080831b063a 0x406149811703fa)) (q (w 0x99c08d821b0411 0x73c0a2822d066a 0xc9413581038482 0x40614981170202) (w 0x3c07d827f03d1 0xb9a007c241006a 0x3c030827f037e 0x40414983050602))))))) (q (q (q (q (q (q (w 0x3c07380da801f 0xb9418182930482 0x86c16181ca801f 0xd608f803b031a) (w 0x61c13a40db8632 0x27c07c829c8203 0x13c11980a705aa 0x2dc06280d501ae)) (q (w 0x69c18b409f8076 0x27a08bc2cb01f3 0xec05b80c50126 0x3c0fe804f0602) (w 0x66c0928100801f 0x13e01d831505b6 0x24e0e7803b022d 0x47c0e7833503b9))) (q (q (w 0x3e00782e48203 0x35c08bc00d033d 0x1d41734133807e 0x9c1798145837e) (w 0xc0a0c2c309001e 0x6160c2818d8206 0x69e0c2827f0611 0x67c18b816b0541)) (q (w 0x73c01280290092 0x674127833a8093 0xe416482b1058a 0x7941a0804900a2) (w 0x944081831f00de 0x73c014802703fa 0x612024c00f034e 0x12618080490502)))) (q (q (q (w 0x24c19283210289 0x9c01d82d705f2 0x36e024800f01b6 0x40e14181bf03d9) (w 0x71c08182f705f5 0x144165819f00c2 0x22c003800d0306 0xec06b809104ea)) (q (w 0x1e06a8125016e 0xbd404180810111 0x2dc07d81150182 0x4ec049823c8103) (w 0x46c09281230102 0x7f400380f701aa 0x9c02480d10042 0xa0400780250052))) (q (q (w 0x45c027400781b6 0xc02007c03b05b6 0x29c13a4007800e 0x4bc18840498116) (w 0x1c188404f800e 0x35407a82ba800f 0x9bc08d812d00be 0x1c126827904e2)) (q (w 0xb7a003c301009e 0x1c172404f830e 0x9340eb830a80bf 0x226105830a8103) (w 0x56c18681bb04ba 0x22e0e1812d03c2 0xc02060c201060a 0x81404040d18226))))) (q (q (q (q (w 0xc44040c20101a2 0x56c0c5823881a3 0x3d609681e081b7 0x76a07bc1b103cd) (w 0xd740ac82430022 0x3740138053006e 0x460e781e502ba 0xc1201bc20d05fd)) (q (w 0xbca040c0bf0102 0xc2a06ec2e500ce 0x32c0a44103806e 0xd4c0ff80a902d6) (w 0xcd413682b701a6 0x73c14d811f007e 0x4dc11581e6807f 0x32606483008153))) (q (q (w 0x98a065c28f0369 0x2ac10e40d3839e 0x45e116833504ce 0x6640cd800b0545) (w 0x71401681948017 0x22a016c2fd0286 0xa04068408b8502 0x48e060832a81a3)) (q (w 0xc0c075804100a9 0xaf4091405580c2 0x302092c1cf04a2 0x3061328251057a) (w 0x67c0b381ad052d 0x4b60f281e302ba 0x4b40e4817701ed 0xa2413b8295002a)))) (q (q (q (w 0x27a00ac0050046 0x5ac0ff82490052 0xc5c188400d801a 0x13c1498091001a) (w 0xa7a006c03b033e 0xf2011c149055a 0x61c001403d81ca 0x67c0028009002a)) (q (w 0x26028804d0336 0xae40a681210439 0xc9c1948292809f 0x804045409f8416) (w 0x3de02f82ee8117 0x3da090c0b10129 0x4b604f82930626 0x48e13282790245))) (q (q (w 0xb4c0aa81170661 0x5740ba81a30032 0x98c09981e503c6 0x2dc091832b039e) (w 0x3dc0968319063e 0xb6a04fc293013e 0x532006c03b001a 0x5d406582290436)) (q (w 0x7940f1815d0022 0xc4418081cf04c6 0xa4c12880b10502 0x32008c08b013e) (w 0xc6418f81250182 0x2a2006c09f0022 0x9740eb81a901f6 0x22413c824d0426)))))) (q (q (q (q (q (w 0xd1c1144011801a 0x46c0e38135015a 0xc3410f827104de 0x44126800d04f2) (w 0xb3c01f82c68023 0x226006833f03fa 0x22e174803f05e1 0xcba044c0110111)) (q (w 0xc4204fc323007e 0x4404f83030202 0x202006c00d0112 0x82c148401184f2) (w 0x3b404c82e48103 0x22600682930122 0xc3404980d10655 0x440448303017e))) (q (q (w 0x262044c081001a 0xcb418640a981e2 0x40417840c184ca 0x30404f82930152) (w 0x2260448081001a 0xa4c04480a905d1 0x8c1604089801a 0x5400181870002)) (q (w 0x2400282d5039a 0x94401d804d00a2 0xc0c05f82930122 0x6040800d0112) (w 0xb4c08b804f0015 0x7940ae80390346 0x34c0e783410012 0x1619f82ec8007)))) (q (q (q (w 0x2614983290609 0xc0a005c0a905c9 0x1c00883110126 0x1e0028009008e) (w 0x60400b815102a9 0x260ab823b0032 0x71412e803f0059 0x71412e400d85e6)) (q (w 0x1a400682e30116 0x18403780710012 0x1c0cb82930002 0x1bc02a82e88013) (w 0x400382930012 0xc0c01f832c8003 0x262000c001000e 0x23c02f400781d6))) (q (q (w 0x40028251000e 0x1c02f40098526 0x1e1498001000a 0x37417280030621) (w 0x2fc072803d0132 0x240488251000e 0x4002820103fa 0x1f417340018526)) (q (w 0xe40a3819e8007 0x60008308800f 0x36a004c27f00ed 0x8d411b8141016a) (w 0x37a006c19102e2 0x6fc13f830300ba 0x17c00482928023 0x42004c0050002))))) (q (q (q (q (w 0xb9c030804d0076 0x8400581bf04fe 0x40048293001a 0x6dc0f54001800a) (w 0x4183400583b2 0x6e414180028013 0x62401981908017 0x58c0b6815a801b)) (q (w 0x340df811500fe 0x97c141830705b2 0xc1a005c00b0002 0x2c07480010086) (w 0x3605283068017 0x424180802f019d 0xc0a008c0fb020a 0x25c07580ad05a2))) (q (q (w 0xcb417f80190132 0x441a6830b041a 0x5608f83028023 0x4618680110609) (w 0x4418780010019 0xd341764011861a 0xb94008801783fa 0xc0408980c88033)) (q (w 0x33401881188047 0x474067402d8192 0xb4180402f8602 0x414084802e805b) (w 0x9413b402f81f6 0xf61ab82e08063 0xfe11f814f0165 0xc2021c06d00a5)))) (q (q (q (w 0xcb417640318052 0x13e132834d009b 0x14619980ab0295 0x1aa029c27d01e9) (w 0xd141124055820e 0x17e086833c80bb 0x142034c1ff062d 0xa140014051839e)) (q (w 0x6000830e8007 0x232035c07f0445 0x2dc19c80d7014e 0x4340d9835680db) (w 0x6f4001405f80be 0x1de03e81ee80e3 0x5bc0a9814300b9 0xa1400581ef02e6))) (q (q (w 0x2e0ad807d02fa 0x2e00581b70005 0x3ba02ec0e70241 0x1c4005407d8312) (w 0x1c615581268017 0x42c07080a1018d 0x5e4157821080ff 0x9540f3820302be)) (q (w 0x3ec087828d0042 0x11415f825903e6 0x19c16681d100ba 0x11612282650602) (w 0xc0402ec0e30221 0x6cc02e4045808a 0x1161878301008a 0x10418080e301b1)))))))) (q (q (q (q (q (q (w 0x2c184804505ca 0x38c0d083108017 0x38c01183010016 0x26c038400b8602) (w 0x30c11782068047 0x42c05e82568083 0x17611b8192808b 0xc02019c0bf0065)) (q (w 0x594180406781ca 0xa2401c804a80e3 0x15a00dc01b003a 0x6c02c805b034a) (w 0xa9c15280bb0532 0x42400f80550186 0xc3200dc02700ca 0xfc186401d815e))) (q (q (w 0x740ad401f8312 0x7600b807d003e 0x7e14280b10441 0xbaa01fc0f9033d) (w 0x62c0ad404b82d2 0xb2c034800e80ab 0x3e0e7803b0552 0xb7202bc21b044d)) (q (w 0x12a021c2e50086 0x6bc0d5809d01fa 0x81c03780a3026e 0x12e12281050696) (w 0x15e09a805704d1 0xbfa001c1bf0005 0x7c01b405981e6 0xc1a6830b0432)))) (q (q (q (w 0x6c03840038282 0x3f416e82f30232 0xc1c030807b00ea 0xc141288019003a) (w 0x5ec0ad401b8006 0x5402b4005800a 0x28c00280610036 0x914081834b0352)) (q (w 0xc182802f02fa 0x40a082510432 0x74183804f0622 0x341764001869a) (w 0xdc19480188007 0x24c0c640058616 0xc002804d05da 0x61a680010612))) (q (q (w 0x7dc00481970005 0x102002c30f0002 0x9140514009820a 0x5605882fe801b) (w 0xbfa00dc0e705fd 0x25417f401d80ce 0x5400b801100b2 0xc2a008c0470032)) (q (w 0x4400bc20d069a 0x65c1a680028023 0xd2c0ef83108007 0x6540d48005021a) (w 0x40f8803305e6 0x5fc16e40198022 0x4c4030806303de 0xd2c188812b0606))))) (q (q (q (q (w 0x174013810d0352 0x1ac01982f3032a 0x400282850032 0xc183801105ca) (w 0x7e08283588033 0xbcc0ca80270352 0xb9400080050066 0x9e00c83050022)) (q (w 0xa1c15980070515 0xc4400681d503a6 0x2e403a82e704f6 0x28412981610462) (w 0x7c00480c3018e 0x9c0e081950042 0x400c8305020a 0xc1c002801105ca))) (q (q (w 0x6c09f40078006 0xc0c0418129002a 0xc0a004c233018e 0xb9408d812901aa) (w 0x3600183070022 0x5416e80130085 0xd6407d813d00f2 0x3402f82f300e6)) (q (w 0x4e002801105ca 0x3ec09e80170029 0x3402f82f300e6 0xc24002801105ca) (w 0x1241aa4019800e 0x7e01d80d500da 0x5409f801b0606 0x2840fd830b007a)))) (q (q (q (w 0x96c1168247041e 0x9400c827304b2 0x1cc00680130052 0xb9402f82f30002) (w 0xc18380050022 0x7a009c0070612 0x24181822d004a 0x4fc07d801b04ae)) (q (w 0x540fa83490056 0x1cc0428083010e 0x9f4006805f05e6 0xc1c002801105ca) (w 0x2600383090006 0x7ec0c7821500a9 0x6a400080090616 0x2613e801300a6))) (q (q (w 0x3ec00d83510605 0x9f400a802b027e 0x34004801700e6 0x44172805f05e6) (w 0x260038309000a 0x26c01c83370089 0x3c09382ab0062 0xccc02882450052)) (q (w 0x1fc011400d839e 0x3fc00b800d018a 0xc440e7833300a2 0x1c18483050012) (w 0x441728003060e 0x7d4070400d800a 0xc0c00d813901f6 0x7e41858087001e)))))) (q (q (w 0xccc08d8001002a 0x2418881cf00e6 0x17c1798003060e 0xb940038309000a) (w 0xc1400680170022 0x12c0fc804c8013 0xc2400080050012 0x1e00882e5000e)) (q (w 0x71c0be828500ed 0xd401f8309060a 0xc183803b0126 0xb2001c01105ca) (w 0xc181800b003a 0x5c105830d065a 0xc2c003800504a2 0x103f2)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1885733 : (runProg 5 (evenMask 217) (s1885733,get4 s1885733 0) p1885733).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H4 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h52 h58 h59 h60 h64 h79 h81 h100 h106 h108 h120 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u15 := (R u79 Z724 79)
  have u17 := (R u81 Z830 81)
  have u21 := Z1042
  have u85 := Z1043
  have u86 := (R u85 (R u81 Z1061 81) 85)
  have u93 := (R u85 (R u81 Z1069 81) 85)
  have u36 := (R u100 Z1818 100)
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
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u33 := (R u81 Z3991 81)
  have u97 := (R u81 Z3992 81)
  have u53 := (R u81 Z4007 81)
  have u117 := (R u81 Z4008 81)
  have u82 := (R u85 (R u81 (R u65 Z862 65) 81) 85)
  have u83 := (R u85 (R u81 (R u65 Z868 65) 81) 85)
  have u89 := (R u85 (R u81 (R u65 Z873 65) 81) 85)
  have u113 := (R u85 (R u81 (R u65 Z875 65) 81) 85)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have good : Claims4 f s1885733 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z2642 u83 83) u113 113) u116 116),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z894,(R u120 Z3305 120),Z894,Z894⟩,⟨Z1511,(R u81 Z3984 81),Z1511,Z1511⟩,(R u120 (R u100 Z2056 100) 120)⟩,⟨⟨Z459,(R u120 Z2838 120),Z459,Z459⟩,⟨(R u21 Z1083 21),Z3517,(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨Z1562,Z4057,Z1562,Z1562⟩,(R Z2217 u108 108)⟩,⟨⟨(R u79 Z544 79),(R u121 Z3040 121),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z3694,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩,(R u106 (R u100 Z1749 100) 106),(R u106 Z2368 106)⟩,⟨⟨Z777,(R Z3207 u122 122),Z777,Z777⟩,⟨(R (R Z1393 u83 83) u89 89),Z3911,(R (R Z1393 u83 83) u89 89),(R (R Z1393 u83 83) u89 89)⟩,(R u37 Z1913 37),(R u79 Z2428 79)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z2646 u83 83) u113 113),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z906 u17 17),Z3321,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨Z1516,(R u81 Z4000 81),Z1516,Z1516⟩,(R u121 (R u106 Z2093 106) 121)⟩,⟨⟨Z473,(R u120 (R Z2910 u116 116) 120),Z473,Z473⟩,⟨(R u21 Z1142 21),Z3525,(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨(R u79 Z1585 79),Z4077,(R u79 Z1585 79),(R u79 Z1585 79)⟩,Z2329⟩,⟨⟨Z567,(R u57 Z3117 57),Z567,Z567⟩,⟨(R (R (R Z1336 u82 82) u89 89) u122 122),Z3810,(R (R (R Z1336 u82 82) u89 89) u122 122),(R (R (R Z1336 u82 82) u89 89) u122 122)⟩,(R (R Z1788 u33 33) u36 36),Z2383⟩,⟨⟨Z793,(R (R (R Z3233 u59 59) u64 64) u191 191),Z793,Z793⟩,⟨Z1426,Z3924,Z1426,Z1426⟩,(R u37 Z1961 37),(R Z2482 u108 108)⟩⟩,⟨⟨⟨Z152,(R (R Z2776 u53 53) u56 56),Z152,Z152⟩,⟨Z989,Z3327,Z989,Z989⟩,⟨Z1538,(R u81 Z4016 81),Z1538,Z1538⟩,(R (R (R u106 Z2166 106) u108 108) u122 122)⟩,⟨⟨(R u106 Z504 106),(R u57 Z2928 57),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u120 Z1226 120),Z3651,(R u120 Z1226 120),(R u120 Z1226 120)⟩,⟨(R (R (R Z1628 u28 28) u64 64) u160 160),Z4167,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z1628 u28 28) u64 64) u160 160)⟩,Z2344⟩,⟨⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z3158,(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨Z1341,Z3823,Z1341,Z1341⟩,(R (R Z1817 u67 67) u97 97),Z2390⟩,⟨⟨Z797,Z3259,Z797,Z797⟩,⟨Z1434,Z3939,Z1434,Z1434⟩,(R u101 Z1997 101),(R Z2487 u108 108)⟩⟩,⟨⟨⟨(R u100 Z187 100),(R (R Z2804 u86 86) u117 117),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R (R (R Z1039 u82 82) u83 83) u116 116),Z3447,(R (R (R Z1039 u82 82) u83 83) u116 116),(R (R (R Z1039 u82 82) u83 83) u116 116)⟩,⟨(R (R Z1550 u86 86) u93 93),Z4035,(R (R Z1550 u86 86) u93 93),(R (R Z1550 u86 86) u93 93)⟩,(R (R (R Z2191 u44 44) u59 59) u171 171)⟩,⟨⟨Z521,(R (R u121 (R (R Z2945 u89 89) u113 113) 121) u122 122),Z521,Z521⟩,⟨(R u57 Z1242 57),Z3666,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z1653,Z2358⟩,⟨⟨(R Z692 u142 142),(R (R (R Z3181 u58 58) u64 64) u190 190),(R Z692 u142 142),(R Z692 u142 142)⟩,⟨(R (R Z1388 u83 83) u89 89),Z3866,(R (R Z1388 u83 83) u89 89),(R (R Z1388 u83 83) u89 89)⟩,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u79 Z2412 79)⟩,⟨⟨(R u79 Z811 79),(R u120 Z3292 120),(R u79 Z811 79),(R u79 Z811 79)⟩,⟨(R u21 Z1449 21),Z3946,(R u21 Z1449 21),(R u21 Z1449 21)⟩,(R (R Z2034 u36 36) u56 56),(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R Z2643 u83 83) u113 113) u116 116),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z898,Z3306,Z898,Z898⟩,⟨Z1512,(R u81 Z3986 81),Z1512,Z1512⟩,Z2064⟩,⟨⟨Z460,(R u120 Z2840 120),Z460,Z460⟩,⟨(R u21 Z1131 21),Z3519,(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨Z1566,Z4058,Z1566,Z1566⟩,(R u37 Z2281 37)⟩,⟨⟨Z548,(R u121 Z3041 121),Z548,Z548⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z3746,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩,(R u106 (R u100 Z1752 100) 106),(R u106 Z2372 106)⟩,⟨⟨Z788,(R Z3210 u122 122),Z788,Z788⟩,⟨Z1421,Z3918,Z1421,Z1421⟩,(R u101 Z1936 101),(R (R (R Z2458 u44 44) u64 64) u176 176)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u60 (R u52 Z2649 52) 60),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z944,Z3322,Z944,Z944⟩,⟨Z1518,(R u81 Z4002 81),Z1518,Z1518⟩,(R u121 (R u106 Z2096 106) 121)⟩,⟨⟨(R Z484 u42 42),(R u120 (R Z2911 u116 116) 120),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u21 Z1144 21),Z3608,(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨Z1586,Z4078,Z1586,Z1586⟩,Z2332⟩,⟨⟨(R (R Z586 u28 28) u140 140),(R u57 Z3118 57),(R (R Z586 u28 28) u140 140),(R (R Z586 u28 28) u140 140)⟩,⟨(R (R Z1337 u89 89) u122 122),Z3816,(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,(R u100 Z1797 100),Z2385⟩,⟨⟨Z794,(R (R (R Z3234 u59 59) u64 64) u191 191),Z794,Z794⟩,⟨Z1428,Z3925,Z1428,Z1428⟩,(R u37 Z1970 37),(R Z2483 u108 108)⟩⟩,⟨⟨⟨Z158,(R u120 Z2790 120),Z158,Z158⟩,⟨Z992,Z3328,Z992,Z992⟩,⟨Z1539,Z4019,Z1539,Z1539⟩,(R (R (R u106 Z2167 106) u108 108) u122 122)⟩,⟨⟨(R (R Z506 u66 66) u73 73),(R u121 Z2935 121),(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u120 Z1227 120),Z3661,(R u120 Z1227 120),(R u120 Z1227 120)⟩,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2345⟩,⟨⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z3166,(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),Z3824,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩,(R (R (R u100 Z1865 100) u108 108) u116 116),Z2394⟩,⟨⟨(R u79 Z806 79),Z3260,(R u79 Z806 79),(R u79 Z806 79)⟩,⟨Z1437,(R u81 Z3942 81),Z1437,Z1437⟩,(R u101 Z1998 101),Z2541⟩⟩,⟨⟨⟨Z258,Z2806,Z258,Z258⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z3491,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1553,Z4041,Z1553,Z1553⟩,(R (R (R Z2193 u44 44) u59 59) u171 171)⟩,⟨⟨Z522,(R u121 Z3036 121),Z522,Z522⟩,⟨(R u57 Z1245 57),Z3668,(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z1655,(R u106 Z2361 106)⟩,⟨⟨(R Z697 u142 142),(R (R (R Z3184 u58 58) u64 64) u190 190),(R Z697 u142 142),(R Z697 u142 142)⟩,⟨(R (R Z1389 u83 83) u89 89),Z3868,(R (R Z1389 u83 83) u89 89),(R (R Z1389 u83 83) u89 89)⟩,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2413⟩,⟨⟨(R u79 Z812 79),(R u120 Z3298 120),(R u79 Z812 79),(R u79 Z812 79)⟩,⟨Z1500,Z3952,Z1500,Z1500⟩,(R u100 Z2042 100),(R (R (R Z2592 u82 82) u113 113) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R (R Z2644 u83 83) u113 113) u116 116),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z901,(R u120 Z3310 120),Z901,Z901⟩,⟨Z1513,(R u81 Z3988 81),Z1513,Z1513⟩,(R u57 Z2076 57)⟩,⟨⟨Z462,(R u120 (R Z2906 u116 116) 120),Z462,Z462⟩,⟨(R u21 Z1133 21),Z3521,(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨Z1571,Z4070,Z1571,Z1571⟩,(R u37 Z2285 37)⟩,⟨⟨(R u79 Z557 79),(R u57 Z3106 57),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z3749,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,Z1765,(R u106 Z2374 106)⟩,⟨⟨Z789,Z3211,Z789,Z789⟩,⟨Z1422,(R u81 Z3921 81),Z1422,Z1422⟩,(R u101 Z1937 101),(R (R (R Z2460 u44 44) u64 64) u176 176)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u60 (R u52 Z2662 52) 60),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z956,Z3323,Z956,Z956⟩,⟨Z1519,(R u81 Z4004 81),Z1519,Z1519⟩,(R u121 Z2102 121)⟩,⟨⟨(R u106 Z498 106),(R u57 Z2924 57),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1182,Z3645,Z1182,Z1182⟩,⟨(R u79 Z1589 79),Z4147,(R u79 Z1589 79),(R u79 Z1589 79)⟩,Z2333⟩,⟨⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u121 Z3132 121),(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨(R (R (R Z1338 u82 82) u89 89) u122 122),Z3820,(R (R (R Z1338 u82 82) u89 89) u122 122),(R (R (R Z1338 u82 82) u89 89) u122 122)⟩,(R u100 Z1799 100),Z2387⟩,⟨⟨Z795,(R (R (R Z3236 u59 59) u64 64) u191 191),Z795,Z795⟩,⟨Z1431,Z3932,Z1431,Z1431⟩,(R u101 Z1986 101),(R Z2484 u108 108)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R u120 Z2791 120),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R (R Z1037 u82 82) u83 83) u116 116),Z3352,(R (R (R Z1037 u82 82) u83 83) u116 116),(R (R (R Z1037 u82 82) u83 83) u116 116)⟩,⟨Z1542,Z4024,Z1542,Z1542⟩,(R (R (R u106 Z2169 106) u108 108) u122 122)⟩,⟨⟨Z512,(R u121 Z2937 121),Z512,Z512⟩,⟨(R u120 Z1228 120),Z3663,(R u120 Z1228 120),(R u120 Z1228 120)⟩,(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2354 u42 42)⟩,⟨⟨(R Z616 u108 108),(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),Z3825,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩,(R (R (R u100 Z1869 100) u108 108) u116 116),Z2399⟩,⟨⟨(R u79 Z807 79),Z3261,(R u79 Z807 79),(R u79 Z807 79)⟩,⟨(R Z1443 u124 124),Z3943,(R Z1443 u124 124),(R Z1443 u124 124)⟩,Z2011,(R u52 Z2554 52)⟩⟩,⟨⟨⟨Z365,(R (R Z2829 u53 53) u56 56),Z365,Z365⟩,⟨(R u21 Z1080 21),Z3500,(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨Z1557,Z4049,Z1557,Z1557⟩,(R (R (R Z2194 u44 44) u59 59) u171 171)⟩,⟨⟨Z528,(R u121 Z3038 121),Z528,Z528⟩,⟨(R u57 Z1251 57),Z3670,(R u57 Z1251 57),(R u57 Z1251 57)⟩,Z1656,(R u106 Z2366 106)⟩,⟨⟨(R u79 Z757 79),(R Z3205 u122 122),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1390 u89 89),(R u81 Z3899 81),(R Z1390 u89 89),(R Z1390 u89 89)⟩,(R u37 Z1907 37),(R u79 Z2417 79)⟩,⟨⟨(R u79 Z813 79),(R u120 Z3299 120),(R u79 Z813 79),(R u79 Z813 79)⟩,⟨Z1504,Z3960,Z1504,Z1504⟩,(R u120 (R u100 Z2054 100) 120),Z2594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R (R Z2645 u83 83) u116 116),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z903,Z3319,Z903,Z903⟩,⟨Z1515,(R u81 Z3998 81),Z1515,Z1515⟩,(R u57 Z2080 57)⟩,⟨⟨Z471,(R u120 (R Z2908 u116 116) 120),Z471,Z471⟩,⟨(R u21 Z1140 21),Z3524,(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨(R Z1574 u15 15),Z4071,(R Z1574 u15 15),(R Z1574 u15 15)⟩,(R u101 Z2304 101)⟩,⟨⟨Z565,(R u57 Z3112 57),Z565,Z565⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z3756,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩,Z1785,Z2382⟩,⟨⟨Z790,(R (R (R Z3232 u59 59) u64 64) u191 191),Z790,Z790⟩,⟨Z1425,Z3922,Z1425,Z1425⟩,(R u37 Z1959 37),(R (R (R Z2461 u44 44) u64 64) u176 176)⟩⟩,⟨⟨⟨Z141,Z2753,Z141,Z141⟩,⟨(R Z959 u17 17),Z3325,(R Z959 u17 17),(R Z959 u17 17)⟩,⟨Z1520,(R u81 Z4014 81),Z1520,Z1520⟩,(R (R (R u106 Z2164 106) u108 108) u122 122)⟩,⟨⟨(R u106 Z501 106),(R u57 Z2925 57),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1196,Z3649,Z1196,Z1196⟩,⟨(R u79 Z1598 79),Z4153,(R u79 Z1598 79),(R u79 Z1598 79)⟩,Z2343⟩,⟨⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u121 Z3137 121),(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨(R (R (R Z1339 u82 82) u89 89) u122 122),Z3821,(R (R (R Z1339 u82 82) u89 89) u122 122),(R (R (R Z1339 u82 82) u89 89) u122 122)⟩,Z1808,Z2388⟩,⟨⟨Z796,Z3258,Z796,Z796⟩,⟨Z1432,Z3933,Z1432,Z1432⟩,(R u101 Z1995 101),(R Z2486 u108 108)⟩⟩,⟨⟨⟨Z184,(R u120 Z2793 120),Z184,Z184⟩,⟨(R (R (R Z1038 u82 82) u83 83) u116 116),Z3417,(R (R (R Z1038 u82 82) u83 83) u116 116),(R (R (R Z1038 u82 82) u83 83) u116 116)⟩,⟨Z1545,Z4033,Z1545,Z1545⟩,Z2170⟩,⟨⟨Z516,(R u121 Z2940 121),Z516,Z516⟩,⟨(R u57 Z1239 57),Z3665,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u106 Z2356 106)⟩,⟨⟨(R (R Z644 u5 5) u15 15),(R (R (R Z3180 u58 58) u64 64) u190 190),(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),Z3854,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩,(R (R (R u100 Z1870 100) u108 108) u116 116),Z2409⟩,⟨⟨(R u79 Z810 79),Z3262,(R u79 Z810 79),(R u79 Z810 79)⟩,⟨(R Z1444 u124 124),Z3944,(R Z1444 u124 124),(R Z1444 u124 124)⟩,Z2026,(R (R (R Z2588 u113 113) u116 116) u122 122)⟩⟩,⟨⟨⟨Z404,(R u120 Z2837 120),Z404,Z404⟩,⟨(R u21 Z1081 21),Z3505,(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨Z1560,Z4050,Z1560,Z1560⟩,(R (R (R Z2195 u44 44) u59 59) u171 171)⟩,⟨⟨Z532,(R u121 Z3039 121),Z532,Z532⟩,⟨Z1288,Z3689,Z1288,Z1288⟩,Z1657,(R u106 Z2367 106)⟩,⟨⟨(R u79 Z769 79),(R Z3206 u122 122),(R u79 Z769 79),(R u79 Z769 79)⟩,⟨(R (R Z1391 u83 83) u89 89),Z3910,(R (R Z1391 u83 83) u89 89),(R (R Z1391 u83 83) u89 89)⟩,(R u37 Z1908 37),(R u79 Z2418 79)⟩,⟨⟨Z819,(R u120 Z3304 120),Z819,Z819⟩,⟨Z1507,(R u81 Z3982 81),Z1507,Z1507⟩,(R u100 Z2055 100),Z2613⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1885733 ok1885733)
