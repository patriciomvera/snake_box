import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1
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
private def s2755667 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1638467) (lf 155653) (lf 155653)) (lf 4362477585) (lf 14295802005) (lf 3350935)) (node (node (lf 113811198828687) (lf 139653412798566) (lf 113811198828687) (lf 113811198828687)) (lf 68723570745373) (lf 105785658223678075989245982) (lf 3342661)) (node (lf 1286173) (lf 565315) (lf 876643) (lf 3506547)) (node (lf 3691307015) (lf 7315497029) (lf 16712130775) (lf 117658348077086))) (node (node (node (lf 9463472261) (lf 16644595832) (lf 9463472261) (lf 9463472261)) (lf 12550840499) (lf 123709622509781) (lf 3440925)) (node (lf 99516339626131) (lf 139100905971869) (lf 140202699514015) (lf 3391829)) (node (lf 8191210140627843072142) (lf 125908377215173) (lf 139104127590573) (lf 3383707)) (node (lf 162730271342600) (lf 16040730831) (lf 17114833147) (lf 15301640227))) (node (node (node (lf 10134560903) (lf 123159530176596) (lf 10134560903) (lf 10134560903)) (lf 1396149973036613654) (lf 15101288661) (lf 3326251)) (node (lf 5838921751) (lf 69823216672799) (lf 1876069) (lf 3318163)) (node (lf 88521357631633) (lf 127008023109831) (lf 1958065) (lf 117657408552976)) (node (lf 7315365933) (lf 123709085573265) (lf 8523735135) (lf 12080472116))) (node (node (node (lf 79174032212100) (lf 126458870415456) (lf 79174032212100) (lf 79174032212100)) (lf 4094124083) (lf 1008926177527169180) (lf 3506487)) (node (lf 153933775552520) (lf 140200551833759) (lf 16040911047) (lf 3457383)) (node (lf 1351717) (lf 745539) (lf 2056403) (lf 117658213859356)) (node (lf 4228243495) (lf 6107619411) (lf 8523817025) (lf 136351656640566)))) (node (node (node (node (lf 1204357) (lf 14362001475) (lf 1204357) (lf 1204357)) (lf 11879702673) (lf 1540282755446358086) (lf 3383707)) (node (node (lf 6493974569610265067656) (lf 16913358972) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 139101174472891) (lf 123710025162959) (lf 3342663)) (node (lf 1302559) (lf 1614019) (lf 1925347) (lf 3408249)) (node (lf 56628540137479) (lf 1679557) (lf 17114783927) (lf 10604077086))) (node (node (node (lf 11074183301) (lf 17047249022) (lf 11074183301) (lf 11074183301)) (lf 837769598330101906) (lf 136904298930391) (lf 3522847)) (node (lf 810733704834072708) (lf 9298010295745849426076) (lf 6510338081) (lf 3539285)) (node (lf 53328528793629) (lf 8412634141899923931268) (lf 69826438291535) (lf 3178881)) (node (lf 876589) (lf 13893165199) (lf 17114816699) (lf 16912449571))) (node (node (node (lf 11208351879) (lf 136353669906516) (lf 11208351879) (lf 11208351879)) (lf 12282290327) (lf 14698586269) (lf 3244337)) (node (lf 84023517546408279781031942) (lf 140200686117051) (lf 1603336999258325028) (lf 3490145)) (node (lf 123705863954577) (lf 8486466157489704943750) (lf 811091) (lf 15771762704)) (node (lf 12684992677) (lf 114912724066449) (lf 69826438225983) (lf 139650057355316))) (node (node (node (lf 95117487743109) (lf 138553498501216) (lf 95117487743109) (lf 95117487743109)) (lf 12819325083) (lf 53332690034719) (lf 3326269)) (node (lf 18790744072) (lf 4362592289) (lf 16711999717) (lf 3195245)) (node (lf 6778429477) (lf 1679555) (lf 16980582645) (lf 10469859356)) (node (lf 7449600047) (lf 14698586323) (lf 8389402689) (lf 13087801408)))) (node (node (node (node (lf 1597587) (lf 15301640259) (lf 1597587) (lf 1597587)) (lf 12953460881) (lf 122610110881943) (lf 3162391)) (node (node (lf 7674638256168252850312) (lf 139654620758136) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 106115557138605) (lf 123710025097375) (lf 3293515)) (node (lf 105014166282391) (lf 1613893) (lf 68726792429613) (lf 3539321)) (node (lf 100067236438150) (lf 1695823) (lf 2039929) (lf 139648580960286))) (node (node (node (lf 1105927) (lf 15302459492) (lf 1105927) (lf 1105927)) (lf 169328817643570) (lf 1117012018962530504) (lf 3457321)) (node (lf 2080563219) (lf 35738356244511) (lf 123710025179297) (lf 3490135)) (node (lf 2214830097) (lf 56630151012359) (lf 17114718415) (lf 85771570872336)) (node (lf 1433773) (lf 8781650092566125265038) (lf 1711436586065690684) (lf 12080144436))) (node (node (node (lf 13356032135) (lf 125358687682646) (lf 13356032135) (lf 13356032135)) (lf 16711688375) (lf 15101239453) (lf 3391797)) (node (lf 100615985488007) (lf 106115691307167) (lf 15369543845) (lf 3375461)) (node (lf 123708011454621) (lf 7969930299079227113608) (lf 2023669) (lf 86871887822876)) (node (lf 15906349229) (lf 15101206729) (lf 1148555360443547838) (lf 13423263798))) (node (node (node (lf 918820095555379332) (lf 15772450916) (lf 918820095555379332) (lf 918820095555379332)) (lf 33539064504349) (lf 69825498701903) (lf 3350935)) (node (lf 50029859659795) (lf 12953575601) (lf 16711999689) (lf 3162479)) (node (lf 99517413499013) (lf 1794255) (lf 16980549845) (lf 10603487262)) (node (lf 11745419407) (lf 14698569875) (lf 3162371) (lf 123158187999296)))) (node (node (node (node (lf 2483101701) (lf 876611) (lf 2483101701) (lf 2483101701)) (lf 3959873587) (lf 9076798002144061571222) (lf 3473689)) (node (lf 5570224147) (lf 139101174472877) (lf 140202699612319) (lf 3244369)) (node (lf 7010483411371519295630) (lf 11953868503918561476612) (lf 15906676909) (lf 3416479)) (node (lf 2617548809) (lf 7449731143) (lf 8523849851) (lf 1597475))) (node (node (node (lf 2617434119) (lf 16644636792) (lf 2617434119) (lf 2617434119)) (lf 1499191) (lf 1827035) (lf 3195179)) (node (lf 3691241495) (lf 34638576148511) (lf 6913040483) (lf 3162463)) (node (lf 53330676293661) (lf 118211393167559) (lf 140203773452463) (lf 105562780467216)) (node (lf 1417261) (lf 123709085573321) (lf 16980549821) (lf 117659824472116))) (node (node (node (lf 73733) (lf 136353804124246) (lf 73733) (lf 73733)) (lf 16644571318) (lf 16980287693) (lf 3522869)) (node (lf 819742003734659206) (lf 140200551866551) (lf 1612349146651181094) (lf 3539301)) (node (lf 303139) (lf 876621) (lf 2056439) (lf 10469531676)) (node (lf 3288719399) (lf 1728595) (lf 8523849849) (lf 125356540198966))) (node (node (node (lf 87420906365063) (lf 15435915366) (lf 87420906365063) (lf 87420906365063)) (lf 68723839311901) (lf 52232909938719) (lf 3178821)) (node (lf 120409073901723) (lf 106115557105825) (lf 2040009) (lf 3342703)) (node (lf 125356406513796) (lf 1053962173398220994) (lf 16443416757) (lf 10603749406)) (node (lf 8781505959783715618958) (lf 186922681647172) (lf 3252619) (lf 15772155968))))) (node (node (node (node (node (lf 286727) (lf 1638595) (lf 286727) (lf 286727)) (lf 11215908654132681342992) (lf 9002984002601856041108) (lf 3416479)) (node (node (lf 783713206245908614) (lf 16643981419) (lf 783713206245908614) (lf 783713206245908614)) (lf 95509714830349899919622172) (lf 123710025195735) (lf 3162439)) (node (lf 1279055281669775386) (lf 581699) (lf 1007723) (lf 3539315)) (node (lf 6912663591) (lf 5167947789) (lf 16712130743) (lf 123155906297886))) (node (node (node (lf 10000343173) (lf 16912449603) (lf 10000343173) (lf 10000343173)) (lf 12148170899) (lf 119311441764553) (lf 3490077)) (node (lf 117110136283283) (lf 139100905906333) (lf 8265145767599913156766) (lf 3424597)) (node (lf 1318945) (lf 117111478853765) (lf 130307497500845) (lf 3408255)) (node (lf 162730942447624) (lf 14027448463) (lf 16980599003) (lf 15435874339))) (node (node (node (lf 11208302727) (lf 125358553464916) (lf 11208302727) (lf 11208302727)) (lf 11437260579116744491030) (lf 16980386011) (lf 3440943)) (node (lf 47832446984211) (lf 96114251527134608856825886) (lf 59930162274341) (lf 3342687)) (node (lf 106113677910173) (lf 118211393151111) (lf 130857723101360) (lf 123154966773776)) (node (lf 7315234829) (lf 14027448465) (lf 8523735103) (lf 15772057652))) (node (node (node (lf 109960357789828) (lf 15033262176) (lf 109960357789828) (lf 109960357789828)) (lf 8254906427) (lf 1135026967093543068) (lf 3522871)) (node (lf 18790744086) (lf 140200551768223) (lf 131407143297191) (lf 3506535)) (node (lf 3557138469) (lf 876635) (lf 2056371) (lf 123155772080156)) (node (lf 3154436111) (lf 5839151123) (lf 8523620417) (lf 138550679928886)))) (node (node (node (node (lf 1597573) (lf 14362894422) (lf 1597573) (lf 1597573)) (lf 106114751766673) (lf 1540282755446358038) (lf 3490055)) (node (node (lf 7674566190327676371080) (lf 17046683755) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 103916399665309) (lf 140202833862871) (lf 3162443)) (node (lf 34636696870935) (lf 1630403) (lf 2056427) (lf 3449251)) (node (lf 88859811120685952352403462) (lf 1941709) (lf 16577781975) (lf 15771877406))) (node (node (node (lf 13221666949) (lf 14228717652) (lf 13221666949) (lf 13221666949)) (lf 1482805) (lf 123709622493385) (lf 3162407)) (node (lf 954862087519248530) (lf 9298023808193998979228) (lf 1585320401457250336) (lf 3359063)) (node (lf 2214846481) (lf 8412670172895966150788) (lf 69826438291503) (lf 3244417)) (node (lf 385059) (lf 16040845519) (lf 16846119099) (lf 17046683683))) (node (node (node (lf 13355835527) (lf 138552693194836) (lf 13355835527) (lf 13355835527)) (lf 9076653868811560468630) (lf 16980336797) (lf 3260721)) (node (lf 100615985488019) (lf 106115691372719) (lf 13134568224772871192612) (lf 3514795)) (node (lf 123708011454623) (lf 14564270279) (lf 811059) (lf 136349106503696)) (node (lf 11611185293) (lf 15101206733) (lf 14093884496544365527102) (lf 105565330604086))) (node (node (node (lf 95118293082253) (lf 139653010145376) (lf 95118293082253) (lf 95118293082253)) (lf 9224227824150620029082) (lf 53332690001999) (lf 3162431)) (node (lf 17044376608787) (lf 4362575905) (lf 15504023753) (lf 3244397)) (node (lf 6778298373) (lf 1794253) (lf 16712114389) (lf 136349911810076)) (node (lf 91277957943850287122137102) (lf 14295916691) (lf 8120967233) (lf 13423345728)))) (node (node (node (node (lf 106662426886276) (lf 15302418532) (lf 106662426886276) (lf 106662426886276)) (lf 3691421747) (lf 122609976533143) (lf 3277079)) (node (node (lf 7674638256168252833928) (lf 139654889193596) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106115557138589) (lf 140202833862815) (lf 3342667)) (node (lf 122606352326807) (lf 55531042086981) (lf 13429720636300764741676) (lf 3187075)) (node (lf 126455515504774) (lf 5436465223) (lf 3080313) (lf 12080021539))) (node (node (node (lf 1543577607) (lf 15436677222) (lf 1543577607) (lf 1543577607)) (lf 169328347856932) (lf 1117015867454554312) (lf 3506473)) (node (lf 3691175955) (lf 35738356211759) (lf 15101272273) (lf 3539287)) (node (lf 4362346525) (lf 56630687883271) (lf 17114718383) (lf 86871082516496)) (node (lf 1532077) (lf 1712209) (lf 16980599021) (lf 13087703092))) (node (node (node (lf 7305658333200028598407) (lf 126458199326806) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16711688373) (lf 16980385997) (lf 3424565)) (node (lf 118208171532423) (lf 140200686117039) (lf 9003074083391570215076) (lf 3391845)) (node (lf 123708011454609) (lf 647245) (lf 2056437) (lf 98966515908636)) (node (lf 15906218125) (lf 123709085524113) (lf 1148555359906676926) (lf 116560447045686))) (node (node (node (lf 918828892453707908) (lf 136354743648356) (lf 918828892453707908) (lf 918828892453707908)) (lf 35738221977629) (lf 53332689936415) (lf 3375425)) (node (lf 87421711769747) (lf 12953575585) (lf 2040037) (lf 3211631)) (node (lf 125906229502117) (lf 1925327) (lf 16980549813) (lf 98966650126366)) (node (lf 16040452263) (lf 1744981) (lf 3187075) (lf 125357211287616)))) (node (node (node (node (lf 4630585349) (lf 1925187) (lf 4630585349) (lf 4630585349)) (lf 3691405331) (lf 9076770979996205891734) (lf 3490073)) (node (lf 10134659219) (lf 139101174472861) (lf 140202699579599) (lf 3293521)) (node (lf 8191075032088930599054) (lf 11953940561512599404548) (lf 16980484301) (lf 3441021)) (node (lf 3288653833) (lf 7449862223) (lf 8389615707) (lf 1638435))) (node (node (node (lf 4764917767) (lf 16913072252) (lf 4764917767) (lf 4764917767)) (lf 1396149973036711974) (lf 1794259) (lf 3244331)) (node (lf 5838725143) (lf 69823216705591) (lf 106993846205060452603936802) (lf 3211615)) (node (lf 4362346513) (lf 113812943986823) (lf 140203773255855) (lf 13087408144)) (node (lf 3288703013) (lf 14027448521) (lf 16980484285) (lf 123157382692916))) (node (node (node (lf 139273) (lf 138552827412566) (lf 139273) (lf 139273)) (lf 16644571316) (lf 14295867549) (lf 3359031)) (node (lf 963857191810515078) (lf 140200551866527) (lf 13208364209366475784230) (lf 3359079)) (node (lf 319523) (lf 647235) (lf 2023635) (lf 13087506460)) (node (lf 4228259887) (lf 5839167571) (lf 8523849825) (lf 126456051843126))) (node (node (node (lf 113809185431687) (lf 15772467302) (lf 113809185431687) (lf 113809185431687)) (lf 33538661785629) (lf 69825364451359) (lf 3195205)) (node (lf 981871590655615122) (lf 12953460897) (lf 136354878750920) (lf 3482023)) (node (lf 1368103) (lf 1679437) (lf 9298276040562678857908) (lf 13087522846)) (node (lf 1450033) (lf 186922681647172) (lf 3260675) (lf 136352327729216))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14227767363) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 106114751783057) (lf 1761367) (lf 3514795)) (node (node (lf 927837190414786694) (lf 16644923512) (lf 927837190414786694) (lf 927837190414786694)) (lf 106115557187765) (lf 140202833862875) (lf 3211591)) (node (lf 1279055281669775372) (lf 680003) (lf 1941739) (lf 3252619)) (node (lf 6912532487) (lf 7315496973) (lf 17114783975) (lf 125354929586206))) (node (node (node (lf 13221568645) (lf 16913031292) (lf 13221568645) (lf 13221568645)) (lf 12550856883) (lf 136903762043093) (lf 3522845)) (node (lf 99516339626117) (lf 7084401006900703232156) (lf 9371954918371161129118) (lf 3473749)) (node (lf 2214846493) (lf 125908377247941) (lf 9298226494919463764140) (lf 3441023)) (node (lf 162730942431240) (lf 14966972615) (lf 16980598971) (lf 1925155))) (node (node (node (lf 13355786375) (lf 126458065109076) (lf 13355786375) (lf 13355786375)) (lf 12282388631) (lf 15101288605) (lf 3178801)) (node (lf 47832447049751) (lf 106115691405495) (lf 1603340847750594628) (lf 3375457)) (node (lf 123705863954589) (lf 8486430125394151096454) (lf 1007699) (lf 125353990062096)) (node (lf 12685025453) (lf 123709085556937) (lf 8523604031) (lf 136351522422836))) (node (node (node (lf 9887797121270329483268) (lf 15772418144) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12819341499) (lf 1826911) (lf 3244349)) (node (lf 18790662152) (lf 7084410014100092207262) (lf 9076870067985174806694) (lf 3539303)) (node (lf 6778363941) (lf 12175328519692063703106) (lf 1728691) (lf 125354795368476)) (node (lf 7449468967) (lf 6107586579) (lf 8389599329) (lf 139650191573046)))) (node (node (node (node (lf 1204359) (lf 15033172035) (lf 1204359) (lf 1204359)) (lf 12953460909) (lf 1540278906820018198) (lf 3244301)) (node (node (lf 7674638247921714299016) (lf 17047576702) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 139100906021045) (lf 123710025162911) (lf 3195211)) (node (lf 86441664369572614550798358) (lf 1728707) (lf 1941613) (lf 3473785)) (node (lf 127005875364007) (lf 1679501) (lf 16577781943) (lf 136350046027806))) (node (node (node (lf 13221798021) (lf 14362935382) (lf 13221798021) (lf 13221798021)) (lf 1387141674136125476) (lf 136904298930389) (lf 3375401)) (node (lf 954862087519248516) (lf 1564735) (lf 15101321433) (lf 3408215)) (node (lf 4362346527) (lf 1630279) (lf 13503584176538449985582) (lf 3309953)) (node (lf 876591) (lf 14966972559) (lf 9372081034554964132026) (lf 100067638165556))) (node (node (node (lf 11208417415) (lf 139652204838996) (lf 11208417415) (lf 11208417415)) (lf 12953510069) (lf 15101239501) (lf 3326257)) (node (lf 118208171532435) (lf 106115691372703) (lf 1603340847750348836) (lf 3539297)) (node (lf 106113677893777) (lf 13490512009) (lf 679987) (lf 138548129792016)) (node (lf 15906218149) (lf 123709085556881) (lf 1148555360443678942) (lf 12214362166))) (node (node (node (lf 112710479126669) (lf 126459138850916) (lf 112710479126669) (lf 112710479126669)) (lf 1548349) (lf 69825498701911) (lf 3211583)) (node (lf 32437673631771) (lf 11806208975238779502624) (lf 2040039) (lf 3309933)) (node (lf 55528894341157) (lf 1925325) (lf 16712114357) (lf 138548935098396)) (node (lf 11879702695) (lf 14698602707) (lf 1729451534465302592) (lf 116561118134336)))) (node (node (node (node (lf 1089541) (lf 15435874371) (lf 1089541) (lf 1089541)) (lf 3959857203) (lf 9076798002144061571270) (lf 3375385)) (node (lf 1812127763) (lf 139101174472885) (lf 140202699612375) (lf 3178833)) (node (lf 87421577519247) (lf 55530505150469) (lf 13429788191944845393964) (lf 3219847)) (node (lf 126456052375686) (lf 7449747535) (lf 2040055) (lf 12214255651))) (node (node (node (lf 2617319431) (lf 1638507) (lf 2617319431) (lf 2617319431)) (lf 169328817643556) (lf 6376087579) (lf 3522857)) (node (lf 5838659603) (lf 35738356211743) (lf 15101206689) (lf 3391835)) (node (lf 6509830173) (lf 12027664488512300269574) (lf 16040714415) (lf 98965710602256)) (node (lf 1532079) (lf 53331750395921) (lf 16980598973) (lf 13423247412))) (node (node (node (lf 1122313) (lf 14362173526) (lf 1122313) (lf 1122313)) (lf 12886393012) (lf 15101173917) (lf 3473717)) (node (lf 118209782210711) (lf 140200686117023) (lf 1892455) (lf 3424613)) (node (lf 864779649745649808) (lf 630851) (lf 2007251) (lf 100066027552796)) (node (lf 8707709976289488437388) (lf 14027399313) (lf 1148553160883421374) (lf 117659958689846))) (node (node (node (lf 43432789794823) (lf 138553766936676) (lf 43432789794823) (lf 43432789794823)) (lf 68723839311925) (lf 69825498701855) (lf 3506497)) (node (lf 102815008792731) (lf 12953559217) (lf 1876169) (lf 3244399)) (node (lf 125356406571173) (lf 1794243) (lf 16443547861) (lf 100066161770526)) (node (lf 16040583343) (lf 186922681647172) (lf 3195139) (lf 126456722931776)))) (node (node (node (node (lf 4630618117) (lf 1597547) (lf 4630618117) (lf 4630618117)) (lf 3959840787) (lf 9076798002144061472918) (lf 3522841)) (node (lf 10403111059) (lf 103915996946589) (lf 122609976598687) (lf 3342673)) (node (lf 8191210140627843104918) (lf 117111747322053) (lf 16980484269) (lf 3506557)) (node (lf 3288637449) (lf 14027448519) (lf 8389615675) (lf 14362001443))) (node (node (node (lf 4765048839) (lf 17047289982) (lf 4765048839) (lf 4765048839)) (lf 1396149973036711958) (lf 2056411) (lf 3260715)) (node (lf 3691175943) (lf 34638307647519) (lf 15504023779) (lf 3244383)) (node (lf 6509830161) (lf 127008023060679) (lf 9372022478413690945710) (lf 13422952464)) (node (lf 7315267629) (lf 114912858284177) (lf 1139548161054703804) (lf 125356405981236))) (node (node (node (lf 110510650499207) (lf 139652339056726) (lf 110510650499207) (lf 110510650499207)) (lf 1531963) (lf 16980287645) (lf 3408183)) (node (lf 2214780937) (lf 105015642808479) (lf 1612345298024710182) (lf 3408231)) (node (lf 417827) (lf 745551) (lf 2023603) (lf 13423050780)) (node (lf 3288719375) (lf 6107603027) (lf 8523849793) (lf 12214689846))) (node (node (node (lf 96217938927759) (lf 136354877866086) (lf 96217938927759) (lf 96217938927759)) (lf 68723570810925) (lf 52232641437727) (lf 3227973)) (node (lf 981886983818403986) (lf 869299194305052832) (lf 893035) (lf 3359091)) (node (lf 3691372583) (lf 5436448837) (lf 17114800375) (lf 13423067166)) (node (lf 4362477615) (lf 22817710148) (lf 3293443) (lf 138551351017536))))) (node (node (node (node (node (lf 1106053) (lf 14228676692) (lf 1106053) (lf 1106053)) (lf 12953460911) (lf 52232641372183) (lf 3547567)) (node (node (lf 927837191354310790) (lf 16912449643) (lf 927837191354310790) (lf 927837191354310790)) (lf 106115557187741) (lf 123710025195679) (lf 3227975)) (node (lf 6936696433977169445004) (lf 811075) (lf 1958123) (lf 3375481)) (node (lf 56628540203047) (lf 1712333) (lf 17114783959) (lf 126454441230366))) (node (node (node (lf 11074117765) (lf 17046683715) (lf 11074117765) (lf 11074117765)) (lf 12282388627) (lf 123709622509769) (lf 3490079)) (node (lf 117110136283269) (lf 9298023808194401697948) (lf 1843297) (lf 3490133)) (node (lf 35736342749213) (lf 125908377182341) (lf 1957999) (lf 3539327)) (node (lf 368675) (lf 16040714439) (lf 17114816731) (lf 16643981347))) (node (node (node (lf 10134610055) (lf 15772319828) (lf 10134610055) (lf 10134610055)) (lf 12819292311) (lf 16980336853) (lf 3211569)) (node (lf 47832446984199) (lf 106115691405471) (lf 1603340847750594596) (lf 3408225)) (node (lf 106113677910161) (lf 8486466154191170060422) (lf 1007667) (lf 126453501706256)) (node (lf 15906250925) (lf 14027432137) (lf 69827243532351) (lf 138550545711156))) (node (node (node (lf 86321394720901) (lf 136354475212896) (lf 86321394720901) (lf 86321394720901)) (lf 12819325107) (lf 69825498701915) (lf 3277117)) (node (lf 153933775552520) (lf 1581121) (lf 1892581) (lf 3178861)) (node (lf 3557072901) (lf 1695949) (lf 9224480056518695862450) (lf 126454307012636)) (node (lf 4228243471) (lf 14430150867) (lf 8389599297) (lf 12885450816)))) (node (node (node (node (lf 1597575) (lf 15033983072) (lf 1597575) (lf 1597575)) (lf 11879686289) (lf 1540282755446259734) (lf 3211535)) (node (node (lf 7674638256168252850316) (lf 138555109113976) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 139100906021021) (lf 140202833862863) (lf 3244363)) (node (lf 86441664369572614550765582) (lf 1859779) (lf 68726792429645) (lf 3506553)) (node (lf 127005875298439) (lf 15906480269) (lf 16577650871) (lf 138549069316126))) (node (node (node (lf 7231862348606289805445) (lf 15034024032) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1387141674136125476) (lf 136904298930377) (lf 3408169)) (node (lf 1237015) (lf 35738356244535) (lf 15101321377) (lf 3473751)) (node (lf 6509830175) (lf 56630687948871) (lf 17114718439) (lf 3342721)) (node (lf 10994736881380318609442) (lf 16040714383) (lf 2072701) (lf 105565196386356))) (node (node (node (lf 13355901063) (lf 123159664394326) (lf 13355901063) (lf 13355901063)) (lf 16711606453) (lf 16980386005) (lf 3375413)) (node (lf 118209782145171) (lf 140200686117047) (lf 15906676933) (lf 3342691)) (node (lf 123705863938193) (lf 14564270217) (lf 1666398938913718322) (lf 139647641436176)) (node (lf 12684992653) (lf 14027432081) (lf 1148555360443678910) (lf 13087719478))) (node (node (node (lf 112711552868493) (lf 15301697636) (lf 112711552868493) (lf 112711552868493)) (lf 68723839311931) (lf 53332690001951) (lf 3277119)) (node (lf 50029859676187) (lf 12953575613) (lf 1892553) (lf 3342701)) (node (lf 55528894275589) (lf 1695939) (lf 16980549861) (lf 139648446742556)) (node (lf 12819243183) (lf 14430134419) (lf 1729451534465105984) (lf 117660629778496)))) (node (node (node (node (lf 872488965) (lf 15436636262) (lf 872488965) (lf 872488965)) (lf 3557187603) (lf 8191327264458147414166) (lf 3408153)) (node (lf 3422740499) (lf 106115557073053) (lf 122610245099679) (lf 3211601)) (node (lf 122608365592719) (lf 55531042021381) (lf 16980484325) (lf 3391869)) (node (lf 3288653861) (lf 6375989319) (lf 2056315) (lf 12885426211))) (node (node (node (lf 4764803079) (lf 1925320) (lf 4764803079) (lf 4764803079)) (lf 9002857884217955877012) (lf 12765696389844703002650) (lf 3162411)) (node (lf 2080563207) (lf 69823350956087) (lf 1013431976446263456) (lf 3490139)) (node (lf 53328528777233) (lf 12027736546106338197510) (lf 140203773452495) (lf 100065222246416)) (node (lf 128655344124076) (lf 1513254010252525584) (lf 16980549869) (lf 116560312827956))) (node (node (node (lf 73735) (lf 15772336214) (lf 73735) (lf 73735)) (lf 16644489396) (lf 16980385949) (lf 3506485)) (node (lf 118209782145159) (lf 105015911309471) (lf 1612349146651181126) (lf 3457381)) (node (lf 1008894837821505680) (lf 745549) (lf 2007219) (lf 105563585773596)) (node (lf 1433647) (lf 15101206673) (lf 9408965512754617893054) (lf 123157516910646))) (node (node (node (lf 9961593105863934074886) (lf 139653278580836) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 35738221912093) (lf 69825364451415) (lf 3547567)) (node (lf 120407194837147) (lf 12953559201) (lf 16711983305) (lf 3285391)) (node (lf 125355869642884) (lf 1925339) (lf 16443547829) (lf 105563719991326)) (node (lf 16040452239) (lf 22817710162) (lf 3227907) (lf 12885778496)))) (node (node (node (node (lf 4630814725) (lf 16643981379) (lf 4630814725) (lf 4630814725)) (lf 12282405043) (lf 9076798001593970114710) (lf 3391773)) (node (lf 7748434236364146507923) (lf 139100905971885) (lf 140202699579551) (lf 3375445)) (node (lf 8191210140627843104910) (lf 112713432342661) (lf 15906480301) (lf 3539325)) (node (lf 162730942447652) (lf 14966989007) (lf 8255135803) (lf 15033172003))) (node (node (node (lf 79187223900077411688054791) (lf 117661971955796) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 1396146124410372118) (lf 1794203) (lf 3309867)) (node (lf 5838659591) (lf 69823216672815) (lf 1053968771944571074) (lf 3277151)) (node (lf 6510092321) (lf 118210990497927) (lf 1958125) (lf 116557896908816)) (node (lf 4094009381) (lf 15101206735) (lf 2089087) (lf 126455917625396))) (node (node (node (lf 110510650499205) (lf 125359358771296) (lf 110510650499205) (lf 110510650499205)) (lf 4228358203) (lf 16980222109) (lf 3473719)) (node (lf 153933775552520) (lf 140200551833775) (lf 1612349146650951718) (lf 3424615)) (node (lf 811043) (lf 876623) (lf 2056419) (lf 116558702215196)) (node (lf 7449485359) (lf 5704933395) (lf 8523817057) (lf 15772074038))) (node (node (node (lf 113810124972175) (lf 138553901154406) (lf 113810124972175) (lf 113810124972175)) (lf 68723570810909) (lf 69825364418591) (lf 3293509)) (node (lf 981886983952621714) (lf 1597507) (lf 909419) (lf 3391859)) (node (lf 6912598055) (lf 7315529805) (lf 16712130791) (lf 116558836432926)) (node (lf 4362477613) (lf 14564368533) (lf 3326211) (lf 139650862661696))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11ae197846b0811 0x102a44ac45d0ed5 0xb4c0db489787b6 0x1c6436942c98592) (w 0x226e10982309133 0x22762c3849b0829 0x196a44fc7210d55 0x228e30a88a18e42)) (q (w 0x229610980e3047a 0x38a38bc7190e2d 0x15842e648a78182 0x227c30a48a98ab6) (w 0x22b62a6840a9157 0x314457c2130479 0x22ce1ed83f69163 0x41a45ac5870831))) (q (q (w 0x107245bc0f30142 0xce420bc4170ab6 0xc8c201441d8912 0x8c245cc0a70ab7) (w 0x15cc44748bb84e6 0x52c3c7456d8ada 0x6da45ec8690ffa 0x135a163c2c705a2)) (q (w 0x1c6430f42d18972 0x1aac390869e8c3f 0x1e340a587fa8d57 0x1c2c31048bf90ce) (w 0x8b611681050ca6 0x7e2329c4f91079 0x1c5434648c18a66 0x182437e854e9187)))) (q (q (q (w 0xf9c24f88b48dfb 0x1ee43b987b70f92 0x14e19f8052918b 0x1aba463c2d50ba1) (w 0x193a357c6e10df6 0x14bc2e748c99142 0x1e442c685a1059e 0x232e3ba87870f1e)) (q (w 0x1b22466c7190d41 0x194411946c98d96 0xcf420d48cf8c06 0x1a8e38586a291a3) (w 0x188608283fb0c42 0x105a469c5a10b79 0x235e24588d5867e 0x12aa46cc8a10ce5))) (q (q (w 0xb244264435886a 0x78c11d48db908e 0x196c11d41e383ce 0x2376109823283cf) (w 0x237e2ab85630b79 0x1a42302c6050c45 0x6bc1b2863f0d82 0x1a4619f80128c47)) (q (w 0x19060d786010c81 0x238632887190e11 0x4a471c7190ca1 0x1b2c32b48219042) (w 0x8cc473c6a711cb 0x1b5c37d86a491d3 0x6da475c4c907f2 0x15341fd42d985b2))))) (q (q (q (q (w 0x1a9e36586a687f7 0x1b6a348c30b0d21 0x18fc0d748ed8e42 0x23be1d3853c8c7f) (w 0x1c6a3bdc77b0025 0x16ac2b348f18e16 0x23ce2a682308b57 0x17da47ac5a10b99)) (q (w 0x1431d88f78e0a 0xa3414f81b691f3 0x1447b868e851b 0x84c11748f786ca) (w 0x23f6109823a91f7 0x6da045c06d0115 0x1322147c28f0546 0x18042ff48ff82d2))) (q (q (w 0xfd42a484c48bff 0x180630186a10da6 0x1984358c6cb0d61 0x24060b4819e8da7) (w 0x159a481c54907f1 0x16a40db49058b46 0x2426369823e920f 0x3a430ec6070c39)) (q (w 0x1a8e351871a9217 0x17de2fc85f70009 0x3a20f3c60903cd 0x9443f245f98c2e) (w 0x24362a683f68e37 0x3d408e490f8466 0x244e02d80e69223 0x1be248ac3ed0b55)))) (q (q (q (w 0x2bc07149178c82 0x18d630386349233 0x1962331c6070cc5 0xc5c41846078c0e) (w 0x23e647c81ae8cb3 0x8ea31dc63b035d 0x1a3c1b2491b8a96 0xa1614281b68d1f)) (q (w 0xa2e14e828b036d 0x194632887190c2d 0x4bc05c82c11149 0x247e05c8240923b) (w 0x248609f81350ead 0x185a491c8a301cd 0x17c40024925919a 0xb0448f45f18be6))) (q (q (w 0x180c35083f68be7 0x18c637d86308c07 0x22ac20649278c32 0xf6c0608929914e) (w 0x24b6484840c9257 0x173a497c5e30ff9 0x181c1194931859e 0x241e28589069267)) (q (w 0x24d61fb892501c5 0x8ca49bc92507ed 0x9aa49cc15902ba 0xad4120493b844a) (w 0x24fe1ed8934927b 0x1dd24a0c5a10b9d 0x84c11f49438176 0x251e2a6823e928b)))))) (q (q (q (q (q (w 0x1826304865b047d 0x196e30d88e50461 0x23a472c0bb0ef9 0x1c843164949841e) (w 0x252e1f384188e43 0x12041b288c30d75 0x2160f880849187 0xaaa142c2910509)) (q (w 0x8c2153c2a70366 0x228c07142ab9192 0x253e228876e929b 0x100a4a8c635033d) (w 0x152c263495387ce 0x1f404849558466 0x3b4077862292af 0x1b5647886d492b3))) (q (q (w 0x1052478c4890829 0x106a4adc3ed0906 0x25762c780cf07de 0x17424afc0cf1041) (w 0x25862c782cf0916 0x1aae44b86ab07ed 0x6da4b1c05b0e79 0x1742143c287052e)) (q (w 0x24dc07049658926 0x19ee38a867a81c3 0x188a4b3c7190db9 0x13724b4c5290a56) (w 0x10fc07e496b8a92 0x172c2a3824292db 0x1c2c37d87250cbe 0x90e26c86df0dc2)))) (q (q (q (w 0x131a351c6a30b61 0x14440b285b10daa 0x1c9627c88368dab 0x1b824b7c0ef0205) (w 0x259c35046e18df6 0x1a861fb84b909ba 0x12da4b3c3bf096d 0xa0436a4971891a)) (q (w 0xefc24484b68503 0x1b6e39086da8dab 0x1b5a390c4f91055 0x1f40fc46d78df6) (w 0x25ae4b5840c8df7 0x252a4b9c0f504d5 0x145c2de494b8842 0x25de29785cc92eb))) (q (q (w 0x105a2ffc5ff0009 0x17643f249798916 0x25f603e812092f7 0xb624bfc0790121) (w 0x12e426c42d985be 0x260e24588b49303 0xec24c2c4b909b9 0x241c2e7498780fe)) (q (w 0x10c02480889313 0x1b7e38586de9317 0x1c2e14c8289036d 0xaa225ec4bd09a5) (w 0x1aaa154c1b1036a 0x19dc31446ab87b6 0x174429989068c53 0x9e43ae498d8baa))))) (q (q (q (q (w 0x157c269498f9076 0x6dc16d85d09323 0x15642ea4993920e 0x3143ed45d38ba6) (w 0x72c0bb45d58f0e 0x12404241cb804e 0x16b628585ac810b 0xd2229ec5070a79)) (q (w 0xc2c1a243498616 0x12fe18784be868b 0xca2195c3090655 0x109c20e43298612) (w 0xd1e1858346883b 0x23ba292c5050a49 0x13f428a48ef8a0e 0x144e27e85128a2b))) (q (q (w 0xc6a0c5c15b0315 0xc0c19a431b8602 0xcde1818336866b 0xc62296c4ff0a59) (w 0x140425d43198602 0x235e21388d68977 0x25a24cac0c51279 0x17f4002496989fe)) (q (w 0x17d62fa80048bfb 0xfa002c5fb0009 0x18dc0d7403f8c16 0x182e31c81ae8bf7) (w 0x7aa0d7c63d035d 0x1a2c1b241eb8c86 0x18e634683648c6f 0x10da1b2c69306c9)))) (q (q (q (w 0x1adc21b463d8d6a 0x12ee36784ba886f 0x153a321c6ff0a9d 0x1c042a7468b8e06) (w 0x18f638c863c8a9f 0x186a321c7190c85 0x1b2c313461b8d96 0xfe365803e8c4f)) (q (w 0x189221bc6cb086d 0x1c4c33546258cee 0x184638986108cd7 0x1a0a315c7130c55) (w 0x1c4c35c46778e26 0x1a3638986f08d07 0x18da2fdc7130bf5 0x1c5437446378e26))) (q (q (w 0x17d638a85f48d27 0x18e2305c7150c15 0x1c1433e46398e2a 0x1a1e38286868cfb) (w 0x12325c6f70c95 0x1bdc0d740058dee 0x19fe360867e835f 0x17f234dc6c10d35)) (q (w 0x19c433445fd8d82 0x1936338864c8cd3 0x4a1b7c36f0025 0xc24009430d861a) (w 0x19c63cc80128613 0x4a35ac81d0025 0xc2c00942ff85fe 0xc3e18780128617))))))) (q (q (q (q (q (q (w 0x4a1b4c3690025 0x204c009437586ea 0x1ae640180128d6f 0x4a360c8070025) (w 0x209400946cb8fd2 0x1ba641480128d9f 0x4a378c80b0025 0x205c00946f78f9e)) (q (w 0x1c0640780128dff 0x4a381c7b30025 0x1d6c00947058e76 0x4600883788027) (w 0xde2005c00b06f1 0x57c25d400f801e 0x12ee0b4895486f3 0xad445888d905d9))) (q (q (w 0x85c10a88f88e27 0x1c5611a823102ce 0x2c00780111041 0x31411e4719910a) (w 0x123c007473b856a 0x2384118475b890a 0x6f41c086228f33 0x1ece26384c909fa)) (q (w 0x23d42e881f505c9 0x178444942e58b42 0xad43e847cf8bce 0x9cc38947e98efa) (w 0x195436b84c68e27 0x201e33c83189007 0x202e1ef83dd11ed 0xff2407c5db1121)))) (q (q (q (w 0x205e0748813924a 0x20760bf818511f1 0x6da412c5a10ba1 0x1eca105c20b040a) (w 0x2602414c54b0432 0x8844b948d98306 0xbf410585a511ef 0x5ac10c88f892ab)) (q (w 0x67a4cbc1a10476 0x27a4ccc15b02b2 0x88c04fc3ef019a 0x184a4cdc0a101e6) (w 0x38a002c0c9000a 0x15c2ff46138166 0x184c074899d80b2 0x864059823c933f))) (q (q (w 0x6040be86410bfe 0x6940d1816b02ca 0x2cc10d823c9343 0x268c4ce89a09347) (w 0x268612687e0933b 0x209248cc1231231 0x20924d2c587093e 0xb543ba49a78b0e)) (q (w 0xb3c3c849a98fca 0x38a4d4c9a9059a 0x125438c49ab8162 0x25044d383ab135b) (w 0x153411e49af8b0e 0x185446688a107ee 0x26c605c80e30c2e 0x127c4d9c2d5134d))))) (q (q (q (q (w 0x26de05c80e6936b 0x1314263816b0631 0x1ce40a087569373 0x26f60c184dc9377) (w 0xcec1a849bf8972 0x234c1c589ae8677 0x270619c889c935f 0x1c624e1c4470e31)) (q (w 0x270a4e2c49d092e 0x11644e284150672 0x4436549c387ce 0x20a24e3c00b001e) (w 0x3740d04829832e 0x56c0ae8159047e 0x1ba206ec6350cc6 0x2726446800b001e))) (q (q (w 0x272e033805f0125 0xbf24bfc05d12fd 0x9343aa49cd85aa 0x39a4e7c1351242) (w 0x1e8205bc057016e 0x1e860ac815f098e 0x23524e8c0b90479 0x108c4e148d581a6)) (q (w 0xb0c0d7866e9387 0x12e40c5466f84be 0x274e15682fc8317 0x27564e5897f1041) (w 0x257a45cc5791171 0xc041fa495f81ae 0x1ac4c549d7860a 0x17403c80d300a6)))) (q (q (q (w 0x272c4aa86e9058e 0xa84446874f07aa 0x14e15089cd1336 0x80a4c5c51d11a5) (w 0x269a0d4c1a9035a 0x6b6469851d0592 0x15c07380390341 0xb224ecc6350c3a)) (q (w 0xb844d349db8a3a 0x277e0a189cc93bb 0x80c28a86930c8d 0x14524f0c1bd06fe) (w 0x6824f1c6370dce 0xc640ec89e580b2 0x1bb4326867f0406 0x130c1c085150dde))) (q (q (w 0x13f44f144c3837a 0x279e22e877e93c7 0x19124f4c2c705f9 0x1a524f5c2030bf6) (w 0x26e231bc3b70c6e 0x1a5c33d8639060e 0x65c11d4695876e 0x198c26284cd0a96)) (q (w 0x27b638488990e22 0x27be2c5833d0829 0x1dba4f8c1bd0a29 0x14044dc49f388ba) (w 0x19ec34989f10d2a 0x106234ac3b70d2e 0x1bea4fac3e70846 0x14bc47a46fb85ba)))))) (q (q (q (q (q (w 0x1f6c3f2858b13ef 0x27ee170882493f3 0x198c073819b047d 0x16407449fd8c3a) (w 0x2cc05e85f513ff 0x26e42a58a0193fa 0x19ec34989f10f42 0xedc34a869706c2)) (q (w 0x1c2444c87110c3a 0x1f943ef81ac8cf7 0x1afc32581a88d2b 0x12fa0d4c4811186) (w 0x23d410f85670a5e 0x1ffc1f385a10b0e 0x15cc3f687f90f96 0x230e2a584dc8d2f))) (q (q (w 0x9343f289cd0ee9 0x7641204a038526 0x76c11d4a0583b6 0x56c0ac81a0940f) (w 0x143c189860082b3 0x282e0a389cc9413 0x2054286852f0a85 0xc1c41384db098a)) (q (w 0x1c2444c83030602 0x213226dc70711da 0x28363bf875f13be 0x62e0d0818b0991) (w 0x13724fcc9f90fc5 0x674074403b8076 0x322508c4c7141f 0x38c07483df00ae)))) (q (q (q (w 0x184430d86a707ee 0x27743ff4a138c8a 0x27e412687fd0eee 0x164c509870e93bb) (w 0x77c0ec89809427 0x23b45098203142b 0x11944ee85930e0e 0x17d405e89fc9427)) (q (w 0x80c4f586470432 0x1dbc0a38052942f 0x14e449883d0e9e 0x76c0ec890d0475) (w 0x184c4eb89ff142e 0x1c24331861d119a 0x284e50985930e22 0x164c26386d70e19))) (q (q (w 0x15241fb4a178972 0x1c244668899098e 0x28660de81bb0b26 0x1eac3cb89b30ee1) (w 0x20640d449b38f52 0x284c1af835906c6 0xd662328a191366 0xfdc1fe83131015)) (q (w 0x23344ff881993ae 0x1c4430e80b70e12 0x1fdc12687dc9367 0x284c4d985929427) (w 0x153430187089367 0x164c38889fd1433 0x6b24d9c9b30172 0x1eac3cb8573052a))))) (q (q (q (q (w 0x285a0d6c7a50f52 0xd5c4c089f1032e 0x23b450a84810a5a 0x135a50dc5930e0e) (w 0x1a3450d83970736 0x191c32286930d06 0x1c1c4768a150406 0x13221cdc4b90b26)) (q (w 0x6a42fb816b062a 0x27b20d4c4810d7a 0x6a4180835513e2 0x90411d80bd0a96) (w 0x80c0ed81d91346 0x1aec35f86930c96 0x226438886630902 0x86450041a98e12))) (q (q (w 0x187410189eb0c8e 0x26e2341c3610c97 0x17fc34086ef13e2 0x130c264469382d6) (w 0x152c34984c3898e 0x268c120823b017a 0x18d433181db03b2 0x164c38488990e22)) (q (w 0x1a4c1b186828d27 0x1c440d4836106ae 0x187450741a98b26 0x8ec2a584c30e22) (w 0xd7c32581db03b2 0x18d444c81a906b6 0x164c38887090cc6 0x11940d6839b13ba)))) (q (q (q (w 0xd7e34083188353 0x27fc1ab83618bfe 0x12041a9836086c7 0x27fc2ff86c306c6) (w 0x152c18389fd0166 0x276444c84c7099a 0x164c38887090c3a 0x6f40dd8a1713ba)) (q (w 0x11940d683590352 0x13344ff83188353 0x278c347867d141e 0xd8634b87fc86b3) (w 0x28541b1c24d13f1 0xa54149876c8737 0x14b426f83628903 0x191433b868d066a))) (q (q (w 0x39c0cd839b0406 0xc540c5464b816e 0x19142fa862b00b2 0x2c41cd82030c8e) (w 0x2dc1ac8a0f0c96 0x187431a889911da 0x164c38887090e0e 0x1f320c5ca13035a)) (q (w 0x285c1b14315849a 0xc540c581bd0376 0x674261418b86c2 0x27f444c80e70a96) (w 0x1c44384861d0c6a 0x26cc0c580b90b26 0x12a40d4846908e6 0x17942ef8465035a)))))))) (q (q (q (q (q (q (q (w 0xe401d418b8bd6 0x164c48587108077 0x164a0d6c05b0353 0x1c3c2c943158e12) (w 0x187438843598c36 0x62a1b0c59301ce 0x17420c5c4a9035a 0x16841708587093e)) (q (w 0x1ff43bb87ff0f96 0x48c50189ce86c7 0x12ac4f08a108737 0x226447686c9142a) (w 0x1c24383870f0c3a 0x130e25c85930e22 0x7ec1b1839b13ba 0x232c24f87e48c57))) (q (q (w 0xe6c31584c3049a 0xe6c0d681fb06c6 0x1d421cdc1fb06c6 0x224a261c78f13ce) (w 0x130c50682d513e6 0x251a261c48105fa 0x66e07283f70336 0x1ff4490845d0fd9)) (q (w 0x130e09a81230986 0x6ec0cb8a070405 0x192437589f1098e 0x152418b83130bee) (w 0x2cc1fb83fd0a9a 0x130c4eb819b017a 0x198c0fd813d01ba 0x278426340dd8c3a)))) (q (q (q (w 0x27f4502819d0a96 0x65e30e866301ce 0x15241be89f1098d 0x3a41fb83fd033a) (w 0x130e24f878e8337 0x275c4cf86ef0335 0x1c2444c88cd0c3a 0xc62315c5930e22)) (q (w 0xdfc4f8464586fa 0x1a0432284cd0c8f 0x13362fb85ff0dd6 0x13341ad83550cf5) (w 0x1c2444c8059033a 0x130c44943558b26 0x1e440a389e886b7 0x6a2261c88d0e9e))) (q (q (w 0x2cc05e862b06aa 0x177c46680dd032e 0x164c38887091132 0x1e820cbc5eb0bca) (w 0x65c1aac1ab13c2 0x1c2444c85e50bd6 0x13bc44041978b26 0x276a324c83d0c57)) (q (w 0x269c325c8d30a0a 0x12e426246778ae6 0x1a0e02d80e88cf7 0x1b2406e84ab032e) (w 0x1c3c30e88cd1132 0xe6c2c987110e12 0x3762ef85e50bd6 0x66c05885f70dd5))))) (q (q (q (q (w 0x275c4ff80b701c6 0x131a0cbc8cd1132 0x1640ce84cd060e 0x2dc07180e90162) (w 0x27920cec9e10337 0xe6e37385f1141e 0x2c41cd86470335 0x7640ee84db021e)) (q (w 0x65c0ce81db03be 0x2dc25583b306aa 0x18d431488990d92 0x1c44384870f0c3a) (w 0x2c609781fb0b26 0x65e2b9829511a5 0x66e1ae8357076d 0x2c00780110ded))) (q (q (w 0x1a5421c838b0936 0x1f7c2b9829511a6 0x6763f187cb0fca 0x766318870d0b25) (w 0x2c402d812f0351 0x77612687968163 0x177c0c580b101b9 0x1bba058c5eb0bca)) (q (w 0x37627e89f10c82 0x62e0ce824d06c5 0x21fc1ad852f0ba5 0x149c46c43559126) (w 0xb541aa85d306af 0xd56449878f06b6 0xc221aec4b90075 0x14740bb439b805a)))) (q (q (q (w 0x136e2ef8876899b 0x1ada04cc09907ed 0x18a60058011001e 0x250441283ab092a) (w 0x234c28d851d0592 0x21dc2b982950b0e 0x21c42f285df10ea 0x2c42f587f30c8f)) (q (w 0x1a4e29785d68163 0x1a560b580590349 0x21fa34bc199047d 0x1af641d86bb89de) (w 0x1b3a35fc61b01c5 0x177c3ff46c3814e 0x186431881a28f43 0x3a449381a49197))) (q (q (w 0x26ce2ef883c928f 0x6da0cec24d0339 0x1fe44e349b9840e 0x676173819c938f) (w 0x18061be837f0c01 0x273e2f585e50ff9 0x1af433bc2950ced 0x231a35ec8d90c92)) (q (w 0x231e449878f06b6 0x8fa4ecc2110e9d 0x60c32449db8172 0x278630e80e293bb) (w 0x2e44f2c5930e22 0x27a629888f493cf 0x164c386c6e10e19 0x15cc14f898a93db)))))) (q (q (q (q (q (w 0x27f61c588d293f3 0x126c29989c7051a 0x1fe44c689410872 0x28064fc85870ae6) (w 0x27e450082d904b1 0x177c4e787f90ffe 0x443bd4a018bd6 0x14141c5800b001e)) (q (w 0x234c21c849b093e 0x19de14a85730cee 0x24429381170d79 0x51c28e854305fa) (w 0x27643a784c307aa 0xd5414a805500b6 0x68a08bc791107a 0xd5433b811713ba))) (q (q (w 0x1c1c47687110c6a 0x2e407141178b26 0x164c388861d022e 0x28042f285df033a) (w 0x276402940b18162 0x23b41aa86770f22 0x17940c585930e0e 0x4f4097813f026a)) (q (w 0x23a029ca010162 0x14a058c07f0786 0x4418540538bbe 0x14c2f587f2822f) (w 0x263410682fc8317 0x62a0cec2d50286 0xa32029c0530c8e 0x7fc31f418b8a66)))) (q (q (q (w 0x2364429435583fa 0x149c29787d50987 0x215c41288f505b2 0x14c2f587ee8c8f) (w 0x161429384c28cef 0x1bc2261c6470ba6 0x215c008800b001e 0x1f544f684c28c8f)) (q (w 0x215c4fc82c9049a 0x1c4405c89e08987 0x173c2c485930faa 0x191c25085310f02) (w 0xb241c584c30872 0xa542d089f911a6 0x215c2f2885b0ae6 0x177c42e44c390a2))) (q (q (w 0x14c33b84c30d7b 0x8444ef86bc8987 0x1fbc3c087410526 0x4fc097813d0ec2) (w 0x14e02984c3026a 0x1fea261c14113a9 0x106a33bc0530bd2 0x1af62c7833f01ae)) (q (w 0x16844fc82d90ba1 0x25040c589ae93b3 0x223c44289f905b2 0x62e12c858f0ada) (w 0x26be22f844b0e31 0x22424eec60f00ed 0x19dc0c589e18bc6 0x62e02987fb10b2))))) (q (q (q (q (w 0x68a33bc2c91319 0xb244c44a018db6 0x20a24c4c20d040e 0x20e2414c23d140a) (w 0xdec38c4a0380a6 0x174431185310b4e 0xab415c82bd0ba6 0x281e40f88830f4e)) (q (w 0x150c0e982f30125 0x1b8446c85270ba6 0x281c1208a0d8cbe 0x1e3405c846908e6) (w 0x16c3a583d51416 0x83414881b900aa 0x60c44284650cee 0x236448586e4941f))) (q (q (w 0xb542e985271217 0x119444884ef10fa 0x248c1204a119342 0x11a42398a071247) (w 0x283c508878d0172 0x22142c386770372 0x2244277887d0306 0x11a642c89a108ca)) (q (w 0x1bc2de85a30e31 0x15b417e82c70a3a 0x51c1088885111e 0x1fc14285db00df) (w 0x51c049809100fa 0x16c3a5821107aa 0x205a503c88500aa 0x27d42fb8849062e)))) (q (q (q (w 0x1e9c05780b3017a 0x20a44ce40b3903e 0x226445086310482 0x267c30b86150c32) (w 0x1e9c34783650166 0x205a059c81f1106 0x270c42480b30626 0x268423384710b8a)) (q (w 0x2ce23284750f1a 0xbf2233c5c11215 0x21f2238c211028e 0x223c059858b08ce) (w 0x11a442c89a10bb6 0x11a423a878d140e 0x280c0c5805310e6 0x23641cc84dc8167))) (q (q (w 0x23e2233c1830972 0x90410c821b057a 0x2834234c0b913b6 0x15c02d874b07aa) (w 0x220c3d3805500b2 0x60c10681b9103e 0x37a2e2c8850cee 0x248a06fc0b90c3a)) (q (w 0x236429385d3055a 0x2e42e280df0dca 0x13bc43e81830b0e 0x149c02d890a81bf) (w 0xb5450585d30e96 0xa4410680df0f1a 0x2214277867710fa 0x6f426340df8b0e))))))) (q (q (q (q (q (q (w 0x22642348165033e 0x1b9436e86630c6a 0x3c421b854e88d3 0x223c10d83e50b36) (w 0x1a1428d85f50c72 0x119c29383350a86 0x1e9c23488d909ba 0x12e41bd881f1106)) (q (w 0x13bc43e80f18306 0x15c02d874b0422 0xfa21bc3c700b2 0x5ac07880750662) (w 0x18d40d181a103f6 0x2e423386e50dc6 0x59448b403f8306 0x68410c82bd0a5a))) (q (q (w 0x18c44ed824111b2 0x185430c88a111da 0x39c01f81830172 0xf1c21b84ef10fa) (w 0x126c3c687190172 0x1f8406f8495093e 0x220c3d38891049a 0x62c029885910e6)) (q (w 0x27ba01fc0b31406 0x8da03ac42307ce 0x157420085bd099a 0xce420a83510ab2) (w 0xa5422c84470e32 0x108c45c85db111e 0xf5402a857907ce 0xcd206fc05b0e96)))) (q (q (q (w 0x267c23384dd0d12 0x1b34362861d11da 0x1372078c1830972 0x18dc19a86010dba) (w 0x1a740cd86890972 0x51c03780928663 0xe4423384690f1a 0x84440f88830f4e)) (q (w 0x60c25c888f052a 0x185c466881880df 0x12ac0378331133e 0x13bc43e818301e2) (w 0x37c037c8490bb6 0x21cc40f88830f4e 0xfc42c80b31342 0x62c02b805900aa))) (q (q (w 0x14c02d874b07aa 0xcb420b40df9406 0x228c2f940f1815e 0x265a198c0b901ce) (w 0x5944d18241017a 0x23640d0852b0b86 0x186445088ed0c62 0x220c3d380e90c2a)) (q (w 0x13bc43e8183103e 0x21cc4d080df086f 0xfc501818b00a6 0x23428e807281bf) (w 0x12941d583ad0a86 0x116422e89c5088e 0x108c45c85db111e 0x16fc42c84a707ce))))) (q (q (q (q (w 0x1e9c03783d50422 0x2684439881f1106 0x15401f80b301be 0xf540c5805700b2) (w 0x280c029805b0e96 0xeec1e3871880df 0x37e2ed888e8167 0x2684439806f086d)) (q (w 0xfc029818b1406 0x20e41ea89d4807f 0x1e343a5899b0422 0x4bc09e876b0ff6) (w 0xfc0918135027e 0x20f201fc05310b2 0xe2419440538bc6 0x24051806f8806))) (q (q (w 0xca62d285bc8317 0x12e40c1846911b1 0x23d4293852f1066 0x14c40088350f36) (w 0x1643be85e91076 0x264a21bc7d100ae 0x27e44d388f503ea 0x17a441d805303eb)) (q (w 0x20c401f8581086e 0x184c2fa4437906e 0x198419a861b0d0a 0x11a412084dd08ce) (w 0x13b441984b90306 0x20d43cd805700b2 0x1df43f480b91002 0x127c02944698fa2)))) (q (q (q (w 0xfc127843708d2 0x20ea21bc7eb1062 0x14742de44698bd2 0x17da266c1b7051a) (w 0x2de05b89ab13fe 0xfc2a7c24f0fa1 0xe6e007839a8b8b 0x1b92300c4ed1089)) (q (w 0x186611d86138cc6 0x11a231bc2e31319 0x11a234ec2ad134e 0x248c05c877d03ea) (w 0x13b441981830d3a 0x14e02988370b02 0x27220f3c1e70c59 0xfa34ec88d0022))) (q (q (w 0x112c4e3405380a6 0x10dc02987ea8d8b 0x127c3be40538b8a 0x127c3bc46dd907a) (w 0x13b441946e3904e 0x2e449181830ef3 0x178c01f86dd056a 0x10dc2e280530fd6)) (q (w 0x60c50084dc80a7 0x249c07344378972 0x8344dc45c58346 0x20a64fc82c8902f) (w 0x14e01f825300a5 0x107a451c5390ba5 0x226426248f9865a 0x94c09f87ea9217)))))) (q (q (q (q (q (w 0x45a029c03f00a6 0x41a08bc339067e 0xc2a0e5c2370396 0xf9c45c49178146) (w 0x12fe28484be9173 0xd42284c0a30805 0xf2602f831f0792 0x14e01f84f900a5)) (q (w 0x105a2d6c43d0b59 0x173a493c33f01ae 0x1f404749978a66 0xb8c2e7499b8412) (w 0x14c416499d8a66 0x1c6201fc03f09f2 0x275c402405380fe 0x268e0c4823e933f))) (q (q (w 0xe4e1ca839309ad 0x26ae0488021011d 0x24f24dcc4950829 0xc5c1fe493d8172) (w 0x27261d383449387 0x8403944e189c2 0x12da010c08f0122 0x275624880738772)) (q (w 0x27be1d68047010d 0x100a1a4c3a50691 0x16244a0456b8ad6 0x280e2a285b09403) (w 0x281e2c2852f1311 0x412506c4e10b99 0x138c0c94a0f8706 0x225a271c05103e6)))) (q (q (q (w 0x19e418d4a11818a 0x1ac049431b8be2 0x36c020808c9427 0x44c208815713de) (w 0xece1d985428227 0x2092208c6af09b9 0x7b40c946af8afa 0x27be1e884b683db)) (q (w 0x3042064a1b884e 0x287e4508706943b 0x8c435fc6bf0cad 0x204e40980e29443) (w 0x2872511c13f01c5 0x8c2512c3050606 0x14cc2e94a2791ce 0x177c41382d31453))) (q (q (w 0x28b638385929457 0x16143494a2f913e 0x25de2c289768d27 0x275c518c8cd0629) (w 0x28d624785d29467 0x2c17f4a378a62 0xe1c1df82ff8022 0x15bc4ba4a399036)) (q (w 0x28ee44c831492eb 0x26f2468c58b11a1 0x287251ec3070606 0xc842014a2f945e) (w 0x28be5178808947f 0x164c38388ed1479 0x14c425085d2947b 0x290e14c85bc9483))))) (q (q (q (q (w 0x2916290856f0b42 0x26724a8c9510db1 0x4cc4094a478b42 0xf0425b48138182) (w 0x292e30386d89493 0x293620c83a50835 0x293e2c084250831 0x19724e8c21313a1)) (q (w 0x4d44944a518c86 0x24a606083050606 0x293a529c3890805 0x14c42e94a4f8936) (w 0x295e29384d694ab 0x12da52cc2c113a1 0x13c20c4a5b8292 0xd0c20b4a5d882a))) (q (q (w 0xf9c2128a5c8687 0x10fc07f4a5f8b02 0x28fe2ba8a3e81ff 0x209a530c27f0461) (w 0x161c0fa4a638bbe 0x15642b08a5c83eb 0x299e24688d494cb 0x286a530c21314c1)) (q (w 0x10845174a698916 0xc141818a31133e 0x3c51c4a2f8f9a 0x28f403a88149473) (w 0x267c51288091002 0x1c2438388cd113e 0x1d63e684af0b26 0xca217fc00f05fd)))) (q (q (q (w 0x206c51c43298a2e 0xbfa40ac387077e 0x119420488090daa 0x11042268815096e) (w 0x1c1c466889f133e 0xc0c03a85930e12 0x1d651783051036 0x150a17fc81b05fd)) (q (w 0xfac51f41ef83de 0xe7c1d085d2902b 0x28962498a5a933f 0x207c517c4f91001) (w 0xfb452e407580ea 0x28f62d089749473 0x207a52dc06d0125 0x1ab2519ca2f1466))) (q (q (w 0x119440484091216 0x14c44a085d30b0e 0x147440882ff0592 0x25d422c84470a1a) (w 0x206c18185a111a6 0x15c41838301060a 0x2034519880514c6 0xbfe517881f00ea)) (q (w 0x2e42ef86e31455 0x195c404861b01c6 0x84c09a82311252 0x1c2c14d87b10eb2) (w 0x208c17f826d052a 0x1d440687cd1036 0x17943f38a2f103e 0x28bc40f8075101a))))))))) (q (q (q (q (q (q (q (q (w 0x207c03a880d0bd6 0xd1420a4075945e 0x10264cf854285ff 0x92a356c3ed0831) (w 0x16244fd46e38b1e 0x1ec624585cc8eb3 0x92a3e6c48f13d1 0xd42408c58905c2)) (q (w 0x22b411f481b80be 0x2c00886c09217 0x23da494c847001e 0x241c14588f785b6) (w 0x27a61078209036e 0x27ee01584010655 0x27321dec3bd130d 0x9a407e49878296))) (q (q (w 0xee41e2800e84d3 0x280616c8a00939b 0x228406088ad0479 0x4940714a2b913e) (w 0x161c1f689b8945f 0x148e29184d29373 0x22e2519c4f90f35 0x179c3d348b98846)) (q (w 0x29ae2ef879e94c7 0x2792536c4650ba5 0x28c41fb4a6f815e 0x44005867094e3) (w 0x114c221848f0eb6 0x1e7c3d4858913b2 0x17842f585e70f56 0x77412787a70f4a)))) (q (q (q (w 0x161c245882483bb 0x1e964508a2c8ce3 0x28b62c98a1f047d 0x1e8a539c15d02b6) (w 0x105c196833d09ba 0x1e743b88427091a 0x2bc06080b911da 0x56c2c98a730e0e)) (q (w 0x1e6c0ee879502be 0xcf427c87a6867b 0x2424205433d8f36 0x1e760608a728ee3) (w 0x28cc3d3833d14d5 0xf9c2118a3e9213 0xa544ba803e947f 0x1e7c2f5879714d7))) (q (q (w 0xcf651987a7067a 0xcf23cbc2ad1349 0xcf648487ab0b42 0x1e9c19e80c11459) (w 0x56c0ee87951466 0x16144a0415d82ba 0x149c536433d8a5e 0x1ea45198a628f3f)) (q (w 0x13bc3cd415d82ba 0x7743ce87948f37 0x1e9a0eeca330f4e 0x3a23caca330b26) (w 0x1934101479d8262 0x16c1cc83350d12 0x26640ac84d909ba 0x1c44383863511da))))) (q (q (q (q (w 0x57c001815b0f2a 0x5740ee81ab034e 0x1e4a001c79b0f46 0xfda001c0031272) (w 0x18ba0acc6570d4e 0x238c18a415b919e 0x1c2a0afc22f02bb 0xb3c4a041a78a66)) (q (w 0x57400141ab8b12 0xde2001ca330f4e 0xe244fd41dd860e 0xc1e2b488d28407) (w 0x282a18ac42714cd 0xf9c52743798422 0x19362be85d08733 0x1c4a194c56f0651))) (q (q (w 0x15e40c54127824e 0x1c4e2c489d88317 0x2552266c5730999 0x12c408947938286) (w 0x2ac00480ac8227 0x2b61f5818a8157 0x23fa0c5c29b0f25 0x441cd44b18972)) (q (w 0x1e4e51d84b08737 0x24ca3cac7990b25 0x79c0cf47998426 0x23640c18a1503d2) (w 0x5a4109815a83cf 0x166c1ef868a82b7 0xe044f885fd0632 0x132426387b30036)))) (q (q (q (w 0x67c01b87990db2 0x19fc373815b0342 0x8e403a863f0bf6 0x12e40c184dd08ce) (w 0x13fc0b4821303ce 0x1a2a0f3c00311b2 0x1a2a1f2c59f07ca 0x19f42ce83191016)) (q (w 0xc1c0868f13c6 0x17c41ee88068b3b 0x16742cf83e50d16 0x131c1c081bd03ce) (w 0x1d43cc86d90992 0x236427f84670472 0x13740d08037033e 0x79e00184b90306))) (q (q (w 0x8ca0eec1dd0df9 0x15c0d043dd82de 0xc18d43e5830a 0x167647382348637) (w 0x167e2de826d07ee 0x1aaa33ec183047d 0x1a6c376468b8182 0x1e6e27c87ea8d37)) (q (w 0x1e8e450889f1215 0x1e9e1198a4b0991 0x38c3d4c8ab112d 0x97c130823a8f57) (w 0x1ece48d84d884c3 0x21820efc1df03b6 0x217a403c7d711b2 0x21c431444db89b6)))))) (q (q (q (q (q (w 0x16842c485668c53 0x164c50f823c9157 0x29c48b48e78172 0x161c1f6841e91ff) (w 0x30c10d823e9213 0x164c3d187069217 0x176434e49178182 0x11d4237885c9237)) (q (w 0x1e0423687909273 0x17643c849399272 0x17942ef889292ab 0x203e407888e9333) (w 0x1c124ecc5d910d5 0x1d24007800b0022 0x161c245841e93c7 0x282e16a896493f7))) (q (q (w 0x105a50fc8990975 0x902020c041008a 0x206a022c2c1018a 0x11e4205481b8646) (w 0x1a2419b4a2d8176 0x256600189589467 0x1c524b4c00312d1 0xc40e47158006)) (q (w 0x17c600185f0903b 0x202a2fac0030be9 0xc2ff480b8006 0x17de00185f68bff) (w 0x18fa2fec0030bf9 0xc320463f8006 0x18ee001863a8c83 0x182a2fdc0030bf5)))) (q (q (q (w 0xc0d7460b8006 0x20660018818835f 0x188a002c0030009 0xc1aa46238006) (w 0x27ae00189ea86ab 0x37205bc003016d 0xc33740dd8006 0x19be21c84a28007)) (q (w 0x214237ac5f70de9 0x15f447a4a3b82d2 0x15f42bf8880949f 0x298e06087aa8aff) (w 0x44005800f0e01 0x17fc1b24a6790ca 0x29d60a682fc94e7 0x23b411f854b09b1))) (q (q (w 0x1c1c53cc66314ef 0x1c3446c4a7b8e22 0x163c06784188e1b 0x5a41194a7d87de) (w 0x69e0d3894094ff 0x2a0609581310ea1 0x71e0e881c705f9 0x4b4541c0bb0f55)) (q (w 0x84c060823c950b 0x29c61ed8a70950f 0x1c2430388cd121d 0x1764444490f8e22) (w 0x142c2b785bc9513 0x1e9411d4a8b8a0a 0x1a3c3438336951b 0x142c2b985bc866f))))) (q (q (q (q (w 0x28443c546878a0a 0x84c0c18a8c9423 0x2a3e0c188fc951b 0x18a4548c169121d) (w 0xddc1b9836d1516 0x247e0c1891e9517 0x20da549c12b01cd 0x18740724a9589ea)) (q (w 0x297c1f382fe952f 0x2a544384a5f8b02 0x215c50887de9533 0x161c2c484650926) (w 0x141c28585cf0ba6 0x2a6e2be85ce9423 0x1f7c54ec183122d 0x161c2c4846510ae))) (q (q (w 0x2a6c44285cf0ba6 0x2a6e285850705e2 0x164a54fc1830345 0x1a1c42387c31516) (w 0x2a6c4468a89089e 0x177c533468785ea 0xddc54d888d0d0e 0x23621b6c36d06e6)) (q (w 0x22844768a8f0b86 0x5a40cf83738c5a 0x56c0cf43778306 0x1f7c3e1818302d2) (w 0x2a640fd825104a6 0x170e4a884c682b7 0x56e1b6815b1109 0x195c1b6c61b145d)))) (q (q (q (w 0x25462c285ce8d0f 0x21ec544c4ef106d 0xfc3e1415b82b6 0x28ce2ff8a328f87) (w 0x2192061c0c30815 0x179c4444a8b8bd6 0x2a662f588849113 0x90254dc5e11109)) (q (w 0x131a550c985080e 0x1ec2551c1bf0382 0x1ec6283850b0b0e 0x1a2619a85ff0d11) (w 0x31e19980c712d5 0x56c3fc87251531 0x1624170896492d7 0x1f7c15a878a92cb))) (q (q (w 0x173c2e985890926 0x2a66283850b055a 0x198c47688c30475 0x2222461c7110e0e) (w 0x22260ad87f9089e 0x60c550caa11539 0x1c1c47687110cc6 0x119405d8896954b)) (q (w 0x162417085cd0f16 0x211c5088aa50fbe 0x21ec283850b1112 0x2a643d888571512) (w 0x1c1c44f815b0ff2 0x25ac43288710b26 0x1c94442478b952a 0x1c9454d478b8f16))))))) (q (q (q (q (q (q (w 0x1e2c446815b0ff2 0x14b432086f882b7 0x1e2e02883448df3 0x1b6e48086db1301) (w 0x1ec632b86a71165 0xd12423c169045d 0x2a5c38848578096 0x142c2c489309113)) (q (w 0x3043e1450b8a0e 0x4f40d080e702d2 0xf54438874900b6 0x187431a883709ea) (w 0x56c2a185930e22 0x1c9444285050a0e 0x21ec28587df0306 0xf4441b450b9512))) (q (q (w 0x150c28588650e93 0x142e0ad85050a0e 0x223439285df1109 0x142e43287f90a16) (w 0x142a3e1c26d0461 0x141428385430e92 0x86411d450b82b6 0x5ac18b84c88fbf)) (q (w 0x61419989848ff3 0x141c3a48542830b 0x142c545815b0a0a 0x17da0adc725110a) (w 0x8ca0c0c63b0302 0x2fc2ff4505915a 0xf5c2a14507816a 0x314456873a8a17)))) (q (q (q (w 0xab4536472588de 0x31e0c480c68e93 0x6260f081e909b1 0x22ea3ccc1690f31) (w 0x181c4668837921a 0x21c6249875890cb 0x141c2ff83330819 0x1240f88192881b)) (q (w 0x51440882e10242 0x1d9c22b887e828b 0xc4c1fa487b90c2 0x1dbc408875087eb) (w 0x124c0a248858eaa 0x223646688b2828b 0x14bc24982e10ba5 0x242c27f8a729177))) (q (q (w 0x1f92480c18311b2 0x16c0d24931849a 0x284602b80e492d7 0xb0a536c24d0fc5) (w 0x17643fe466d8cda 0x50c0a887828ffb 0x2a2e0ad87129513 0x8d254ac21105f9)) (q (w 0x1dba54cc16904e6 0x6bc3334a9b8bc2 0x70428a41af8506 0x17643e44667846a) (w 0x67414b898c954b 0xa5e2f287c6833b 0x1eba553c5e10f5d 0x140437e4aa98bd6))))) (q (q (q (q (w 0x17843fe4aab8a06 0x2ab62ec883a8ffb 0x199e0b486670975 0x217c43b88710f09) (w 0x16241254aaf8fb2 0x1d5414d87ca9563 0x28060ad8a009567 0x2ac416cc15b05b1)) (q (w 0x217c22b8764956b 0x20bc22b875c956f 0x8ec13186fc9573 0x1bf649887c884c7) (w 0x64a498c6ef0ccd 0x115c3b44abb8092 0x17ac435476990c6 0x2afe237878e957b))) (q (q (w 0x2b062c482cf1049 0x1362561c7d90fe6 0x1d643bb481d903a 0x9ec11a4ac58f96) (w 0x171c0ee4ac782c6 0x77611f823d0306 0x17422e3c52f12a1 0x137a4a8c589059e)) (q (w 0x1c4c4454ac98306 0x1eba389c15b0fba 0x2b2e3e487ad1582 0x17fc00f801b0341) (w 0x56c1644acd9216 0x6de0ad81b68593 0xa3a163c15b058d 0x56c145428f82b6)))) (q (q (q (w 0xa160ad82848517 0x1c2a143c15b050d 0x56c146470b82b6 0x264e0ad8992851b) (w 0x62a005c15b0015 0x56c105418b82b6 0x3e0ad800e8417 0x1d6a008c15b0021)) (q (w 0x56c0fa475b82b6 0x26260ad898883eb 0x19da266c15b0999 0x56c40b467782b6) (w 0x20a60ad8828902f 0x45a503c15b140d 0x56c4f4411782b6 0x27360ad89cc93d3))) (q (q (w 0x69a1cdc15b0735 0x864131415b82b6 0x98e2f28886834f 0x18fa381c00b0e05) (w 0x2b2c3e342b38566 0x2c00886f68c7f 0x2b4600886ce959f 0x2b4e2c2853711e9)) (q (w 0x2c008800f0dfd 0x51c0a1873095ab 0x179444949bb9376 0x1d8c0a5875095af) (w 0x3c3814a899512 0xb644c64ad98022 0x26744c94adb8b12 0x2b761718a28933b)))))) (q (q (q (q (q (w 0xb9256fc4b9098d 0xba570c55d0442 0x3c5684ae380ce 0xb6c0db4ad18016) (w 0xa32572c5d305c6 0x4ec3984ae78a66 0x2bae29385d295d3 0x14c422f844b14cd)) (q (w 0x2ec5174aed8ec6 0x2bc60a5877495df 0x2ec579c12513c9 0xb7416b81b695eb) (w 0x25041d584a295ef 0x12844e34af9904a 0x3c0094afb8932 0x250257ec00b0022))) (q (q (w 0x18f257fc5850a72 0x1284533459b8b36 0x3c567463d8932 0x2c0616281b6959f) (w 0x2c02578caf10fad 0x177c3dd4b018596 0x32c06887009607 0xfd646683f4960b)) (q (w 0x2c1e57b8911036d 0x221a584c81705f9 0x9fc35147138e26 0x32c41046a387ee) (w 0xc7c1a84b0b81a2 0x111438c43c5878a 0x12dc22a83bf161b 0xf041e68718961f)))) (q (q (q (w 0x6dc48388f69623 0x121422a871891ef 0x2c3e5878b13891e 0xfe4492c925114d) (w 0x104450e43f987b6 0x287609989348823 0xf6c1fb81331249 0x2c562488718924b)) (q (w 0x1daa58bc5350a85 0x1c6258cc457143a 0x223432e4b1b8932 0x2a5e54b86b2911b) (w 0x4258ec6ed0a29 0x2c862228b1f88aa 0x19363b982d50c99 0x264a01ec03d0481))) (q (q (w 0x147418346378c6e 0x2c962ee87fa9647 0x1c62586c4551619 0x2c6a593c485091e) (w 0x10e42304b1b8942 0x2cae09889349653 0x1936232846f0c99 0x2cb6221845315b1)) (q (w 0xa597c7b11135 0x17744474b3183c2 0x2cd62f4888e9667 0x289a16ec2dd0495) (w 0x1aaa513c3f704fe 0x24d259bc0bb08fe 0x9b444d4b39824a 0x2cf62ee87ea9677))))) (q (q (q (q (w 0x38a217c42f13dd 0x11942174b3f825a 0x2d064468a86885f 0x2a1c5a1c6030cb9) (w 0x4b415a88a4968b 0x2d1e2f48860914b 0x29ca5a4c5e910bd 0x242539c333065e)) (q (w 0x115c3b54b4b80fe 0x110c2298718969b 0xabe15782b2969f 0x24d2159c47f1509) (w 0x6fc0d74a85827e 0x2d4609a8934837f 0x2b3a5a9c61501c5 0x2ec59f4b5588a6))) (q (q (w 0x12642508ace967f 0x2d161568b4496af 0x1742362c45f0d89 0x15f43558465168a) (w 0x79a5a2c3db0b42 0x193c18b8b5991da 0x12e41b982330f4e 0xfda5adc21302d2)) (q (w 0x9c08348e991d2 0x1b4431a8b58804f 0x12e40b484c70db2 0xb2457c4b598426) (w 0x2d7e52282c896bb 0x69a5b0c2ef02b5 0xeac41241a79142 0x244a5b1c5a10b9e)))) (q (q (q (w 0x4bc3d54913827a 0x199a5b3c0bb16cb 0x1a0a333c8e31132 0x13e43da4b69827a) (w 0x2db62a588ea96d7 0x237430e819901c9 0x225c3d887710d66 0x1dc61ed80c10426)) (q (w 0x185254bca97112d 0x66432080e503ba 0xafc11f88dd02c6 0x2d0444687b10576) (w 0x1dc41ed80c10426 0x1f445ad883283bb 0xaec0ee87d08577 0x2a5a0eec4ed09f2))) (q (q (w 0x77215dc0bb08fe 0x94c3da41dd84a2 0x7745b7c4f916b7 0x1eae09287aa83bb) (w 0x23725b8c0bb08fe 0x2d1443b816902b2 0x12ea5a2c3db0182 0x1aa435286070dae)) (q (w 0x167c28683f70977 0x1f943ec85a102d2 0x2d9e2378b6696e7 0xf6c5a2825116e5) (w 0xa5a2c1dd0ad2 0x2cbc46e817d02c6 0x22343d8823f047a 0xe060821316ce)))))))) (q (q (q (q (q (q (q (w 0x15a44fe8439159d 0x1c565638714965f 0x75c05f86a90c0e 0x2acc3858b5107ee) (w 0x20945b18b2f04da 0x1d43f28a450592 0x2d14128800307b6 0x94c3e44b2f83ba)) (q (w 0x94c32686aa968b 0x2cbc0ee8b450b42 0x9443d6464d8182 0x2cbc3268b7384a6) (w 0x1f940018b448c9b 0x774326857d0b06 0x228433e88808007 0x237441e864f09e2))) (q (q (w 0x1194412887702d2 0x193610980c10d16 0x20940c184e91101 0x1dc44468465047e) (w 0x84c5a082ad0c9a 0x2ada274c1dd0182 0x12ec30e8aaf15de 0x234c28683f70d52)) (q (w 0x1ec411a464d87b6 0x9443ec867d82d2 0x15a438d864d04da 0x110c5b18ace8c9b) (w 0x27f412887d70592 0x2ec3d547718ad2 0x209450584650eea 0x94417787d71566)))) (q (q (q (w 0x1c6c52287710b42 0xc0ee84e90c9a 0x23b4199890085df 0xc4c18b87bf1142) (w 0x13c430a839708f2 0x229c4958a6307f2 0x115c3a9812516b6 0x1eec3de8a0b0ee6)) (q (w 0x94c2d0823900ea 0x119453143f9968a 0x1dcc3a98825024a 0x1eec50584570592) (w 0x2d1452282530b42 0xbbc00181dd07f2 0x8fa001c2ef16e6 0xbbe0608213111a))) (q (q (w 0x15fc3f28183168a 0x774001857d0b06 0x7762998a008007 0x8d2147c28f0546) (w 0xc3cd42a38c0e 0x30412887dc8007 0x39434b88dc87f3 0x190c30a864f0cba)) (q (w 0x9443ee82131556 0x1f041ed85010a06 0xc3fb83f904a6 0xfe6325833c8007) (w 0x13a617e8973102d 0x1c620acc15907b9 0x2db40ac45038872 0x284c5804159862e))))) (q (q (q (q (w 0x186c3ce876a8aff 0x6943c6863301ea 0x1d2c135805b0576 0x205c10885a5044a) (w 0x1e3215dc1fb05e2 0x5440a1886716ce 0x18ce277887c8b07 0x169449d46438006)) (q (w 0x4c44a3464b81ea 0x190c41c464d80b6 0x24dc07446438006 0x1aa430e8b688d2f) (w 0x22fc0a383f70e96 0x160c3b58b710f1a 0x14c048458387b6 0x1d2c1e9844308a6))) (q (q (w 0x1daa029c05500b6 0x20e20c5c74b0316 0x1dc643e871b89de 0x1c2c14c82c915fd) (w 0x1ec60b488728f57 0x1f1440b82bb0652 0x1e3416682fd04ae 0x1e7602d879c8577)) (q (w 0x160c35580bb0575 0xaea3dec00304ae 0x160c12b87bd08fe 0xde43a542bb8006) (w 0x219c301861716d2 0x1aac05d878d10e2 0x160e1ed8ac108ca 0x1f84177c18305dd)))) (q (q (q (w 0x1f1415d88910b06 0x172426c42bb8006 0x1a7c33188ed0482 0xf6c25c83f70d52) (w 0x21ca2c1c1830182 0x1a2c2c185c989ea 0xaec00189a10006 0x180e34587e08b07)) (q (w 0x4f40c546ab849a 0x1e3416a893516a2 0x62e06083db08de 0xfdc3548a790d3d) (w 0x49430d88a68f7b 0xb54120878d0cc2 0x1ef429385d3055a 0x62c43384570ed6))) (q (q (w 0x3041ed86ab08ca 0x224412687e10306 0x20e400182bb0b06 0x167a0c5c6430006) (w 0x16d42dd85b902d2 0x1f141ed84f510e6 0xc41c818b052a 0x20bc27a885e8317)) (q (w 0x2c00786b88577 0x2ec57845838022 0x13d441e459f8182 0x62a321c8770b73) (w 0x194411a418b94e2 0xca619488168d57 0x62c0018a710ff5 0x16720c5c5e30007)))))) (q (q (q (q (q (w 0x167655c83f704e6 0x255a38dc4ed0e35 0x2d643e8488d8412 0x147429f8a0102b2) (w 0x20f40b483070a1a 0xf6c27c88311066 0x24c20accb6b0e36 0x85c30386d7081a)) (q (w 0xfdc47486a90d4a 0x12e44758313062e 0x1672474c3db02d2 0x13e441881690316) (w 0x2dac001815907b6 0xc0444f88e882b3 0x12e411a88eb0c9e 0x9b42d783db02d2))) (q (q (w 0x1c6c27c88311066 0x96a0accb6b02b2 0x17420c5c00305ce 0x280416c85310a06) (w 0x1684469851d0a36 0x2c6c3ac45038b12 0x5660ac818a8b3b 0x562474c1330ec5)) (q (w 0x1d620acc18b09e6 0x12842c1418b8c7a 0x1b4c20548eb8932 0x240602b80e68da7) (w 0x134a0c6c18d05b9 0x28ac30a41c98392 0x6362c6818c85bb 0x2422269c56913f9)))) (q (q (q (w 0xc144054909892a 0x7d624f81f4860b 0x28b206ec1bd01b9 0xc0418d480b87c2) (w 0x24c62128a5e8637 0x23da4a3c3031465 0x21c40c548f78516 0xcde18183368317)) (q (w 0x29ca438c21f15c1 0x2e445243038606 0x77e0c381de914b 0x79a0cec2d50339) (w 0x93c0ac41e782d2 0x282e27c87d092af 0xc1ed8a8510c1 0x149c5274a2d8182))) (q (q (w 0xf6c34587bd08ca 0x28b4345c1830182 0x16bc50e887a945b 0x129c060800307b6) (w 0x194c5058a2d0d16 0xcda345c4ed12ae 0x185423b88a1007a 0x229c53183970626)) (q (w 0xadc099892b1026 0x2d0c120403d8182 0xadc1ed88610306 0x1d9a19bc0c10bc6) (w 0xf643c886d007a 0x229c44b8123085d 0x904330861b0d62 0xadc22b803d0306))))) (q (q (q (q (w 0xc19b80c10006 0xf650584f109ee 0x287400185e31571 0x282c1ed80c1007a) (w 0xf634589570006 0xcde476863103cd 0xe5e2ac85630495 0x219a217c4871629)) (q (w 0x121e01e800313c2 0x1c6402985410779 0xd2c2298443095a 0x14e02d874b0292) (w 0xd2e229842f096d 0x1aa430e805301d1 0xacc3c683db07ee 0xf424388910006))) (q (q (w 0x1d2c02d869680a7 0x1e34029834b0292 0x224400183db0566 0x14e01e848707a2) (w 0xc02981331699 0xf441c803d090e 0x2bdc4be8b0680a7 0xd2e30984dc8567)) (q (w 0x15cc2818ae71401 0x14c30183bd93f2 0x21ca243c03d02b2 0xf6c20384f50d42) (w 0x11944bb887d1072 0x101e01e80530b42 0x1ef43c6852715c9 0x1f844fc83db08de)))) (q (q (q (w 0x25dc43e8159077a 0xf402985a108ca 0x13c458c886689e3 0x25dc43e8183080e) (w 0xc1ed848708ca 0x14c1de87e10b42 0x38a001c03d02b2 0x182430a403d8266)) (q (w 0x3de07b811c80a7 0x24b20acc1670465 0x101e06084110a96 0x4400789930ef5) (w 0x23d429885330016 0x134c47544118afa 0x1df4523899d051a 0x121e4fc857d0b42))) (q (q (w 0x11fc06286d30089 0x9de13b82ec808b 0x12143ad80110e05 0x29c400144f1891e) (w 0x13de2f08abc8007 0x24ca304c0110ef5 0x1afc119468b82d2 0x287a34bc217016a)) (q (w 0xb3c5b146a191c6 0x238c44f85048da7 0x482282c6170c2a 0x1ef6248870380fe) (w 0x204e22184531251 0x21ee05d805b0e65 0x23ae22384590e31 0x24ae223845915f9))))))) (q (q (q (q (q (q (w 0x92a499c01b0991 0x11744204957844a 0x30401e8a230ec6 0x1eac1fc497d8006) (w 0x1eae21c892887f3 0x250a480c0bf1201 0x128452749438182 0x111c22c8ad8933b)) (q (w 0x30e1f180c293c3 0xafe15f817d11f9 0x211a505c169098d 0x9cc44a4a1d8426) (w 0x16ec17c8b16943f 0x162436942f98e16 0x234c13682348da7 0x181c0b48a170a1a))) (q (q (w 0x1e8a516c5930e22 0x14c0714a338306 0x14e06082130306 0x2a1c11f827b1661) (w 0x185447188a11136 0x30410980e30c2e 0x19744718a7e948b 0x8c252fc213148f)) (q (w 0xaf415c864104f6 0x185c30a88e31456 0x56a320c21315de 0x28ae2c48503059e) (w 0x8c2320c46f0c81 0x78432082c304be 0x238c4508a87047e 0x84c07186170c2a)))) (q (q (q (w 0x4d451587e10182 0x1dac394872f0cd6 0x16bc173845d0bda 0x78644185bf0ae2) (w 0x84c50f82ab0e75 0x150c1e1874a84bf 0x234c17681c50402 0x6dc450851d0ce6)) (q (w 0xab417182db151e 0x4e447585310ba6 0x1e3458d8a1f0ae2 0x7843fd887d04be) (w 0x150a12fc89508b2 0x111c57c42c3873e 0x1674335c5890c83 0xb0c47a459d88b2))) (q (q (w 0x14740e288eb0a62 0x15c4281858905b2 0x97c3f0859d0a07 0x8ba12fc4a7080a) (w 0x197447184e70f62 0xab450f82131162 0x25dc58d878d067a 0x1f822cec4590b42)) (q (w 0x97c19e859d0a06 0x4d44f2425f8ff6 0x167611c89430a07 0x1cbe07186511135) (w 0x1d443d8c12f13c9 0x8e44a1845d0b3a 0x225606085028b3b 0x2302458c0c113c9))))) (q (q (q (q (w 0x111c31448c180fa 0x18a622c85a112ea 0x287e57a845d0ead 0x164c38886071135) (w 0x1d52531c26d1457 0x250c4564a7395ea 0x1c2c29987c31402 0x227c38886070532)) (q (w 0x162453947c38e0e 0x111c28e82c915f2 0x10142c987c311a6 0x129c237845d0ae2) (w 0x26a433587748f87 0x16fc25384050f86 0x16ec1d984aa8cd7 0x16ec20484a28767))) (q (q (w 0x285a204c5d3088e 0x16245ab47c382d2 0xb54385815b15ba 0x16ec0e282c282b7) (w 0x2882539c8f50587 0x288610980c1026a 0x2042a1839f0241 0x29e647585bb0a6a)) (q (w 0x8e4542c22b04ad 0x227c45682309557 0x2abe30b861511c6 0x20e2559c0bb145e) (w 0xbe647582f90776 0x22b441c8a7f0b91 0x185c30a88e3113e 0x11743b580bb145e)))) (q (q (q (w 0x2ade448846d0f1a 0x14d453c824903f1 0xb3447582f90102 0x20614488170e16) (w 0x3720fccaaf01c5 0x29fc3268215142a 0x13d443981690d42 0x1b3425583b51072)) (q (w 0x185430e88e311da 0x4d42d78b690c2e 0x11c43a5845d0ed6 0xed60b4850485f3) (w 0x14164f98af50f21 0x1a72326c0c51465 0x111c22c83b30a6a 0x14162ef85048767))) (q (q (w 0x150a05fc0bf0e29 0x4dc29a874f0786 0x11642dd83b30d3a 0xa6c3b7870b088e) (w 0x1b242ef8289102e 0x2fc4f243b38e1e 0x12a42c987110c0e 0x1dbc0eb85930766)) (q (w 0x222c136829b0e16 0x1d3a05fc5df104e 0x29145b489a908e2 0x4d4084888b05ce) (w 0x1dbc2c987110c3a 0x177c28280bf08ba 0x22442f187fa817f 0xecc2f587a08767)))))) (q (q (q (q (q (w 0x2a1c1b686608767 0x4d4029436d818a 0x1026299840880a7 0x1022254c59d0cd5) (w 0xa2438582c9102e 0x14c57e44098532 0x56c56e849915aa 0x56e16a8a410e16)) (q (w 0x18a42238a2d15a9 0x116422e857102b6 0x12a41fc82d51482 0x2fc0adc57103c2) (w 0x288404087e0817f 0x206136829b0ed6 0x2aac3f082cd05f1 0x204236871b10fa))) (q (q (w 0x56c05f8891156e 0x2fe50f87768103 0x2b1422e88950ead 0x116405f810915f6) (w 0x97c04083b30bd6 0x1c1a040c0810766 0x279205fc5930c9a 0x786062815b8252)) (q (w 0x56a12fc64d16a5 0x2a743c387670baa 0x8e42b883f908ba 0x164c293870c82b7) (w 0x1e1c3c288290ba6 0x56c232846f0ee6 0x10244ba857107f2 0x56e2d08405094e)))) (q (q (q (w 0x1d54094894313c9 0x56c5ae85890eea 0x102446984470a3a 0x11742538571080a) (w 0x2fc324415b8102 0x56c49c87910dfa 0x2fe2ef8081080a 0x1ddc22e81e10ead)) (q (w 0x78616c864082b7 0x27e40ad87cb0b12 0x101405f87af0766 0x2fe2f58081094e) (w 0x2b640db849915b9 0x290414a82990512 0x1194255415b85aa 0x149c34085d30c8a))) (q (q (w 0x131406388d9159a 0x226444f88ed0d92 0x1c3c0b586630c6a 0x285c38887090e0e) (w 0x8e403a81830b26 0x93437b40c78972 0x440058137018e 0x278c0078ad515b2)) (q (w 0x18a4223892b0a1a 0x29040ad88d306f2 0x15c4001845907f2 0x164a063c2d508ba) (w 0x304489413794f6 0x164c388861d02b7 0x1f2414a84710e9e 0x198c4768aa082d7))))) (q (q (q (q (w 0x60c2c987110e0e 0x1924321816b055a 0x20406386fd018e 0x2902063c0bf0bbe) (w 0x13344e3816b85b6 0x116457d8add088e 0x31c3d783b30b42 0x2fe04085eb017e)) (q (w 0x15c41fc825f10f9 0x31e1de87e1018a 0x97e450889f0e49 0x129c12f861512f9) (w 0x1f141de87e10f1a 0x4a423780c70ff6 0x1f1422e876b0f1a 0x2772063c0bf0102))) (q (q (w 0x17d4087852b0a52 0x16c31387270b96 0x15141f1805900ae 0x11419886610cc6) (w 0x2ec1608183123e 0x1dc43c6881f1342 0x1dac3c6812908de 0x31c1d9889108ba)) (q (w 0x31e04080bf0f8a 0x2b74475816b036d 0x1f1422c89f91636 0xa660638081017e) (w 0x1540a382111695 0x2cc48980e70e96 0x60c3d188390c2a 0x1f843b883710182)))) (q (q (q (w 0x23ac2368135049a 0x31c14c83b31122 0x2fc3e2845d0ed6 0x128c4c640818102) (w 0xc1c28e84470592 0xb22059c57d16c2 0x2fe2be8b611646 0x129c20280b316c6)) (q (w 0x22aa059c0810afa 0x11bc0fc40c7844a 0x3c09c877b0176 0x24ac4e380110016) (w 0x116412a828f088e 0xdb437b413984da 0x3c15682d90822 0x2be425180110016))) (q (q (w 0x147422e84471256 0x129c2028139060e 0x150a09cc4590afa 0x9520e2c51d038a) (w 0x9940e282a5051e 0x293c1cf857d16c6 0x9520e2c1390a62 0x15f45b182d90166)) (q (w 0x714183851d0272 0x293a09cc0810166 0x111c56c85310586 0xc1c1328459054a) (w 0x95416c851d08ba 0x101405981390c82 0x2ce040857d094e 0x3c09cc4f90d71)))))))))) (q (q (w 0x116452080110016 0x14c44ce41c5888e 0xb6c170822884cb 0x15f41868567038a) (w 0x15c4005800f061e 0x111c13280110b42 0x2ce059808108b2 0x5a456f868b0db1)) (w 0x1c58426 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,16979255381),(2,212945636025492529259076435972),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(16,515044718053547161499015979150),(19,56825601668094157741260933),(29,1612345298024325127),(30,153935990202390),(31,125356473065558),(32,999917878961578119),(34,4685864852973475381279),(41,3800466176180469800989),(55,604183655912936430039030988932),(57,8302034751047723458720),(58,1491011),(64,1139547059461562455),(66,113260906021007),(69,62871706505693199774892168),(76,186922681163795),(79,7932901679850289528979),(85,116560313417877),(86,8412688192242479177875),(88,7637744768021773295756),(89,9408979005407664808023),(91,1788082988123422751),(95,1148557009912078527),(97,1540282755446136851),(99,77078356151936474907369655),(110,4575283464424686755886),(111,1135043454063018081),(112,382851050450894856),(120,999917878961037335),(123,67103463518288104782012566),(127,102265185853586),(137,37056632180424777868648959363538632844),(139,8043748802220925706372),(147,26296534901074886576562205),(155,4464607518425262374934),(156,136898996650116),(162,631418941572030871144412455062),(172,169328347856901),(173,1261061227816607761),(174,2531449),(175,544968543817842724),(181,140201625608351),(192,2150098843603716468584701136879620),(194,1612345298226176007),(196,1612345298024652847),(197,9408979000460064317536),(198,8523220018653901873302),(203,1148557009039663285),(205,184724061036560),(206,9408947485158948462749),(211,15237452002731508555814),(212,8120434696),(213,1148557009173881015),(214,8120434705),(215,307041168638452088749129302044),(219,12483674284),(223,307041168638452088749129244700),(226,486445391383289909),(227,1067459227310989472),(228,73753182891143743202107565),(229,4949472500775113761819442522833044),(236,2433145),(238,1148557005482746028),(239,13209264929289064030255),(240,5172640920948257372057794686320798),(241,1396146124410445839),(243,886454532439467932373360197636),(245,126941269622481847775969294),(246,126455716831366),(247,1071986467646464175),(250,1148557007630278815),(252,3468379732013882802198),(257,15302434965),(261,106115355779217),(278,18135842874291025558609932),(289,2576138397605860767789380566040598),(303,15237447501881062907935),(304,1396149423549374502),(305,138546586148961),(308,981889732597473426),(315,96716463925149484414402589),(320,4612235513113841344541),(322,106115557138606),(323,106115557081245),(325,103915996954781),(326,139100905971886),(331,1135006070264832052),(337,238048294379556),(339,1135012671898681500),(340,1135011022027219100),(341,170978085085234),(343,14905446628856175190060),(345,549700692145356836058130727057),(349,15033204832),(351,1396185707164639279),(355,106115691282591),(356,140200686117036),(360,1612349146651205702),(364,140200551833772),(366,1265563178176593975),(370,631425893670432554441829171358),(375,463918596079673397),(383,4990042282019735149658621567631494),(385,262474421489161483201370275844),(386,32039670540121858879045636),(388,108311694327940),(389,109411205955716),(390,116008275722372),(391,124804368744580),(394,1013428127148531847),(396,1459212463857246212),(397,3689691126247949647876),(404,1139536612759666865),(405,1026937276964839556),(410,1468220762757849094),(411,1052373858783932617113202999300),(413,65289669037080275546341511),(414,140204712976574),(417,8191327264457945694343),(418,1035941177416278150),(419,1035945575462789254),(420,1035950524204638342),(421,1400676115538296870),(426,1819512527936503857),(427,1612420065151197239),(428,2302073),(429,9298163434072474353694),(430,1612345298225651719),(431,1837514832556367876),(432,66522601144328),(433,64986846921532349673291806),(434,15053020595190753755202),(436,112709740839044),(439,113809252466820),(441,10957937993567776989237),(442,120406322233476),(443,4685936921012873895984),(444,1148524020469325969),(457,1612345298024800335),(459,1130507972356915350),(460,9408960992110882447510),(461,981897982156251301),(473,139654621298785),(474,10367525084670017839126),(478,9408979024649320308856),(482,68010047270111171421732997),(484,7969916788280344584325),(494,1387164214124494853),(498,162734633418759),(506,1878056575655624781),(508,1148557009576845505),(509,186922681532467),(515,3800421137436423675942),(518,1012738319093439253098075930628),(523,999917878962077846),(526,1013428127551529110),(535,9150598493085333971064),(538,12986944727088527310875),(539,3800484181233130405896),(563,1612345298226110519),(564,138551887667265),(565,12618036870511105556559),(568,869299194304913553),(576,869298644079050780),(579,9408979025200216973342),(600,1603338098971279413),(605,187473981120565),(606,9003074084491283169444),(607,15436906723),(609,5030552625516973389041000359534712),(614,1139548157161939118),(617,1148557009912176828),(621,1144039664711049316),(624,131405062922374),(625,16040648871),(628,619028357324096065914090545309),(632,9408852910117267865652),(635,139653010104385),(641,66526963277846),(643,1842020080779714564),(644,73752444949314404689027219),(645,1071986468787191953),(649,1639370194458083372),(650,1639378441399271468),(657,73752924623204367514050724),(658,1135037413527748780),(662,1648386740299874350),(670,1144045712428351662),(679,136902620913718),(685,73752444949314405024301189),(693,9187451443338951557268),(694,134702322122872),(703,4219219100147671792618166002262152),(705,119860593524936),(717,15385147559110341443610),(719,7121262956101197553687),(725,74357940935341590908985522),(726,139654890217658),(732,17047527550),(737,3984951637362918866980),(738,216193674982375432),(739,140204511649982),(740,136352931709028),(745,140203706269886),(760,1751936540138848260),(761,1396185707164516383),(763,1787965337157812228),(764,27917549576),(765,1751958533056086060),(766,1823994134176776196),(767,1842008532686258180),(768,136903425572948),(769,9150404781669125644373),(770,3514653),(771,3547445),(772,65894058146376852752597022),(773,1769972931565568044),(776,3186967),(777,2941239),(780,1616826354777866278),(781,3514649),(782,3547417),(783,3416349),(784,25692699239116720486719500),(785,262470492037476332793191841836),(786,3547421),(787,3514655),(789,139651466641510),(792,3481897),(793,136352931709030),(794,3547433),(795,1148553159809269919),(796,14499618272979467206722),(797,1783483730447679532),(798,9408848406517640323168),(799,67102024384000181699788852),(803,981902380337037398),(805,76471568700152851494854813),(806,15237474527328594223135),(808,2531609),(809,17047691390),(812,1026930671908069381),(813,154485410668594),(817,3547447),(819,15386223935914628448309),(820,3350845),(822,118479379190005248588890142),(823,1008928926440472734),(824,1148557008301646014),(827,1148553159809441964),(829,1603340847884836932),(830,454911396824973365),(831,3318085),(833,18790744081),(835,169876627103766),(836,25994783133581884581265412),(837,238051045842994),(838,3187055),(839,14610298737421724516418),(840,968384434159108228),(841,1148555359436914878),(842,162734499299333),(843,391842307055550483),(845,2990417),(846,1144034165945630846),(848,229255422976053),(849,37783433354946641343717405),(851,3514709),(853,154485410668580),(854,9076798003793396162710),(855,1148557009912316094),(856,3514711),(858,80273342496875),(859,1026900988382969956),(860,109960961769604),(861,138551954997350),(862,7969961829224622252167),(863,20736901142),(864,954843394345042004),(865,76170185763930494244798588),(866,1139523968308584512),(868,3514721),(869,864771401797632064),(871,1134987379439861884),(873,1148557007093506231),(874,1013428677844263072),(875,3481957),(877,4058747622506614882342),(878,1004420927826411550),(879,3449191),(880,3481959),(881,7932955736241568268438),(884,1143994578694602878),(888,963850593599782998),(890,1652857348336697348),(891,819735405523927094),(892,38085258972469627871150124),(893,71937838568131166416920721),(895,1035908187637710950),(896,1008886589873487968),(897,67103020796430335752716433),(898,657604719426961424),(901,139101174472878),(905,8191169589537149902902),(907,3416445),(908,1117012568181407864),(909,1892472),(912,16711843924),(919,270246217769025558),(925,11437373174605322534943),(932,140203705229375),(940,1148557008100057247),(941,1148541615004549255),(948,139095402348572),(952,16643981414),(956,16711745638),(957,711649014467035166),(965,1035941177416278183),(969,544992186539212853),(970,66524480446514),(971,1148557007630098495),(972,238051045859381),(973,16711680064),(974,18790719505),(975,140200484135007),(977,15237433991081509568534),(978,2547833),(979,3726683693039764258852),(980,1265563178176782358),(981,1004419278962262100),(984,66526963294230),(985,108210298332287599078989862),(990,68009715161141307633746065),(993,544994935452770357),(998,1148557009711014095),(999,139654889152577),(1007,1396149973305188390),(1012,900819991635959871),(1020,1603336999258464261),(1022,138551351042169),(1025,1391671665264181284),(1027,108207347366689597001867360),(1029,188022595969055),(1031,1144052860461187169),(1032,9408663734191356371094),(1033,1139534415011627092),(1034,8449581680389965119635),(1035,12953534641),(1036,102762605831897403118108676),(1037,65289853509024612403519621),(1038,59485184138905808780406803036318613508),(1040,1116972980930379896),(1042,1148557009710989502),(1044,1148557006153965749),(1051,12545173125541331902493),(1059,1387164214594281522),(1067,1035941177416278159),(1074,15976758415610691887133),(1080,77078356052838589461323934),(1085,711647911800397833),(1090,440756830163169145189180882972),(1092,25300221960),(1094,7674633752569565028488),(1098,544988887064698909),(1099,1540282755446382614),(1100,3416421),(1101,169328817659957),(1102,9408812373322977894598),(1103,3383639),(1104,3383607),(1105,1148544913472209071),(1106,35737819324447),(1107,153937466810400),(1108,140203706269907),(1109,77078356151936474907336882),(1110,1540282755446104086),(1111,1396149973036736534),(1112,66526292402208),(1113,22817726549),(1114,9408839395470833500310),(1115,56826191963905616159858828),(1116,968391031363379333),(1117,1148544913673478303),(1118,9297884160865784561694),(1119,9150310206077084893214),(1120,77076031555910372343144593),(1121,13909308940825689251878),(1122,534844504167757660019835174942),(1123,623997346740324037168890609694),(1124,2548021),(1125,154484605239304),(1126,3416405),(1127,229251731570724),(1128,8523368657784919367830),(1129,1148557009576886460),(1130,8191327264457543114887),(1131,9408852905719019782279),(1132,1612349146651205687),(1133,7822288786995836600404),(1134,169328482099236),(1135,139104060145843),(1136,3088693),(1137,3416373),(1138,109961766690839),(1139,544969643463688223),(1140,1008892084880941089),(1141,1139547059462455416),(1142,3383655),(1143,1144045712428294318),(1144,74357239914028594649227462),(1145,169330361204789),(1146,1148557009711120606),(1147,9408654724793481027741),(1148,9076798001593969721415),(1149,1387141674270367780),(1150,1396149973036736550),(1151,959376134184804486),(1152,153937466621959),(1153,186923621195844),(1154,76473634987712128990462130),(1155,140204578291884),(1156,1148538315932745878),(1157,1396163716931960851),(1158,22817710131),(1159,207263646523428),(1160,67102393593621030745907350),(1161,153938137628689),(1162,74357940935341591244529842),(1163,544987237797257254),(1164,18791800983),(1165,9371927887426607882361),(1166,572010482681421855),(1167,1396172513494884383),(1168,105563586043937),(1169,2287643984012358369288),(1170,391859901187940381),(1171,8191327264457543311495),(1172,981901280825409620),(1174,26297162157928486757777430),(1175,1135012667737473121),(1176,75264118773201901591314632),(1177,13134536697922050924549),(1178,46734747369494),(1179,18858287186),(1181,9224227824150620070042),(1182,1396151622304055327),(1183,47834460323862),(1184,1148557009711120574),(1186,1396146124611698710),(1187,3763487110841554223108),(1188,7674624745369370738828),(1189,9076811516241478590614),(1190,20871118870),(1191,1144038014705451036),(1192,1148555358832697527),(1193,9002984003701568995476),(1194,1144001175160299550),(1195,9076653871010919268502),(1196,2150128559605231334346751075393563),(1197,9076811514592278274246),(1198,972895730301067411),(1199,9150553435095270719608),(1200,9408965501208202059959),(1201,13422952457),(1202,1148555359033942175),(1203,1013431976446255264),(1204,314470321470415540720478142508),(1205,162730942431249),(1206,102265051635858),(1207,10478160494420612603933),(1208,8302007728900270194847),(1209,75564874335441879278280861),(1210,139105000005820),(1211,140204511650014),(1212,9408852906269715513494),(1213,1144014369299832886),(1215,62871559003799854343397511),(1216,1612349146651205670),(1217,9408852906269715611798),(1218,1612345298226036774),(1219,9408852893623519674527),(1220,1148553160883183793),(1221,1148557009576493229),(1222,1148553159809417388),(1223,1135017067729657917),(1224,9261364533069014925476),(1225,9408947485157673500831),(1226,11437373174605322436639),(1227,1148555360443285679),(1228,139654889152609),(1229,7674633752569565028492),(1231,140201759989950),(1232,1116998822607650870),(1233,11437445226701466550279),(1234,1148557007630352543),(1235,1148557008100319422),(1236,869299739899117598),(1237,7674638256168252850309),(1238,77078171589914098054824056),(1239,1139547058992291960),(1240,382840056878202911),(1241,139651399491681),(1242,1148557007630377119),(1243,1261038134381240328),(1244,1148538315999994054),(1245,725166955476254736),(1246,1612345298024710199),(1247,1612345298226036791),(1248,9408812373322977894601),(1249,186923755413509),(1250,9150589481488032718968),(1251,981897982156210240),(1252,1076486768202145926),(1253,62871559003799854209179781),(1254,1013429776953188487),(1255,138551350992993),(1256,1396149973036736543),(1257,869298093987987519),(1258,8302007724501753921695),(1259,22817710147),(1260,1144037459044016224),(1261,1396146124410372127),(1263,9408708775685859303581),(1264,1139527817538994228),(1265,981897982155816976),(1266,8120434710),(1267,66524144730143),(1268,9408654726441876037777),(1269,32038895664264827462058000),(1270,2941049),(1271,1013431976446206112),(1272,1639378441399271473),(1274,9076798001594171465878),(1275,1148557009711063262),(1276,140204712566957),(1277,9408852905719624155286),(1278,1148557009576632508),(1279,18790744069),(1280,1148557009173799084),(1281,1711436585125961788),(1282,1396146124343336982),(1283,140203236270257),(1284,1878069770868924493),(1285,1603340847750594613),(1286,77078245480477032210555014),(1287,10478097448975510798365),(1288,18790662151),(1289,62870636653085369849487496),(1290,1612345298225864751),(1291,544994935452770340),(1292,25300738099),(1293,1013431976379097248),(1294,1387164214594297909),(1296,3579060196456274501661),(1297,153938137980950),(1298,9408852906269245431953),(1299,4612068869479248314397),(1300,140202632265903),(1301,66524480462901),(1302,77078356151878743365558325),(1303,153933708501014),(1304,2793593),(1306,1148548761964372158),(1307,140202833731774),(1308,9076798003793396162695),(1309,1026938368556441637),(1310,140204712960188),(1311,1031442526463664276),(1312,140201625632927),(1313,9335178535360133603501),(1315,170980836548658),(1316,8302034751047723122833),(1317,2924853),(1318,9076770979996205965462),(1320,1400686560898859058),(1321,9002984002601856114836),(1322,140202632405182),(1323,1612420065151172678),(1324,1396185707164639263),(1325,62871706577752443885592712),(1326,9076798002144061571207),(1327,170980836565045),(1328,1387177408398270493),(1329,103911969447989),(1330,1130525566757953671),(1331,1008926177124515936),(1332,1148541614467653792),(1333,9335178507318895321174),(1334,1135013221117165622),(1335,10134429728),(1336,8120885333),(1337,77078356160950271030567085),(1338,7121298999746992775313),(1339,124833028351988749761298454),(1342,999917878961954963),(1343,169331569106994),(1344,86871887847441),(1345,423386199433150495),(1346,16644489269),(1347,1396163717401862197),(1348,869283245211238428),(1349,1148557008100057269),(1350,544992183921860661),(1351,1396172513494884405),(1352,207264720527413),(1353,1261024939570503688),(1354,869299194304921745),(1355,423386199433068552),(1356,1387164214929825821),(1357,1144000075379777564),(1358,544992186069606455),(1359,1333122118241878024),(1361,1603336999258267693),(1362,1144013269788205108),(1363,864790093025452084),(1364,864790092622602292),(1365,16643448885),(1366,138551887913081),(1368,9408695262138332397718),(1369,3468379732013882794013),(1370,9408663734191759081622),(1372,139101643472924),(1373,126455515504783),(1375,9297870650066969813079),(1376,1148557008100139191),(1377,77078356079876674463203382),(1379,169328347815965),(1380,1612349146650951735),(1381,76472749255711228795732020),(1383,981897982156128310),(1384,1135026966690889852),(1385,1148557008704356559),(1386,1035947774888738918),(1387,1144052852273913953),(1388,981897982156111924),(1389,140202632208556),(1390,140202632143007),(1391,1603340847884836900),(1393,59243416400319521383055493),(1396,702640711069343772),(1397,140202632265839),(1398,9408979019704268750876),(1399,153937466613789),(1401,66522534092822),(1402,66526292205597),(1403,105015642783903),(1405,9408843892471847182400),(1406,981897982155915292),(1408,106115691372716),(1409,1008905281101307956),(1410,8264965591174996852832),(1412,869299194305134752),(1413,9150409306713055330424),(1414,1117016416471720056),(1415,77078171598921843977986168),(1416,9150598490336890331256),(1417,9408956494009483894904),(1419,1062963875161702575),(1422,1819522426494091308),(1423,1013429776751501459),(1424,123708883837075),(1426,1116998269227999352),(1427,9408956494009484279928),(1428,1008928926306238620),(1429,382851050249568273),(1430,1139534414608760884),(1433,1135043454063018049),(1434,1135043453593067585),(1435,69824827531295),(1436,382851050383843350),(1437,169337474703413),(1438,109964048719997),(1439,153937466892319),(1443,1035951067986968641),(1444,1026943868732211265),(1447,1139547060267761784),(1450,9335065931073784823862),(1455,1148557008569901247),(1456,1148557009710751933),(1457,1148557009710866622),(1458,3579091736499086155798),(1460,18791276561),(1461,16711581748),(1463,16711688244)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755667,get4 s2755667 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755667 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8a630a889f1159 0x1b840d0805903cd 0x1d9432f837302d2 0x60c029823f0ede) (w 0x29fa029c0c10426 0x1d9c132c1350d7e 0x30402984ed10da 0x211a029c45d0426)) (q (w 0x9443e8428f8c0e 0x13cc029829989f2 0x14e059808116d6 0x1faa152c6530101) (w 0x20427c82a50bc6 0x3a2029c0530166 0xb0e13980b38d56 0x288a16dc2731441))) (q (q (w 0xbe610982730cb6 0x24b411f85490695 0x97c30a8a22860f 0x3043cd84f9090e) (w 0x13e43bc425f84a6 0x13e412f854e8663 0x101c2a6830684bf 0x14c12f82a4860f)) (q (w 0x184c46c425f8102 0x178c129879a854b 0x14e029808104be 0x8d2040c44f10d5) (w 0x1d0a12fc26d02ba 0xb3430e84710f3a 0x2bd42c987830e22 0x11743b1825f04ae)))) (q (q (q (w 0x1eec433885f02d2 0x8d212fc44f00a6 0x130415d434b9496 0x101e1d5854286db) (w 0xa243858817162d 0xdb2204c3bf0513 0x97e029825f089e 0x11642c4818b03c1)) (q (w 0x78639d87828317 0x14c42c48a731401 0x1f5c109815e8823 0x9b42238a670822) (w 0x1fc42f0886b08b2 0x57e02987bb02d2 0x25dc45084a103c1 0x71411788610c9e))) (q (q (w 0x299c3eb82730426 0x1174223818b0ec6 0x57c469850d0a3a 0x15c4202885f02d2) (w 0x21ac22c85a10f76 0x57e02987f10bc2 0x150c3c181fb024d 0x49e298899f1482)) (q (w 0xab40c5c7a511f9 0x10443eb8183024e 0x139c3b18a6710c2 0x145c4ba845d088e) (w 0x21ac2d0845902be 0x1eec43387f10bc2 0x25da093c25f00a6 0x113c093415f890a))))) (q (q (q (q (w 0x7862328a9c824f 0x1f5c298822f8ba6 0x111c126886114ce 0x11642b8882907f2) (w 0x14c4500825884bf 0x27e412f844714ce 0x2a7212fc86708b2 0x1f5c43088070b82)) (q (w 0x1046277882e87f3 0x1c1c476824d07f2 0x217c2f087f10b26 0x49c12f886b00a6) (w 0x14c1b6805310ce 0xb545204127889e 0xdb6060872e84bf 0xfe6223845914cd))) (q (q (w 0x7e2243c4850ba5 0x30418344a38176 0x26c05443078306 0xaae1558a868953) (w 0xb0e09981690585 0x49c27c8053105d 0x49e29e854280a7 0x1eaa029c44f00a5)) (q (w 0x2d843578b6309a6 0x2fe424857d017e 0x131600180531055 0x204a269c24d0f6d) (w 0x2b4a282c5890f9a 0x8ac12a4529891e 0x153e2a285ca84ab 0x1e643db8829045d)))) (q (q (q (w 0x1c1c47688d90a4e 0x211442185930e22 0x14c00184c509de 0x2ac40578912845f) (w 0x26041bc817b0e7e 0x1c1c30e88ed0cde 0x28b42ab85930e22 0x2d844a087b70a4e)) (q (w 0x1b4c56082cf049a 0x211411787d30b12 0x10142ef884d09de 0x14c4218841098a) (w 0x1c84424459d8006 0x14c001859d0b97 0x167427a84c48b3b 0x1fb42f585ca8b3b))) (q (q (w 0x14c00188410b3a 0xc11780be8b3b 0x1b4c40940bf80a6 0xc02980bf0fa6) (w 0x170446c40bf8b3a 0x13bc422422f953a 0x1c1c476822f0b83 0x213442184c50b26)) (q (w 0x2fe0298003017e 0x2fc117c4f91091 0x2fe0298003098a 0xbf420681fb0d29) (w 0x153410b86ef04da 0x199c11a814b059a 0x1d7c57a877f14fe 0x12c450b838108ae)))))) (q (q (q (q (q (w 0x94442488050b5e 0xc0b488990b3a 0x18d438485c100a6 0x1c1c44f87110c0e) (w 0x1f4c12888490b26 0xc42184c5017e 0x2fc3e984d300a6 0x131427a80530006)) (q (w 0xbac1478710817f 0x1fb410988b10b26 0xa3e0298003017e 0xbae0c187a51329) (w 0x2b74409816b0999 0x2114175877f0926 0x168414787b709de 0x167426285e1109a))) (q (q (w 0x14c42180bf0fda 0xc02985cb0006 0x1784282884c82d7 0x5ac3e980bf0fda) (w 0x8bc00180530b3a 0x13d40298003098a 0xab43cf4053898a 0x5ae18e8a66817f)) (q (w 0x8604781cf0041 0x47a0e7c209036d 0x7ec4e9422f80fe 0xbae0b48234851f) (w 0x21e218ec0590a0d 0x24ca206c88b067a 0x242262c0e902de 0x34412544d38752)))) (q (q (q (w 0xeec1e3800a8a0b 0x2ec09280e68a0f 0x1706162893a8b3b 0x10520c7c18f0a09) (w 0x218a282c48b084e 0x221c2e9848b0bca 0x2154167840d0a5e 0x103643c888b0fba)) (q (w 0x221a2e5c5eb0fed 0x218c24585e713ee 0x163c20687f70b96 0x21e444587dd10aa) (w 0x103643c84ed1106 0x1ad22e5c9ed09ad 0x1756007800b0022 0x220a2fac4f91069))) (q (q (w 0x21ba131c5f504c6 0x2d843e089750f86 0x16842f587f7049a 0x13f42fa888304c6) (w 0x222c3ee88550b1e 0x141441a4263881a 0x1c1c47684d7065a 0x258444185610b26)) (q (w 0x163c28084ff04a2 0x179c389825a89af 0x220a27fc7f70b22 0x222c24584ff0bea) (w 0x135e3ee888b09ae 0x13fe1f384210829 0x215413184d710c5 0x4943c44263881a))))) (q (q (q (q (w 0x218c09189710ed2 0x135e537841c881b 0x103422184530baa 0x218c41a83d1084e) (w 0x220c2ec85df110e 0x155420a440d8bea 0x215420682628a03 0x103647983f684c7)) (q (w 0x1920bec17d0301 0x15744b94181870a 0x154420c45558ab2 0x4ec09687328bab) (w 0x18a6028824a8beb 0x1022320c48512a1 0x1052204c9750a2e 0x48c4ff46438672))) (q (q (w 0x19fc41583191436 0x13241c086670dda 0x22643508a7f0a96 0x1c44384861d0c0e) (w 0x204c24481690b26 0x20fc42187b71092 0x9342d78251089e 0x1584204464580a6)) (q (w 0x204c2448339082a 0x20fc415858f084e 0x1026227864500a6 0x20b2322c3a70a85) (w 0x1024001864989ea 0x199e4018a7e8cb7 0x2164335c90f0b25 0x1ee432d8a3b04a2)))) (q (q (q (w 0x196e2048003049a 0x190e24484270c85 0x238c466890d14fd 0xf6432188388d57) (w 0x3a430b88cd07ee 0x115c5a7876b0262 0x1d2c2c7840900b6 0x20e2357c65b04a2)) (q (w 0x2d3c24484b7084e 0x110c35781531622 0x19aa357c65b04a2 0x20c43da86b582d2) (w 0x1afe3578409049a 0x2a043988a2f0e65 0x164c388861d13ca 0x1b664b181a88d9b))) (q (q (w 0x1cc237ec24d0f69 0x894092812b0416 0x5ec01c824b000a 0x8e40d480e50346) (w 0x7ec2c987110c3a 0xe410889628073 0xf7c3ca826d05fa 0x59c4eb83f70a9a)) (q (w 0x164c384890f119a 0x4943be403983b2 0x3540bdc9e50eba 0x134c20f41d9815e) (w 0xbc42c184890782 0xf640d486d900aa 0x164c38488cd07ee 0x1bf42c781d90072))))))) (q (q (q (q (q (q (w 0x115c32d844308a6 0x82e20486af0006 0xec29084bd0f0d 0x15bc11c80051602) (w 0x49455c44bd859a 0xc442a4820b097a 0x275c1fe83f70132 0x2334476816102ce)) (q (w 0x5ec3848707121e 0x76401c82cd0b26 0x1abc32d858f094e 0x102400186bf08ae) (w 0x54c36c40398dfa 0xe635780390246 0x24d20b3c1ad13c5 0x107432180af07b2))) (q (q (w 0x163c221845302ce 0x1abc20480390cb6 0x1ca0b3c1530246 0x2a4a039c4270912) (w 0x28bc57e417b80b6 0x2bc30e877b08ae 0x105420d8711091a 0x2c08b830d0b26)) (q (w 0x114c039800f0022 0x109c2c7844302ce 0xe6357865b0072 0x59e32380031251) (w 0xd120ecc58711e9 0x902105c39d001e 0xf2c56c43d98f4a 0x12f62448a488813)))) (q (q (q (w 0x1412269c5510a01 0x52c50d45018b0e 0x36232dc48d0a0b 0x234420a86af891a) (w 0x247a35fc4270b16 0x1bdc246877b0582 0x141406c46d98072 0x1bfc21386d9082e)) (q (w 0x14163d280390d7e 0x1054357c6af0835 0xdbc28287190b02 0x110c08b80390dd2) (w 0x13d41954505884e 0x113c35fc04106a2 0x14144e6800f0912 0x14162138443022e))) (q (q (w 0x273400784890d7d 0x45c28283e7061a 0x141622984270886 0x107235fc0110016) (w 0x36236cc0731232 0x14c06f46fd800e 0xf54107809281bf 0x3a401988188e1b)) (q (w 0x242019c9c301c6 0x1144134471382a6 0xdc26e4269887e 0x1c561ae80e7006a) (w 0x1c962ae85650829 0x1c9e185830d0829 0x1b2a39dc5e10dd1 0x84c15547698bd6))))) (q (q (q (q (w 0x126c24a8ad88557 0x1de602987b88eeb 0x69e34281a70c15 0x67a342c335060a) (w 0x18d40b28adf037a 0x1e2638488990e22 0x1bcc11f82190c15 0x29c4342852d0076)) (q (w 0x1a1638886630e0e 0x8ec01b80970d11 0x77c0c48a9f0482 0xde31a86630306) (w 0x22a428040978d0a 0x122c0ec41df8916 0x1a161ef83f68477 0x15842988345083d))) (q (q (w 0x1a262c385d10ba6 0x20823cec39d0689 0xcdc32a479f8bbe 0x252a19bc2130c9e) (w 0x52c4b847a18916 0x105406c879d0f57 0x35440847c38832 0x1a0e09d86828fbb)) (q (w 0x1f0c1d382cf0ba5 0x1f0e2458587068a 0x1052159c0d50565 0x22aa401c5810852) (w 0x100a402c21f0ae6 0x15aa2bac4210aea 0x4bc0714807884a 0x211e24588029027)))) (q (q (q (w 0x2972437c06b020d 0x14c44748798906 0x22b605c89129157 0x7ae26c86df03d5) (w 0x136602985e91125 0x170e0c184b90b85 0x5e236fc6531121 0x2752268c02d09a2)) (q (w 0x60c4a248b18296 0x24c1d1808891a3 0xe8e1f388068113 0x201e06680d30dd1) (w 0x1a1e46e80b90d0d 0x12dc220844d0415 0x23ce0ae88dc8417 0x23f6201857115ad))) (q (q (w 0x243622d84490015 0xa447ec3e711f9 0x2466211883c9227 0xfc0bc84d11226) (w 0xd0447844d1880a 0x110400548f18b16 0x1a72495c44d1227 0x1084478844d0882)) (q (w 0x24b61f384d110d6 0x1e442288af30edd 0x13ea403c0af100e 0x24ac20185510c86) (w 0x1084403802d0052 0x154649683e70b22 0x13462a884d110d5 0x16e4202803f02f1)))))) (q (q (q (q (q (w 0xa401688fc8aa3 0x213436f85511232 0x100c24485d48aa3 0x10841f380291256) (w 0x1ba424483428053 0x113422080a30d3a 0xa40bc85790806 0x20f2014c42107ce)) (q (w 0xe6a19fc417067e 0xcfc2448483089a 0x5e421080a30dd2 0x15444358029005a) (w 0x21342dc86df09a2 0x110420e839a867f 0x15e419f8a5300de 0x1084014802d02f2))) (q (q (w 0x1b7c268855110d6 0xa62dc884d07ce 0x1422037c4b90f4d 0x1f3c3ff433f8af2) (w 0x26c04e81068687 0x134613f82348737 0x14c449816102ba 0x179443587c9129e)) (q (w 0x93442e80531126 0x57601486df109a 0x14b219fc3eb067d 0x4dc50280590dea) (w 0xcbc485819f0342 0x61406083070306 0x13d443b84ef1102 0x18d43318161104e)))) (q (q (q (w 0x164c38388ed0e22 0x5743f2883d10ba 0x17c20aec6df0052 0xc6433c85fb043a) (w 0x14c0ae8342833f 0xa636f802910ba 0x1ab2037c16900dd 0x1534351415d8906)) (q (w 0xe0c18d421d8a8e 0x4141fe809900ae 0x1a9c07189ff01d2 0x2a1c1c61b0c0a) (w 0x2b6208bc1170672 0xe7e21c839f070e 0x2942284c44115b1 0xf8e10d890b07c6))) (q (q (w 0x106a2a3c44b15b1 0x11644fa8497022e 0x151a20dc0d507ce 0x1b54596454788be) (w 0x10261df84088aa3 0x26da2eac2010345 0xb044d845fb824a 0x299427088468cf3)) (q (w 0xa9448f46a38ac2 0x14262268508854b 0x48c0a981ad0e69 0x1b7e16989968d5b) (w 0x1f120bec21902f9 0x127c0ce46f596d6 0x2bc05c88c48e6b 0x209e2f287ba900f))))) (q (q (q (q (w 0x25a423ca710de9 0x25e46c84dd08ce 0x12aa26ec32d1211 0x152418283938726) (w 0x27fc0d483f700ae 0x1eec3b9837b025e 0x1194245849f0eea 0x187442387b90f82)) (q (w 0x23b438488cd0e22 0x164c38786c90e0e 0x1bd23e0c7c90dea 0x72427d48c58bca) (w 0x1ab450d82fd0712 0x2b6428f88c50f76 0x154c2af85a70a62 0x2b6c4a8863f0ba6))) (q (q (w 0xb9c11c82cf0f82 0x16443e488470f72 0x164412b86f50f7e 0x1f0433b41c98dea) (w 0x161c3df81c9041a 0x72642387b90f92 0x7260e484ef0f69 0x95e2c782c512ad)) (q (w 0xca6103870b0651 0xd1231fc5df0f91 0x1f1a3dfc9b91472 0x177c2f287c903b2) (w 0x12cc25a85508f83 0x1de41d087c0908f 0x211c3dd43a1873e 0x1dca1d0c7790742)))) (q (q (q (w 0x20944da82ad1362 0x1f2456587af0b0e 0x1f063bc85df0bd6 0x1edc3dd8753026a) (w 0x2b644f08b2d0896 0xe861c3839f0742 0x2a92423c4410811 0xe7c204843d12ee)) (q (w 0x1f1c41383a10f8e 0xf44413439f8742 0x1e7221ec3a10f8e 0x161c4dc843b10f2) (w 0x1eec3e484b30812 0xe843e385e50bb2 0x22721cfc43d073e 0x211c41344099152))) (q (q (w 0x29c43db83a10f8e 0xe7e37a839f0f72 0x2d8a01dc03b1345 0x821d0c58716be) (w 0x86102814700fa 0x1eea1e9c3d31449 0x26d4554443b965a 0x12ce0e48aa8887b)) (q (w 0x109c2a886ad154d 0x2dac3e287790f76 0x161c3e6843a8aa3 0x1de43dd85510f92) (w 0x27843e087b68877 0x4a45b587c50876 0x1dca2a8c43b0ea6 0x10ec2a38551087a)))))))) (q (q (q (q (q (q (q (w 0x1f245b587c50ef2 0x116425987b6887b 0x1de43e4843d0eea 0x10f621d8b6b0f8a) (w 0x10f2259c21114e9 0x10ec5b587c50bbe 0x18fc29881d8887b 0x10ec5b587c50ef2)) (q (w 0x126c31f4547887a 0x2dac3e287790a8e 0x76221dc43d0876 0x18fc0ecc5310936) (w 0xace0a082b2887b 0x12da14bc779052d 0x101414b439f873e 0x151e2c38676852f))) (q (q (w 0x1bd2285c2110a15 0x10ee21d87c70bb2 0x27822a8c48b073d 0x2c0c3e2443d887a) (w 0x161c39a463f96d6 0x92c04281188d5b 0xc62042c22501ea 0xfc42d547358036)) (q (w 0x16ae2ec885c87e3 0x216a3bac5d91099 0x176437445ab8b56 0x17742ed87f08f3b) (w 0x209e1f689048f83 0x148a0c7c58d031d 0x1d42291c57702e6 0xc42c4577825a)))) (q (q (q (w 0x54c25e458d9092 0x27fc48085f6897b 0x1e862c387a0908f 0x2276220844d0e31) (w 0xfe247ec0f5023d 0x124c31e43f9889e 0x6060e181808c7b 0x1ef226cc5e309b1)) (q (w 0x169c32047bd8292 0x21e61f688788c83 0x10222bac3e70ae9 0x84c0f344098936) (w 0x67e180819e83cf 0xd1a175c8e305d5 0x17643f143018f86 0x57e2d3815e868f))) (q (q (w 0x220210ec21d144d 0xefc1d847c38bb2 0x220425888769203 0x6ee0dd84c6920b) (w 0x1fec3f68a710fdd 0x242e4c88974898f 0x1e9a2b7c56f0a2e 0x23ec0d083370036)) (q (w 0x12e4109818306e6 0x122c52e48fb82d2 0x16407249198b0e 0x2dc405868e9257) (w 0x1984504861b0d62 0x13cc41846b18cba 0x24b61c384b69017 0x24ce220844d15a1))))) (q (q (q (q (w 0x24e602d813b0b89 0x8fa49dc4f91075 0xc9c2ba4943948e 0x15d6160878e864f) (w 0x12dc4a2c12313c9 0x29c4425842b0182 0x7841e8893b111e 0x253e42d893b111e)) (q (w 0x1c3236dc1830db5 0x29c4447470d80d6 0xcde18b833692af 0x17422e1c1650b85) (w 0x255a4b8c5a70932 0x23a4abc83b09f2 0x141c1a8497d871a 0x10cc19285228a0f))) (q (q (w 0x15842a3841915a2 0xd6c12f89710abe 0x224c2c3878f118e 0x38c18e80e8864b) (w 0x74c1c78524863b 0x231421e87c683a7 0x13c41cf438f8dea 0x83c0e7439f889a)) (q (w 0x10ce0358948839f 0x2cb221ec5bf0391 0x1f243dd877903b2 0x179c2f085eb0f8e) (w 0x148e5b587c509e3 0x162406a849f13e9 0x8441ea897e8deb 0x23e036808e918b)))) (q (q (q (w 0xe7c28484ad14a9 0x1f24167843d0f6e 0x1f1401c87c70bb2 0xe7e29187af16d6) (w 0x142421ec43d0f6d 0xe7c25785d30a62 0x1f1c2ec87c9059e 0x1f1429187af0072)) (q (w 0xe3c21e439f96d6 0x17943e487c70ef2 0x1ebc1cf87bb0bbe 0xe3e5b587c50a46) (w 0x1eec5b582970f89 0xe7e05c87b0852f 0x17943e389b50ee6 0x1f1431f87c90f5a))) (q (q (w 0x1ee43dd838f16d6 0x1f143dd8aa9052e 0x13c43d7429796d6 0x27ea21ecb6b0f8a) (w 0x201c4a244ad865a 0xa5c20284210aa2 0xe3c3d68b6b0f8a 0x1dca1c7c3f30f92)) (q (w 0x114412f875315ea 0x1f1414b843d0a12 0x1f241c787b916d6 0xa5c0e487b6852f) (w 0x7263da843b087a 0x217214bc3a910ad 0x216c32385d904be 0x259a1c7c44f089a)))))) (q (q (q (q (q (w 0xa242de443b891e 0x110c22981668513 0x10f6429844f0a52 0x261446c80370a59) (w 0x226447687f908ce 0x164c38887090e0e 0x214425c88090306 0x20b422784f5107e)) (q (w 0x10f401c87d50b7e 0xb9c2f787290d1a 0xde2d784a70b7e 0x191c1c881330065) (w 0x110c22b84530ec2 0x2144227883f10aa 0x1c2430e88cd09ea 0x1fbc41685930e22))) (q (q (w 0xf444164037806e 0xb3c34387d4887b 0x1e0424785310ba6 0x11441c786470ec2) (w 0x19ac41f844d0882 0x216c2f387ef1476 0x10ac416438f806e 0x1104323848f096e)) (q (w 0x25a21ec43d089a 0x1c4440488550306 0x214a04bc70711da 0x1524140809709de) (w 0x16fc3b083f70a8a 0x1c2450488cd1386 0x20fc416885b0b26 0xab448f8852812f)))) (q (q (q (w 0x97c2e9878109de 0x1114323848f0a62 0x10f4416809708aa 0x1f542c987110cc6) (w 0x21441c781c9049a 0xdc42d85e70fde 0x25e2c88a84806f 0x247a142c2850391)) (q (w 0x192401b438f8f4a 0x1e0415688e6806f 0x20a40e4821305aa 0x25d221ec2cf0faa) (w 0x181c3cc88511676 0x29ac0e485930e22 0x18d44b544f18b42 0x7ec10887110e82))) (q (q (w 0x25d417e85931476 0x16241268b610392 0x10f42d084f10faa 0x17ac2f287ef10b6) (w 0x1f5201bc037109e 0x214a21ec03914c6 0xbf427382ad151a 0x10f401c87d50652)) (q (w 0x164c3458710887b 0x1f54109843d10a2 0x153401d443d8072 0x214c40c83f70972) (w 0x270c0b3839109de 0x1f5442a844308a6 0x23b441f882d0072 0x1c243838663119a))))) (q (q (q (q (w 0x113c42885930e22 0x150c1d584b68077 0x168c2298167077e 0xca427a89750862) (w 0xa54227803b0a2e 0x213c42d843d0392 0x17842ef85d90fde 0xde2c8803710ba)) (q (w 0x52c3c080b91289 0xee01c87d5006e 0x213c2ef84f110b9 0x6b43a0443d8076) (w 0x2b045b0866f06f2 0x10f43ea85890da6 0xec42785df10ba 0x6b201dc0370246))) (q (q (w 0xdc0a987410246 0xec42d85e5109e 0x179c229885a887b 0x10f43f785eb109e) (w 0x1f342c4825889e3 0x217427884430c8e 0x216c2f5884f0bc2 0x164421e87ef0bce)) (q (w 0xa5614a81c889e3 0x54c0a38abf10d1 0x148e05186c28a13 0xd6c2c389f50649) (w 0x21a42ef85911126 0x151644a88688a53 0x2e42a8c05b06c1 0x5343c7863f8e9a)))) (q (q (q (w 0x216a324c1230286 0x2bc06080b90a52 0x21a409e805b06c2 0xfc06083608a53) (w 0x1d34294813d00b6 0xd4c18c452990d2 0x17fc4a384c90d02 0x30c20781990a92)) (q (w 0x30448b8a9d0816 0x14a2061c05900ae 0x1db43248481152a 0x1c343a6419994da) (w 0x39c45680551076 0x1e3c05c812f06b2 0x177c44982c905aa 0x21a40cc876d0c92))) (q (q (w 0x6663b6845114da 0xfa1acc183026d 0x1512205c405147e 0x103e42d883b129e) (w 0x1e3c09289e70f1d 0x24ca240c19914da 0x20ec21584c993aa 0x140c43445298902)) (q (w 0x29b442d80c10a52 0x177c1ad45298332 0x102c211852311aa 0x20ec1adc8690212) (w 0xa5c2918a3e8817 0x28c40a404b8096 0x48408d82690416 0x252c20b858b0096))))))) (q (q (q (q (q (q (w 0xc9a025c48d0842 0x33406986cf0a46 0x22e441d404b8096 0x34e06680d30d9e) (w 0x21fc0c189ed1309 0x252c20b858b065a 0x1234025887501a6 0x1204294840b0842)) (q (w 0x54c31f404b94da 0x101401f8869117a 0x30a069c12305ce 0x226444f874d0a12) (w 0xd84384870700b6 0x48c41180c10b26 0x34c42d40c390ea 0x12a061c3f30186))) (q (q (w 0x177c19240d3928a 0x1e3c45e814b06b6 0xb9c06980af0172 0x12c06182f30b22) (w 0x13ac41d40d394da 0x30c069840f10fe 0x12e53681990096 0x12e0258253111d)) (q (w 0x5f2061c49b1359 0x255c42540d38436 0xcdc037411b90b6 0x27aa037c21314fe) (w 0x60c4a1417d80b6 0xafc130817c8333 0x23ec0d084fd037a 0x7141bb8373148e)))) (q (q (q (w 0x5f60c1821302d2 0x6862ab855309d1 0x82e1098a47151d 0x13cc419817d1061) (w 0xe64498417d89da 0x8fc41e86dd015e 0x60c523817d13b6 0x1f4441988310426)) (q (w 0x20b412884ed09e6 0x5f65b782e71056 0x13cc419806f1061 0x94627c882b09da) (w 0x20cc41880c10331 0x84c27684f302fa 0x13e45b7825107e6 0x11443ae417d8532))) (q (q (w 0x94e0b484d084a3 0x24d430b854d119d 0x84c0cc426181c6 0xb24483826a8333) (w 0x108c20d4269836e 0x4741d6811884d7 0xa6612681c8823b 0x146028804306a1)) (q (w 0x149215fc48b15b5 0x13fc23143258716 0xd9c1b883278912 0xec219bc53d11de) (w 0x150a1adc3390912 0x14f400583738716 0xb2c178841d02ba 0x109c277858f048e))))) (q (q (q (q (w 0x15ec2b3437787a2 0xfb40ae8441048a 0x54c041835b0016 0xe2c0d981c70b5a) (w 0x163c0038039064a 0x14fc12684270f56 0x13bc27a84bf06ee 0x54436a408387a2)) (q (w 0x20c2a183370a7a 0x109c277858f0072 0x1154005408387a2 0x54422286d5038f) (w 0x105c0578360864b 0x2ac0178055069a 0xc7c226838d02ea 0x572055c42709ea))) (q (q (w 0x12bc055800b14de 0x48c21383250b1e 0x5d635088768157 0xaa417e81b10155) (w 0xe40418427064a 0xc9a041c377049a 0x2ae1b383710672 0xf1402a88890b25)) (q (w 0x120c05784130016 0x205c0f684b704ae 0x13bc003808305f6 0xf4421383250156) (w 0x1cfa041c0390b1e 0x29bc4c142a980b6 0x258450d85610246 0x20e21380830916)))) (q (q (q (w 0x9fc151c1690545 0x164c3af88430e22 0x13c427a831f94e2 0xe4041811b08aa) (w 0x13c45388774864b 0x11341928298864f 0x190451b800a864b 0x17643c74337859e)) (q (w 0x1c2405d817506b7 0x7242d585930d9a 0x14940e6802f014e 0x13d41a6850d03a6) (w 0x52c0a982fb0a86 0xf441a483a7096e 0xe42288337000e 0x10ac191891309de))) (q (q (w 0x39c5408730805f 0x1e4217dc0bb0b3a 0x1c4430e82fb06b6 0xe427880550b26) (w 0xbc40d83511162 0x10ac22883231226 0x12da017c33707a2 0xcdc19342fb8872)) (q (w 0xc9401780390236 0x1d7a017c17d0106 0x46a041c76114e2 0xc9e01c8325864e) (w 0x28dc3238a711251 0xc9e19382cf0c82 0x1c443bd861d15dd 0xd44030859307a6)))))) (q (q (q (q (q (w 0x4457e83090616 0xb3c3208a37001e 0x246c568433787a2 0x10ac22883370072) (w 0xd362ce89548693 0x18741a685d90edd 0x1db21a6c5930e22 0x18741a6878f15de)) (q (w 0xd4402a85930e22 0x114421583d10072 0x21d43c981c8869b 0x24121adc48110fe) (w 0x22641ad82990bb2 0xc8427785930e12 0x27541d2834d0622 0x10ac1e88039096e))) (q (q (w 0x38c43d81a88643 0x48c2c987110c3a 0xcdc190814b02a6 0xc9c1a4842b08a2) (w 0xbc27883270882 0x1b3c245879c8643 0x45a193c4270e4e 0x109c067895d02ba)) (q (w 0x107400743378b1e 0x163c21380d710f2 0xe419b83268693 0xbc19083490b1e) (w 0x1b8c1c480508643 0x1af42b280d707a2 0x147c0934051884e 0xb1458082cb102e)))) (q (q (q (w 0x35c46b8051064f 0xc9a028c36707a2 0x138c1b9432786ce 0xc9c371895d03da) (w 0xf441f784271306 0x1441b48227019e 0x260c3e1422789aa 0x14443f836907de)) (q (w 0x146213803909de 0x14406b80cf06d1 0x8443894051844e 0x72418f84f0844f) (w 0x46c22a824d09ea 0xc84028844d0072 0x176441e402f805e 0x160a18fc2cf00a3))) (q (q (w 0x144190c641146e 0x113401c883b063e 0x1154190431f805e 0xe441d8051059e) (w 0x28643ca4051805e 0x20ec13f83218b26 0x1d7414c882b0072 0xbe017831f00a2)) (q (w 0x26ca028c5e51075 0x13340e4431f859e 0xd36446870a8693 0x20aa1adc5df105d) (w 0x14344698571121e 0x7240b48593142e 0x20cc4ba824d1062 0x162419e8b610b42))))) (q (q (q (q (w 0x20bc18f835b107a 0xc7e1c88582849b 0xbc417824d00a1 0xedc34d851280a3) (w 0x13bc193424d86fe 0x101a193c2cf078e 0x107a1adc4a50776 0x14c01b4377822e)) (q (w 0xd6c179824706ee 0x16f42ac85610b46 0xb1440b8327059a 0x210201bcb010a3a) (w 0xc9e42f82c58d6a 0x213201dc0530075 0xc9c2ef84db0d6a 0xa6402884f5005e))) (q (q (w 0x14401780370ae2 0xdba01bc2cb0e16 0x205c2a142cb8046 0x159c1d585a50b66) (w 0x293419c8245082a 0xf9c21183f90776 0x2102122c58f0ae2 0x217c0b482450cd6)) (q (w 0x13d425f85df048b 0xd6e01780510532 0xc64551867f1639 0xe04262890f05d6) (w 0x1c2450b861d1132 0x1e4c0b484b90e22 0x21dc440812f0b26 0xbc122835b0f22)))) (q (q (q (w 0x13d425f82990b5e 0x14c427435b80a2 0xd6e1ad803a86ef 0x1cd400080c901c9) (w 0x1bb4308867f0632 0xbac55185150dce 0x12c41f28adf0702 0x625c889902d2)) (q (w 0x210a064c58f04d5 0x2a443a240018002 0x9ae388861d16d2 0x1c2430e86350002) (w 0x4242d785930e22 0x50c3258b088003 0x199428182828633 0x17dc002831b1546))) (q (q (w 0x15342a483df0462 0x243c1fe83f7003e 0x1c4430385af06f6 0x1c2446689d71132) (w 0x64c01884610b26 0x9742e0825701f2 0x1014084823905ce 0x1c2002c0c901aa)) (q (w 0x64c0ea8007071a 0x155c48786e302c2 0x205c0db851d0b7a 0x164c06a8471000a) (w 0xf1c09340058632 0x205c23085b306ce 0x91200fc5a50b46 0x13d425f803b000a))))))))) (q (q (q (q (q (q (q (q (w 0x140008844800b 0x9140648319003e 0xd6c238803b080a 0x12fc14c802f0472) (w 0x13bc02884f5006e 0x12e4505400180a2 0x5d42ef885f10c2 0xbc2c987091132)) (q (w 0xe040cf40058532 0x27fc5638233121e 0x12e40b487930e2a 0x1dbc30e860711da) (w 0x1c4438388771102 0x7e13185930bbe 0x7c42f83f90589 0x1428685430a6a))) (q (q (w 0x8e41ea84b300a6 0x48c0eb8299005e 0xdc028820709de 0x177c135884c800b) (w 0x55c22e83270b26 0x6a413582a8803f 0x7c06483270b26 0xa6401780050076)) (q (w 0x40da8b090246 0x602884f5006e 0x136c2c982a30e21 0xa64000802f04da) (w 0x1f2a000c05109ea 0xfc400840058bba 0xde24c80f6803f 0x41a01fc03f0391)))) (q (q (q (w 0x177449d405181fe 0x32612781c880e3 0x2a0a07bc445038d 0x117c49440f988ca) (w 0x13e441841278896 0x88c051823682eb 0x217426c886a8353 0x75e490893e838f)) (q (w 0x1d411e80d30481 0x14dc51a40d38472 0x1f4171811e8463 0x23dc145886e823f) (w 0x91605080f3023e 0x47c083806b11ed 0x3c005830c849f 0x1faa00fc01f04af))) (q (q (w 0x1154494426b82fa 0xaa6092872e8547 0x174a162c17d1679 0x10a42be85d10d46) (w 0x113c49d42e38916 0x4cc57443198bba 0xc9e2c0895a8637 0x7220e7c1cf1355)) (q (w 0xf6c59542938526 0x16041f3864286b7 0xc5c0b787a686cf 0x150c28c84fa874b) (w 0xeae1ce8341074f 0xec60a6821114b5 0x1c0a1dbc81713bd 0x158420143c58942))))) (q (q (q (q (w 0xbcc51b43df8aa6 0x27444648a6087db 0x14cc0f785ce87df 0xfc624f863683df) (w 0x101e1b884950f7d 0x25c2111c2230391 0xa740e4440b85c2 0x5c60b881c8853b)) (q (w 0x722148c2910391 0x22dc0e44237846e 0x2a611580a8881f 0x722052c0a50391) (w 0x28c0e440a18142 0x29e05381c88147 0x72220dc5730391 0x87c0e444398af2))) (q (q (w 0x88611081c8843f 0x96a0b9c1730391 0x8ac0bc425b8456 0xa9e11582a682f3) (w 0x722150c2a10391 0x15b40e4429f853e 0xa2e14581c888c3 0x722146c28d0391)) (q (w 0x2a2c0e444639342 0x120e4fc81c88903 0x7220fac1f50391 0x72c0e440ad815a) (w 0x126641481c88397 0x722252c8b90391 0x23fc0e444c593d2 0x136e43881c8899b)))) (q (q (q (w 0x722271c8f70391 0x8ac25443bd877a 0xcfe19f81c88457 0x722254c8050391) (w 0x65c0e441a98352 0x12e02581c8832f 0x722122c2450391 0xfec1ee41c9849e)) (q (w 0x13c442c424f862e 0xfee300884887bb 0x8d205ec0bd1421 0x6e4069416382c6) (w 0x3c005860889d3 0x60c30c88d889d7 0x16a4110856689fb 0x58413682368a07))) (q (q (w 0x1cc58645098b62 0x8601082848a27 0xa2a28ccb3f0ff5 0x27020e4c1c9023e) (w 0x2cd2291c3e70846 0x25ec3f1452580a6 0xfbe16083ee8a53 0x21dc3c2876510ea)) (q (w 0x223a29ac5290332 0x1dac448878d07de 0x26f21f7c5350fc2 0x14242654335866a) (w 0x2532284c7171132 0x14d6092841d015e 0x2564311847b0b35 0x17cc2a68219030e)))))) (q (q (q (q (q (w 0x14442878535047a 0x1c941c880750a12 0x134c201831107de 0x45c24483e7015e) (w 0x11443b58883084e 0x26c51f88730972 0xb04227888f0b32 0x224420e80cd0f1a)) (q (w 0x441b387e10a46 0x100e22683370882 0xb04201865d123d 0x224420e80cd0f1a) (w 0x441b387e10a46 0x100e22683370882 0xbdc0d485d90051 0xfcc12c804b096e))) (q (q (w 0x2bc06684d307de 0xd9c29183b90912 0x109c2288337022e 0x107404d8a3f0806) (w 0x113c22684410022 0xbde17b84b68353 0xcde43f87c310f9 0x148c1b3844f0352)) (q (w 0x1104008842711e2 0xb2a0d4c3e7089a 0xb2e20083510082 0xcda1b3c5d910e9) (w 0x23c429184f9089e 0x1ff219bc3e7084e 0xd9c2ec81990096 0xbdc12c404b868e)))) (q (q (q (w 0x21dc0148199046e 0xa92014c3d10fca 0x1f84439878d0582 0xb2c1f980290096) (w 0x13e41e881a9089e 0x107405784f50a46 0x109c19c848909a6 0xf9c321858f0aba)) (q (w 0x156c1b74029866e 0xce426983e70596 0x109c01483150097 0xa624483d10352) (w 0x149c48080470095 0x10741e881a90052 0xa619c84270912 0x2b4418585011235))) (q (q (w 0xa444e800f0016 0x110422681a909f2 0xa8a014c3e7089e 0x295c454404b888a) (w 0x122c4bc8983065a 0x6f40dd41a9884e 0x76c12e80dc8377 0x6dc52f8a8f038a)) (q (w 0x14cc0cb88430db6 0x146c4ba88450a4e 0x168419e8b611282 0x28720cbc37b1096) (w 0x17940cb41bd91c2 0x125424d88411252 0x161c2a388db0916 0x12542e64197909a))))) (q (q (q (q (w 0x255a0e2c5870b4e 0x11044e341db8006 0x60c46142a3889a 0xab45758ac8854b) (w 0xa9638382a511da 0x1032041c0830ed5 0x1832165c8e3119a 0xfda032c0650bee)) (q (w 0x181c353871f1406 0x1b545a742f78cae 0xa0c33486ee862b 0x5f43f742838a2a) (w 0xd1e0be8858866f 0x7960f281e90315 0x1fbc1a3c4f1068d 0xd0e3fe834286cf))) (q (q (w 0xfbe4cc89d910d1 0x95a200c05309e1 0x1e0a1f4c3eb07d2 0x13c31443eb8256) (w 0x103606f88588807 0x25f223dc05310b1 0xa14010820500fa 0x2c9c25b4021828e)) (q (w 0x14060b88236840b 0x142626280670161 0x10a419388790689 0xc9e27683710b02) (w 0xd1608b85310811 0x7a1b8c60d0301 0x12fc281891508a6 0x106c26d852f05ca)))) (q (q (q (w 0x1f3411d848103ea 0x2d5200fc48b0b0e 0xe436c812513ce 0x164c388861d0886) (w 0x49433c87d08477 0x242a11dc0390476 0xb1c20d852102e6 0xa5419482fd052a)) (q (w 0x110c18f881882e7 0x1c4430e80bd08a6 0x5cc41886590b26 0x196c41a87d1150a) (w 0x164401c83110296 0x1b6422984ea82e7 0x110c2c987110c3a 0x5ce11d81730efa))) (q (q (w 0x1cc11dc4530d39 0x48c071431f8886 0x1c4430e831f0653 0x22443c880b90b26) (w 0x1c9a204c65b09f2 0x114c008800f0016 0x10242c3848b03b2 0x1632204c4270886)) (q (w 0x14860be8481889e 0x1482001c0030879 0x105201dc4090076 0x16f42ac8561095e) (w 0x10f622186be8813 0xcac006806106a1 0xee419c84bd0a0a 0xcae0148427087a))))))) (q (q (q (q (q (q (w 0xd42257c0090df9 0xcac0068061099e 0x12f43d584af0a0a 0x10f419c83b9083a) (w 0xec2df82390a36 0x16d41444061884e 0x122403984d30812 0x18421383390772)) (q (w 0x184229843c80c3 0xd1a01dc03b0b7e 0x137a01dc03b00a6 0x13cc542406181e2) (w 0x3c601d88310472 0x20ca144c03b1071 0xa24276882b00de 0x1be227803b01e2))) (q (q (w 0x1be03785911555 0x3c6227803b1055 0xec0378b6f1071 0x270c05e88188513) (w 0x187446688351062 0xec2c987110e12 0xcae1c880f10512 0x20f43ae817307f9)) (q (w 0xcac51884570742 0x160c14480f10076 0xee01d84530886 0xec0018b6f0b19) (w 0xe03780f107e6 0x254a01dc5ff06bd 0x24943b140238046 0x1f4c53887d480df)))) (q (q (q (w 0x5ce27c882c81e3 0x27f202cc0590165 0x26f2144c41b052a 0x284c271432b8c26) (w 0x1c021a3c88d098a 0x111c007435f8bca 0xe1c2a143a188b2 0x31606287a28773)) (q (w 0x6bc119854b1545 0x152c53f41af837e 0x12e42338334837f 0x127424b8a66866b) (w 0x116422381168813 0x122628d8a66887b 0x2094469849516c6 0x1c2c2ab855d10d6))) (q (q (w 0x8340ea44978fe2 0x12be16482fc893b 0x6da25ec51d1485 0x14cc25f83e9018e) (w 0x31e2b8833d0a36 0x4840d880790325 0x1e6170849f0566 0xace37d853b1219)) (q (w 0x23a1f4c4a11219 0x22c007408f879a 0x142045ca3707ae 0x6cc14e806b0736) (w 0x48403e8aba80a3 0x1d44442849305c2 0x48c10f82390636 0x486099812d0b7e))))) (q (q (q (q (w 0x1214247808f09d5 0xb7c0f881f30ba6 0x87c0a2819303da 0x123c22a84ea811f) (w 0x27ea0f6c12d090a 0xebc1d481f19152 0xf0453887810866 0x115422884eb0efe)) (q (w 0xb643c681ed088a 0x48c0478ab10192 0x87c09081450bea 0x1ec4a4408f825a) (w 0x111422a800f0782 0x22a03dc2d900d6 0x1dfc53887811212 0x10c024878d08a2))) (q (q (w 0x1ec12580c90806 0x87c0a285f5011e 0x48409685890246 0x29c422d88408087) (w 0x1e44338a67109e 0x204401b80c9078a 0x1d8c3a1878305c2 0x4ec091821f0086)) (q (w 0x10e099812d027e 0x1402024c4c50565 0x10e402484e30516 0x3244338a711082) (w 0x2c14052821f0492 0x1d0c3c180d5109e 0x32426140498ec6 0x12c262806314e2)))) (q (q (q (w 0x28dc1eb8451068e 0x12e17087050de2 0x28dc22a89710015 0x35406880cb0096) (w 0x10c024858905c2 0x4ec09f812d0266 0x3243c6404b8246 0x1e04228877f14e2)) (q (w 0xb6451b80f680f3 0x35c3bd80a500a2 0x12c2fa8079019e 0x4b409980430092) (w 0x12e091813b027e 0x1e624985891325 0x110457e80fd045d 0x6cc0648083089a))) (q (q (w 0x6d44b6811e80f7 0x22c03d80788117 0x35406582e10926 0x124025831b0ea2) (w 0x4fc09681330086 0x22ec021c1230276 0x173422a875a8093 0x13402784e50abe)) (q (w 0x10c2c4852f01b6 0x123c2eb404b8092 0x72c2a98b210a6e 0x12142478b1e809f) (w 0x13c14585390ba6 0x12c04d809d048e 0x139c2c48123043e 0x4cc2bb404b8086)))))) (q (q (q (q (q (w 0x12e024804b009f 0x3fc29b85a90bad 0x19e033810701ee 0xb6403388a30515) (w 0x1dec2fa80a500a2 0x33c06b804f025a 0x48c024804b0916 0x1e0a024c0430b12)) (q (w 0x354025c13f025a 0x73c1e78a6680a3 0x7242d481150a12 0x210422483e90d26) (w 0x213c58280a514e2 0x4ec09f874310ce 0xb8402884ed0246 0x14602180490096))) (q (q (w 0x144033c13f11d1 0x22ec03340498092 0x13aa027c043009e 0x115410789fb0756) (w 0x122c15f84ef1152 0x1460af852f09da 0x1e0453884510efd 0x4b42fa878d00a2)) (q (w 0x10c02488bb09da 0x127c4164051809e 0x154c02f8a710d26 0xe2411b8ae31082) (w 0x1c04052817108b6 0xf140358a67081e 0x4ec09f874310ce 0x63401b84e30516)))) (q (q (q (w 0x14402582e1031e 0x13b4091821f009e 0x1cfa01bc0430092 0x10e3a0874b14e2) (w 0x4b401b85e10f21 0x13e2f0886a8093 0x1daa028c12d0f19 0x4cc54d40678266)) (q (w 0x19e0648067006e 0x2c4586407988ae 0x1ee57b806b041e 0x1fc58588fd039d) (w 0x1154586842f0f7a 0x1f3c3a5807b07ae 0x19c06480370246 0x13a033c0790276))) (q (q (w 0x3240338867006e 0x1240284037827e 0x20201bc0c9006e 0x107411d40498bd6) (w 0x101401f886b0886 0x13c2608382809f 0x27942c980af0e1e 0x1dbc024884d107a)) (q (w 0x9b420080370bc2 0x77414640498542 0x1222024c29f0092 0x234c3388495007e) (w 0x76416c89a7147a 0x13dc202841b0906 0x2742024c0490802 0x1174093404f8f4a))))) (q (q (q (q (w 0x1b2c00f873a80cf 0xfc0b488f2803f 0xe400186f680f3 0x20602986f080f7) (w 0x234c06389e70ded 0x1dec5b08941147a 0x14c37889b50b0e 0xb2409a817d1042)) (q (w 0x168422e84bd0026 0x1ec380857106de 0x177c380408b8d9e 0x22c37486cf00f6) (w 0x22e22e86ce80f7 0x1c6418483a30101 0xda41b7837500f6 0x2a45b740818d9e))) (q (q (w 0x1ec38c808b0102 0x1ee1b4837506de 0x1b3a040c5eb1041 0x1174054408b80a6) (w 0x1094279803f0ad6 0x113c380830d0102 0x1b3c184807b0d96 0x1ada03dc08b0de2)) (q (w 0x208436084f50d6a 0xdd42c1807b09f2 0x200a040c36f06d2 0xfc38084290d5e) (w 0xc3418585810192 0xda4367837502ce 0x1ec36081db06de 0x4412b408b8102)))) (q (q (q (w 0x26e0298172811f 0x102a058c5df01bd 0x123420440c78b12 0x33e0a388c48197) (w 0x101a068c3d7044d 0xf3c1d840d78b0e 0x37e2c383f081b7 0xa0a010c2930041)) (q (w 0xb5c04240f78382 0x3f62ca8a0c810b 0x1e7a07fc1430341 0x1b7c3b441078116) (w 0x161c2d085030692 0x106c18781070dd2 0xdd40b3830d0102 0x1b3c1b4807b06de))) (q (q (w 0x7a083c08b1042 0x20408387010006 0xda41b7837502ce 0x22c410807b0d9e) (w 0x1bdc254873a803f 0x204186830f003e 0x1ee04588210d9e 0x1ec045c2990d95)) (q (w 0x7e040801f0dee 0x7c03dc4f50d71 0x7a040c5e5003f 0x7a083c8210bce) (w 0x20438041158bb2 0x4e42c98820823f 0x2082090c8e30e12 0x9d4365817d0cd6)))))))) (q (q (q (q (q (q (w 0x7c0b48121046a 0x48403d86b68243 0x4e404088208243 0x41e09c81068103) (w 0x45609c81151041 0x25dc228822b07bd 0x454374848b1306 0x1b0421083e70612)) (q (w 0x45604087010242 0x161c245830109fd 0x1e74210802907ce 0x1c0408386cb022a) (w 0x7c09086c10102 0x1dea040c1391042 0x176437484931566 0x9fc23280810de2))) (q (q (w 0x4c0be8821003e 0x28ac37b411588a2 0x20842ec86e912a2 0x4c1ef817d04fe) (w 0x7c08a84510152 0x4e441040138612 0x4c08386ca8153 0x4c21586b88027)) (q (w 0x2082083c11f0027 0x17a4365810702fa 0x4e0098701003e 0x1b040408a710de1) (w 0x362009c0a90026 0x109c39340818222 0x7c2f3808a81b3 0x22e37b80a90026)))) (q (q (q (w 0x122c2c380d90d71 0x2a400f85d90dd2 0x7c054835f01b3 0x1bc453880a8820f) (w 0x74c2a14111820e 0x18c27d80930a5e 0x176437485910b5e 0x179c365815307ae)) (q (w 0x2a400f85e50e02 0x12dc0f086fe80c7 0x54c031842b09de 0x205c2f2870107ae) (w 0x1b0421c830d0a06 0xc3c2ec86e90222 0x22c2f386cb0026 0x2a408386f1003e))) (q (q (w 0x261c148898c80c7 0x5ec3bd82d50926 0x140c40b80630e0a 0x1b0421c830f061a) (w 0x1c4430e80130222 0x1bc404580c10b26 0x1c042f386cb020e 0x7c2ec86e90bca)) (q (w 0x2fc12040138152 0x60c46c8a9d00c7 0x4c2c286ff017f 0x1c4433185d90dd2) (w 0x7c2c9870711da 0x22c06086b70152 0x2fa009c1070de2 0x1ec009401f8182))))) (q (q (q (q (w 0x1ee05d87b08027 0xbec25b83ad15a1 0x1d340a980d1089a 0xf44215805500b6) (w 0x1e3c45e84c88117 0x1c4430e808b0b3a 0x10ac228876d0b26 0x223c17384050236)) (q (w 0x216c41d88691276 0xd7401a80e48117 0x2fe21c8236806b 0x14bc2af819109c9) (w 0x1a142fe40d192ee 0x4464b7876a820f 0x5c116854d0c41 0x199a00bc0190036))) (q (q (w 0x12ec1fb854d0a92 0x2c054401982d2 0x286c1938011001e 0x10a42c8892d0daa) (w 0xee34a803a8037 0x1c02054c2170465 0x299a08ac4a5067e 0xd5c2a1411f8776)) (q (w 0x105c06687008243 0x10fc0b540cd91aa 0xce42668223013e 0x23540668701022a) (w 0x94011409f894a 0x96305866c8047 0x7fc1aa82af0fbd 0x4562088860819b)))) (q (q (q (w 0x1f5c29380b906b1 0x299c24d86d311ea 0x26d43c185870512 0x6bc3ca412786ee) (w 0x22bc51782b9057a 0x187433180b90426 0x1c2444c87110c0e 0x125c48a41398b26)) (q (w 0x106c24c8349024e 0x25d442f84bf0272 0x4543c186df16c2 0x10442d089b50b0e) (w 0x16bc17388630b7e 0x4944f3412786ee 0xb041c781148273 0x205c09088608277))) (q (q (w 0x106c2de85a509de 0x47a090c2950576 0x16f409085a3078e 0x69a08fc2950836) (w 0x236419a83050a56 0x2f40b2818308ce 0x285c33d8313062e 0x218c27788610972)) (q (w 0x1c4430e82bb00a6 0x47c28687091132 0x2f62c9870711da 0x2f44208423013d) (w 0x23b408f851b0196 0x1e0c1bb85930e0e 0xe74322409f8276 0x169420a8a67102e)))))) (q (q (q (q (q (w 0x16f42ac85610b46 0x27e04f882e817b 0x15bc08fca7f10bd 0x9b40b083fd0622) (w 0x181c109889b11ba 0x164c3888709119a 0x108c4174121813e 0x15c422c80cb017a)) (q (w 0x2f428b811e817b 0x484420889b04da 0x198c3038a590f06 0x27c2c982130e22) (w 0x27e1bb812710d6 0xddc00081d907f1 0x16fc00040bd8fae 0x260401a81068197))) (q (q (w 0x181c46688ed049e 0x1c4438487070c3a 0x1cb4293885f0b26 0x4542f781ab147a) (w 0xb9c40680cb10d6 0x2f442087d70b5e 0x9b41904035813e 0x27c05e8841006a)) (q (w 0xd604f87d70532 0xaea04fc58716c1 0x9b405ec23502d2 0x164c38886070197) (w 0x4e43c141078532 0xa4414980df0ec6 0x181c44d81070fae 0x41c3eb85930e22)))) (q (q (q (w 0xca417e410784da 0x90429382ad1312 0x1c4430e866306b2 0x23e208ac1830b26) (w 0xb542e882a50ac2 0x2bc05c8783093e 0x10444308593022a 0x37c1f541158b0e)) (q (w 0xbf4108820d0e86 0x47e16781ad0246 0x1c44303827f0179 0x47c3a140bd8b26) (w 0xa6405e87630966 0x41c08a87d7059e 0x2141db410790d2 0x2ec3c18a8904be))) (q (q (w 0x12cc3a1805b06c2 0xa6416780bd0ec6 0x25cc3b140bd8b12 0x89409581310f06) (w 0x205c1068743120e 0x48c17e8211040e 0x29bc05e4115859e 0x18c3d140bd822a)) (q (w 0x60c1ac80638cc6 0x3042c987110e0e 0x104443080bd0fae 0x13d400f885e817b) (w 0x1c1c33188ed105e 0x104443085930e22 0x181c06580bc822b 0xa6442785930e22))))) (q (q (q (q (w 0x41c42781150fae 0xd601a886907de 0x279405c80490fad 0xddc0fa8783025a) (w 0xe1c0f7404990d2 0x168428d89fd051a 0x1243f840bd8836 0x20dc22388408093)) (q (w 0x1c2430388cd15da 0xddc0e285930e22 0x1c4443287088197 0x299c22c88410b26) (w 0x41e1bb81d90196 0x299c083845f0ec5 0x7643f880490196 0x1784435886906ee))) (q (q (w 0xd601a87f10bce 0xa344e385330389 0x27c0ec8587017a 0x32e19087ec8093) (w 0x12404f826d088e 0x11640654107947a 0x7641368107138e 0x32e51e8049013e)) (q (w 0x29bc484832d0b95 0x1b140e285271242 0x12544bb87f50972 0x32c3f981d90b42) (w 0x45635a87ec820f 0x41c4e38459017a 0x32c0ec85870fe6 0x1d5407b81bc820f)))) (q (q (q (w 0x1d9c55a8a170b26 0xcf412e809d0326 0x127416481b704d2 0x1d94009817902d2) (w 0x117c1bd85a10dbe 0x146c1c688df0512 0x4a44f387d881ef 0x2ad407b86b50f0a)) (q (w 0x274164833d0326 0xa240bc849d04d2 0x1b7c28d88df071a 0x1f4a07bc0130b42) (w 0x64c55a80f7032e 0xb24134833d013a 0x237c1c68179093a 0x32c22c851b0512))) (q (q (w 0x168436f809f0026 0x27608389b50b0e 0x3de42283590fa5 0x269c4a880970931) (w 0x41c04e8011092a 0x2760ec85a10026 0x1e12083c39f0f0d 0x41c0f3818313b6)) (w 0x1c1c331863511da 0x84c06585930e22 0xac015093e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1144053406526529657),(1,139103321989175),(2,864791192537112630),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,9798992004),(10,347130055760230325779198342787968149151797),(11,25691887514808089491611653),(12,59380406591541),(13,1121520017173307552),(15,886458769287736880367223365687),(16,7674714833305776300084),(17,9002984003701568512133),(18,311992928795602617047980539934),(19,56825601668094157741260933),(20,123709488275657),(23,123708011634809),(25,102769025321361848742297632),(26,15033376864),(27,100609676443681),(28,139103321989303),(29,6003843331959076520094993918083078),(30,153935990202390),(31,125350835830836),(32,999917878961578119),(33,1117010369560313872),(34,4685864852973475381279),(36,9408979006507780145204),(37,123155906043937),(39,544969643463712799),(40,1116979577060073505),(41,2072663),(44,270245117116547077),(48,886432171481282662989432143895),(49,1072180905020353953507886546966),(50,188186834870795995242748231684),(51,139102046625876),(55,67705601714963629851811895),(56,138555176247361),(57,1013428127551529120),(58,1491011),(60,8412260288698314833975),(61,66526963752991),(64,7047475979810050818182),(65,1117010369560412188),(66,4989982850318530796942535959953552),(68,7637744768020833730696),(69,1135024766794563680),(71,119860929085644),(75,12214804533),(76,186922681163795),(77,16980582614),(78,42374274347628638099604674175199617088),(79,1148557007630377149),(80,86321663205428),(81,117107988783156),(82,86321663090740),(83,117107988668468),(84,169328347742227),(85,76171403447234030657413276),(86,8412688192242478899252),(88,136347965464663),(89,270245117116547080),(91,1788082988123422751),(94,1148557009710850100),(95,7859159749997756579892),(97,9408956492909435781240),(98,15237433991081509568543),(99,140202430881951),(100,16711606324),(101,9408979014206106837056),(102,122112945239820544887889958),(103,905329638645047431),(104,631423777496845909927753269382),(105,93695662009130803884376068),(107,9408875425917187055816),(108,1013428123457339524),(109,923344037020311688),(110,4575283464424686755886),(111,140202162356383),(112,382851050450894856),(120,963886880704634934),(123,69521056867050090413064214),(124,1004350551363944479),(126,77078245493987831092666502),(127,9039773895311985205405),(136,703224901470836736136004763679),(137,37056632180424777868648959363538632844),(138,7822284244908537020469),(139,981902929958609095),(141,138552828133500),(142,7637807818416556556438),(155,4464607518425262374934),(172,169328347856901),(173,1261061227816607761),(174,9076811514592278274198),(175,140203236532443),(177,169328817643565),(185,16711860310),(186,16711975012),(188,125355399610421),(189,153933708443665),(190,2040001),(192,1207024624592855044),(194,1612345298226176007),(196,1612345298024652847),(197,544969643463712806),(204,463926290647785494),(205,184724061036560),(206,9408947485158948462749),(207,2150143414885813461893590642900996),(212,886442145451335927037829111906),(214,8120434705),(221,1603336999258169389),(223,169331569483829),(226,140203706245335),(227,1144037465016746049),(233,138554371768461),(235,7084252339178490732566),(236,140204712845519),(237,8322211925),(239,9408911458012673679558),(241,1396146124410445839),(242,544996581498593327),(245,272377942098479825194458595342),(248,77077802664043672013160598),(250,1148557007630098484),(252,3468379732013882802198),(257,15302434965),(258,631424381738367772259096199288),(261,463926291117563957),(270,4612172453921891459101),(271,12282388532),(272,12550823988),(276,1265563178176503830),(280,1148544913673674942),(283,9002857882567748780084),(289,2576138397605860767789380566040598),(290,631416521322206814367086944308),(294,4021840612566875078672),(296,123709353951260),(297,1387177411485278237),(298,12886392885),(301,16644571189),(303,140201625657503),(304,382835107800809494),(305,7181353014),(306,3726679181193598181398),(308,77076142290419659933319322),(309,16711745600),(315,96716463925149484414402589),(320,4612235513113841344541),(322,106115557081140),(323,106115557081245),(325,103915527053364),(326,139100905914420),(327,869298092913451057),(328,106115557072948),(329,106115556941876),(331,126457260597391),(332,12953509940),(337,1013427027972718656),(338,13909993571534684864567),(339,1135012671898484789),(340,2213857015963790319638),(341,391847256468676661),(351,1148541614467506348),(353,454899300049330184),(354,136902620471421),(355,106115691282591),(356,140200686117036),(357,229253879136309),(360,1612349146651205702),(365,3579060199205053571101),(366,1265563178176593975),(369,9408960997608574746814),(370,631425893670432554441829171358),(373,229254952878133),(375,463918596079673397),(379,1391681011582672956),(380,3578961114515558866966),(381,1013430327178821792),(383,4990042282019735149658621567631494),(385,262474421489161483201370275844),(387,56630687875127),(394,76473708689114533081645176),(396,1121520016568606785),(398,1842126185061433376),(399,76776124611458376775499902),(402,1144052858180239481),(403,1121520016971981000),(405,1400676115538296887),(408,2039910),(411,136903559659584),(413,65289669037080275546341511),(417,139654889734265),(418,77077064753744478157242569),(419,631412290081838163164841181236),(421,196266852524068),(422,626460531142316860569103245448),(427,1612420065151197239),(428,544996034964021270),(429,391859898771750929),(432,66522601144328),(433,64986846921532349673291806),(434,15053020595190753755202),(435,14362001472),(438,391846156621488160),(440,1783485376896278532),(441,130855844028592),(444,1148524020469325969),(455,544992183921860639),(457,886471457400929049475419856928),(459,1130507972356915350),(460,9408960992110882447510),(464,139102516789383),(466,3726683702385613094917),(467,74962182502228371506069677),(473,139654621298785),(474,10367525084670017839126),(475,9408708775686530392221),(476,130857723076784),(478,9408979024649319809076),(484,7969916788280344584325),(489,9408852906268775669905),(492,544969643463589910),(494,16644751446),(497,4501446954581060010003),(498,162734633418759),(502,1148541613930717345),(503,139654889996409),(506,1878056575655624781),(509,116556286443604),(518,1117010363855863905),(519,56825417196149820548546612),(523,999917878962077846),(525,16980549684),(526,1013428127551529110),(537,7674624745370176069774),(538,12986944727088527310875),(539,3800484181233130405896),(540,16443416628),(541,1148541614534811808),(542,1139528917520556231),(560,134698496884788),(561,1116998818513469492),(563,1612345298226110519),(564,138551887667265),(565,12618036870511105556559),(568,869299194304913553),(573,139104865665144),(576,1139547060267827320),(577,140204712501300),(579,1148548761964470462),(588,1148557006153965620),(590,8707732500884695056524),(593,3468379732013882802207),(598,9408852905719623761991),(599,9408708775685859410080),(600,1603338098971279413),(601,869299194304897169),(607,15436906723),(609,5030552625516973389041000359534712),(611,1117010369560707136),(616,1387177408263913501),(619,8302003220902126231584),(620,139644487000129),(621,77078356052838589326934068),(622,1148538315932352583),(624,131405062922374),(625,9408623198495705374772),(628,93698134070998913597489156),(632,14362288214),(638,4058747622507218919474),(643,65894427067769522454855813),(645,1071986468787331217),(649,74961702819324609671962744),(650,1639378441399271468),(652,10331293679546106830879),(657,1148536116775346377),(658,1116958684795822145),(660,1144052856032010294),(662,1648386740299874350),(675,1148539965200146604),(679,14093884489946221928510),(680,66522601144337),(682,9113547359708362563741),(698,9297870651718048931895),(703,4219219100147671792618166002262152),(705,119860593524936),(710,1139547059529613432),(717,15385147559110341443610),(719,7121262956101197553687),(732,17047527550),(736,9224241334949502181530),(737,3984960646211910893613),(738,216193674982375432),(739,140204511649982),(740,136352931709028),(745,140203706269886),(746,1333101226379845640),(760,1751936540138848260),(763,1787965337157812228),(764,27917549576),(765,1261038134314115080),(766,1823994134176776196),(767,1842008532686258180),(769,9150404781669125644373),(770,3514653),(771,3547445),(773,1769972931565568044),(781,3514649),(782,3547417),(783,3416349),(785,262470492037476332793191841836),(786,3547421),(787,3514655),(789,139651466641510),(792,3481897),(793,136352931709030),(794,3547433),(796,14499618272979467206722),(797,1783483730447679532),(798,1148540514217484384),(806,15237474527328594223135),(808,2531609),(809,17047691390),(813,1013428127148810399),(817,3547447),(827,1148553159809441964),(829,1603340847884836932),(830,454911396824973365),(833,18791014417),(834,22817710099),(836,631418941461494533986939224198),(837,238051045842994),(839,14610298737421724516418),(840,968384434159108228),(843,391842307055550483),(851,3514709),(853,229254953082933),(854,1148536115432775837),(856,51676273899812877933500698219256217631),(858,66527232172085),(861,138551954997350),(866,1139523968308584512),(868,3514721),(874,1013428677844263072),(875,3481957),(879,1148555360443310255),(880,3481959),(890,9408807868623234719903),(892,38085258972469627871150124),(902,7416370328338242347144),(909,1892472),(912,16711843924),(922,1459212463857246217),(932,140203705229375),(940,1148557008100057247),(952,16643981414),(964,1697913691145871398),(965,1035941177416278183),(969,544992186539212853),(971,1148557007630098495),(973,16711680064),(976,1148541614467752086),(980,1265563178176782358),(985,108210298332287599078989862),(992,123158188253309),(1006,9408807852129016660127),(1012,900819991635959871),(1020,1603336999258464261),(1029,16711745636),(1031,1144052860461187169),(1033,153938137702422),(1035,12953534641),(1036,102762605831897403118108676),(1038,59485184138905808780406803036318613508),(1043,76473634987712128990503090),(1059,14647975850254232977426),(1099,1540282755446382614),(1100,3416421),(1102,1117016416941883512),(1103,3383639),(1104,3383607),(1106,35737819324447),(1107,153937466810400),(1108,140203706269907),(1109,136347764326487),(1113,22817726549),(1114,9408839395470833500310),(1118,9297884160865784561694),(1119,9150310206077084893214),(1120,77076031555910372343144593),(1124,2548021),(1125,154484605239304),(1126,3416405),(1128,1396172513025105942),(1129,1148557009576886460),(1132,1612349146651205687),(1135,139104060145843),(1137,3416373),(1138,109961766690839),(1141,1139547059462455416),(1142,3383655),(1145,66524144902180),(1150,67102393593621030745907342),(1153,186923621195844),(1156,1148538315932745878),(1159,207263646523428),(1160,67102393593621030745907350),(1164,9408852906269715611783),(1166,572010482681421855),(1167,1396172513494884383),(1169,2287643984012358369288),(1170,391859901187940381),(1171,8191327264457543311495),(1173,18790662149),(1175,1135012667737473121),(1178,46734747369494),(1179,18858287186),(1180,292760366608465937),(1181,16913473660),(1182,1396151622304055327),(1192,1148555358832697527),(1199,9150553435095270719608),(1200,9408965501208202059959),(1201,13422952457),(1202,1148555359033942175),(1203,1013431976446255264),(1204,314470321470415540720478142508),(1208,1148553159608090783),(1211,140204511650014),(1212,9408852906269715513494),(1217,9408852906269715611798),(1221,1148557009576493229),(1223,1135017067729657917),(1226,11437373174605322436639),(1229,7674633752569565028492),(1234,1148557007630352543),(1235,1148557008100319422),(1236,869299739899117598),(1239,1139547058992291960),(1240,382840056878202911),(1242,1148557007630377119),(1245,725166955476254736),(1247,1612345298226036791),(1249,186923755413509),(1250,9150589481488032718968),(1252,1076486768202145926),(1253,62871559003799854209179781),(1255,138551350992993),(1258,8302007724501753921695),(1266,8120434710),(1267,66524144730143),(1271,1013431976446206112),(1272,1639378441399271473),(1274,9076798001594171465878),(1277,9408852905719624155286),(1279,18790744069),(1283,140203236270257),(1284,1878069770868924493),(1287,10478097448975510798365),(1290,1612345298225864751),(1291,544994935452770340),(1298,9408852906269245431953),(1300,140202632265903),(1307,140202833731774),(1312,140201625632927),(1318,9076770979996205965462),(1322,140202632405182),(1328,1387177408398270493),(1330,1130525566757953671),(1332,1148541614467653792),(1335,10134429728),(1336,8120885333),(1339,124833028351988749761298454),(1342,999917878961954963),(1343,169331569106994),(1345,423386199433150495),(1346,16644489269),(1351,1396172513494884405),(1355,423386199433068552),(1356,1387164214929825821),(1361,1603336999258267693),(1366,138551887913081),(1372,139101643472924),(1376,1148557008100139191),(1377,77078356079876674463203382),(1383,981897982156128310),(1384,1135026966690889852),(1386,1035947774888738918),(1389,140202632208556),(1390,140202632143007),(1391,1603340847884836900),(1399,153937466613789),(1402,66526292205597),(1405,9408843892471847182400),(1408,106115691372716),(1412,869299194305134752),(1413,9150409306713055330424),(1415,77078171598921843977986168),(1417,9408956494009483894904),(1419,1062963875161702575),(1426,1116998269227999352),(1427,9408956494009484279928),(1428,1008928926306238620),(1433,1135043454063018049),(1434,1135043453593067585),(1435,69824827531295),(1436,382851050383843350),(1439,153937466892319),(1443,1035951067986968641),(1444,1026943868732211265),(1458,3579091736499086155798),(1460,18791276561)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755667 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x60c388868b10d9 0x269c156818b0b26 0x27410980cb002a 0x17ac2f2805309e2) (w 0x1f4a00ac0350bbe 0x47e22c81078d6a 0x47c0058447020d 0x32c0ec80150fb2)) (q (w 0x179402984f1013a 0x5601a85df0bd6 0x23b405784dd05a1 0x164c097870713ca) (w 0x2b0c29387f50eee 0x12540e280c712a2 0x1fca083c2390b42 0x2c08ac459022a))) (q (q (w 0x13ea08fc1d9020e 0x55c08984130792 0xe3440b8b090496 0x237c2e08193070e) (w 0x27c56082cf01f6 0x117c08f89b50dbe 0x54083800b0a36 0x7642c385a10b22)) (q (w 0x13c404e80090196 0x177c2f585e500a6 0x151c26d4009806a 0x2f40058495104e) (w 0x240fa841b0906 0x32c0ec8587097e 0x179402984f1013a 0x2601a85df0bd6)))) (q (q (q (w 0x562c381150179 0x146c00a8a070771 0x14bc0e2800b002b 0x7642ef809d0012) (w 0x179402984f10196 0x3a004c0350bd6 0x76429781c5002a 0x9a40bc849c802b)) (q (w 0x117c46f80fb071a 0x32c1b5851b017a 0x161c2d086df136a 0x13c3bf409d813e) (w 0xb44419404f8fa6 0x2bc484832d0d22 0x1c1c33188ed047a 0x27e10985930e22))) (q (q (w 0x5bc40c84730725 0x243c46688ed0d92 0x164c38487070e1e 0x1d5405ec1290972) (w 0x27c13187db1352 0x540188007001a 0x71429385a112a2 0x112c4d38499055a)) (q (w 0x4a44d8409f892a 0x27c3c28ac30eca 0x16844a889b5009e 0x112c4d38499055a) (w 0x2740078495088e 0x1c00681d90bbe 0x14c27880cb0012 0xb92006c0350bd6))))) (q (q (q (q (w 0x209c4d38adb04ce 0x16dc06f800f1652 0x7642c3851d0a36 0x61c0c481ea809f) (w 0x18ec0f181e5142a 0x23b434282710bee 0x5b433188cd0596 0xe9438887090e0e)) (q (w 0x12e4109859311e6 0x27405e8362813b 0x1f9c01886c50eae 0x1fcc00a87f50fee) (w 0xe8204ec1d90196 0x1b14027409f83b2 0x27420d804911a6 0x12fc006809f0fda))) (q (q (w 0x7640658009002a 0x17ac2ef805309e2 0x12ca004c0350bca 0x1ad401f400d859e) (w 0x7a00ac1db10ea 0x1c44383866311da 0x8540ac40498b26 0x285437380dd0be2)) (q (w 0x285c054803b13e2 0x2b440b4879306f6 0x1f8c12f80c70532 0x1ec02481850f1e) (w 0x1c4430386351046 0x21d42c9870711da 0x20ec35d883b09ea 0x244e785eb06ce)))) (q (q (q (w 0x67a027c0350bca 0x27fc5518a7f142a 0x2a409782eb0076 0x2264476878f07ca) (w 0x1bd430e86350c0e 0x1c4438487070702 0x164c3c98a170fc6 0x208c01f816900f2)) (q (w 0x20ec202884b110e 0x13bc43f88750972 0x1794027883b09ea 0x5201dc0350012) (w 0x179401d883b09ea 0x1e42004c0350012 0x16e401f401593ce 0xec0008a848077))) (q (q (w 0x14c2f587ff0b22 0x241f780350bbe 0x198c0c187b28003 0x2638388ed0e22) (w 0x2c007801101b1 0x76401ac4530886 0x14c27880010077 0x1e62f0883c809f)) (q (w 0xc7c09184d70069 0x14c27885e100f2 0x13e3f58001009e 0x13c00180390fa1) (w 0x48c26b404f8002 0x13c4027803500e6 0x20ea027c00100a6 0xbfa03cc04f0bce)))))) (q (q (q (q (q (w 0x1ee2c3848b1232 0x6a203cc0790fd5 0x21d405788ed0972 0x164c27a89e50e0e) (w 0x41a18a690246 0x1e42f3887f009e 0x29bc0d4409d809e 0x12e42c9870711da)) (q (w 0x29a409184f50fe6 0x1fd402783430002 0x131a04ec079013a 0x164404e811b0bce) (w 0x2bd43bb409f809e 0x2cfc3c740a985c2 0x1f8c38882e10c3a 0x27427880490b26))) (q (q (w 0x2b4451b887510fe 0xd0c22685e70882 0x13c03c809f09ea 0x2a43e540498002) (w 0x1c1c33188ed003e 0x27427885930e22 0x1d5c51b87f50fe6 0xd0c02482a308a2)) (q (w 0x13c03c809f09ea 0x13bc03c401f8002 0x279c45e401f803e 0xa9405784ac8093) (w 0xe3c3c7407986b2 0x1e204ec87f0fc6 0x149c2c385d10ac2 0x1e6000848b0ba6)))) (q (q (q (w 0x14c41d3409f855a 0x2bc0f840a9877e 0x24120832d0a4e 0x198c2458183054a) (w 0x1e441940098e22 0x2441940798b26 0x1f442c98079055a 0x29c441540798002)) (q (w 0x2b3a05ec07909e2 0x405e8441089a 0x160c29384868197 0x3040008a3706b2) (w 0x3642208ad481b3 0x32c2268001146e 0x13c400080bd146e 0x60c1ec40bd80f2))) (q (q (w 0x2a406580c11066 0x2f415682c9041a 0x42c8807909e2 0x2c0094079803e) (w 0x27ea005c011001e 0x161406884e5009a 0x25dc2af852f1152 0x147c2a140118916)) (q (w 0x2f600580a98796 0x2c40b83cb06e5 0x57c2e382310b52 0x7c00080790a5e) (w 0x10c41a080108197 0xefc24782f3096e 0xb2410680bd05a6 0x57c00f85910196))))) (q (q (q (q (w 0x4603c852f0002 0x8c405ec44d0015 0xffc25b40cb82be 0x7342b180bf05e6) (w 0x123c148854312ee 0x2a40058097077e 0x4406582c9041a 0x403c815f0a5e)) (q (w 0x400f802f003e 0x1e602783248023 0x440278aad1079 0x25e220800a8023) (w 0x52054c04f0a51 0x86437c40158bb2 0x224c2ba809c817f 0x1b5422080bc813b))) (q (q (w 0x124400540bd8842 0x123c00540cb8882 0x11341e88441096e 0x10ac4f740d18856) (w 0xbec1c5800a81b3 0x1cda039c42700e6 0x27c00440dd835a 0x1e1a004c0010b26)) (q (w 0x37432d800913ce 0x13bc534812302a6 0x7c0008011005e 0x27e3a482408013) (w 0x3dc38880630e0d 0x13bc42281830b26 0x13c40788a710182 0x44000802f0012)))) (q (q (q (w 0x129c0244009803e 0x13c01780a905ce 0x7c00081230012 0x2a403c865b002a) (w 0x48c0048011005e 0x1d3a00ac01f0002 0x1cc30e850b02f6 0x4dc00a87110a4e)) (q (w 0x220405c81830b26 0xf4404e85d90f22 0xbc05480790cb6 0x240088001009e) (w 0x2600884ef003e 0x129c39b859f0aa1 0x54c091802909e2 0x2400f8001005e))) (q (q (w 0x27c06240158022 0x1c4438385270cc6 0x13c40608593026e 0x34400a81830052) (w 0x1ccc00080110012 0x3041b0805b0e8e 0x48c01484f1002a 0x34400f81530296)) (q (w 0x13bc00880090002 0x7a405f40158022 0x119c3c48241047e 0x304445818306b2) (w 0x1c1c47687110cc6 0x22c2ec88770b26 0xbc05484f5094e 0x13c400f8015009e))))))) (q (q (q (q (q (q (w 0x400880090052 0x5404585d90c56 0x7c00880090052 0x600084a7009e) (w 0x158453289c90829 0x262c385d10ba6 0x2a008c2a703a9 0x2a00aca3712e2)) (q (w 0x2a00fc43300fe 0xa60ec844b08be 0x115422283450015 0x2e4409402f884e) (w 0x13e2f487d68093 0x90411f82190049 0x1e2c026841e804b 0x18e2ea873c809b))) (q (q (w 0x12ca03cc4590015 0x3d408e407f8536 0x112c22f8b090016 0x12c2045c1430536) (w 0xe5a04ec1690696 0x17443448561009a 0x13b417080d51482 0x96a026c49f0b02)) (q (w 0x82c3e9409f85ce 0x58a054c3fb1086 0xe43f040bf84fa 0x112400540398006) (w 0x37629180c588b6 0x26ba078c1d911d5 0x17a41d9888f03b2 0x271421e841681ef)))) (q (q (q (w 0x2474132878d015e 0x13d443984230426 0xb3454240fb88b2 0x354045410788e2) (w 0x1d2a045ca85059a 0x1245b487e1001a 0xc8c0118506801b 0x23ac08b8a4d12be)) (q (w 0x3ec3f0858f088e 0x15c421184591122 0x1dac43383e701e2 0x41c0a3834c8047) (w 0x42c1ca854e81e3 0x1a9c081803307ee 0x3ee11a86570c0a 0x181c36b81bf0995))) (q (q (w 0x1aa4352837f06fa 0x185c0b480330d1e 0x145400c40338d56 0x3ec13d803306a6) (w 0x17b423a84ab0336 0x2dc34c86eb0e56 0x1541ea80f10f1a 0x38c5b480e90e96)) (q (w 0x1aac30b86c70e46 0x212427a887302d2 0x207c44185af0046 0x1dac3fd8839026a) (w 0xdec39a402390ce 0x21f406186810962 0x25427789f50bfe 0x18140718103015e))))) (q (q (q (q (w 0x195c02b86d70c36 0x134405980590caa 0xfcc27a887302d2 0xce2c3827f103e) (w 0x143c082809900c9 0xbdc30286a70a22 0x21cc0b484d10cae 0x2da4074805709ea)) (q (w 0xb2c30b89ff01c6 0x176c44880331092 0x20e4011888f04fe 0x1dac4338135103e) (w 0x126c52a4023813e 0x15e17380f68067 0x19622e80dd101d 0x8440a6857f00fd))) (q (q (w 0x1d2c02a87e107aa 0x185c5b480e90092 0x1e34439812f0d56 0x21243fd808b09ea) (w 0x219c011883900ca 0x36c0618a288093 0x1d2c02a8287059e 0x2da4074800d0fc2)) (q (w 0x1aac13086170172 0x4bc27a887302d2 0x176c44886ad0f1a 0x1944248049111e) (w 0x20e401188670ff6 0x36433802300ae 0x109c20e815d0015 0x298446488d08047)))) (q (q (q (w 0x13d441c40498172 0x126024863280af 0x12e44b4801d1039 0x143c3b8801d8962) (w 0x220c2cc85b10a22 0x223c3b5827f103e 0x5ea032c8730072 0x15843a588b5015e)) (q (w 0x122c534896102a6 0x1243f080651122 0x41408880ed01d6 0x186c302871f0206) (w 0x195c30388ed0dae 0x5a4268864f0caa 0x9fc092805710e6 0x109c01c888f0ed6))) (q (q (w 0x20e43fd865b0f1a 0x5442894049801a 0x343fd88390092 0x126107808c801b) (w 0x72006c09f0019 0x70c07780ed01d6 0x181456f8103020a 0x195c18988ed0dae)) (q (w 0x8d404e864f0caa 0xb2c2fc401d82d2 0x72032c2730266 0x5f4006401d84e6) (w 0x76403c407f8fd6 0xcc123839880f3 0x20f42f1807e8067 0x3418c882e8117)))))) (q (q (q (q (q (w 0x25641e808b00fe 0x7436a81490ef9 0x115c3ae80350266 0x13b441988351002) (w 0x2ae200ec4291062 0x69431788e31532 0x744b1873d0402 0x20bc418882b02d2)) (q (w 0x25441e807109e6 0x7603f800d0116 0xcc03d8469105d 0x109406b825500f2) (w 0xce17384ed07ce 0x19c3af80b905f1 0x1df2033c7d30efe 0x6040824071914a))) (q (q (w 0x19a03dc60d00f3 0x19e0ec80a90f2e 0xb2c32e8a8f0fa1 0x26944c582ad04da) (w 0x1c43e8408b81be 0x13b441980670116 0x1fc00e84f30066 0x1e2033c00d0ad2)) (q (w 0x2dc32b860d0c0a 0x20c43be80191532 0xb2c02d86171002 0x1d741398065002e) (w 0x19c02680291056 0x742798033027e 0x1fc234800d00fe 0x11541c68010802f)))) (q (q (q (w 0x1504003800f02f2 0x22a407e853f0a62 0x91c4c189790ac2 0x2401d8255057e) (w 0x20bc21483270916 0xb9c276801709e6 0x13e4006801d00fe 0x22ac42c4007801a)) (q (w 0x9cc0fc400d800e 0x97c062400f827e 0x3d408e80848023 0x50c1668211102e) (w 0x2b7c423807a802f 0x1b5c30d860500b6 0x195432b80b300b2 0x4d434b84d104fe))) (q (q (w 0x207c006801982d2 0x7643e800710b2 0x2242014c0070819 0x743b580290022) (w 0x20e43fd84f510e6 0x40c21a8364803b 0xc74082824d070a 0x4d410e801904fe)) (q (w 0x2da446686c70c4a 0x1aa430380bf0c3a 0x1a7c44f846b03b6 0x41a00cc3db1166) (w 0x3cc08c807d050e 0x1dac4e584c31616 0xf5410881470032 0x1aa430e8b690e96))))) (q (q (q (q (w 0x21f400e88491166 0xb3441c8883103e 0x1c42c87fb150a 0x275444e40198e36) (w 0x19f42e4401d8856 0xe4447827f0053 0xa2019c00710b2 0x1c42c82fd04da)) (q (w 0x2bc49b80e48053 0x1d2c2aa805b002e 0xa4108881705ea 0xf6c16680330ed6) (w 0x1c42c801d1092 0x2a1400c8867117e 0x5e3fd81091072 0x2ec132822915dd))) (q (q (w 0x7dc143401988de 0x2c0410884b30a86 0x24c048806b03a6 0x1d2c1ea8211029a) (w 0xed4073817b00aa 0x1f8400c876b08ba 0x212427a88730332 0x2ec3fd887d1506)) (q (w 0x5c3c6846f025e 0x1c6c41c800710b2 0x7613f82a88033 0x2122019c4550409) (w 0x743b5845105de 0x216400b878d0176 0x219c01c888f000e 0x21ca00ec7fb0032)))) (q (q (q (w 0x185c27a88e304a6 0x1e34003885915de 0x219c01c888f002e 0xee41c87fb0032) (w 0x1d2c33b812b01f1 0x16240148211041a 0x212459b8891059e 0xec3b5845102a2)) (q (w 0x216443e801d0fc2 0x219c00b878d000e 0x1c6c41c87fb0032 0x2cd4003847a802f) (w 0x17740064019802e 0x115400a401d802e 0x224200ac58905c2 0x1204599401d803a))) (q (q (w 0x1c42c846d10ce 0xb6c3f04029802e 0x219c237878d0eb2 0x5c00388590902) (w 0xa4448876b08ca 0x13d416188728077 0x1e32026c839002e 0x10ac30d83d30a32)) (q (w 0x19f454c88490cae 0x16c3a584f510e6 0xb9c0038859009a 0x13600b82731072) (w 0xec44785e910ce 0x5c3b580291122 0x223c22e858c8077 0x1c01d85e900b3)))))))) (q (q (q (q (q (q (q (w 0x2ec49a4065802e 0xdb43f080150f1a 0xf6c00b805904ea 0x19443384511092) (w 0x216401d80291122 0xba41554067800e 0x216402880150fc2 0x5c003805904ea)) (q (w 0xa4448806510ce 0x72014c0670076 0x64433876b009a 0x212400a86028077) (w 0x128a026c85908a2 0x2164026878d00a2 0x9d401d8029000e 0x644338017001a))) (q (q (w 0x15540ce400d803a 0x11bc3c682d5076e 0x3bc2cd401788ca 0xbc4488401988f2) (w 0x1774455401d902e 0x1c0b940298ff6 0x1c04d403b801a 0x259c005404d801a)) (q (w 0x10b422684410196 0x340be825480a3 0x1961e7800a80b3 0x5d2033c17d0f35) (w 0x19c006407189e6 0x1e601d84d900cf 0x2904005845908d1 0x13e403382e1018e)))) (q (q (q (w 0x166006805900f2 0x3c3ae845d08d1 0x1643be88e508de 0x34033803b09f2) (w 0x1342f4811a801f 0x1e0338007001e 0x5243ae89630585 0x13e4033805108a2)) (q (w 0x194454c400f801a 0x3c3be825115de 0xec03884f9105e 0x1c84003800d00ce) (w 0x19f44054007801a 0xec0ed8275001a 0x3427c800700ce 0x113421d8096800f))) (q (q (w 0x1e0008006801b 0x20aa007c05310d1 0x32a01dc82d03b6 0x2a026c0d9089a) (w 0x31c170844d146e 0x3542c7802280a3 0x83c04480c48047 0x402b405980d6)) (q (w 0x661f0801880af 0xb0423f82dd0bf5 0x1ae003829880cf 0x29da02bc4f300ad) (w 0x1c06440719142 0x1c0a0834680f3 0x1d2c1bc878c80f7 0x5ca03ec13d025e))))) (q (q (q (q (w 0x17c009407f83b6 0x4424408580ba 0x22e00382368113 0x28a048c007081d) (w 0x1c0534093800e 0x25e0038438812b 0x88204cc007043d 0x1c230409d800e)) (q (w 0x28e003828a813f 0xa32053c0070509 0x1c23140a9800e 0x2b600380ac8167) (w 0x138a01fc007007d 0x1c1de40b7800e 0x28600380a0817f 0x912061c0070525))) (q (q (w 0x1c05240c5800e 0x860038020814b 0x219a003c007006d 0x444840378002) (w 0x3265878890818f 0x2da052c0a50025 0x8423840b795ba 0x24ec447402187ae)) (q (w 0x18603080708197 0x3563fa817d10f9 0x1632030c8ed00c1 0x213a06bc11b00fe) (w 0x2ce4041406f80de 0x1a0a06cc85907b6 0x19206dc05b1196 0x1fea032c08d0786)))) (q (q (q (w 0x254009408d80d6 0x28405240938126 0xc5c48187f8812b 0x401f88668143) (w 0x15c01f40a580ae 0xcb4195824081bb 0x60c20c8415015e 0x29427c882e81bf)) (q (w 0x2c605880e381ba 0x24bc07184050135 0x2c204dc5db0162 0x5da04dc09b02fa) (w 0x3c0714027804e 0xda007c7c10136 0x3e007817d0136 0x21ca01bc20101b5))) (q (q (w 0x26e02b800102ea 0x2c5a058c00110e5 0x2a401a85bb077e 0x8a054c0a90412) (w 0x13e412c402388a6 0x32c001823901b7 0x9da072c00f01c7 0x28441a80d303fe)) (q (w 0x233444c88a10cea 0xf430b86150c36 0x394227882b0eba 0xadc22b812d0172) (w 0xda01ec00f0196 0x524419873d0306 0x123441c84ed0036 0x26c01e80e30efa)))))) (q (q (q (q (q (w 0x1fea00dc00f0002 0xc00d80378f36 0xe00780010196 0x22a00dc41d0069) (w 0x45c1a8802d0056 0x109c22183d108a6 0x6c4af805f0152 0x109c18a845702aa)) (q (w 0x264065809f09f2 0x32c27c87e10046 0x8e03c87d08037 0x3c173801b1072) (w 0xdc0be80388037 0x406580030036 0x5cc42c4003801e 0x142a001c0010006))) (q (q (w 0x149c3a5815300e6 0x1b8430d88d902f6 0xf4448f865f0cc2 0x6e32d878d0172) (w 0xb0400d871b01a9 0x17743fd865b0f1a 0x1774001401b801e 0x26c00d88388057)) (q (w 0xa00dc0030002 0x6e00d84f9058a 0x1f84001806b1649 0x12016c0010036) (w 0xc016817d00f2 0xac19b40038036 0xe001800110b2 0x8415684e9058d)))) (q (q (q (w 0x6e1738258800b 0x182c307817b00ed 0x434087833301da 0x1b8430d8627137e) (w 0x90c32f86610a56 0x12e40c1891f0502 0x13bc005887d0722 0x220c04d844d05f6)) (q (w 0xe444785990182 0x1f84160800308fe 0x1fec228876b024a 0x10ac1e880010036) (w 0x16c033400b801e 0xc00581530e96 0x11443b5878d0fc2 0x4007801b0ff6))) (q (q (w 0x1dc2005c0011072 0x21241ed80450306 0x1f84001878d0016 0x13441c400b8002) (w 0x6c3fd800b0296 0x18ca015c00f0002 0x1acc33182410306 0xc0a016c0c1112e)) (q (w 0x197446683f51386 0xc1c0c183e30482 0x18cc1ed80c10972 0x220c001802d08ee) (w 0xe444785990fc2 0x212404d801b0ff6 0xb600780010056 0x9e02b80270115))))) (q (q (q (q (w 0x119400e804711f9 0x3d40138095152e 0x205c106805b013a 0x3fc23882fd0086) (w 0x76061814b080a 0x74156802d1071 0x1fec00587e10182 0xac424800f0036)) (q (w 0x12013c0030002 0x198c30e874b1256 0x1dac45986a906b6 0x2c0158849004e) (w 0x1f84060801b0ff6 0x44418003001e 0x140358028800b 0x39a002c0030002))) (q (q (w 0xc64002400b8f52 0x13e4002400f801e 0x6c2ee803a8037 0xe0018405001e) (w 0xc002801b04d5 0x1602b80b08007 0x2272007c003018d 0x6e21584b50676)) (q (w 0x60c12081890049 0x21403d40258006 0x80449c402787aa 0x427c88908053) (w 0x1492015c003107a 0x12ba016c0dd09f2 0x1540a6821100b2 0x3040ad80e70e96)))) (q (q (q (w 0x18ca01ac0c300fa 0xd430a80378c9a 0x30c00880170f1a 0x4d4453401189f2) (w 0x13e43fd80110ed6 0x11bc01b40118056 0x6ec28885c2802f 0x13bc43e84b9004a)) (q (w 0x23b4029888f002e 0x185c30a88991142 0x374060802d0022 0x15c27c88731106) (w 0x4600084f90fc2 0x4400bc4f910cd 0x2fc44740118002 0x401585e909f2))) (q (q (w 0x13e404640258022 0xb40128016805b 0xfa008c0110002 0x9ac234805700a6) (w 0x440008839105e 0x5e17380da8023 0x34427c83ed1139 0x5c27c80010ff6)) (q (w 0x22a00bc0110056 0x14c42a181cd03a2 0x2c9c56d889d041e 0x1e404c8097089a) (w 0x15c101402587a2 0x94049805d0036 0x114402881550002 0xac00b807901a2))))))) (q (q (q (q (q (q (w 0xb200dc2e70022 0x5e00b801b0002 0x2f417189190101 0x10b405683e70f42) (w 0x258c031401b80ae 0x19ec5078638804b 0x150c296850d0de6 0x6417681fb03fa)) (q (w 0xf5c0a7875d131e 0x23642338527004a 0x226431886e10ce6 0x197432f88a10c3e) (w 0x1df43f4812d132a 0x1f440c18801106a 0x6602b80031062 0x640a480290e79))) (q (q (w 0x6c41680c1001a 0x113c198893b0306 0xac0008839085a 0x3600b87d10022) (w 0x9ac008c0011071 0x42006c017001a 0x3600b800d00f2 0x5e00687210111)) (q (w 0x28a00cc38d0121 0x6603680191336 0x219c3fd85250149 0x50400c401b8002) (w 0x2140244019804e 0x1f740aa808700d2 0x2ac0d88a690326 0x2fc277802f057e)))) (q (q (q (w 0x2642c3800107a2 0x122c4938a7d0026 0x4e00d8427001e 0xca012c0c5004d) (w 0x1c32015c001029e 0x53c56d802d869e 0x362015c3d10056 0x3400b83dd0176)) (q (w 0xce2938060805f 0x197c45486e106ad 0x161c15a893d01be 0x77a01ac1830972) (w 0x68c196862d0066 0x1d2c02d8201086e 0x60c01a878d144a 0x4c27787e110fa))) (q (q (w 0x122c43987fb07a2 0x3c000801b084e 0x4e000883900ae 0xc1c48f832f0d61) (w 0xac41764033802e 0x282433a862304de 0x185c30d847d08f2 0xa40bd800b02fe)) (q (w 0x6e4021805b0402 0x207c4418adb0056 0x13bc43e800701ae 0x543c680bb10e6) (w 0x3400b83dd0002 0x2e0008b1300ae 0x1a0c08283710b61 0x1c742cb884713fe))))) (q (q (q (q (w 0x259405a861d0c4a 0x1e3449a86a90d4e 0x20c017827907ee 0x6c40f88390016) (w 0x4c1ee83db01ae 0x43fd8259000e 0x1e0068017001e 0x2e00380030ca5)) (q (w 0x13e402b803f105d 0x37a007c007080a 0x4e2e988a9055a 0x68a00ac0571061) (w 0x17f403280cd12c6 0xa5c27080310082 0x1fe412080af082e 0x86c1c68663106a))) (q (q (w 0x23c372862d0da2 0x150446c806109fa 0x4c06f85270a62 0x2415684b90306) (w 0x16042768833002e 0x122c00a832700ea 0x1f44214807909f2 0x2c007807909f2)) (q (w 0x26003879b000e 0x1fa005c003038e 0x5c00380091692 0xad4019400f80ae) (w 0x56431804b0f06 0x1d0c00a81410049 0x17a442780c10052 0x1d4007800900fe)))) (q (q (q (w 0x60c003800b00f2 0x24037401b802e 0xf1c00c4025802e 0x6c014863d0e86) (w 0x213c01280c1002a 0x2403f81830bd2 0x2c03c8075001e 0x13b45a38017000e)) (q (w 0x5c003800900fe 0x2403f8079009e 0x20ba005c017000e 0x1c004807f0bd2) (w 0x2d92005c0170016 0x3e00b80c108de 0xf6c02d813d01c1 0x31200ac0170182))) (q (q (w 0xf54013801915f6 0x1ddc00a87391376 0x3040eb8101001e 0x1fc43ff80790f96) (w 0x243f780070fd6 0x2e00180170016 0x66003800902e5 0x6e02b8175000d)) (q (w 0x7a012c4f9000d 0x111424980b708aa 0xca00fc14f07ae 0x7c3be87e9025a) (w 0x2494014875d0e7a 0x9441e88350182 0x60c11c80750016 0x2403f80190036)))))) (q (q (q (q (w 0x260018017000e 0x13b400480251065 0x940114009800e 0x1faa003c0070012) (w 0x5ea003c007004a 0x149c3a580710c2a 0x1e3400981530172 0x109c32d848b14d2)) (q (w 0x60c42c80a50b0e 0x444880050972 0x16001800702fa 0x8440ca88c1014d) (w 0x1d2c06782d506f2 0x8e400780150f1a 0x14000889109aa 0x26001800702fa))) (q (q (w 0xc00381510191 0x84401684ae8017 0x3e00380c302a2 0x4ac2e2828f1245) (w 0x1e34007804300b6 0x30420288910306 0x2c0618151000a 0x5f4000800910ce)) (q (w 0x2e001800d000e 0x224400582d50039 0x2443380050182 0x3400b817d0002) (w 0x10a005c003000e 0x1e341ad82d50042 0x219c0058083005e 0x1420280c10012)))) (q (q (w 0x1c0be80011122 0xe0018017001a 0x5f400180010c65 0x5f40034003800e) (w 0x140018010800b 0x1c00080b28007 0x50006 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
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
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  intro h10 h12 h20 h28 h36 h44 h58 h59 h64 h81 h92 h110 h116 h120
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u52 := (R u116 Z2647 116)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755667 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4079 u36 36),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u20 Z1199 20),(R u110 Z2161 110),Z3328⟩,⟨⟨Z346,Z4153,Z346,Z346⟩,Z1520,Z2408,Z3641⟩,⟨Z671,(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2719 21) 37),Z3840⟩,⟨(R u20 Z944 20),(R u37 Z1911 37),(R u121 Z3028 121),Z3971⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4098,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u121 Z1268 121),Z2250,Z3454⟩,⟨Z491,Z1545,Z2428,Z3708⟩,⟨Z775,Z1752,Z2797,Z3881⟩,⟨(R (R (R u20 Z1013 20) u28 28) u52 52),(R u101 Z1987 101),(R u121 Z3132 121),Z4001⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4115,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1366 u28 28) u59 59),(R u110 Z2356 110),Z3525⟩,⟨(R u12 Z522 12),Z1572,Z2541,Z3756⟩,⟨Z805,Z1808,(R u120 (R u116 Z2892 116) 120),Z3908⟩,⟨(R u21 Z1085 21),Z2046,(R u64 Z3219 64),Z4044⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4134,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,(R u21 Z1452 21),(R u110 Z2377 110),Z3578⟩,⟨(R (R u12 (R Z587 u10 10) 12) u44 44),Z1598,(R u116 Z2626 116),Z3789⟩,⟨Z883,(R u37 Z1882 37),(R u121 Z2940 121),Z3951⟩,⟨(R u21 Z1140 21),(R u57 Z2076 57),(R u64 Z3271 64),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4083,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u120 Z1218 120),(R (R Z2191 u44 44) u59 59),Z3341⟩,⟨⟨Z400,Z4159,Z400,Z400⟩,Z1530,Z2413,Z3651⟩,⟨Z724,(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2745 85) 101),Z3859⟩,⟨Z956,(R u110 (R u101 Z1936 101) 110),(R u121 Z3038 121),Z3975⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4102,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1282 u81 81),Z2255,Z3467⟩,⟨(R Z506 u76 76),Z1551,(R u64 Z2445 64),Z3715⟩,⟨Z781,Z1761,Z2823,Z3887⟩,⟨(R u21 Z1048 21),(R u101 Z1997 101),(R u121 Z3144 121),Z4013⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4121,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u92 Z1375 92),(R u110 Z2362 110),Z3547⟩,⟨Z538,Z1583,(R (R Z2565 u52 52) u58 58),Z3762⟩,⟨Z812,Z1817,(R u57 Z2926 57),Z3913⟩,⟨(R u85 Z1107 85),Z2050,Z3231,Z4049⟩⟩,⟨⟨⟨Z285,Z4139,Z285,Z285⟩,(R u85 Z1487 85),Z2386,Z3604⟩,⟨(R (R (R u12 (R Z591 u10 10) 12) u28 28) u44 44),(R u64 Z1616 64),(R u116 Z2675 116),Z3811⟩,⟨(R u20 Z898 20),(R u101 Z1890 101),(R u121 Z2973 121),Z3955⟩,⟨(R u21 Z1144 21),(R u121 Z2096 121),(R u64 Z3280 64),Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4087,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u120 Z1228 120),Z2203,Z3422⟩,⟨⟨Z404,Z4166,Z404,Z404⟩,Z1537,Z2417,Z3668⟩,⟨Z756,Z1712,Z2771,Z3864⟩,⟨(R (R Z983 u81 81) u84 84),Z1958,Z3052,Z3980⟩⟩,⟨⟨⟨Z88,(R Z4106 u36 36),Z88,Z88⟩,(R (R (R Z1311 u10 10) u28 28) u58 58),(R Z2273 u76 76),Z3512⟩,⟨(R u12 Z513 12),Z1556,Z2468,Z3722⟩,⟨(R u12 Z788 12),Z1784,(R u120 Z2840 120),Z3896⟩,⟨(R u85 Z1060 85),Z2009,(R (R Z3183 u46 46) u58 58),Z4036⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4125,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u92 Z1427 92),(R u110 Z2368 110),Z3564⟩,⟨Z555,Z1587,(R u116 Z2583 116),Z3775⟩,⟨Z819,Z1866,(R u121 Z2930 121),Z3940⟩,⟨(R u85 Z1111 85),(R u120 Z2054 120),(R Z3260 u128 128),(R Z4053 u36 36)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4143,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1506,Z2390,Z3613⟩,⟨Z631,(R u92 Z1637 92),(R u116 Z2681 116),Z3818⟩,⟨Z926,(R u101 Z1895 101),(R u121 Z2978 121),Z3961⟩,⟨(R u85 Z1167 85),(R u121 Z2109 121),Z3317,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4091,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u57 Z1248 57),Z2219,Z3436⟩,⟨(R u1 Z421 1),Z1541,Z2424,Z3691⟩,⟨Z771,(R Z1734 u36 36),(R u120 Z2792 120),Z3875⟩,⟨(R u20 Z992 20),(R u37 Z1970 37),(R u57 Z3106 57),Z3990⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4111 u36 36),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1341,(R u110 (R u101 Z2304 101) 110),Z3519⟩,⟨(R u12 Z518 12),Z1565,(R u57 Z2490 57),Z3750⟩,⟨Z793,Z1796,Z2850,Z3903⟩,⟨Z1076,Z2042,(R u110 Z3203 110),Z4040⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),Z4130,(R u20 (R u12 Z155 12) 20),(R u20 (R u12 Z155 12) 20)⟩,(R u92 (R (R Z1445 u76 76) u84 84) 92),(R u110 Z2372 110),Z3570⟩,⟨(R Z559 u76 76),Z1592,(R (R Z2616 u52 52) u59 59),Z3783⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1876 37),(R u121 Z2935 121),Z3947⟩,⟨(R u21 Z1130 21),Z2064,(R u64 Z3265 64),Z4057⟩⟩,⟨⟨⟨Z331,Z4148,Z331,Z331⟩,Z1516,Z2395,Z3632⟩,⟨Z660,Z1646,(R u120 (R u116 Z2690 116) 120),Z3825⟩,⟨(R (R Z933 u81 81) u84 84),(R u101 (R Z1904 u69 69) 101),(R u121 Z2982 121),Z3967⟩,⟨Z1180,(R (R (R Z2141 u10 10) u44 44) u58 58),Z3322,Z4074⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4080 u36 36),(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z1206 u56 56),Z2167,Z3331⟩,⟨⟨(R Z347 u69 69),Z4156,(R Z347 u69 69),(R Z347 u69 69)⟩,Z1524,Z2409,Z3642⟩,⟨(R (R Z694 u10 10) u46 46),(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2720 21) 37),Z3841⟩,⟨(R u20 Z945 20),(R u37 Z1912 37),(R u121 Z3029 121),Z3972⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4099,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u121 Z1271 121),Z2251,Z3456⟩,⟨Z495,Z1546,Z2430,Z3710⟩,⟨Z777,Z1753,Z2798,Z3882⟩,⟨(R (R (R u20 Z1014 20) u28 28) u52 52),(R u101 Z1988 101),(R u121 Z3137 121),Z4003⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4116,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1367 u59 59),(R u110 Z2358 110),Z3539⟩,⟨Z528,Z1577,Z2560,Z3757⟩,⟨Z806,Z1809,(R (R u120 Z2909 120) u128 128),Z3909⟩,⟨(R u21 Z1086 21),(R u120 Z2047 120),(R u64 Z3220 64),Z4045⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4135,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,(R u21 Z1462 21),(R u110 Z2380 110),Z3579⟩,⟨(R (R (R u12 (R Z588 u10 10) 12) u28 28) u44 44),Z1599,Z2639,Z3791⟩,⟨(R u20 Z894 20),(R u37 Z1885 37),(R u121 Z2941 121),Z3952⟩,⟨(R u21 Z1141 21),(R u57 Z2080 57),(R u64 Z3274 64),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4084,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1222,(R (R Z2193 u44 44) u59 59),Z3347⟩,⟨⟨Z401,Z4160,Z401,Z401⟩,Z1532,Z2414,Z3661⟩,⟨Z736,(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2746 85) 101),Z3861⟩,⟨Z962,(R u110 (R u101 Z1939 101) 110),(R u121 Z3039 121),Z3976⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4103 u36 36),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1288,Z2260,Z3498⟩,⟨(R Z508 u76 76),Z1552,(R (R Z2457 u44 44) u46 46),Z3716⟩,⟨(R u12 Z782 12),Z1763,Z2824,Z3889⟩,⟨(R u21 Z1049 21),(R u101 Z1998 101),(R u121 Z3150 121),Z4015⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4122,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1393,(R u110 Z2365 110),Z3548⟩,⟨Z550,Z1584,(R Z2566 u58 58),Z3763⟩,⟨Z813,(R u116 Z1852 116),(R u57 Z2927 57),Z3915⟩,⟨(R u85 Z1108 85),(R u120 Z2051 120),(R Z3237 u59 59),Z4050⟩⟩,⟨⟨⟨Z287,Z4140,Z287,Z287⟩,Z1496,Z2387,Z3606⟩,⟨Z619,(R u64 Z1622 64),(R u116 Z2676 116),Z3813⟩,⟨(R u20 Z899 20),(R u101 Z1891 101),(R u121 Z2975 121),Z3958⟩,⟨Z1154,(R u121 Z2100 121),(R u64 Z3283 64),(R Z4067 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4088,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u57 Z1239 57),Z2214,Z3427⟩,⟨⟨Z405,Z4167,Z405,Z405⟩,Z1538,Z2418,Z3670⟩,⟨Z757,Z1729,(R Z2776 u56 56),Z3866⟩,⟨(R (R Z985 u81 81) u84 84),(R u37 Z1959 37),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3983⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4107 u36 36),(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R (R Z1312 u10 10) u28 28) u58 58),(R Z2275 u76 76),Z3514⟩,⟨(R u12 Z515 12),Z1558,(R u110 Z2472 110),Z3724⟩,⟨(R u12 Z789 12),Z1785,(R u120 Z2841 120),Z3897⟩,⟨(R u85 Z1062 85),Z2011,(R u110 Z3192 110),Z4037⟩⟩,⟨⟨⟨Z139,Z4126,Z139,Z139⟩,(R u92 Z1433 92),(R u110 Z2369 110),Z3566⟩,⟨Z556,Z1588,Z2592,Z3776⟩,⟨Z823,(R u37 Z1873 37),(R u121 Z2931 121),Z3944⟩,⟨(R u85 Z1112 85),Z2055,(R Z3261 u128 128),Z4054⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4145,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1512,Z2391,Z3614⟩,⟨Z645,(R u92 Z1638 92),(R u120 (R u116 Z2684 116) 120),Z3820⟩,⟨Z927,(R u101 Z1896 101),(R u121 Z2979 121),Z3964⟩,⟨(R u85 Z1168 85),Z2117,Z3318,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4092,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u57 Z1251 57),Z2220,Z3437⟩,⟨(R u65 Z434 65),Z1542,Z2425,Z3694⟩,⟨Z772,(R Z1735 u36 36),(R u120 Z2793 120),Z3876⟩,⟨(R u20 Z995 20),(R u37 Z1972 37),(R u57 Z3111 57),(R Z3993 u36 36)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4112 u36 36),(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1363 u28 28) u59 59),(R u110 (R u101 Z2307 101) 110),Z3521⟩,⟨(R u12 Z519 12),Z1566,Z2511,Z3752⟩,⟨(R u12 Z794 12),Z1798,Z2852,Z3905⟩,⟨(R u21 Z1077 21),(R u120 Z2043 120),(R u110 Z3204 110),Z4041⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z4131,(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,(R u92 (R (R Z1446 u76 76) u84 84) 92),(R u110 Z2373 110),Z3572⟩,⟨(R Z560 u76 76),Z1595,(R Z2617 u52 52),Z3784⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1878 37),(R u121 Z2937 121),Z3948⟩,⟨(R u21 Z1131 21),(R u57 Z2067 57),(R u64 Z3267 64),Z4058⟩⟩,⟨⟨⟨Z333,Z4149,Z333,Z333⟩,Z1517,Z2398,Z3633⟩,⟨(R Z666 u69 69),(R u92 Z1649 92),(R u116 (R Z2697 u84 84) 116),Z3830⟩,⟨Z936,Z1905,Z2998,Z3968⟩,⟨Z1182,(R (R (R Z2142 u10 10) u46 46) u58 58),Z3323,Z4076⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4081,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1216,Z2170,Z3337⟩,⟨⟨(R Z349 u69 69),Z4157,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1527,Z2411,Z3644⟩,⟨(R (R Z697 u10 10) u46 46),(R u37 (R u1 Z1677 1) 37),(R u101 (R u85 Z2736 85) 101),Z3854⟩,⟨(R u20 Z946 20),(R u37 Z1915 37),(R u121 Z3036 121),Z3973⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4100,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u121 Z1274 121),Z2252,Z3458⟩,⟨Z502,Z1547,Z2432,Z3712⟩,⟨(R u12 Z778 12),Z1755,Z2804,Z3883⟩,⟨(R (R (R u20 Z1015 20) u28 28) u52 52),(R u101 Z1995 101),(R u121 Z3138 121),Z4006⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4117,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u92 Z1370 92),(R u110 Z2359 110),Z3545⟩,⟨Z531,Z1580,(R (R Z2562 u52 52) u58 58),Z3758⟩,⟨Z807,Z1814,(R u57 Z2924 57),Z3910⟩,⟨(R u85 Z1104 85),Z2048,(R u64 Z3221 64),Z4047⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4136,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1475 85),Z2382,Z3601⟩,⟨(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),Z1600,Z2646,Z3792⟩,⟨(R u20 Z896 20),(R u37 (R Z1888 u5 5) 37),(R u121 Z2944 121),Z3953⟩,⟨(R u21 Z1142 21),(R u57 Z2083 57),(R u64 Z3276 64),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4085,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u120 Z1223 120),(R (R Z2194 u44 44) u59 59),Z3375⟩,⟨⟨Z402,Z4161,Z402,Z402⟩,Z1533,Z2415,Z3663⟩,⟨Z747,(R u101 (R u65 Z1703 65) 101),Z2753,Z3862⟩,⟨Z980,(R u110 (R u101 Z1940 101) 110),(R u121 Z3040 121),Z3978⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4104 u36 36),(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1309 u10 10) u28 28),Z2261,Z3508⟩,⟨(R Z511 u76 76),Z1553,(R u110 Z2462 110),Z3718⟩,⟨(R u12 Z783 12),Z1765,(R Z2830 u56 56),Z3891⟩,⟨(R u21 Z1052 21),(R u101 Z1999 101),Z3155,Z4034⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4123,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u92 Z1421 92),(R u110 Z2366 110),Z3551⟩,⟨Z551,Z1585,(R (R Z2567 u52 52) u58 58),Z3764⟩,⟨Z817,(R u116 Z1854 116),(R u57 Z2928 57),Z3916⟩,⟨(R u85 Z1109 85),Z2052,(R Z3258 u128 128),Z4051⟩⟩,⟨⟨⟨Z288,Z4141,Z288,Z288⟩,Z1500,Z2388,Z3608⟩,⟨Z621,(R Z1627 u28 28),(R u120 (R u116 Z2678 116) 120),Z3816⟩,⟨Z901,(R u101 Z1892 101),(R u121 Z2976 121),Z3959⟩,⟨(R u85 Z1156 85),(R u121 Z2102 121),(R u64 (R Z3286 u56 56) 64),Z4068⟩⟩⟩,⟨⟨⟨⟨Z35,Z4089,Z35,Z35⟩,(R u57 Z1242 57),Z2217,Z3432⟩,⟨(R u1 Z417 1),Z1539,Z2420,Z3689⟩,⟨Z761,Z1731,(R Z2777 u56 56),Z3868⟩,⟨(R (R Z986 u81 81) u84 84),(R u37 Z1961 37),(R u116 (R u92 Z3087 92) 116),Z3985⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4108 u36 36),(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R (R Z1314 u10 10) u28 28) u58 58),(R u37 Z2291 37),Z3515⟩,⟨(R u12 Z516 12),Z1559,(R u110 Z2476 110),Z3735⟩,⟨(R u12 Z790 12),(R Z1787 u36 36),(R u120 Z2842 120),Z3901⟩,⟨(R u85 Z1066 85),Z2026,(R u110 Z3194 110),(R Z4038 u36 36)⟩⟩,⟨⟨⟨Z141,Z4127,Z141,Z141⟩,(R u92 (R (R Z1441 u76 76) u84 84) 92),(R u110 Z2370 110),Z3568⟩,⟨Z557,Z1589,Z2594,Z3778⟩,⟨(R Z824 u76 76),(R u37 Z1874 37),(R u121 Z2933 121),Z3945⟩,⟨Z1128,(R u120 Z2056 120),(R Z3262 u128 128),Z4055⟩⟩,⟨⟨⟨Z318,Z4146,Z318,Z318⟩,Z1513,Z2392,Z3618⟩,⟨Z647,(R u92 Z1643 92),(R u120 (R u116 Z2685 116) 120),Z3821⟩,⟨(R (R Z931 u81 81) u84 84),(R u101 Z1898 101),(R u121 Z2980 121),Z3965⟩,⟨(R u85 Z1170 85),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3319,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4093,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u57 Z1254 57),Z2221,Z3439⟩,⟨(R u65 Z443 65),Z1543,Z2426,Z3696⟩,⟨Z773,Z1749,(R u120 Z2794 120),Z3878⟩,⟨(R u20 Z1001 20),(R u101 Z1985 101),(R u57 Z3112 57),Z3997⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4113 u36 36),(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1364 u28 28) u59 59),(R u110 (R u101 Z2310 101) 110),Z3522⟩,⟨(R u12 Z520 12),Z1570,(R u121 Z2516 121),Z3753⟩,⟨(R u12 Z795 12),Z1799,Z2858,(R Z3906 u36 36)⟩,⟨(R u21 Z1080 21),Z2044,(R Z3206 u128 128),Z4042⟩⟩,⟨⟨⟨Z174,Z4132,Z174,Z174⟩,Z1447,(R u110 Z2374 110),Z3574⟩,⟨(R u12 Z570 12),Z1596,(R (R Z2618 u52 52) u59 59),Z3786⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1879 37),(R u121 Z2938 121),(R Z3949 u36 36)⟩,⟨(R u21 Z1132 21),(R u57 Z2070 57),(R u64 Z3268 64),Z4059⟩⟩,⟨⟨⟨Z334,Z4151,Z334,Z334⟩,Z1518,Z2400,Z3635⟩,⟨(R Z669 u69 69),(R Z1656 u128 128),(R u37 (R u21 Z2710 21) 37),Z3833⟩,⟨(R u20 Z941 20),(R u37 Z1906 37),(R u121 Z3026 121),(R Z3969 u36 36)⟩,⟨(R u20 Z1187 20),(R (R (R (R Z2143 u10 10) u44 44) u46 46) u58 58),Z3325,Z4077⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4082,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u120 Z1217 120),Z2188,Z3339⟩,⟨⟨(R Z352 u69 69),Z4158,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1529,Z2412,Z3645⟩,⟨Z718,(R u37 (R u1 Z1678 1) 37),(R u101 (R u85 Z2742 85) 101),Z3858⟩,⟨Z954,(R u110 (R u101 Z1933 101) 110),(R u121 Z3037 121),Z3974⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4101,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u121 Z1277 121),Z2254,Z3465⟩,⟨Z505,Z1549,Z2435,Z3713⟩,⟨Z780,Z1758,Z2806,Z3886⟩,⟨(R u21 Z1045 21),(R u101 Z1996 101),(R u121 Z3143 121),Z4011⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4119,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u92 Z1373 92),(R u110 Z2361 110),Z3546⟩,⟨Z532,Z1582,(R (R Z2563 u52 52) u58 58),Z3759⟩,⟨Z811,Z1815,(R u57 Z2925 57),Z3911⟩,⟨(R u85 Z1106 85),(R u120 Z2049 120),Z3227,Z4048⟩⟩,⟨⟨⟨Z284,Z4138,Z284,Z284⟩,(R u85 Z1484 85),Z2385,Z3602⟩,⟨(R (R (R u12 Z590 12) u28 28) u44 44),Z1606,(R u120 (R u116 Z2674 116) 120),Z3810⟩,⟨(R u20 Z897 20),(R u101 Z1889 101),(R u121 Z2945 121),Z3954⟩,⟨(R u21 Z1143 21),(R u121 Z2093 121),(R u64 Z3277 64),Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4086,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u120 Z1224 120),(R (R Z2195 u44 44) u59 59),Z3384⟩,⟨⟨Z403,Z4165,Z403,Z403⟩,Z1536,Z2416,Z3665⟩,⟨Z749,(R u101 (R u65 Z1704 65) 101),Z2770,Z3863⟩,⟨Z982,(R u101 Z1941 101),(R u121 Z3041 121),Z3979⟩⟩,⟨⟨⟨Z87,(R Z4105 u36 36),Z87,Z87⟩,(R (R Z1310 u28 28) u58 58),Z2266,Z3509⟩,⟨Z512,Z1554,(R u110 Z2465 110),Z3721⟩,⟨(R u12 Z784 12),Z1782,(R u120 Z2837 120),Z3892⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z2000 101),Z3158,Z4035⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4124,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u92 Z1424 92),(R u110 Z2367 110),Z3563⟩,⟨Z554,Z1586,(R u116 Z2579 116),Z3774⟩,⟨Z818,(R u116 Z1864 116),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3917⟩,⟨(R u85 Z1110 85),(R u120 Z2053 120),(R Z3259 u128 128),Z4052⟩⟩,⟨⟨⟨Z289,Z4142,Z289,Z289⟩,Z1504,Z2389,Z3610⟩,⟨Z622,(R u92 Z1633 92),(R u120 (R u116 Z2679 116) 120),Z3817⟩,⟨Z903,(R u101 Z1894 101),(R u121 Z2977 121),Z3960⟩,⟨(R u85 Z1157 85),(R u121 Z2106 121),(R u64 (R Z3288 u56 56) 64),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4090,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u57 Z1245 57),Z2218,Z3433⟩,⟨(R u1 Z420 1),Z1540,Z2421,Z3690⟩,⟨Z770,Z1732,(R u120 Z2790 120),Z3874⟩,⟨(R u20 Z990 20),(R u37 Z1969 37),Z3105,Z3987⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4109 u36 36),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1339,(R Z2299 u46 46),Z3517⟩,⟨(R u12 Z517 12),Z1560,(R Z2486 u128 128),Z3739⟩,⟨Z792,(R Z1788 u36 36),Z2849,Z3902⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R (R Z2034 u36 36) u56 56),(R u110 Z3201 110),Z4039⟩⟩,⟨⟨⟨(R u20 (R u12 Z149 12) 20),Z4128,(R u20 (R u12 Z149 12) 20),(R u20 (R u12 Z149 12) 20)⟩,(R u92 (R (R Z1444 u76 76) u84 84) 92),(R u110 Z2371 110),Z3569⟩,⟨Z558,Z1591,(R (R Z2615 u52 52) u59 59),Z3780⟩,⟨(R Z825 u76 76),(R u37 Z1875 37),(R u121 Z2934 121),Z3946⟩,⟨Z1129,(R u120 Z2057 120),Z3263,Z4056⟩⟩,⟨⟨⟨(R Z323 u5 5),Z4147,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1514,Z2394,Z3620⟩,⟨Z648,(R u92 Z1644 92),(R u116 Z2687 116),Z3823⟩,⟨(R (R Z932 u81 81) u84 84),(R u101 Z1901 101),(R u121 Z2981 121),Z3966⟩,⟨(R u85 Z1171 85),(R (R (R (R Z2140 u10 10) u44 44) u46 46) u58 58),Z3321,Z4073⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4097,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u121 Z1265 121),Z2222,Z3452⟩,⟨Z455,Z1544,Z2427,Z3707⟩,⟨Z774,Z1751,(R u120 Z2795 120),Z3879⟩,⟨(R (R (R u20 Z1011 20) u28 28) u52 52),(R u101 Z1986 101),(R u57 Z3124 57),Z3999⟩⟩,⟨⟨⟨Z113,Z4114,Z113,Z113⟩,(R (R Z1365 u28 28) u59 59),(R u110 (R u101 Z2311 101) 110),Z3524⟩,⟨(R u12 Z521 12),Z1571,(R Z2537 u81 81),Z3754⟩,⟨(R u12 Z796 12),Z1800,(R u120 (R u116 Z2886 116) 120),Z3907⟩,⟨(R u21 Z1081 21),(R u120 Z2045 120),Z3211,Z4043⟩⟩,⟨⟨⟨Z180,Z4133,Z180,Z180⟩,(R u21 Z1449 21),(R u110 Z2375 110),Z3577⟩,⟨(R (R u12 (R Z586 u10 10) 12) u28 28),Z1597,(R (R Z2619 u52 52) u59 59),Z3787⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1880 37),(R u121 Z2939 121),Z3950⟩,⟨(R u21 Z1133 21),(R u57 Z2074 57),(R u64 Z3270 64),Z4060⟩⟩,⟨⟨⟨Z335,Z4152,Z335,Z335⟩,Z1519,Z2401,Z3639⟩,⟨(R Z670 u69 69),Z1659,(R u37 (R u21 Z2716 21) 37),Z3835⟩,⟨(R u20 Z943 20),(R u37 Z1908 37),(R u121 Z3027 121),Z3970⟩,⟨(R u20 Z1193 20),(R u110 Z2156 110),Z3327,Z4078⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
