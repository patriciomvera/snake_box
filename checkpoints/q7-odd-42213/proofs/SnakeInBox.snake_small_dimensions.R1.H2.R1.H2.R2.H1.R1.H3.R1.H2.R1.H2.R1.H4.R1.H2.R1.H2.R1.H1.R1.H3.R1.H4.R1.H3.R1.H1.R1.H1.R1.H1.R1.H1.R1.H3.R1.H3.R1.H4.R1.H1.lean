import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s2708329 : Store4 := (node (node (node (node (node (lf 57349) (lf 125906229469349) (lf 5436448837) (lf 1007667)) (node (lf 9887797121270329483268) (lf 12685025453) (lf 50583239802948) (lf 3277079)) (node (lf 99516339626117) (lf 846777897163456660) (lf 53332690001999) (lf 3342685)) (node (lf 981886983818403986) (lf 17114325179) (lf 130857454854342) (lf 100066832859176))) (node (node (lf 10000343173) (lf 10847144907794660253702) (lf 7449747535) (lf 1153058409375531192)) (node (lf 1187857) (lf 4058562945784431820814) (lf 118761685827734) (lf 3326245)) (node (lf 10256777027746147745798) (lf 101167352037526) (lf 140202699612375) (lf 3244399)) (node (lf 14966841505) (lf 5704884293) (lf 1117024664621449384) (lf 125356540198966))) (node (node (lf 10134560903) (lf 26940786663433) (lf 14966972559) (lf 140754603065566)) (node (lf 10134659219) (lf 7583703087) (lf 8255152219) (lf 3195187)) (node (lf 14429642887) (lf 8254890043) (lf 53332488618016) (lf 123154966773776)) (node (lf 53328528777233) (lf 125358554259588) (lf 69826572574767) (lf 139652339056726))) (node (node (lf 2751537157) (lf 385069) (lf 132506252353743) (lf 3219847)) (node (lf 46731190509573) (lf 1080961229026328720) (lf 53332555702301) (lf 3293511)) (node (lf 119309428007061) (lf 33538661785629) (lf 59930162274341) (lf 131951596797976)) (node (lf 123705863905425) (lf 5436399685) (lf 1144046262788145326) (lf 2080894)))) (node (node (node (lf 1106053) (lf 1026915284316102788) (lf 7315497029) (lf 67076786634802)) (node (lf 112710479126669) (lf 15906349229) (lf 121510599237829) (lf 3195163)) (node (lf 7822230218758660702340) (lf 30239992635415) (lf 69825364418639) (lf 3293535)) (node (lf 51129505521685) (lf 17114325167) (lf 1071984270166769830) (lf 1376296))) (node (node (lf 13221601413) (lf 127005338443943) (lf 7449862223) (lf 1702429936633724986)) (node (lf 6493974569610265067656) (lf 16040468655) (lf 136904298930391) (lf 3260711)) (node (lf 100615582834835) (lf 136901614297269) (lf 14967038159) (lf 3342703)) (node (lf 14966546575) (lf 5704818693) (lf 1639371844329504812) (lf 139650191573046))) (node (node (lf 13355835527) (lf 26391030841352) (lf 7583965263) (lf 1153061708313116862)) (node (lf 29138736029715) (lf 7583703085) (lf 6376087579) (lf 3277117)) (node (lf 18143619768341) (lf 4501284810151336230938) (lf 141302345441441) (lf 136349106503696)) (node (lf 6509830169) (lf 5302181895) (lf 13503584177088541540430) (lf 136354475212896))) (node (node (lf 79790579942186610048679940) (lf 1433773) (lf 123709085556881) (lf 3293443)) (node (lf 83418980732527781374738436) (lf 3959873587) (lf 123709890978005) (lf 3244363)) (node (lf 7969822186296669536392) (lf 103916332548268) (lf 59380406452260) (lf 92369446043676)) (node (lf 29139809902597) (lf 5369282628) (lf 62129789829168) (lf 29139809902597)))) (node (node (node (lf 1089541) (lf 25841275035655) (lf 15906513101) (lf 1876181)) (node (lf 918828892453707908) (lf 3288719399) (lf 51682885648454) (lf 3326235)) (node (lf 30238247673875) (lf 30239925518358) (lf 123710025195735) (lf 3228003)) (node (lf 103914386186381) (lf 4228259873) (lf 128108608659625) (lf 125356405981236))) (node (node (lf 1105927) (lf 127005875364007) (lf 14027448519) (lf 69827243532351)) (node (lf 7674638256168252833928) (lf 12819226767) (lf 136903762026649) (lf 3195179)) (node (lf 14429659287) (lf 101716973658265) (lf 1843297) (lf 3277179)) (node (lf 999903581619568790) (lf 55531042021381) (lf 132507057627309) (lf 126458065109076))) (node (node (lf 7305658333200028598407) (lf 101716168319113) (lf 7583965261) (lf 141304358904033)) (node (lf 46732801122323) (lf 91882494582086001678942224) (lf 14967070875) (lf 3350935)) (node (lf 13745371906056) (lf 104466222637210) (lf 9445746397716005126304) (lf 92369177608216)) (node (lf 10805813393) (lf 56630687948871) (lf 140203907735783) (lf 131956697071716))) (node (node (lf 84122371432581) (lf 4094042157) (lf 5839167571) (lf 3211529)) (node (lf 117108257235091) (lf 33538661834789) (lf 123709890928797) (lf 3178833)) (node (lf 1270064574820999186) (lf 4228309039) (lf 56631493189671) (lf 123155772080156)) (node (lf 55528894275589) (lf 647245) (lf 132507057660081) (lf 55528894275589)))) (node (node (node (lf 2483200005) (lf 56627600613383) (lf 8707854109071898083468) (lf 17249018089)) (node (lf 11745222791) (lf 3154436111) (lf 122610110881991) (lf 3178789)) (node (lf 47832447000599) (lf 101717107859607) (lf 15101321431) (lf 3244397)) (node (lf 8117414157133615939724) (lf 4161241120) (lf 132506789388457) (lf 139650057355316))) (node (node (lf 2617434119) (lf 1035927981531652230) (lf 14966972615) (lf 69827176415294)) (node (lf 1812127763) (lf 1450033) (lf 1117015867454570648) (lf 3326251)) (node (lf 12282159251) (lf 1116994424628641944) (lf 53332555735073) (lf 85771570872336)) (node (lf 1318945) (lf 125908377182341) (lf 69826572574823) (lf 123159664394326))) (node (node (lf 2751537159) (lf 8560081976655523119240) (lf 6510223377) (lf 141303889133792)) (node (lf 29138736029701) (lf 97318390276241) (lf 53332555816989) (lf 3342661)) (node (lf 119307817394327) (lf 33539064504349) (lf 194620404039779) (lf 117657945423896)) (node (lf 15100813457) (lf 118211393151111) (lf 140203773452495) (lf 139653412798566))) (node (node (lf 756683911430455428) (lf 3020201997) (lf 5839151123) (lf 3227925)) (node (lf 99516339658901) (lf 29140413874196) (lf 995415378645057692) (lf 3178845)) (node (lf 12550643867) (lf 69823216672815) (lf 56631426072614) (lf 136349911810076)) (node (lf 99517413531813) (lf 1695949) (lf 9445818464106941382832) (lf 99517413531813))))) (node (node (node (node (lf 155653) (lf 125905424130181) (lf 6241787981) (lf 811091)) (node (lf 86321394720901) (lf 12684992677) (lf 50583239802900) (lf 3293463)) (node (lf 117108525670533) (lf 1499191) (lf 69825498701911) (lf 3211615)) (node (lf 1286173) (lf 12819292335) (lf 130857454854310) (lf 123156577386536))) (node (node (lf 11074084997) (lf 10847144912192706764806) (lf 6375989319) (lf 8523833435)) (node (lf 44533509398537) (lf 11879702695) (lf 122060220711062) (lf 3162407)) (node (lf 10256777044238889312262) (lf 104465886920854) (lf 14967070935) (lf 3260783)) (node (lf 10403111055) (lf 6778626117) (lf 1941613) (lf 126456051843126))) (node (node (lf 11208302727) (lf 26940786647049) (lf 16040714383) (lf 140754603065534)) (node (lf 84672462880915) (lf 3288703017) (lf 6241869851) (lf 3309875)) (node (lf 14429905047) (lf 4228341811) (lf 123710025179345) (lf 125353990062096)) (node (lf 6509830173) (lf 1630279) (lf 69826438291535) (lf 125359358771296))) (node (node (lf 1677860873) (lf 483373) (lf 123709085573265) (lf 3227907)) (node (lf 46732801187861) (lf 3691421747) (lf 51132995575837) (lf 3342663)) (node (lf 6789122479188201341064) (lf 11658617006051033448476) (lf 59380406698052) (lf 136349643374616)) (node (lf 1351717) (lf 4765294601) (lf 1144045712428351662) (lf 1351717)))) (node (node (node (lf 1204357) (lf 1026919682631049348) (lf 7315628109) (lf 2040037)) (node (lf 95118293049477) (lf 15906218125) (lf 990910679573102740) (lf 3244315)) (node (lf 7822230220957683957892) (lf 34638307581975) (lf 12913153249393756520526) (lf 3318163)) (node (lf 51131384569877) (lf 1144019321196298414) (lf 130857387475110) (lf 139649252048936))) (node (node (lf 11074183301) (lf 100616656707719) (lf 6375989263) (lf 2089087)) (node (lf 7674566190327676371080) (lf 12819226791) (lf 123709622509721) (lf 3309863)) (node (lf 118207768879251) (lf 101717107875993) (lf 17114587351) (lf 3252619)) (node (lf 14966841499) (lf 6778560517) (lf 1639370194458083372) (lf 117661971955796))) (node (node (lf 11208417415) (lf 26391030824968) (lf 62128917192783) (lf 140203706269886)) (node (lf 46730922074131) (lf 3288670225) (lf 4501428942933745877018) (lf 3326269)) (node (lf 13745439023113) (lf 12819341499) (lf 9445746397716005191888) (lf 1179664)) (node (lf 6509830161) (lf 6912925767) (lf 13503521126143398363182) (lf 1835104))) (node (node (lf 84122371432583) (lf 12483674284) (lf 132505178579089) (lf 3318163)) (node (lf 83418980840616371454885892) (lf 3691405331) (lf 123709890977949) (lf 3260747)) (node (lf 7969822190145161576584) (lf 1564735) (lf 1062977070777794724) (lf 100066027552796)) (node (lf 55528894308389) (lf 4698177544) (lf 62129789599792) (lf 55528894308389)))) (node (node (node (lf 1409359877) (lf 56628003282983) (lf 14027432077) (lf 1876149)) (node (lf 9731956871) (lf 4228259887) (lf 51682885648406) (lf 3178785)) (node (lf 47830433718291) (lf 34088551759894) (lf 15101321435) (lf 3309923)) (node (lf 6936696433977169445004) (lf 4094042145) (lf 136905372803303) (lf 126455917625396))) (node (node (lf 1543577607) (lf 127005875298439) (lf 14966989007) (lf 69826438225983)) (node (lf 1204243) (lf 16040583343) (lf 136904298930329) (lf 3244331)) (node (lf 100615582834823) (lf 136901614182553) (lf 53332690051153) (lf 3309947)) (node (lf 999903581619568782) (lf 11953940565911115702276) (lf 131957302001836) (lf 131955623329876))) (node (node (lf 1122313) (lf 128105521160329) (lf 62128917192781) (lf 141303956250849)) (node (lf 15944596496389) (lf 97318524493969) (lf 122060556427418) (lf 3178821)) (node (lf 17593863946248) (lf 1548349) (lf 9445746397715736690848) (lf 98966247473176)) (node (lf 15100813469) (lf 56630687883271) (lf 132507192058063) (lf 1867876))) (node (node (lf 92918464454789) (lf 3288702989) (lf 6107603027) (lf 3244301)) (node (lf 99516339626131) (lf 33538661720085) (lf 123709890863261) (lf 3211601)) (node (lf 1270064576834273307) (lf 8523341879) (lf 61029808136231) (lf 125354795368476)) (node (lf 10773132750418941878276) (lf 745549) (lf 9445818464107210014896) (lf 10773132750418941878276)))) (node (node (node (lf 4630683653) (lf 56628540203047) (lf 1695823) (lf 17249018073)) (node (lf 13892706439) (lf 7449468967) (lf 122060287959238) (lf 3195173)) (node (lf 47832446984211) (lf 855785096552431766) (lf 140202833862863) (lf 3309933)) (node (lf 8117414157133615890572) (lf 4161142816) (lf 136904835899561) (lf 116560447045686))) (node (node (lf 4764917767) (lf 1384489) (lf 16040714439) (lf 69826371108926)) (node (lf 3422740499) (lf 3288719401) (lf 1117015867454554264) (lf 3178801)) (node (lf 14429642899) (lf 1116994424494424216) (lf 53332622934096) (lf 100065222246416)) (node (lf 2214830105) (lf 125358554316997) (lf 62129856897103) (lf 125358687682646))) (node (node (lf 13745036271621) (lf 8560118005452542083208) (lf 7583965201) (lf 3162371)) (node (lf 46730922074117) (lf 132503030833321) (lf 51133398294557) (lf 3162439)) (node (lf 119309428007063) (lf 4094074925) (lf 1876069) (lf 123155503644696)) (node (lf 88521223381137) (lf 127008023044231) (lf 140203773452463) (lf 1966192))) (node (node (lf 756688309476966532) (lf 7315234853) (lf 1744981) (lf 3277077)) (node (lf 117108525703317) (lf 32988905898004) (lf 1826911) (lf 3244381)) (node (lf 14698127515) (lf 11732696719070832541742) (lf 60480052314150) (lf 1277980)) (node (lf 95119098552453) (lf 1794255) (lf 9445818463007429755056) (lf 95119098552453))))) (node (node (node (node (lf 155655) (lf 99517413499013) (lf 7315529805) (lf 811059)) (node (lf 95117487743109) (lf 11611185293) (lf 46734747664404) (lf 3326231)) (node (lf 117110136348821) (lf 34638307680295) (lf 69825498701903) (lf 3244383)) (node (lf 51131384569883) (lf 140200551833775) (lf 1071984270166769830) (lf 125355600674856))) (node (node (lf 13221568645) (lf 10847144912193109417990) (lf 7449731143) (lf 8523833403)) (node (lf 2951695242168969052168) (lf 12819243183) (lf 123709622509781) (lf 3211559)) (node (lf 10256777044238822162438) (lf 101717107974313) (lf 17114587355) (lf 3285391)) (node (lf 14966546583) (lf 5167947781) (lf 62129722662989) (lf 131953610063926))) (node (node (lf 13355786375) (lf 26391030841380) (lf 1712209) (lf 140754602934462)) (node (lf 1220629) (lf 62125695672361) (lf 6376087635) (lf 3178813)) (node (lf 118209782145159) (lf 4228341787) (lf 141302345474265) (lf 126453501706256)) (node (lf 2214797329) (lf 5839118407) (lf 69826438291503) (lf 126458870415456))) (node (node (lf 2751602697) (lf 483375) (lf 132505178595473) (lf 3252619)) (node (lf 46732801122309) (lf 3959857203) (lf 12839366271999406604316) (lf 3162443)) (node (lf 7969714099905612644488) (lf 103916399665309) (lf 59380406698020) (lf 1245208)) (node (lf 29140078370853) (lf 5436399625) (lf 1974385) (lf 29140078370853)))) (node (node (node (lf 1204359) (lf 1368103) (lf 14027432133) (lf 2040021)) (node (lf 112710479093893) (lf 8707709976289488437388) (lf 1761367) (lf 3277083)) (node (lf 7822230220957885309060) (lf 34088551858214) (lf 12913288357932669026382) (lf 3342687)) (node (lf 2213753419977885646860) (lf 4228358193) (lf 132506789404901) (lf 100067638165556))) (node (node (lf 13221666949) (lf 127005875314855) (lf 7449731087) (lf 69827243663455)) (node (lf 7674638256168252850316) (lf 11745419407) (lf 136903762043033) (lf 3326247)) (node (lf 10268893319) (lf 136901614297257) (lf 17114587343) (lf 3187075)) (node (lf 855771900466610318) (lf 55531042086981) (lf 132507057823949) (lf 123159530176596))) (node (node (lf 13355901063) (lf 101716705222823) (lf 53331750412305) (lf 141304358969585)) (node (lf 29139004465171) (lf 7583703081) (lf 14967087323) (lf 3211583)) (node (lf 18143619751945) (lf 12685107355) (lf 8302034753247350751392) (lf 139647641436176)) (node (lf 10625756950164750401552) (lf 5839052807) (lf 13503584177088541343790) (lf 139653010145376))) (node (node (lf 92918464454791) (lf 1417261) (lf 132506252353681) (lf 3326211)) (node (lf 86321931657363) (lf 11289668611578937106450) (lf 121510733455517) (lf 3293515)) (node (lf 7969822190145161560200) (lf 4228341815) (lf 1892455) (lf 116558702215196)) (node (lf 55528088969221) (lf 5369282568) (lf 62129655382064) (lf 55528088969221)))) (node (node (node (lf 2483101701) (lf 30239321546759) (lf 14832738501) (lf 1745077)) (node (lf 11745239183) (lf 7449485359) (lf 47834259308566) (lf 3244321)) (node (lf 30238247673863) (lf 105015777091751) (lf 123710025162959) (lf 3342691)) (node (lf 8117288054694580748428) (lf 34088887386144) (lf 132506789404841) (lf 131953475846196))) (node (node (lf 2617319431) (lf 819750800968704134) (lf 16040730831) (lf 69827176546398)) (node (lf 1543675923) (lf 16040452239) (lf 1117015867454570708) (lf 3260715)) (node (lf 118207768879239) (lf 1116994424628740264) (lf 53332690051105) (lf 3342715)) (node (lf 999903581619536014) (lf 117111747289221) (lf 130307430383788) (lf 1736788))) (node (node (lf 22541666164743) (lf 6789194545579406164104) (lf 53331750395921) (lf 141304291852528)) (node (lf 29139004497941) (lf 132503030849705) (lf 1810525) (lf 3227973)) (node (lf 17593863929864) (lf 4094124085) (lf 9445746396616225063072) (lf 100065759117336)) (node (lf 10805780625) (lf 12027736550504854511622) (lf 132507192058031) (lf 131956831289446))) (node (node (lf 92919001325701) (lf 7315267629) (lf 5704933395) (lf 3178773)) (node (lf 117108525670547) (lf 32988906012708) (lf 121510330736797) (lf 3293521)) (node (lf 1270064576834265106) (lf 8523341871) (lf 60480052543558) (lf 126454307012636)) (node (lf 10773348923201055662084) (lf 745551) (lf 8892402629997261095088) (lf 10773348923201055662084)))) (node (node (node (lf 4630814725) (lf 56628540137479) (lf 5436465223) (lf 17249018041)) (node (lf 13892968591) (lf 4228243471) (lf 999917878962077846) (lf 3227941)) (node (lf 47832446984199) (lf 104465954168998) (lf 15101321423) (lf 3342701)) (node (lf 14966595739) (lf 4026925088) (lf 136905372803241) (lf 117659958689846))) (node (node (lf 4765048839) (lf 26940786663461) (lf 13893165199) (lf 141304358887647)) (node (lf 5570224147) (lf 62125695688745) (lf 6376104027) (lf 3211569)) (node (lf 118209782145171) (lf 4228358203) (lf 53332622934048) (lf 116557896908816)) (node (lf 53328528777241) (lf 116561924366468) (lf 62129856897071) (lf 126458199326806))) (node (node (lf 22541666164741) (lf 8560118009301034123400) (lf 62128917192721) (lf 3187075)) (node (lf 46732801155093) (lf 132503030833297) (lf 53332555767885) (lf 3211591)) (node (lf 119307817394325) (lf 4094074909) (lf 59930162520133) (lf 125354526933016)) (node (lf 123705863938201) (lf 117661570228358) (lf 140203773255855) (lf 139654083887216))) (node (node (lf 756688309946753158) (lf 7315365933) (lf 51132995625029) (lf 3326229)) (node (lf 99516071190661) (lf 103916265447589) (lf 53332690034775) (lf 3277149)) (node (lf 12550627475) (lf 12819325111) (lf 128108608413863) (lf 139648446742556)) (node (lf 125905692598437) (lf 14631420108) (lf 1007715) (lf 125905692598437))))) (node (node (node (node (lf 141838207991812) (lf 125905692565637) (lf 6241755205) (lf 679987)) (node (lf 95118293082253) (lf 12684992653) (lf 50583239688212) (lf 3162395)) (node (lf 7822230220957885309074) (lf 34638307680279) (lf 69825364451415) (lf 3277151)) (node (lf 33537319477269) (lf 17114325175) (lf 127558852591782) (lf 131952670539816))) (node (node (lf 11074117765) (lf 100617059377319) (lf 5302181903) (lf 8255135803)) (node (lf 114908697059465) (lf 11879702671) (lf 119311441764505) (lf 3227943)) (node (lf 10268893331) (lf 101717107974297) (lf 140202699579599) (lf 3309935)) (node (lf 12819062927) (lf 6778691653) (lf 62129722662957) (lf 1490998))) (node (node (lf 11208351879) (lf 22542538801160) (lf 6510223439) (lf 1153061708313116862)) (node (lf 15944596496403) (lf 3288702993) (lf 8255168603) (lf 3244349)) (node (lf 1253401) (lf 8254906427) (lf 141302345441489) (lf 131951059927056)) (node (lf 53328528744465) (lf 6912860231) (lf 69826438094895) (lf 131956428636256))) (node (node (lf 2751668233) (lf 163831125229612) (lf 132506252353741) (lf 3260675)) (node (lf 83417800140907063963435012) (lf 3557187603) (lf 12839352759550854397980) (lf 3195211)) (node (lf 7969822190145161576596) (lf 103915996946589) (lf 55531914428452) (lf 139648178307096)) (node (lf 55528357437477) (lf 5436383241) (lf 62129789829200) (lf 55528357437477)))) (node (node (node (lf 9798992004) (lf 30239724216359) (lf 14832771277) (lf 2039989)) (node (lf 112711552966797) (lf 1433647) (lf 52232641372183) (lf 3293467)) (node (lf 1237015) (lf 34088551858198) (lf 12913288357382577635406) (lf 3162467)) (node (lf 3394471143134332141580) (lf 4228358177) (lf 136904835916005) (lf 123157382692916))) (node (node (lf 7231862348606289805445) (lf 127004935774343) (lf 4058707078566841466894) (lf 69827243663423)) (node (lf 7674638256168252850312) (lf 16040452263) (lf 123709622493337) (lf 3162411)) (node (lf 12282175639) (lf 136901614297241) (lf 9371954918371161194702) (lf 3219847)) (node (lf 999887088542466190) (lf 46734412128261) (lf 132507057823917) (lf 125358553464916))) (node (node (lf 13356032135) (lf 101716168335497) (lf 6510223437) (lf 141304358969569)) (node (lf 46731190509587) (lf 7583703057) (lf 14832853147) (lf 3277119)) (node (lf 17593863946260) (lf 12819325083) (lf 9445746397716005191840) (lf 85772107743256)) (node (lf 10805813401) (lf 6912794631) (lf 13503584176538181550126) (lf 126459138850916))) (node (node (lf 92919001325703) (lf 3288703013) (lf 1080987069898670284) (lf 3350935)) (node (lf 99516071190675) (lf 1482805) (lf 123709890928845) (lf 3342667)) (node (lf 1270046982634954770) (lf 8523341883) (lf 61029808365607) (lf 117658213859356)) (node (lf 55528894341157) (lf 5369266184) (lf 141303419363505) (lf 55528894341157)))) (node (node (node (lf 4630585349) (lf 56628540153895) (lf 13758931085) (lf 2039929)) (node (lf 13892722831) (lf 4228243495) (lf 51682885550102) (lf 3326241)) (node (lf 47830433718279) (lf 105015777091735) (lf 140202833862871) (lf 3178861)) (node (lf 8117414157133615939732) (lf 4161241136) (lf 136904835915945) (lf 1474612))) (node (node (lf 4764803079) (lf 1035923583082487942) (lf 14027448463) (lf 69827176546366)) (node (lf 3422724115) (lf 8781505959783715618958) (lf 1117012018962530456) (lf 3309867)) (node (lf 118209782161559) (lf 1116994424628740248) (lf 53332689952801) (lf 83572547584016)) (node (lf 999903581216882830) (lf 125907840311429) (lf 1957999) (lf 139652204838996))) (node (node (lf 1677795335) (lf 8560118009301034123428) (lf 7584096337) (lf 141304291852512)) (node (lf 46731190542357) (lf 132503030849681) (lf 53332555817045) (lf 3293509)) (node (lf 84122774184073) (lf 4094124061) (lf 6913040483) (lf 116558433779736)) (node (lf 15100813465) (lf 127008023109831) (lf 140203907735759) (lf 1884262))) (node (node (lf 92919001391241) (lf 4094009381) (lf 6107619411) (lf 3195157)) (node (lf 86321931657349) (lf 32988906012692) (lf 1008927827197329612) (lf 3342673)) (node (lf 10537361555) (lf 69823216705591) (lf 60480052543526) (lf 131951865233436)) (node (lf 10773348927599370608644) (lf 181425459019852) (lf 9445818464107209818288) (lf 10773348927599370608644)))) (node (node (node (lf 9463472261) (lf 10846928735012546469894) (lf 6376005711) (lf 16712016089)) (node (lf 927837190414786694) (lf 7449600047) (lf 122060287959190) (lf 3309861)) (node (lf 10256632912558071889926) (lf 104465954168982) (lf 17114603743) (lf 3211631)) (node (lf 14966595735) (lf 1613893) (lf 1117020816129425576) (lf 123157516910646))) (node (node (lf 9597689991) (lf 22542605918217) (lf 16040845519) (lf 140203773386943)) (node (lf 3025491222364862709779) (lf 3288719377) (lf 6241869907) (lf 3309873)) (node (lf 12282159239) (lf 4094124083) (lf 53332622835744) (lf 117657408552976)) (node (lf 2214830097) (lf 125358017388676) (lf 69826572574799) (lf 1753174))) (node (node (lf 1677795333) (lf 8560118009301034107016) (lf 101553901350691461298487312) (lf 3195139)) (node (lf 29139004465157) (lf 132503030800529) (lf 53332555767837) (lf 3227975)) (node (lf 119307280490633) (lf 4094009373) (lf 55531981545509) (lf 126454038577176)) (node (lf 123705863938193) (lf 126457663250566) (lf 1080995317645164718) (lf 2031736))) (node (node (lf 756688309946753156) (lf 11879686309) (lf 51132995510293) (lf 3211543)) (node (lf 117108257235077) (lf 12685090997) (lf 69825498701915) (lf 3293533)) (node (lf 14698373275) (lf 140200551866551) (lf 131407143297191) (lf 98967321215016)) (node (lf 99517145063557) (lf 1679437) (lf 1007699) (lf 99517145063557))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12423f1c3cb0921 0xc023f2c3d10a02 0x1f9e080820506ce 0x1fa608081ff0601) (w 0x18e23f5c4710925 0x37417b47ed8bfe 0x126a3f8c2e30fdf 0x181418845278a4e)) (q (w 0x3740a747f38af2 0xde4107830c8feb 0x1a6435981f504ce 0x196c331865d0cca) (w 0x4640a747f7800e 0x1fee2dc86368ff3 0x18e43fec601061d 0x147428983fc8fff))) (q (q (w 0x200e30384929003 0x120a402c2e3061d 0x4c424f480788e2 0x5dc07981929013) (w 0x49c096800e9017 0x1aa639286a8901b 0x5aa407c60f0fbd 0x155c2ba481183ae)) (q (w 0x205639786e69027 0xc6a40bc52b093d 0x180c2b34819870e 0x20761c3831e9037) (w 0x18d240fc519093d 0x208e24888218bfe 0x1a22412c3730c71 0x47a344c7030e5e)))) (q (q (q (w 0x73c0d648278cfe 0x20ae33f81209053 0xa6614e82990619 0xbe2416c1cf035d) (w 0x183c3cb482f85c6 0x19ae33586829063 0xfdc35b870b0dd9 0x10b4411468384ce)) (q (w 0xdac18f4427884e 0x99c33786b8885b 0x208e115831a8d73 0x2022419c6050acd) (w 0x73c0b248358a56 0x1a163378684906f 0x12121bfc37f04d5 0x7740b2483988e2))) (q (q (w 0x20f628c849c9077 0x121241fc6230c71 0x1adc13348418c0e 0x210e2dc863a8d6f) (w 0x124a267c4cf0a9d 0xdcc18648458fda 0x21260f582f4908f 0x14ba425c0f702d9)) (q (w 0x181c17b452f89a2 0xfdc40a871e909b 0x21463958662909f 0x1ba2429c0070d66) (w 0x21461fb800710a2 0x1c32f8661104d 0x209e17182f48cc3 0x120242ac5030921))))) (q (q (q (q (w 0xdcc1cd4857874e 0x216e302830c90b3 0x159a42ec2e30619 0xd3c1c5485f83d6) (w 0x19b21a7c1b5035e 0x180c2b1438b8cde 0xe9c1f4466d8902 0x21860f582448cdf)) (q (w 0x2172431c4710921 0x180c242486586e6 0x137c071848290cf 0x21ae0f182f890d3) (w 0x1902436c4570a7d 0x72429e486f8a56 0x21ce22b854090e3 0x16c41fe48758392))) (q (q (w 0x21de2fc85f30862 0x190243cc3150c85 0xf7224cc6210932 0x8d243dc6410872) (w 0xfb243ec2a3049a 0x2206033887f88ae 0x140c441c119092d 0x221e291849e910b)) (q (w 0x14fa444c06707d9 0xe9c243488b88ba 0x19943318006911b 0xbe430384828ccb) (w 0x17e420885b4911f 0x7240aa45b58be6 0x224e0bc81b09123 0x218a44ac3a707d5)))) (q (q (q (w 0x13ec24f48978a06 0x226e03383ea9133 0x1ca23c8c3a70f21 0x374417489d8d72) (w 0x214e4298266913f 0x99a450c60105ed 0x6e40aa46b38d66 0x229637483f69147)) (q (w 0xd961b3836504d5 0x1e5c1d380dd090d 0x19343ed48a78fa6 0x229a455c7e11153) (w 0x5ec26948a78c1e 0x16d443b88ad8a4a 0x22c622b866e915f 0x93445788b38fb6))) (q (q (w 0xc543e9877b046a 0x1f8424c86430556 0x15fc2be804f0786 0x127a126c4df09aa) (w 0x22c44554315821e 0x229c12687d30786 0x229e26f8486849b 0x2182126c60b0499)) (q (w 0x210417c48af859a 0x22de06e82f8916b 0x2a245cc0870519 0x5e41a848bb8352) (w 0x22fe194831e917b 0x211c460c6010c71 0x231626e84809187 0xdcc106885d1061)))))) (q (q (q (q (q (w 0x196c00348c78f4e 0x182c3e9465b8cba 0x936463824c8cbb 0x19c41880dd02a9) (w 0x724126822d0f12 0x20c40f587d2849b 0x9343b248c78c16 0x23260e48152849b)) (q (w 0x1dec465c4df0905 0x192444088aa919b 0x124442a84fb0fc2 0x552324c57f0786) (w 0xe1c32448cf80ce 0x1e2423888550fc2 0x7243fc87a7045a 0x14f2324c3c301ba))) (q (q (w 0x46424a48d189be 0x1efc324883091a7 0x125a126c24d0eca 0xe1c3254649821e) (w 0x235e08a815291ab 0x1daa46cc17b07f9 0xdbc44e48db89be 0x18d431c829f0b96)) (q (w 0x237e02f815491bb 0x91a470c2e30621 0x181c24a48e383d6 0x239e033815291cb) (w 0x1ed2474c0d902a9 0x5dc0cb424d849a 0x21c16c80b091d7 0x23be04380ac91db)))) (q (q (q (w 0x2b2343c72d0d0d 0x43c0da48f185ba 0x23d603388e291e7 0x3d447bc1770185) (w 0x23ee1c0864a91f3 0x11ba126c60d0499 0x76c05480af0112 0x23fe44b87e091fb)) (q (w 0x38c0b381db0ef5 0x11643a588b5018a 0x1f4c46383a70cde 0x4dc30587b50f12) (w 0x8b441883c3095a 0x21fa480c24d065e 0x198c2d4800700b2 0x9f4396872b0e2e))) (q (q (w 0xfdc17a86e50dd2 0x39426b84dd0c0a 0x120442f856901a2 0x11c446383a7116a) (w 0x1ed43df87890fa6 0x4bc0b146638c16 0xf7420d86628dd3 0x8b402783c31202)) (q (w 0x65a331c60d1062 0x21ec3f0487f82f6 0x13c1e187bf112e 0x22d630687b50afe) (w 0x8d413485b51165 0x12b4310833310fa 0x15f402783c3116a 0x1f4c331824d0afe))))) (q (q (q (q (w 0x16d630687b50c16 0x1e9c43ec20d10c9 0x22cc41a87e09167 0x186c4188663049a) (w 0xf0c458424d8b6a 0x9343df88ff1152 0x18343e987b50b6a 0xbda126c3c30c16)) (q (w 0xb2c1ce45b581c6 0xfdc40a87028c37 0xda240ac50f0cc7 0xab404f434d869a) (w 0x22c622c854086d3 0x2072459c2cf0739 0x12b441a48b5825e 0x2406097831e91ff))) (q (q (w 0x21ea481c2e31091 0xccc11a44998932 0x190c1558499065e 0x234a43dc04f0fc2) (w 0x147c320490588e2 0x220c3dc49078afe 0x13ec483875b0f3e 0x15fc12683c30c82)) (q (w 0x15fc43c857f10de 0x15fc2be804f0932 0x15f42bf887b0fc2 0x6c421e88d88933) (w 0x1252437c801036a 0xe7c245487988e2 0x220e033815090f7 0x12643f0864f0f95)))) (q (q (q (w 0xcbc4804499849a 0xbe430285649203 0x24260338248920f 0x1254485c6030ae9) (w 0x243e22d83ec921b 0x18d2488c09d0365 0x21c0cd49138b72 0x245e28a849a922b)) (q (w 0xc8248cc5570aed 0x178248dc04d009e 0x1714341491d8876 0x180c2bc491f8b86) (w 0x248e2fe85749243 0x154a492c4610aa5 0x13ac2a749278a32 0xf0c2c549298a22))) (q (q (w 0x1902495c5b70b17 0x43c190492d8b6e 0x5ac0108166925f 0x24ce26a848a9263) (w 0x19449ac45b07dd 0x24e61e18586926f 0x125a49dc9210929 0x129424f493d8796)) (q (w 0x25061e58494927f 0x1a4a1c0450b0d 0x16342c3438b8716 0x251e03283ee928b) (w 0xc824a4c0430641 0xf2c2bd494b8466 0x253e04a81b4929b 0xc721bfc38506fd))))))) (q (q (q (q (q (q (w 0x145c24f4385855e 0x8341b5831a92a3 0x25562dc85e892a7 0x1d1a4abc5b70c95) (w 0x6d23a3c2cd0596 0x25661c1831b055a 0xc7a4adc45b0bd9 0x11b4058495d86fe)) (q (w 0x25862ab857892bf 0x11c05449638796 0xdac32249658086 0x9ac1c0864492cf) (w 0x25ae1d387d292d3 0x82601382850411 0x22d2142c04706d1 0x74c4374369864e))) (q (q (w 0x109e284842690df 0x1a334c669000d 0x199c003465f8cbe 0x199e3578266800f) (w 0x99a357c6b104cd 0x1b0417642678d6a 0xbb636182ec8d63 0xfda35ac6e507ed)) (q (w 0x1bac1fb46c18dce 0x1b9637683f68d87 0x15621fbc6ef07ed 0x1c542ac46e78e22) (w 0x1bb638985588dd7 0x18a22acc70f0ab1 0x1cd431446ef8e62 0x18a639986288e1f)))) (q (q (q (w 0x1b6a351c72d0d45 0x1cb433346db8e5a 0x1ad639686b48ccf 0x19da2acc72d0ab1) (w 0x1cbc34d46778e5e 0x197e397865e8d37 0x1ac2357c72f0d5d 0x1cbc36046b18e5e)) (q (w 0x19e639586788d83 0x1a9a34ec72b0d39 0x1cac36a46a78e56 0x1b7e39586de8dab) (w 0x1c8a373c72b0dcd 0x1c9400347118e4a 0x99e3928266800f 0x1a3a361c7250d85))) (q (q (w 0x1c2c36b468f8e16 0x1b8638586e08daf 0x1bfa37ac70b0de9 0x1c2c38446ff8e16) (w 0x19a638586688e13 0x1a82372c70b0dc9 0x1b4434846a18da2 0x1ab636886ac8d23)) (q (w 0x1b2a33ec6d10cf9 0x1b4434b46cb8da2 0x1b4630282f88d2f 0x15a2385c1eb120d) (w 0x20cc17a471383d6 0xd743bd471583d6 0xb9c17288528e47 0xbec17b81e90e4b))))) (q (q (q (q (w 0x1cb61ae839c8e57 0xbda397c22d0b0d 0xf34332473185c6 0x124c24b84790e67) (w 0x241e167839a8e6b 0x25b628d84610a95 0x16642e8822d0b05 0x5144b2832092df)) (q (w 0x25c6312882492cb 0x82618082090335 0x25ce23a847310a1 0x15024bac45707dd) (w 0x1544b9497788a6 0x25ee42082f692f3 0x25f6109821910a5 0x17a24bfc143063d))) (q (q (w 0x44433249818b6e 0x261627f883e9307 0x261e225845307ed 0x5c2317c62f0c11) (w 0x16942f340b98172 0x262e06981549313 0x4924c6c2171231 0x9224c7c0070d02)) (q (w 0x264e0a989918616 0x30a4cac6330a7d 0x3cc0bb89978276 0x266e26b83f69333) (w 0x263a4cec0070d01 0x36c065899f8072 0x26860aa81530492 0x554241805d12f1)))) (q (q (q (w 0x16aa4bcc4df01ae 0x12024d1c6e50e36 0x7b42b0821512e6 0xe2a4d2c24b0492) (w 0x54c06d80cb022a 0x32c0a749a782aa 0x1541c549a98222 0x26ae4d489a700ba)) (q (w 0x4444d6c2eb061d 0x26c60628484935f 0x14f24d9c4d70901 0x26de26b89b589fe) (w 0xc3a4dcc52b0c89 0x19c4c949bb8c0e 0xd8c13386c8937b 0x25de26e89768d93))) (q (q (w 0x26d233dc0070cf5 0x34c4cf49b589b2 0x5540a98249018e 0x26fe10b8578933f) (w 0x15024e0c0c70cd1 0x25dc26f89790896 0x92c2b085ec92f3 0x270e033845707de)) (q (w 0xfba4e2c6010619 0xc424e3c067074e 0x21c05449c9842a 0x273608a89829397) (w 0x1ada4e7c093001d 0x914304820f05d2 0x120433485610aba 0x11cc263805d00aa)))))) (q (q (q (q (q (w 0x15042258987134a 0x15762d389770a7a 0xfdc2f584290a7d 0x8140174561930e) (w 0x9ac062839f0106 0x5e42418481001e 0x6c44b98093012a 0x14c02e8055036a)) (q (w 0x26844cc814303a2 0x13ec22e844b0e96 0x112e3d3853d0a82 0x26962b285570449) (w 0x9842d381e7048a 0x1b2c4d0836300aa 0x112c26b85610d5a 0x25e43bd897705de))) (q (q (w 0x191c2ae89808897 0x1f842b0852b09ae 0x112c1b989a91356 0xe6c4bb836b067a) (w 0x1ed43e981c9073a 0x179429882cd0cb2 0xb344e1444b8c2a 0x18da225c44b0f76)) (q (w 0x18ea2aec293052a 0x91a2b0c293052a 0x1eee02a81530072 0x25e635a87170b51) (w 0x215a4c0c275080a 0x14f420f898108e6 0xe9c33649818a82 0x112c0e489811343)))) (q (q (q (w 0x26a613a89789303 0xa4c14889c50ab9 0x270e00d85689357 0x16a2378c6b50de1) (w 0xe1c32249c584ea 0x274e00d815493a3 0x15a409283ab1339 0x54c0aa80b50f76)) (q (w 0x18142bc49d580ce 0x51409e800e93af 0x276e30a87b493b3 0xa4418949819302) (w 0xa4c18649dd8526 0x3ae33d80ea93bf 0x246233dc03b0af1 0x5524f0c2950522))) (q (q (w 0x15924f1c05d01b6 0x10a42ba49e58aae 0x3ac46749e78846 0x274e02e89d281d7) (w 0x26e233dc0390cf5 0x14ac3f049b9870e 0x27ae2ab856293d3 0x15a24e1c1ed1385)) (q (w 0x139a4f6c4070816 0x199437e80cb018e 0x1c72063c8a50d86 0x27c64e289ef8d72) (w 0x27ce1b786250c71 0x19ea4fac40b0ac5 0x11fc4ed49f78aae 0x2d44c7803b1136))))) (q (q (q (q (w 0x90c0a9815503da 0x26924fcc9810392 0x197c38e86a5138a 0x91c0aa80b50716) (w 0x239c4f687bb00ce 0x8924d2c1c90576 0x27142ab87170d46 0x274c12385690ace)) (q (w 0x1eec4f689a500ba 0x7244c0844b13f2 0xdb435949a58576 0x199418083530732) (w 0x5540888115018a 0x78c12181ed02a6 0x552121c2c30576 0xd5c12080eb08fe))) (q (q (w 0x1adc1b68399061a 0x27142b485650c0a 0xaec1c586690e3a 0x226a075c9ed0586) (w 0x1bfc27383f507aa 0x271438b871b0db6 0x5542b4821701a6 0x1744f189d3048e)) (q (w 0x27b4473811101d6 0xc0c19c82430f76 0x8ec1778147134a 0x3ae0e489810896) (w 0x141429f84210c69 0x90e22383ec8483 0x235a225c45907dd 0x3ac3e946db80aa)))) (q (q (q (w 0x1eee00c824681d7 0x191432585d10cb1 0x269614b89089303 0x1b141b18067133d) (w 0xe6c1ce833d0cce 0x79c13e89d48d8b 0x92a362c39d0d8a 0xe6a4cfc1ed00ba)) (q (w 0x26f417786c5134a 0x1b160e480eb0736 0x12724d2c1430645 0x101433649bd89f6) (w 0xf0c4de49d38802 0x27562828638937b 0x63a4fcc6250c6d 0x1054017418f82ea))) (q (q (w 0x25c23280ac882b 0x43c106832293f7 0x264c0a982490f42 0x7241cd806706d6) (w 0x172a075c6c501d6 0x168c2fd46c58e52 0xaec16186b69327 0x27fe1ba839a93fb)) (q (w 0x1912367c6cf06f5 0x27cc3414a0186fe 0x281623984809407 0x155c4c684250af1) (w 0xf0c24e498d842e 0x282620f853c940f 0x3aa40dc81b0901 0x174432040eb8c1e)))))))) (q (q (q (q (q (q (q (w 0x1b92506c64d1417 0x2292507c50509fe 0x26ca508c50509fe 0x14ac3db49b388e6) (w 0x28562db863a9427 0x11ba50bc1431039 0x116429f4a198862 0x287636e83d49437)) (q (w 0x43c50fc3c30945 0x288e1ed84a09443 0x66a3ffc3730ffd 0x2540564a258112) (w 0x1b8c1ea4a2785ae 0x112e031844a9453 0x111c1f484230a7d 0x28b620f88149457))) (q (q (w 0x28be16d82d504d5 0x14fa518c5f511f6 0x17445184a3393ce 0x28d651588149463) (w 0xc32504ca090a81 0xc4251bc3710436 0x19a44e68a39843a 0x15d251dc6b70d66)) (q (w 0x28cc51ec421083a 0x28c62ca8a309467 0x2b251fc71f0b99 0x17d2520c0af003e) (w 0xe72521c5950ba2 0x148424d42c7858e 0x291e13d81f2948b 0x29261d880db090d)))) (q (q (q (w 0x18ac2c084990b05 0x29360e38a1a9497 0x27a527c1c311a1 0x144c0d881af0562) (w 0x1141ef4a5187f6 0x127c250851514a7 0x12ac098881e94ab 0x250e021894294af)) (q (w 0x128252cc137093d 0x11742f64a5b826e 0x127c21c83de94bb 0x4b40b54a5f8942) (w 0x1f8a530c06b03aa 0x43c18d820d1242 0x160a490c93d06d6 0x225a531c581049a))) (q (q (w 0x11c43f148978796 0x3dc038816294cb 0xe16159838494cf 0x8da534c20d12c5) (w 0x9ec4bc4a6b8096 0x44c08b838a94db 0x22941fb873514df 0xf14213842e94e3)) (q (w 0xe9c2b344278b7e 0x29ce0318934885f 0x1282487c063121d 0x6940ca4a75828a) (w 0x1314241419f833e 0x6ec0a741a5897a 0x29de03a884a898b 0x229a404c4ad1011))))) (q (q (q (q (w 0x3540a748a781ae 0x29ee0e4814e94f3 0x29f632382b50369 0x20d253fc46d0aa1) (w 0x146c3234835894e 0x147c3234a818bae 0x127c21c84a09507 0x207e254881e8873)) (q (w 0x2a160ea807702c5 0xe6a543c1c90a81 0xdcc31b4a898596 0x126c026849e9517) (w 0x5041ec849c951b 0x12e02584a087b3 0xc3a547c1dd0a9d 0x2a4e1718a9186e6))) (q (q (w 0xbda54ac06302a5 0xd7417b4a97818a 0x2a6e0dd83989533 0x1542267c4d1099d) (w 0x145c2a544d18a3e 0x2a7e0df839c953b 0xe5a550c05302c9 0x74c2a64aa386e6)) (q (w 0x4645494aa589e6 0xb3c22d85ea954f 0x2aae16685ea9553 0x2c2556c10f061d) (w 0x1cb2557c46b0112 0x8ec2cf4ab18386 0x2ace0e183988b3f 0x4c40b24ab586d6)))) (q (q (q (w 0x2ae61ef849a956f 0x21aa55dc36b0645 0xe1c1914abd818a 0x2b0614d85cc957f) (w 0x92a561c04f07bd 0x8b41904ac58596 0x2b260eb8166958f 0xe6252dc04514b5)) (q (w 0x6e40b54acb885a 0x2b3e2558950959b 0x2b4622f86f50d55 0xc42569c27b0b51) (w 0xe0445e4ad59006 0x2b5e1358365117b 0x2b6607680f7001d 0x2b6e27980890329))) (q (q (w 0xc441b680b510a5 0x178256ec30d146e 0x12f41fb42a98552 0x17442c44adf8816) (w 0x15e414d821e8b13 0x3941c54ae18aea 0x7ac2d54ae381a2 0x464401830e95cb)) (q (w 0x2b9e1a5826a9007 0x7e013801f04a9 0x20da013c72505ed 0x12d40b34725825a) (w 0x2ba61f0853a906f 0xb8c173801d0cc1 0x2bae23f82f705f6 0x7d2397c5910e5d)))))) (q (q (q (q (q (w 0x19a434e811d1392 0x177a576c6b70d66 0x125215ac2b50886 0x177e08e8311007a) (w 0x21161b985031089 0xc72577c4711281 0xdac4804af1845a 0x2086410849295e7)) (q (w 0x17aa19cc23b0671 0xcc45424af588ae 0x2be6328864495ef 0x173257dc52b1301) (w 0x10ec1ee484f909e 0x1bc0b14afd8b06 0x17445254aff8266 0x2c0e25986209603))) (q (q (w 0x155243dc0c510f5 0x140c4384b058866 0x102c20185ec90e3 0x2c062c98b00960f) (w 0x5b2584c1c90739 0xcac1904b0b80ea 0x14c1f74b0d845a 0x25b6328896c961f)) (q (w 0x2bfa56dc1df15b5 0x3452f4aff8656 0x2b9613b8ae49623 0x1fa213c509084d) (w 0x43203ec07d0012 0x274a03fc1070016 0x112421341078806 0x109e0f5882e821b)))) (q (q (q (w 0x25cc571899b0901 0xfac227844700b2 0xfda4cdc0e507d2 0x217a4e9c4d709ba) (w 0x34c4e04b138aae 0x176428d864081a7 0x2d433d88529383 0xbe417a8293067a)) (q (w 0xb8c42e8311048a 0x9c417a4b15842e 0x85c1718b15048a 0x2c5400982f8962b) (w 0x155c10b824705c6 0x2c5e3758608962b 0x215a58cc1f105f1 0x194453f4b1b88e2))) (q (q (w 0x2c7610b831094ff 0x2c7e2428ae313a5 0x44c24a4b2190ae 0x153a591c3cb08f2) (w 0xcfc1864b25896e 0x216c2bb4b27867a 0x2ca614a829310b7 0x155c595c3cb0ae9)) (q (w 0x2cbe08c8150965b 0x16e424a80390af5 0x1b941c586ed079a 0x2cc6301810d07ee) (w 0x1d943d383690fc1 0x240854b338f2e 0x1c0c286410b801a 0x16942b14b358d82))))) (q (q (q (q (w 0x2ce630183a3166f 0x6d40db81cf0301 0x46c17583108303 0x2cee14d85ce836f) (w 0x2cf632d867501cd 0xfb259fc331106d 0x2d061e28863083e 0x59a5a1c26f03ed)) (q (w 0x192a5a2c12b01de 0x2b4c2b14b478bb6 0x153a569c6030ace 0x47459e4b05960a) (w 0x128a5a4c1190236 0x13cc2a84b4b8a2e 0x17aa5a7c467169b 0x268a5a8c2910536))) (q (q (w 0x2d4e2f385eb04ea 0x2442163c1c5058d 0xa1c57349118712 0x20b40ca81970562) (w 0xe409042878362 0x1272158c30f061a 0x18d2020c041008a 0x6ba573c6230a0e)) (q (w 0x1ff431b4b5583b2 0x2d5e1d784848ffb 0xff25acc2e50fdd 0x14f25adc46908c6) (w 0x1d125aec53f0806 0x8825afc75f00ee 0x1e9a5b0c6690d56 0x1bf25b1c7650656)))) (q (q (q (w 0x16442c14b658d86 0x11643a54b67845a 0x7d4334869e96d3 0x1acc353821e96d7) (w 0x2dbe281863a96db 0xe641ce836d13f9 0x111c1e283e896e3 0x2dd609e849e96e7)) (q (w 0x95a5bbc1eb05f1 0x1db25bcc25d0046 0x66a5bdc0dd01aa 0x2daa144c28b0512) (w 0xa2e17a82f70032 0x15a2103c2070ad5 0x2df61d3848505e6 0x2dfe28483c50921))) (q (q (w 0xf2c1e68ae30dd5 0x1b3e13386ce9703 0x161a5c1c1ef05e9 0x2cf25c2c22f07b6) (w 0x13f44524b87816a 0xa542e54b898a02 0x16d61ae85b49717 0x162a5c6c3a110a1)) (q (w 0x4641874b8f841a 0x16342c14b9185c6 0x2e560f5824a9727 0x5b25cbc1370641) (w 0x21725ccc16b0182 0x7042a04b9b842e 0x2e7606e81508383 0x922503ca070af5))))))) (q (q (q (q (q (q (w 0x29ac18f4b9f842e 0x3fc0b64a6b863a 0x2e8e08c8ad49743 0x192619183c30c91) (w 0x234a016c02d0779 0x18225d2c3110c0e 0x1240c04ba78dce 0x59a0c0c00d009a)) (q (w 0x4dc0b54ba9824e 0x2eb633084949757 0x15425d7c41f10a1 0xae41cd4bb189e2) (w 0x4644dd88d29767 0x1a9413b86ae9377 0xf1c51e83e8976b 0x2ee62478312976f))) (q (q (w 0x15925ddc10f1281 0x58a2b2c27704fa 0x16e457a4bbd8262 0xd541ad86b8977f) (w 0x2f0e3f687e29783 0x25f25e2c12f0641 0x2ae25e3c2e505ce 0x2f2e28c8bc9951a)) (q (w 0x275e10b89d7108d 0x2c4a371c38b0dc5 0x197c4154bcd874e 0xdac08783229057) (w 0xf4c08e893a979f 0x2f4627d853a9277 0x1aca5e9c1c90735 0xdac5414bd58d3a)))) (q (q (q (w 0x2f5e0a184a29507 0x5925ecc0670495 0x1982529c4a114a6 0x2ee44614bdb81a2) (w 0x275e10b837313ae 0x1a0a025c04f0095 0xbcc1ce4bb98b7a 0x2f7e1d3883897bb)) (q (w 0x19a43554be181ba 0x180c5954be395c2 0x140c29d4be58fc6 0x3744bd4be788ae) (w 0x169c2d2868297d3 0x12602483de97d7 0x27325f6c3a70909 0x27343594bef80be))) (q (q (w 0x2fce088814e97e3 0x291e2b38a470ac5 0x192a5fac2e90619 0xe9c4bd4bf786d6) (w 0x12942a64bf981ba 0x7ca5fdc4f10a32 0x141c2484bfd8d3e 0x263a5ffc3cb08ee)) (q (w 0x19a44fe4c0185ce 0x79c161824a9807 0x1bc6378845e980b 0x27dc247811915c1) (w 0x4e447c4c078aae 0x7b41d8856691f3 0x8641e989609813 0xfbc20385409817))))) (q (q (q (q (w 0x27340a74c0d889e 0x15c32f86bc981f 0x27e2608c2d100be 0x19c1f74c1386de) (w 0x1acc10a8664982b 0x306616685ec982f 0x201a60dc2cd072d 0xc7a60ec7eb0292)) (q (w 0xb241cb4c1f864a 0x308e13a85e69843 0x2e92612c4dd0a81 0x2e9608c8037006a) (w 0x1a921a2c34502e5 0x24fa613c2210d5e 0xdbc35b4c298286 0x248c3fd4c2b86ea))) (q (q (w 0x30b64fb88789247 0xe5c12581e51855 0x122a617c2cb00ca 0x10941fb4c31804a) (w 0x30d607c8b3e9867 0x15da61bc2cb0e59 0x16e44898c398bfa 0x30f603283ec9877)) (q (w 0x150261fc32b1169 0xa7c2f54c418386 0x311608e86649887 0x311e1cb823d10b9) (w 0x24ea624c4b502d5 0x8f417a493b843a 0x312e171839710ba 0x19a24cec99d0561)))) (q (q (q (w 0x9f42f64c4d842a 0x2a260e58a88989f 0x21a2628c3df0945 0x127a629c5b50c0e) (w 0xbcc2b34c55894e 0x315e42b888d0c06 0x54262cc0e50cc9 0x92262dc055022e)) (q (w 0x107c2f54c5d807a 0x7144834c5f8852 0x124401d8b8698c3 0x92a631c4710fd6) (w 0xe5a632c01303da 0x1ada0c3c39b030e 0x19a414b833d04ee 0xe6c1ce82490496))) (q (q (w 0x319e0a4814b022e 0xe2c634c3d30929 0xcc43c4c6b94de 0x31b610c83d30492) (w 0x6d402382ad046d 0xab60e98abf070e 0xbb41a1833f072d 0x120456f85628687)) (q (w 0x108c26388a5075a 0x11c463387eb092a 0xd0c30480cb01b6 0x11c463586690cca) (w 0x155c63680cb01b6 0xeb44fa84808687 0x1dac55f877c98db 0x258421285cc98df)))))) (q (q (q (q (q (w 0x27144f2823d1232 0x31c64f0871d0e52 0x1adc1fb850713e5 0x279411e89190b86) (w 0x19a438e8c71138a 0x302c15d82c318d6 0x31ce260860898e3 0x30b2156c51f0559)) (q (w 0x1bf42724c2d87a6 0x1c042724c758d86 0x12542488a6f034a 0x11c42418485080e) (w 0x31e61fa84e498ef 0x31c263dc51f14fd 0x155c6368343059a 0x32c06d82ef08e2))) (q (q (w 0x15462e434397be 0x3176537838b092a 0x99414b83630729 0x52c6028249044a) (w 0x12f43f582658292 0x197c1fb86c70d4a 0x226c1e683c50cca 0x271c1d38857020e)) (q (w 0x35c177847118ba 0x191a638c0cb01b6 0x174428f83870ca2 0x31fe3d387e118fb) (w 0x30ac2848b8b13f1 0x17f431b4c818d66 0xe2c37b845e9907 0x41c44d83cd078a)))) (q (q (q (w 0x32c06d89c7074e 0x1bde63882cb0bca 0x319c638c2cd0fb5 0x321606580db0fd6) (w 0x1b1c3528c7104c9 0x99608b86650cbe 0xf3408384bd018d 0x36c23889c710ae)) (q (w 0x99424a8c718846 0x321406580db08e2 0x2f7c1a186f701ae 0x135c452426585de) (w 0x12445ae853d083a 0x15021a1c4710a7e 0x14045c489d3020e 0x45c53786650686))) (q (q (w 0x9940e488e70392 0x1e245ef80cb01b6 0x1bde1d6848084cb 0x321610b81b710a1) (w 0x11c44698c7117bd 0x9943c481190fd6 0x92c148822484cb 0x108c35a4c71848e)) (q (w 0x6942728c770df2 0x11c42418485080e 0x53c53789d298ef 0x11c424185350a02) (w 0xe2c02a8150990f 0xf41234c8994de 0x45c02a84951917 0x7dc13182ec991b))))) (q (q (q (q (w 0x1a7c2608c710c12 0x19c1e28a710d4a 0x29bc32f86690dd6 0x124408b81130232) (w 0xf2c1d482ed880e 0x1e9c55f87e0991f 0x120c64784849923 0x1fac238849105de)) (q (w 0x9241308224991f 0x324e6388b4303ee 0x19a44f989fd18cd 0xe5264ac113022e) (w 0x98c130827706f6 0x324a131cb4303ee 0x19a4352869f0796 0x323c06d814b0cbe))) (q (q (w 0x44c08c826505de 0x11c424887eb022e 0x12441e582ec86f7 0x222420f83f685db) (w 0x1822647c48f14de 0x15be19f89f90ade 0x43c63a85091921 0x4640dd820d0a6a)) (q (w 0x278c00b801d048e 0x12140d28407191e 0x220c1bd84710906 0x52c23f83ea9107) (w 0x15bc1cc4c91891e 0x27f4123836f0c4a 0x15be2868c671686 0x319e4418c9106f5)))) (q (q (q (w 0x92c16582cd08bd 0xfd4283888904c6 0x19942478c8f1712 0x19a434f86f30d9a) (w 0xbbc08c81170cbe 0x1c0c0a4856e84c7 0x1a94334869f1926 0x46408b814b0cbe)) (q (w 0xfcc200854105de 0x319c240826307e2 0x36c1bd826508e2 0x220c0a581490196) (w 0xe2c5a18c8c84c7 0x30522b7c6a118ba 0x32c2b783f70806 0x108c177826501b6))) (q (q (w 0x12f42388263092a 0x98e441847f06f6 0x324a1bdc6290c11 0x197c33486a50d3e) (w 0x220e1d083f68d9b 0x120462ec61312d5 0x98e238826318cf 0x85c5cf8b43048d)) (q (w 0x91c5a18248991b 0x99430987849687 0xf8c0a8426384c6 0x5c0aa4265892a) (w 0x120c64385350f0b 0x1212643c471090a 0xe2a132c47104ca 0x2e22648c3f7079a))))))))) (q (q (q (q (q (q (q (q (w 0x20743cc47338e66 0x242414b8396992f 0xb9417886b713fa 0x1c0427284c10c12) (w 0x19a437681831912 0x1a941e58c7103ca 0x45c08983e30cbe 0xbb408c84070922)) (q (w 0x11c43f584850906 0xd7417d4c8997be 0x6ec3bd4c9983d6 0x32241f181551937) (w 0x322623884850922 0x92c1c982fb0f2d 0x322400b801d13c6 0x325a644c471090a))) (q (q (w 0x37406d878d192a 0x464087833b1912 0x185c0a382630fd6 0x32560dd81549913) (w 0x101c0d28c8f04c9 0x32242388483090a 0x325e06e8796991f 0x31d2647cc8f04c6)) (q (w 0x20640dd87990a12 0x6943c681470676 0x101c64489e3165e 0x8340a8810f0906) (w 0x36c242801d048e 0x17430b826308e2 0xe4c17d4799991e 0x121400e824b0f32)))) (q (q (q (w 0x323c06d805d13c6 0x2f7c176479988e2 0x11c424184850fd6 0xbb40e489e285db) (w 0x32261d688c485db 0x36c33281490685 0x1fac089811705da 0x29bc1e283f685db)) (q (w 0x22461f188908687 0x124417680dd090a 0x15446442ed88e2 0x2e241fb866514de) (w 0x32c06d84fd0a02 0x11c464482ed190e 0x12042008a869193 0x23242b783f713a6))) (q (q (w 0x11c464380db0196 0x1e6417684fd0a02 0x15bc06e8c868adf 0xbea176c79905da) (w 0x30ca2b7c35b03de 0x30ac31c863b0982 0x10b431c47998cd2 0x43c20383430982)) (q (w 0x2302464c1190f02 0x7445b82fb071e 0x1e2c1f181551192 0x120c242833b103a) (w 0x11c4248877f01ba 0x1fac08c8781021e 0xbb430b814704c6 0x23a40dd84e49193))))) (q (q (q (q (w 0x1ad453786f9002e 0x20743c5850907ee 0x99408781190f02 0x120c24284070676) (w 0x37446481a508e2 0x51c13182ed0efe 0x3745f647818c2e 0x321c44884908f17)) (q (w 0x1dfc06e84850f02 0x98e238826305da 0x324a3bfc6511649 0x1ad445286990d4e) (w 0x18241848b428f03 0x1a643568c929123 0x1e02464c5590dd6 0x2ec46486090982))) (q (q (w 0x130444840bb8d9a 0x19a41fb86eb0d3e 0xf2c05d811b0716 0x101c23883c507c6) (w 0xc9c19040bb8076 0x2246335811e8f03 0x12443f583a90175 0xf1442840bb88e2)) (q (w 0x2ec24248c98752 0x2ee5ef84710906 0x18223ccc38b0f31 0x254c4214c338682) (w 0x8cc2c349539876 0x136c27188509877 0x4c3dd485181c2 0x4c00c824a8f77)))) (q (q (q (w 0xb0c44e8b8a9913 0x21446318c89059a 0x18ec46184250536 0xec05a89d706e6) (w 0x27cc3f584710922 0x1d9419387a6991f 0x224644889fc9927 0x198401d80b51912)) (q (w 0x98c4f98c8f193b 0x124401d80bb016a 0x14264fc7eb08e2 0x17da650c09300d6) (w 0xc8c31f837f0512 0x11b40ef8a7f0ca2 0x1d543a787370ec2 0x1e9a31fc75b0ece))) (q (q (w 0x83431f87818f02 0x91c15c82cb059a 0x318c00980191912 0x1fac08784d5018a) (w 0x328e07086608c7f 0x124401d80b50c7e 0x31ea31fc7eb08e2 0x77c63d4ca583ae)) (q (w 0x1d9c3a787370ec2 0x32943ed4ca78eb6 0x32963f087cb0e96 0x322416582cd194e) (w 0x1baa653c4d518c6 0x214435981e707a2 0xc2c31482450c12 0xe541b68371060e)))))) (q (q (q (q (q (w 0x136c0c5818908e2 0x38433486650716 0x1d92183c03b016a 0xc1c16582cd194a) (w 0x98c64f863f194e 0x12443f584d50176 0x1e043b2430788e2 0x1a946384395821e)) (q (w 0x107421285e68c7f 0x32961778306993f 0x1244654c03b0cc1 0xdcc4fe81869957) (w 0x2d43348cab13e6 0x3294240801b170e 0x1fac23884910076 0x329613182ef0176))) (q (q (w 0x2d0c464830b107d 0x19a434f83a70742 0x1fac23884910076 0x7941ad82fa995b) (w 0x92c1c688c0995f 0x5c00e82f905f6 0x2f6e0728bda9963 0x32bc2038cb10f31)) (q (w 0xd6c5514cb1890a 0x199433486b313fa 0x2d401d8c9c9967 0x14c6564c9d93e6) (w 0x12040eb801b02c6 0x32741818c8f066a 0x2ec3c780c5016a 0x43c65282630c2e)))) (q (q (q (w 0x323e3f584710922 0x18e4212862307ed 0xe3435c8c9d8c76 0x109463a4cb58576) (w 0x32de31c863b0c46 0xf8c1e582250491 0x32dc1ba86b30d4e 0x20fa65ac5b5196a)) (q (w 0x7943fb88c906ee 0xb8c08d882f03d6 0x101c3f584910076 0x20fe2388483090a) (w 0x27cc432820f1965 0x1fac23884910076 0x32ce64780d101ca 0x1b3600d83a70d99))) (q (q (w 0x11c424883e31959 0x20bc0f4883e995b 0x1fac2388caa907f 0xb8c0f287f69957) (w 0x323c3a947f783d6 0x32d2647cca504c6 0x1fac248803b13e6 0x11c42418485080e)) (q (w 0x79465582e705ee 0xb9c6584ca583d2 0xec6528cb185f2 0x11c424187eb0922) (w 0x32d601d8bda994b 0x1fac2388491194a 0x20fc6598764994b 0x323e1318c8f194a))))) (q (q (q (q (w 0x328a028c09300a1 0x1f946384ca3816a 0x19fc34086c10d52 0x12044d984dd023e) (w 0x318c009801b0032 0x11c4248803b1946 0x12023f2c7eb016a 0xec5c384df195a)) (q (w 0x1fac05a84710922 0x1c9c5c54b878fca 0x189435c86e5058a 0x18ec31c8c9d084a) (w 0x1584185821709ba 0x322412384811366 0x2e1c009801b0032 0x1fac13180bb0fca))) (q (q (w 0x1f9664784710922 0x2e1e312833d0c71 0x924615829b0c75 0x1b9434183e30ac2) (w 0xf145c384dd09ae 0x79465582e705ee 0x120c242849103d2 0xec2418cb108e2)) (q (w 0x2f6c3f584710922 0x1fac23884910076 0x172c26e8be6970f 0x18ec64e820f084a) (w 0x1ca41b98b9b10ba 0x1f945c3883f15c6 0x11c4248803b04c6 0x16023f2cc8f0fd6)))) (q (q (q (w 0x198241fc58d0ba2 0x92a5c3c03b03d2 0xb9465480171122 0x121401d8b8705f2) (w 0x22463f584710922 0x9245a88c7f0fb5 0xf2c1f183e10fae 0x1ad25c3c2bb0f96)) (q (w 0x101c27286f9078a 0x1acc1e586e697cf 0x2f9c2608b870c12 0x7ac23885b506aa) (w 0x1b9437646e783ca 0xdea5c3c3c50796 0x31fe1e28b870dca 0xb9c17c86e705ed))) (q (q (w 0x124424184851122 0x1f9413180bb08e2 0xb1415e86b28dcf 0xb161838796857b) (w 0xc1e1e583e30d99 0x32d2366c3f118f1 0x11c424886e704c6 0x100c56848918fd6)) (q (w 0xfbc63882cb059a 0x318c00980191912 0xf2c183848110a2 0x2d41318471078a) (w 0x11c4248803b0dce 0x31ca183c8910fd6 0x7ac20388c90dda 0xb8c4178483090a))))))) (q (q (q (q (q (q (w 0xfba373c3cb08e2 0x100c42e8891847e 0x130438784e506da 0x11c40f58b810c12) (w 0x2b4623f870105c6 0x31c6122820f0d65 0xdc410782990541 0x23243138aed13fa)) (q (w 0x2e0424086090742 0xf2c2e486e715a2 0x1ca43348471078a 0x7ac17185b50716) (w 0x85c56e45c983ca 0x13041a0870e9703 0x3940f4882e98f3 0x323c33486e6991f))) (q (q (w 0xe5c1f189909947 0xbcc56882cd0902 0x323c1c584710b92 0x46c08e8ca301c6) (w 0xd544fe8c708b93 0x264617182f506b6 0x323c33486650b92 0x21722e4c11b023a)) (q (w 0x220c2404ad1847e 0xf8c42884809107 0x214442b4c718496 0x2d0c18583969947) (w 0x9dc428848107c6 0x19a434f8c7103ee 0x27f431388c898e3 0xe845a183090c12)))) (q (q (q (w 0x1a7c162848107c6 0x19a41e586ed18e2 0x172405d8c63078a 0x46c08e84910fca) (w 0x11c413183070fd6 0x11c41e28ca2858b 0x98c08d811d18c6 0x11c424885c90176)) (q (w 0xb143f283070fd6 0x3846538480858b 0x172405d82c50036 0x11c418387eb0922) (w 0x31fa162c7e504c6 0x135c57582f106aa 0xf841d0824b0a76 0x11c4248803b07c6))) (q (q (w 0xbc458f848085e3 0x12441e287eb0076 0xe4c57542f188e2 0x2c7c01d83e10a7e) (w 0xc1e1e2803b08e2 0xc1c2e4cae90901 0x30cc17b430788e2 0x2e1c46482e718fe)) (q (w 0x2b8c242862788e2 0x11c426b84dd13a6 0xc1c1784ae9878a 0x98c23887eb0922) (w 0x2dc2178c2c50fca 0x1b9429c86090682 0xf141f78c7f170e 0x8343cb83950612))))) (q (q (q (q (w 0x4c00c82470922 0x98c23887eb18c6 0x137c26e84d70fca 0xbc405d847f058a) (w 0x6c0e18c62860f 0x98c23884810a7a 0xbc405d83070613 0x264433042f1858a)) (q (w 0x124401d86690cca 0x39406887eb08e2 0x11c413181eb17da 0xe4c29f430785e2) (w 0x89418580b90692 0x107438b86870d46 0xec4d489c513e2 0x155c16682750522))) (q (q (w 0x270c12386050bfa 0x4c00c8c651812 0x135c26e84df18c6 0x2ec17882c504c6) (w 0x11c424887eb060e 0x2e418482c48173 0x30f205cc3070176 0x29fc2a8874b088a)) (q (w 0x1f6c0eb80bb8ca2 0x13ec24787cb0eca 0xb944fe422589aa 0xbc61e68626858b) (w 0x6941128307892a 0x11c42428483080e 0xc260238236844b 0xe560498c3d0e95)))) (q (q (q (w 0x3dc1f684b51541 0x6d40bb8395001e 0x1dec1c381cf0362 0x43c24787650f4e) (w 0x14c427d848d08f6 0x89443483070a66 0x120c20381a50c2e 0x8963f08471090a)) (q (w 0xc1e1d083cd1191 0xe560da84430c95 0x189e27d865113a1 0xfb4007807116d1) (w 0x12d40b28053007e 0x1f2c246847b060e 0xf344cd403f818a 0xfc24089d315c6))) (q (q (w 0x73c0d881b502ee 0x140427e812f070e 0x1f6c3bd86270f96 0x11c430b87650f4e) (w 0x89406880e309f6 0xfe3f082630172 0x1c6c28086ff0d99 0x27b42d4897906ba)) (q (w 0x1c2c0d28caf05f6 0x8960f584710906 0x91a343c0371915 0x156c4b547178066) (w 0x27b41ad89788fcb 0x1f9424087130e2a 0x189c3e5850109fa 0x7ac23887a70fb6)))))) (q (q (q (q (q (w 0xe438b46278172 0x1f82343c687092a 0xe5a01fc03f0c4e 0x13941ae85b5058a) (w 0x1b943618c2b0dfa 0x12146578407058b 0x30bc22f46278906 0x16434383ed05e6)) (q (w 0x1b0457186f3060e 0x34423883f70dca 0xe6416581cc8dfb 0x7941798c2b072e) (w 0x1bf61d086fc8e27 0x91415d82c31901 0x16342c38713041a 0x19a43eb86930e52))) (q (q (w 0xf2c32d838b0cca 0xfbc1f480590786 0x31d420187db0a06 0x3443e986fd0902) (w 0x11c431380e301ca 0x1424283850304c6 0x1bda313c03f0172 0x3441c583f713da)) (q (w 0x7ac112868701ca 0xfc28385090c4e 0x143201fc0b908e2 0x17b43818533058a) (w 0x32bc20389a30d82 0x317c2418485034a 0x10242f64225859a 0x189e5838c74858b)))) (q (q (q (w 0x92424a80390cc1 0x189a37bc3e707c2 0x2aaa313cc5f097a 0xb3432585b70dee) (w 0x12043f087a7070e 0xb3427d84710c4e 0x1bde06880e501c6 0xb164c382c507ed)) (q (w 0x14dc2f684091345 0x1a1c0f282f3073a 0xb3462f82c515c6 0xb1627e8471044a) (w 0x2b8c1ce82f30d0d 0xb1424089d30a6a 0x11c411282cd18be 0x268c1ad8396858b))) (q (q (w 0x2aac2f686330812 0x1a1a37ec2cd18be 0x1b9434b8ae30e26 0x141c37e840107ee) (w 0xb1431386f70902 0xb3462f822501c6 0xfc05c826308e2 0x2b7c173838a807f)) (q (w 0x121438582f90762 0x2eb2112c1eb0906 0x8941d882e70846 0x7ac238848505f2) (w 0x12f45c484e4844b 0x1c041d3848113da 0x3940688ae30cca 0x7ac343822501c6))))) (q (q (q (q (w 0x2e41318471007e 0x125408d865a807f 0x101c2728be70df2 0xb1608d80be844b) (w 0x1824214857b0dd9 0x1bbc37383f7041e 0x19a41c587f715da 0xd640c282c5000e)) (q (w 0xbdc0d285df191e 0x120c242840705c6 0x1a5e41781e508e2 0xbc4373c11b0929) (w 0x8942818b890cca 0x12140d284070d2e 0xb8c2ef8c8f0906 0x2b441f6422588e2))) (q (q (w 0x1c3c211841f06da 0x1c4c263870d0a1a 0x7945c086eb0c12 0x19a457180e31322) (w 0x34432d86930cca 0x11c417185df044a 0xd1c38742f1991e 0x21742bd86eb0c12)) (q (w 0xbc405c434785c6 0x1202178c263007e 0x2b8c28089d30742 0x89406886651712) (w 0x11c417185df191e 0x89601f80b905e2 0x34433486651321 0x177c11281eb105e)))) (q (q (q (w 0x11c401f82e3191e 0x8962e88b92807f 0x1a04211811f0929 0x11c4571800707ee) (w 0xfaa003c0d101ca 0x15ea08fc3cd00b2 0x184c3e942f1842e 0x1a4e01f86818f2e)) (q (w 0x26b234bc0cf10a1 0x2aac3ed46ef8236 0x107c21480bb0def 0x13ec3f08b350846) (w 0x2cf205dc7cb03ae 0x61e1668c89030e 0xfa237ec01307dd 0xb0c3574713883e))) (q (q (w 0x172c59e871f1912 0x85410781870d2e 0xc3c18987fd05d2 0x6241cc418786e6) (w 0x1eec07341898316 0x49c007418b836e 0x2d4073471782ce 0x6c1fb867d1282)) (q (w 0x21462118b348fcb 0x1ada434cba70d65 0x8ec349499186e2 0x1a4a4cdcb1b0d27) (w 0x1a5c24249a9874e 0x31b46048c84935b 0x11c42ab898d1816 0xbb4599498d8d26)))))))) (q (q (q (q (q (q (q (w 0x2e42818aa1807e 0x27144e14ad18476 0x9f41b149c398ca 0x1bbc11f836d0ad2) (w 0x2aac4e180e707de 0x26a4242818b1676 0x1b2c38d872716e2 0x13744e986e50cfa)) (q (w 0x266c26f85330a6a 0x140c27e8ad1131a 0xfc05c84710a02 0x62e11d869305da) (w 0x58a365c23b1541 0xeb408380f9161e 0x324c25e8c750ef6 0x75c3d3812f0f2e))) (q (q (w 0x26b24c6c7cb0eca 0x11c44c6896b023e 0x1a4c2ad82ed007e 0x2e4284899b0316) (w 0x1c1a365c6cb0476 0x14341b8836d04ce 0x12143028b49061e 0xeb463681ed03ce)) (q (w 0xfc2388c7513da 0x12f4365818b0d26 0x2ea0f3c23b0172 0x138c05d41ed87e2) (w 0x135425e81ed03ce 0xbb405c87651336 0x25a205dc18b0476 0x27b20f3c6450712)))) (q (q (q (w 0x62463a8b490032 0x26a42408485030e 0x14241b989d70dde 0x62c36580bb0a0e) (w 0xbb401f80b908e2 0x1d4201fc6930476 0x120a05cc03f04c6 0xb8c2ef40bb81ba)) (q (w 0x62e2118712830f 0x15aa0f6c18715c5 0x16640fe82678b5e 0xfc41f9850c85db) (w 0x1b2e1c4826a8d27 0x1c4e3c680dd0ea9 0x2b8c3ae8c2d0ebd 0x185c4c0879101ba))) (q (q (w 0x1e4c0658c6a8ea3 0x7b23c6c4710ea6 0x2e9433241ed88e2 0x1e4606589cd02a6) (w 0x1c4e38981ed0ea6 0x1d4e238896b0901 0x1e4e54388570eb9 0x257408783e10929)) (q (w 0x1d4e3098752931b 0x14dc5c4871307ed 0x6c27e85010802 0x266e54387648e27) (w 0x11c424088070e26 0x2636238898c8e27 0xfdc4c682ed0ea1 0x185c32c839f0802))))) (q (q (q (q (w 0x1d7c5dd895c931b 0x2a1c3c9896f05da 0x13ec3898387131a 0x12041cf84fd0a02) (w 0x2e432c880708e2 0x25763a985310c2e 0x32c53787330929 0xfdc00d84710eaa)) (q (w 0x1cce28084fd0802 0x2e2439987910ec9 0x120400d84010a6e 0x184c3c9473388e2) (w 0x11c440383250e66 0x13ec3a847338172 0x1e4606e87648ea3 0xfdc3a8896f0f1a))) (q (q (w 0x6c27e85010802 0xe1c05c84710902 0x19643998337100e 0x266c4ae86170a62) (w 0x1d4633d8ae08e67 0x6dc1b887e50441 0x1a9c07380050dde 0x13f42808b890cf2)) (q (w 0xba33cc1c30036 0x7b43cb478d8106 0x22d43c9c8070f4e 0x13f4280840107ee) (w 0x5b23f2c4710902 0x11ec39d8077096a 0x7b433c495d818a 0x185c24683f712ba)))) (q (q (q (w 0x120427e85010a62 0x72c0dc814708e2 0x11c424087890742 0x1d4c3f28541116a) (w 0x19e63998807007e 0xfda4aec3310f11 0xcac27e85010f26 0x1e4e01f895d0f12)) (q (w 0x120439986790742 0xdc24a467988e2 0x32c53781530716 0x1d94399c4710392) (w 0x6c27e850107ee 0x12524b7c4710902 0x1d2c542810f060e 0x15040e5879701a2))) (q (q (w 0x31427e87130fca 0x120440387530f12 0x13ec4e8803f08e2 0x10044cd47e58cf2) (w 0x120401f895d12de 0x1c4a4aec80708e2 0x12041d0895d0f26 0x2e2389c7e508e2)) (q (w 0xfda3c9c327064a 0x6c54387330802 0x257640384710902 0x1f82389c7130fc1) (w 0x19e432247e58fca 0x257427d8767070e 0x19e6389850109fa 0x1e2433c832b0fc9)))))) (q (q (q (q (q (w 0x2d0233cc03f0e26 0x75c389c16300a6 0x11c42118495021e 0xa2c13783968ecf) (w 0x86c37647e585ea 0xd6c31486b30c12 0xd1c18587e506aa 0x10a424a896b0ab6)) (q (w 0xfc2388b350846 0xb8c34986690cca 0x15c411043478e1a 0xc3c18883710c53) (w 0x256c2e6495d891e 0xc2c1ce857b039a 0xa2c3f2826f04f6 0x1ada0e6c2e305ea))) (q (q (w 0x734145c35506b6 0x25ac2ad86ed146e 0x131c304895d092a 0x1a54355834707ea) (w 0xb8c39486650cd2 0x38c06881ed030e 0xfc3d3879701ba 0x120c240801b0cf2)) (q (w 0x1e3a0e6c4710ea6 0x1fa21a3c75b01ba 0x4e4113800f06ca 0xe1c40e831d027e) (w 0x22d2263c77b07eb 0x3743b2867996c6 0x1f843a987970906 0x11c40e683030f12)))) (q (q (q (w 0x71439c41cd807e 0x25741b6837a8d2b 0x1405b86ef092a 0x125205bc0e71692) (w 0x159a073c11d079a 0xe2453e437b8aae 0x1d8406e87948ddb 0x1e561c48b468f1f)) (q (w 0x317c5a082cf00d1 0x16dc323495d807e 0x179c16085ce92df 0x73c0eb8770931b) (w 0x73c0ea87389337 0x54c5d280c69353 0x1e9c3b2811901b6 0x1cce06d8732818f))) (q (q (w 0x137429a84bd018d 0x2da063c1cd0a02 0x49c096800f0022 0x1dec3d381cf167e) (w 0x31430b848d0f12 0x11c423d80c7028e 0x1b9426f8531007e 0x19f435684dd097a)) (q (w 0x31e28081cd13a6 0x7a33ecc870ec9 0x24440d982a7050a 0xd940c880830712) (w 0x1d40ff87e9005e 0x2cfc093812d001e 0x1dec19880f9039e 0x12141cf867d0f12))))) (q (q (q (q (w 0x11c4246847b018e 0x14c427d803f0c2e 0x2e200fc1cd09be 0x1e4c0e684df098e) (w 0x6460a38b32818f 0x7e00f8303018e 0x31ac3ed898d0c4d 0x1c1c386877f0e22)) (q (w 0x185c246850d03a6 0x1f2c3b284d509f6 0x31d4201840b0ef6 0x121406d80cb097a) (w 0x24142118c75080e 0x11c423d87a70eca 0x2412063c1cd097a 0x138c3d3876510a2))) (q (q (w 0x7c0e684bd018e 0x2da142c191018f 0x19dc35484850dfa 0x101c38187070e12) (w 0x11c459a850d0806 0x51c0e684bd007e 0x2de063801f050a 0xfa2153cb3f0f05)) (q (w 0x2d3c1fe44c788fe 0x19c44ae87870ca2 0x131c41c83a90cbe 0x13ec01f828702f6) (w 0x107c20d814709aa 0x21e408d811d021e 0xcc438944c78846 0x11ec07c82a7098e)))) (q (q (q (w 0x266c01f8617091a 0xa9e2118879021e 0x154412f85f10ad5 0x1ddc263c6510b32) (w 0x1dcc338820112ba 0x1bc1d483a70cbe 0x3f441c800f073e 0xcc438980c501de)) (q (w 0x46c15387690ee2 0xfc43c810f023a 0x266c0a384d509f6 0x7c0e680b70846) (w 0x1d9a05bc285018e 0xa9e01f87890662 0x19c44ae84c70fb5 0x25ac1d482010cbe))) (q (q (w 0x4740a3800f00de 0x12543c483310236 0x3bc01f84fb0846 0x314242839f01fa) (w 0x1f2c0eb8471054e 0xa1405b84e3166a 0x7c0e684bd09aa 0x2ecc12a401f818e)) (q (w 0x31e01f8788816f 0x6ec0a7810f1039 0x1d941fa877b01ae 0xc0c0c880c70f26) (w 0x208a00fc797003e 0x30fc3cf41918266 0x1bbc1a282c48403 0xbe4242801d0cca))))))) (q (q (q (q (q (q (w 0x11c40c382e303da 0x1e4433e41ed8d22 0x1e22142c7cb003e 0x1e9c01f81470cf2) (w 0x137445281ed054f 0x137c25e850113a6 0xd160e6801f050a 0xfc3c182010509)) (q (w 0x2b8c2424285868a 0x2cd428684070e1a 0x7b437d43f5897a 0x12f41fa86cd0e02) (w 0x16d40f6c471030e 0x7341a2828505c6 0x1a640fa4285803e 0x199c11182a0868b))) (q (q (w 0xe4c1c7835b0d46 0x10a437c82e50aea 0x1b4417d84230856 0x31d4272815505f2) (w 0x101c00b801d0002 0x1d9406e848518ee 0x73425e803f08e2 0x88e1428531003e)) (q (w 0x9c04082bf0e59 0x1a2c0ba818d04f2 0xbec00e86650ce6 0x44c1ae81bb16b2) (w 0x2cd42118495022e 0x12f42388765090a 0x7c07182850a62 0xa9c0e6822309c6)))) (q (q (q (w 0x88e31486088103 0xa1429881ed0399 0x7d20f6c01f0102 0x1c3c34c86090abe) (w 0xd84162838b0cb6 0x121400e8359030a 0x7b4071882f05ee 0x7c040818705c6)) (q (w 0x73425e803f08e2 0xe0c1be826a803f 0x6162ab8ae08103 0x312200fc01f0fc1) (w 0x307433041cd80de 0x124429e801b0076 0x1fac40380b50902 0x1e1424241ed88e2))) (q (q (w 0xa16238873314de 0xa1429f841d13a5 0x1fac24887650392 0x7b600f847103da) (w 0x1faa142c3a715d1 0xb163b282a78232 0x6120f6c01f03da 0x10ec32043f58d4a)) (q (w 0x157c63c86088857 0xa14590443b8716 0xa162388ae9078a 0xbe417b8b190875) (w 0x1724248443b890a 0x73c61a44c788e2 0x12343c4877b0f2e 0xfc30b847b021e))))) (q (q (q (q (w 0x131c26f87eb0a62 0x222a0f6c01f03da 0x32d424844e38396 0x131c14281ec8b93) (w 0x11c43f584910076 0x5dc14341ed803e 0x3cc080800e850b 0x1e9a2f8c74f098f)) (q (w 0x7c3f5810f103a 0x19ce3c987a68c53 0x7c16286290f2e 0x3c28f82848c53) (w 0x11142684285821e 0xa12268c65107de 0x43c0b1806f00ea 0xa142688776850b))) (q (q (w 0xa16087816300a6 0x1f6a268c177001d 0x1d4c3cb46778ca2 0x8b44b187d68cf3) (w 0x1e9c3408781041a 0x7c3f5810f018e 0x1a5c142467d8c52 0x121402983c5126a)) (q (w 0x2bdc62e81630e96 0x43c3c4833108e2 0xa160eb803f09aa 0x1dec20384db1191) (w 0xa1406280f9090a 0x46c08e849108e2 0x11c43e5867d0fd6 0x19e400f81ed0c52)))) (q (q (q (w 0xf1418389ac850b 0x1e5a314c4db08e2 0x1cbc3e14285850a 0xf2c1d386798f8a) (w 0x1e7c24284910786 0x11c43ad8347054e 0x1e0c14282ef003e 0x1e0a153c1ed007e)) (q (w 0x7b4153803f0402 0x20dc0e68ad88403 0x73630b848d08f6 0x2aa233ec35b1705) (w 0x16242c287c70b6e 0x1dc12787c50e82 0x12d40b283cb04a6 0x185c246847b018a))) (q (q (w 0x266c1e1803f0f06 0x2c5a354c2e30b6a 0x741e584c10716 0x1214417843b060e) (w 0x266c0e686a90906 0xb8c08d85b50ee2 0x43c248803b0402 0x11c43c182a70fd6)) (q (w 0xa140f6801f007e 0x80606e8bda839b 0x11c4153c4910076 0x1306142801f0fd6) (w 0x1aa64b5872f0fad 0x11c424283c30796 0x1e9c23884910172 0x7c162801f0982)))))) (q (q (q (q (w 0xb160a38cb48173 0x2172260c79504d5 0x1be62e78b3b06e2 0xa1c0bc88ed0981) (w 0x1dc0b285470a8a 0x147c33b8aa90e96 0x174416d85f28983 0x11a41fe45458b2a)) (q (w 0x2aa45ad874a8a8f 0xa240bd85450fb6 0x1bb44b48551050e 0x27041fe42878a3e) (w 0x130414384eb09e6 0xf2c1e287d70df2 0xec5718729021e 0x266c062803f0f12))) (q (q (w 0x7342388491058a 0xa14071801f0fd6 0x38c3bd80b903da 0xd7457540b9850a) (w 0xf2c35487a6839b 0x31c23884850786 0x11c405c801f0922 0x741ad8b6a83db)) (q (w 0x46c41782f70876 0x120c24281ed05c6 0x1fac248803b0172 0x7c01f8471050a) (w 0x2e626f877c803f 0xe6a00fc01f0fc1 0x8820f6c3710582 0xea41f54285852e)))) (q (q (w 0x18c41bc8222850f 0x220a111c30f0622 0x58a162c6970716 0xb1221dc06f025a) (w 0x189a162c0e1019e 0x172c24086290592 0x197c3578729075e 0x88435286ad0d82)) (w 0x15cc14d82e9007a 0x12543fe830f0626 0x4c188e2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,15786408082237463954542165518253727750),(15,69277353435221),(19,18135842856281024290144260),(22,116561924366485),(31,66526292647977),(32,999917878961578119),(36,126457663250575),(37,118761685573767),(40,7305658333200229924999),(62,92369178460297),(63,954862087519273109),(64,12819292332),(91,55616823449457563089223712),(92,9371648620262064889941),(93,414377900465627161),(99,92367097618517),(105,1823973793681547270),(115,47834259185671),(117,8412530502476195242009),(131,55531042119757),(133,954862087519248519),(134,69826572378191),(143,47833319546887),(192,67103426665348848495566983),(194,88859848225856477404135430),(195,391858251249393671),(196,51131451678741),(197,6375989316),(199,5719867316400044381368080398434316),(200,7010591510957722378375),(207,8228238735114278961292),(210,52232909922324),(219,47832447107091),(224,436899746758762513),(230,230282539526636930897897775110),(243,140754602934444),(246,62126098341920),(256,3136189716049103593478),(259,8707908163811694452869),(260,4624934140076169162931527503552660),(273,48851704946348715154568486831868002310),(274,1148550411634647206),(288,572024229395554336),(289,53331616120840),(294,1121523314164293729),(305,756671263690891289),(306,391859898503315476),(307,8892375604548789969060),(322,10847144917140509089798),(323,46733941866501),(324,8744747577974843482260),(325,222105442885678),(332,30239925592079),(339,232759024658543927256024277013),(340,1144046262788145329),(342,77077507516117049029140630),(344,84023517582450822507331602),(346,131957436235919),(350,1783487578738401321),(354,27203967257159739398856710),(355,32988368936977),(374,1085493417432424617),(376,495452588557656105),(387,3320805793169309999122),(388,1035923583082487951),(394,122060287959063),(412,1116994424628510761),(417,27204041017110587913723908),(418,14315123785353289572356),(419,8264952076524132671509),(422,103915929829531),(423,76774980719648480066453646),(434,103915996954781),(436,140200014946457),(445,56631627382820),(447,140200551833772),(450,131403989049519),(453,224851335888900),(458,9408839390521353044118),(492,999917878962151559),(506,118478530806414892184436742),(507,224306412503116),(522,66800715437450194964250757),(531,454893802491289620),(533,1153061707239252167),(534,101167351906367),(535,55531914567716),(540,118761685901462),(541,6789163015433339699335),(549,53330877554705),(588,1121523314164293758),(608,1416228004322000292094952074527596465319231506),(610,15944596504596),(611,99516339626118),(615,9445746396066468855963),(616,86322065752196),(625,62128917299217),(659,1148536666665377990),(663,9371954918370892693659),(675,1013429776953229457),(684,213861857525859),(686,69827176046639),(688,69825296998447),(690,55531914371117),(695,55528894341140),(708,9408924972660920205478),(709,130857387212871),(719,1117020816129425449),(730,46732801359901),(740,1906761930002791852081350944415765),(751,391858251249369095),(760,6678405983748827086872),(781,32988100558865),(787,4169396558455630069788),(791,4685972948162437439538),(799,118478493701241618152095750),(804,7342659925882056720471),(813,213856219611140),(814,2039908),(815,216055242866692),(816,1992356458997280194564),(817,192970331111500),(818,218254266122244),(819,213858904293420),(820,222652312633348),(821,3318039),(822,486444291267928132),(823,55531042111558),(825,6826110525331380805686),(827,141304358772848),(828,67707151633324070153257056),(829,56631425687559),(830,55528894382125),(832,819252),(833,3320765255823988736044),(834,3350807),(835,391858250309730311),(836,2875675),(839,3318043),(840,3350811),(841,1576329145255452749),(842,702640708921819161),(843,3431477246561202905094),(845,3219749),(846,3252517),(848,3350821),(849,3186983),(851,3252519),(854,3350823),(855,216057927548972),(856,14499402080404399087634),(857,217707194990636),(858,213861052039244),(859,222105241501740),(860,224854020571180),(864,216060075294796),(865,220458121805900),(866,15053047628335000698926),(868,2250764014361342476316),(869,140200551858348),(870,1567305453124837404),(871,4648863265240792809516),(872,54429382639636),(874,3252549),(875,3318085),(877,247720521641435143),(879,3252551),(880,3318087),(881,179771359150084),(882,222657145061452),(883,391858252256043027),(884,6789226065828122886280),(885,224307217989731),(887,47832917008403),(888,33853465129440271045066768),(890,3318097),(891,131948777963561),(894,43985028685829),(895,3318109),(900,3318111),(901,486444288650321940),(906,454900949786730537),(907,65288783381669163501142148),(913,10469482549),(914,7969700589106596216967),(917,18135842856281025699545094),(918,29140279623709),(919,1040457421293019305),(920,32989040254996),(922,1787980734951243780),(931,131951059410985),(936,88859848212345678522023959),(965,454910297111961625),(966,59243416400319521383055493),(967,8855247886883912065045),(968,83568588398613),(969,6826119565518266097749),(970,140203236507823),(972,2576098780501477326252078119567364),(989,22542538678277),(1009,56631157776466),(1010,247606748421128088847904817158),(1011,828761848849604741),(1012,6936804533563372576901),(1013,51682885672982),(1014,69825297276990),(1015,382838957232504857),(1016,382838957366747161),(1017,463909248217432086),(1018,382835107532316694),(1019,2576009637333004807194080471728132),(1020,391843406298685460),(1021,572024230469492798),(1022,572017629976780822),(1023,69825297047574),(1024,15101321420),(1025,423386197889835033),(1026,34088551882774),(1027,50583374045204),(1028,136904097587353),(1029,6936791011218812985484),(1030,10268893316),(1031,1482872),(1032,8302007711854148894856),(1033,60480052568134),(1034,4649007398023202455628),(1035,140202229817494),(1036,1148519072331514006),(1037,454914145604108324),(1038,140200082071702),(1039,136904298913942),(1040,572017632124526614),(1042,69827176415287),(1043,32989040255012),(1044,7010469897823791005838),(1045,3172948079714691497988),(1046,8191061518541202309262),(1047,30240126828564),(1048,2039860),(1049,55529901023268),(1050,140202162692249),(1051,5030592243528567713122289458528404),(1053,68010047053911997807755400),(1054,1013428677844189334),(1055,1148550411634647238),(1056,46733808001044),(1057,572019281996005438),(1058,572010484828921878),(1059,69822679760934),(1060,454896551270432809),(1061,65288783381671362859958405),(1062,45633759518740),(1063,38085295888482371839295534),(1065,2140029502323630850052),(1066,572010484829143110),(1067,55531511914578),(1068,69822679744544),(1069,495452588020785190),(1070,34088551882790),(1071,454917442998018089),(1072,454892702644117542),(1073,51682885673030),(1074,69822679785510),(1075,54431530385428),(1076,302088200883751101919889047596),(1077,90713266470932),(1078,62128917299232),(1079,8301953676907440742550),(1080,572010485164728345),(1081,62128917282848),(1082,62128917282841),(1083,633898146676441616215547707565),(1085,990910679572062229),(1086,91817744195637),(1087,8117553784115428565140),(1088,508960088904769561),(1090,4685909891719534927897),(1091,120411020517526),(1092,43985163067417),(1094,55531511914516),(1095,414377898519330836),(1096,360325356336767013),(1097,8191210155471317213334),(1098,55531042029576),(1099,572013784035156053),(1100,118761685434463),(1101,38487470710809),(1102,201764276387884),(1103,382836208453320729),(1104,67623992074260),(1105,88512363921416),(1106,217709342736460),(1107,436895897662758937),(1108,141304358969456),(1109,141303955308656),(1110,140202498285725),(1111,508962286787174438),(1112,53332488224785),(1113,62126433763345),(1114,140200082071705),(1115,382835108740366361),(1116,71333560125763489279221905),(1117,67404108418090684514402440),(1118,140200350539933),(1119,1121500773102297238),(1120,69825297104947),(1121,572008833883758630),(1122,436895898602676292),(1123,16710443045),(1125,436895898602283028),(1126,702614873888669716),(1127,22542136057876),(1128,436900846605959197),(1129,391858252256043033),(1130,140203706269879),(1131,247715573369208839),(1132,113263389155483),(1133,6715317457704702353462),(1134,38387896282777701094899756),(1135,17593863929861),(1136,30240126844950),(1137,454892702174330888),(1138,47833453846550),(1139,22542136057878),(1140,238708374114467845),(1141,8117414157133615890579),(1143,62870636653085369849487502),(1144,72845455256526777146785932),(1145,999903581619470359),(1146,454892702174330905),(1147,86321730322579),(1148,117110270566547),(1149,140203706269883),(1150,4868332964280174423327107244474504),(1151,140204444410009),(1152,136901949841561),(1153,454896551404675113),(1155,62126567981073),(1156,26391030841369),(1157,60480052420678),(1158,495452589698629654),(1159,62127104794641),(1161,572024230469492830),(1162,66497856833787026402869393),(1163,1013428677844263110),(1164,60480052568102),(1165,109413756493959),(1166,1144046262788087982),(1167,38387490413869084560539692),(1168,55617339674526364237086783),(1169,4685981961960171290686),(1170,77380144799411771631329440),(1171,9445746394417134698656),(1172,77379554476576516559077533),(1173,127004733988935),(1174,140754602934383),(1175,101167352037399),(1176,7969822190145161576581),(1177,972894630654935133),(1179,62126970707985),(1180,127558852329543),(1181,56630687752199),(1182,56631157776406),(1183,1013431976379195542),(1184,56630687973398),(1185,127558852092039),(1186,1085494519158849702),(1187,43985028849681),(1188,828762946817564807),(1189,1040432681274491015),(1190,60480052453414),(1191,8191210148874247389329),(1192,1148541614534877334),(1193,55617339886213690410459230),(1194,572019282331623472),(1195,140202632265839),(1196,8191183131675536392342),(1197,62129655119889),(1199,72846082459336082153635976),(1200,56631627399206),(1201,56631627538470),(1202,532369834232716843631435153543),(1203,140754602934335),(1204,1153061707238981804),(1205,15301517381),(1206,9408924968811891458255),(1207,1153061707239112815),(1208,69825297080375),(1209,3136320334185749331972),(1210,62128917086216),(1211,508960089911697440),(1212,4132561614353581309996),(1213,382843355748802580),(1214,31131979875570177766735876),(1215,118210252177591),(1216,9408956497308086419646),(1217,14646962506250328260612),(1218,69825498669118),(1219,1837530776884428881),(1220,508967237811044429),(1221,144131132672245765),(1223,3173083187703512612868),(1224,1819488887966720044),(1225,9445818460806795624557),(1226,4685972947612547407904),(1227,118207835963539),(1228,118209647976595),(1229,88520954478620),(1230,212944427136656475319624056836),(1231,454889953395154949),(1232,59380406648917),(1233,4021840617514677665836),(1234,118210252169382),(1235,15089819488501457166344),(1236,88520953921552),(1237,69822679752751),(1239,34088551653395),(1240,81919321194564),(1241,53332421550148),(1242,572010485097168925),(1243,572010485097603104),(1244,140754602877111),(1245,391851654649405465),(1246,972895727079120967),(1247,463924642386993193),(1251,454910296977645593),(1252,247725470047715335),(1253,53199119357155448965939336),(1254,1787959290313760772),(1255,80274080784516),(1257,1837521980522930254),(1258,572024229395554366),(1260,118209782145156),(1261,1482836),(1262,30239858483222),(1263,247725470584791078),(1264,56631627227183),(1265,382828510462550021),(1266,59380540940324),(1267,56631426277455),(1268,14967038078),(1269,59380540940356),(1270,55531578957860),(1271,200664764760108),(1272,33853944681723146380099628),(1273,8523595835),(1274,454917444675936324),(1275,56631627014151),(1276,69826370846779),(1277,8892262985418631422092),(1278,222105241526313),(1279,69822209974304),(1280,1153061707239055532),(1281,38386863166017186210103340),(1282,50583642480708),(1283,67103352950408152362049574),(1284,53332488609824),(1285,1153061708514517214),(1286,1148554810352263390),(1287,1824027674583752780),(1288,1783495277937418316),(1289,1004420928631717972),(1290,131400163115070),(1291,140202162454711),(1292,1080987069898653895),(1293,53332622442513),(1294,14462706768234515324934),(1295,122060220317767),(1296,122060219670551),(1297,1040450275608019079),(1298,66498484090639526938181777),(1299,8892267488468502978700),(1300,15053002578593220976646),(1301,53331616104480),(1302,4649007398023202480204),(1303,132503634845865),(1304,77077913394052658443714729),(1305,463924644199129120),(1306,311990209856328229287444906016),(1307,56628540227631),(1308,463901001544548359),(1309,2089231806845254059076751080964100),(1310,56631426162767),(1311,14462814868921438027822),(1312,7674638256168252850309),(1313,77077913394052657503928489),(1314,1148538315999994054),(1315,88255311515560969450618884),(1316,454914145603756037),(1317,1148554810150944999),(1318,53332622385169),(1319,53332622876701),(1320,68010157747887788702957702),(1321,569517707998561897618575900820),(1322,8486515702584237539465),(1323,15101255833),(1324,999917878961954969),(1325,7969961814377993674887),(1326,508966138030718993),(1327,1035946675980648582),(1328,972878684850626695),(1329,1121527164670107745),(1330,56631157776469),(1331,55616491367525793297211525),(1332,91816133959767),(1333,8486358059002946240680),(1334,4132561614353581309989),(1335,1842020078028251140),(1336,28413077566733106960080900),(1337,62126970576913),(1338,972895730301067399),(1339,65288783422205409042309253),(1340,238708374383042582),(1341,53327991848980),(1343,77077913344508114605703313),(1344,9445881516150522241214),(1345,1153061708313141311),(1346,6789163011584847675537),(1348,53330475032593),(1349,69827176546359),(1350,122060287959175),(1351,77379554490089514531528857),(1352,69822679760918),(1353,69822679785494),(1354,17593863946257),(1355,81917643235378),(1356,29140413816852),(1357,34088887230489),(1358,77380661308244735987212496),(1359,32988570296337),(1361,69823015346224),(1362,8302034751047790600349),(1363,572004985123282969),(1364,7584202769),(1365,62129789599785),(1366,83017289097266),(1367,72845344589573134576918664),(1368,53329871110173),(1369,53330475188253),(1370,105009870503965),(1371,7969961801733610045576),(1372,8486502191785355886726),(1373,100616455241791),(1374,90719708946482),(1375,140200014823574),(1376,13503584177088541343783),(1377,126457663250599),(1378,22542404427784),(1379,1040432681274646678),(1380,8302007711854148894868),(1381,828762946816933920),(1382,7969822186296669437985),(1383,1148541614467260566),(1385,13429734144349726933060),(1386,423386197419933718),(1387,1148517422460141725),(1388,86321931657350),(1389,8301958157414907936913),(1390,255032272667680624427061526532),(1391,1837528577726980174),(1392,88859848212345678522023942),(1393,1842018980395655174),(1394,110016271317446433922424869),(1395,69826371084375),(1397,230282539526668469289428901894),(1398,16617114660564635238629881849370001412),(1399,56630687997974),(1400,1040435979876753577),(1401,136901479833663),(1402,62129789739056),(1404,1148550411231936702),(1405,9408956497308086362302),(1406,8560329699376254730374),(1407,6752269527285920596103),(1408,140204444623079),(1409,9445854489604955504793),(1410,9445746396616225054880),(1412,53330340872217),(1413,65288783422205408773832837),(1414,1040432130579177622),(1416,1035946675980648595),(1417,463926291520200745),(1418,3800484172986658922532),(1420,454892702778163205),(1421,55531511930965),(1422,463901001544704022),(1424,250093207523088300872695193606),(1425,56630687506451),(1426,5192910944804581875748044407046296),(1427,33539064520742),(1428,463901001477644326),(1429,60480052543575),(1430,60480052568151),(1431,391843405828882440),(1432,2576145824339438990847552293847044),(1434,4649011904371877331020),(1435,508962289807368260),(1436,62129185644621),(1442,65289927187903518518485139),(1444,26296165952668867930267652),(1445,1148541614467629206),(1446,77379554490082916723589277),(1447,77380144799411770892746909),(1448,62127776063527),(1449,34156213138218936416452684),(1450,8302034716959037333646),(1451,382851053470777349),(1452,382838957635182617),(1453,123709689569425),(1454,53332622811168),(1455,8486263457566811160592),(1456,30829305680793252013326340),(1457,101716167409688),(1458,191870819483724),(1459,1071983720276615337),(1460,9664471121),(1461,30224768984008543076139012),(1462,17531416839961858464342022),(1463,572017632325853246),(1464,1819487238497837088),(1465,53332153065540),(1466,999917878961954963),(1467,454892702778335252),(1468,8560118009301034123397),(1469,954848886466486293),(1470,3984951630218375176245),(1471,69824827506767),(1473,454896551270432813),(1474,1044962121572753543),(1476,1783478785128718412),(1477,13503521126143398363185),(1478,27203967239140392348729348),(1479,130857386434599),(1480,391847256133115929),(1482,454892702644117512),(1483,968375087236694169),(1484,7969822190145161552008),(1485,463904850171043881),(1486,382835107062530056),(1487,463901001410486280),(1488,65289853400915678338285701),(1489,423386197419933721),(1490,391843405828792327),(1492,7969822190145161560211),(1493,65289927187904618030112904),(1495,28715308994614063085436932),(1496,77379554490085665703985309),(1498,1328595429071634469),(1499,56631426146372),(1500,279808000370424894123485380652),(1502,7932928701997742456968),(1503,572019281996030000),(1504,224854221955118),(1505,572013783833829438),(1506,101167352037529),(1507,31131795439656287464644612),(1508,1035949974583173326),(1509,1035951623850614990),(1510,463926292661051433),(1511,100616454529047),(1512,122602056810576),(1513,53330475089945),(1514,161082346160172),(1515,122060220711095),(1516,26391030824985),(1517,25691666153874806527926278),(1518,238717171012993045),(1519,55531176370196),(1520,454911396824915993),(1521,255045269358156281734655688708),(1522,60480052510807),(1523,29017651170520610153996316),(1524,382843355748802585),(1525,34156176249234388490338350),(1526,55531042127892),(1527,1787959290313760777),(1528,17531453733450004876681220),(1529,247715573369307155),(1530,34088820334630),(1531,140203706269759),(1532,454910295635566617),(1533,8302003224201131196573),(1534,14905203422929881440260),(1535,69825901322327),(1536,25993897608793307228454916),(1537,2140043011473245519876),(1538,55528357437448),(1539,727939876666328871027303718935),(1540,454917444138770437),(1542,53331481591816),(1543,14646962510098753290244),(1544,2271751207637107473953484406128649),(1545,8523726907),(1546,43985028849689),(1547,143617668984422448746939432964),(1548,62129655382057),(1549,62126568210473),(1551,855784546662424726),(1552,62126568210477),(1553,508967236401504301),(1554,436895898468458528),(1555,30829748429675369062522886),(1556,1013431976379195575),(1557,222109872152620),(1560,8117540287059636330629),(1563,238713322386726929),(1564,67627347927078),(1565,1044962120432017543),(1568,53332488618013),(1569,508950742586228783),(1570,14647106637931078631428),(1571,2287666511357753499685),(1573,279256165937225769),(1574,14942110420226847948804),(1575,508950742452011053),(1576,8486502191234995634310),(1577,53332018634781),(1578,999917329071677590),(1579,3726656680788855595061),(1580,14647097629632178044934),(1581,391835709247488007),(1582,12147400773),(1583,62128782958640),(1584,62126567923729),(1587,99511977025618),(1588,463918595878076423),(1589,123616465476733266517180420),(1591,6125021676485269176348),(1593,441403896880578610),(1594,3542193746400837730332),(1597,9408924968811890999441),(1598,1148550411634614455),(1601,69826371149886),(1606,722988116472113698553806782468),(1607,382836208453361669),(1608,27204041026120539034501124),(1609,101716972716056),(1610,15944596488200),(1611,98961750958101),(1612,454892702174257172),(1613,10469253145),(1614,15053115172981817532478),(1615,62129655373895),(1616,7305658334849832984711),(1623,29140078370836),(1627,314465787666564103333518753820)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2708329,get4 s2708329 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2708329 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xea4242801307d5 0x17ce1d48b8c8a8b 0xfa4162840318e9 0x114437e46298902) (w 0x1ca41d785cb090a 0x1a9435686c10cbe 0x10942b9829b0442 0x46c31d88c30c46)) (q (w 0xec01f8373104a 0x7c3f584710922 0x4e409f800e875f 0x32c06d838a8d53) (w 0x1be656387d68ddb 0x9dc37ec26f0739 0x27b41f781f3029a 0x12041fb86990806))) (q (q (w 0xc1c3e986ed0cb6 0x11c406580db079a 0x184c2848507007e 0x1d94132801f0eca) (w 0x1212132c471092a 0xcfc35847018be6 0x18cc31686090732 0x301c40985570d4a)) (q (w 0x11c40a487d30fae 0x1c04089848f007e 0x2b1c3b28113022e 0x43c3d387930c26) (w 0x141c063847104ca 0x1302132c01f0a12 0x14242838503007e 0xcfe00f83730dde)))) (q (q (q (w 0x18a2260c40307d1 0x141c28184710be6 0x123c1b986ef0a12 0x99419f801f023a) (w 0x1bbc19f811d0e02 0x141c238826506e6 0x1d72132c01f0a12 0x18da314c75f0e5e)) (q (w 0x4bc3d3462d8b82 0xcc41f7805302c6 0x1ac64cd8c750806 0xf3424a803307d5) (w 0x11fc3588697079b 0x1424283850308e2 0x319c13280c7003e 0x3174242426588e2))) (q (q (w 0x99623882650d2f 0x99423880c50d2d 0x12141628b4884cb 0x1bbc23885f30a8a) (w 0x123c08e801f06e6 0x141c2848265067e 0x1be43d34265803e 0x1fac1e5810f0ce6)) (q (w 0x99406384710922 0x31e3cb8265075e 0x996397891d16cd 0x100c1f780530dd1) (w 0x31407180071336 0x31c23883cd090a 0xcac00f85070a06 0x1e442424007828e))))) (q (q (q (q (w 0x1e9a162c0c708e2 0x11c424082c5000e 0x38c4cd8162800f 0x1c3c442c5818a) (w 0x224c1354007807e 0x17a422f433f8102 0xcc0df863307da 0x9e424a818d072e)) (q (w 0xc1c0ba827b04de 0xb9c17281f50be6 0x11c41ae85b505f6 0x11fc28180c7007e) (w 0x1b0c34686c10de6 0x141c20383f70d42 0xe9c1d4801f0a12 0x141c203850318ea))) (q (q (w 0x1c0bac01f0a12 0x5dc04081b0831b 0xe7c4b5800f05da 0x1f6c0eb8aff025e) (w 0x2d7a13cc0750ef6 0x116c33d874304ca 0xfb413c85e51662 0x2a141838053092a)) (q (w 0x34407182c515c6 0x18ac2388807018a 0x25640a380c7003e 0xea419581d7025e) (w 0xe841fb83a70742 0x1c0c6850309f6 0x99600f85070a12 0x314071899b106d)))) (q (q (q (w 0x9940978175100e 0x185c246847b0656 0x1c00f8503018e 0x2ec3b240078f4e) (w 0x1c0638471031a 0x1212003c03f0f12 0x31c23887eb054e 0xb9c4344175800e)) (q (w 0x188c575866106b6 0x11c465b8be706ea 0xea44f9803b080e 0x2b9a0c6c3cb074e) (w 0x2f9c1ba8a6f0d8a 0xea42038cb7031a 0xd0c0e642658796 0xea401d840709b6))) (q (q (w 0xbec13d85ec839b 0x5543cc838f0722 0x32dc0c682650226 0xf845bf83e3039a) (w 0x101c23f801f0752 0x1fac23884910076 0x14c40c6c0c7000e 0x82c12b41cd82ea)) (q (w 0x7d417c426596f2 0x1984350835b05ce 0xfc0c689d315d6 0x1fac01d847f018e) (w 0x7c5bf83a70752 0x63600384710922 0x18a213cc14702ea 0xf2c33c84d714e2)))))) (q (q (q (q (q (w 0x11c42488b7f0786 0x9e420383a9074e 0x7c0038175039a 0x1e7c26b8306854f) (w 0x1fac0898491039a 0x5d415382790eaa 0x1faa0bac00708e2 0x120c05d80070b92)) (q (w 0x2ee063817508e2 0x31c0c68bdb0909 0x11c4248803b04c6 0x5d600380bb0fd6) (w 0x31c0ba8bdb0905 0x11c4248803b04c6 0x1e00380bb0fd6 0xbdc05dc27703e9))) (q (q (w 0x2df45c1417585f2 0x1abc56f86090dd6 0x1ab414b863106ee 0x88c188830f0d4a) (w 0xb8c238848f0796 0x13041fb418d8a12 0x151408d838b0be6 0x61c01f818d092a)) (q (w 0x141c063800708e2 0x1c1d7801f0a12 0x141c28485f2807f 0x3440c38481003e) (w 0x1c238803f0906 0x1e00383af018e 0xc7a00fc12f1591 0x2bf42c3403f8102)))) (q (q (q (w 0x24742c140c78b2e 0x6364078796830f 0x12cc0b341cd800e 0x1c3ef422383ba) (w 0x9e628187ea84c7 0x160a153c2b50365 0x22f413542c58baa 0xc1e0e588b085db)) (q (w 0x6d21a1c46d0aa9 0x4b440843af854a 0x194c31043cd80de 0x10ec38b44038b3a) (w 0x176c525443b83ae 0x1bc00744818b2e 0x1bc06344db80ea 0x172602981508a8b))) (q (q (w 0x9fc06380090415 0xff2105c25b04ba 0x1756275827f89e6 0xbb2304cb5116c1) (w 0x192a176c365122a 0x71454a45dd8bba 0x18c602b81508c53 0x15141054661822e)) (q (w 0x2bbc3eb8597045a 0x2cb22a2c2ef091a 0x2c343eb86738b72 0x1f843d38545021e) (w 0x75c585843a8a8b 0x15141718a970877 0x136a2a2c1cd0966 0x12cc0b5822301da))))) (q (q (q (q (w 0x77453b880d03ba 0x73425985450e46 0x15162db85848447 0x11c433cc96b0909) (w 0x88c3b2869781ba 0x98c32786530fb6 0x1a5c0e64223839a 0x2a9c3d346978eca)) (q (w 0x1e9c55387648d63 0x1f84111832d0666 0x1f4c131864f039a 0x1ba62ec83dc8447) (w 0x1bae0da82b50c95 0x31a379c20d0621 0x744bd40c7845a 0x98c30582228df3))) (q (q (w 0x1c060e585408447 0x1f5a383c91b001d 0x140c0978ac714ca 0xccc11187cb0fc2) (w 0xf2c337470f84c6 0x4bc56387d708ae 0x88c3e5870f1152 0x1c3e13183330fa6)) (q (w 0x12145718b7313a5 0x1e9c23883a701ce 0x1c462388857039a 0x1f4c11187cb0e1e) (w 0xd42bc42238d2e 0x182c111469787d6 0xa8c11c422384c6 0x121211cc25f04b6)))) (q (q (q (w 0xe04449455f8abe 0x1c4e0e288b28e1f 0x155238bc3830645 0x182c33c472f88ce) (w 0x26c421d467988e2 0x12cc310859b12d6 0x88c23887650666 0x250c105443b84c6)) (q (w 0x165c196822d018e 0x82e0bd8194818f 0x19e2063c60b018d 0x98c0e6843b01ba) (w 0x43c27d87ea8877 0x166e1c3881d0c8a 0x1f5c21d88970f95 0x7341778263018e))) (q (q (w 0xccc2cd40c7891a 0x31c3f0822304c6 0x1c443e540c78eca 0x98c32e80c70876) (w 0x98c32e81cd17c2 0x88e1e18544818f 0x10ee1b982e31559 0x244a2a2c1cb1435)) (q (w 0x241a2cdc5070c46 0xe8463a46798396 0x882388c4850906 0xc3c18886a506e2) (w 0x1d4e04a826a8e67 0x1d9e16c82d304d5 0x29723b4c2cf1545 0xdb44c8477f859e))))))) (q (q (q (q (q (q (w 0x1e0e1a9819a8f03 0xbea3c2c0810645 0xb8c2da4787802a 0x1e662288c748f27) (w 0x882411c4b30aa5 0x7a43fb4825976a 0x20de08e8c688fef 0x251a41cc3731735)) (q (w 0x474249485188b2 0x61e0c3858690af 0x21a644f80bb0fe1 0x88a43cc1bb0ee1) (w 0xe043654223841a 0x1b2e04081b48703 0x220e5b9811f1641 0x222e197812f02d5))) (q (q (w 0x22ba449c6690515 0x10144d14897841e 0x22a61078864880b 0x233a458c05502a5) (w 0xb9434148b38392 0x16410c8248917b 0x8c611887169193 0xa2a38bc20d1211)) (q (w 0x16ec5dc48ed8582 0x244602c8248920b 0x128a49ac1e50d6d 0x129c52c49438a42) (w 0x6461958190928f 0x2fea4aec1d918f5 0x9d44f8498d83a6 0x26b610d8b289323)))) (q (q (q (w 0x2cba4d8c1eb1629 0x137c2a049c180ce 0x101620285ea9387 0x27160e2806302a9) (w 0x17a24e8c3331605 0x253c19f49d784fa 0x22742e7494f8102 0x22760bd81b08b9f)) (q (w 0x1d3a4f8c1e905f1 0xa2a50dc1c30392 0x225e44b88af189a 0x177629683890bb9) (w 0x154252ec07102c9 0x38c3b54a7788c6 0x2a1e071877494fb 0x1fea1d7c3af069d))) (q (q (w 0xe3c4504a959872 0x230c111863a9143 0x134a111c50310aa 0x24e442a417f82fe) (w 0x24e617382f890ab 0x9a54bc113029d 0x2a862b782fb03e2 0x27f2553cc2b0731)) (q (w 0xaec4ff4aad86aa 0xe64476839a9593 0x18b2568cc2b11db 0x40c0cd462d86ea) (w 0x2d6c0554adf8106 0x6540d1c17b0346 0x2ba604b81b495cf 0x10cc0574aeb8a3a))))) (q (q (q (q (w 0x9aa57bc097036a 0x2f3c1cc42a5854a 0x30aa57ec1bb098a 0xd7457e4aff8592) (w 0x16dc324858495fb 0x17fc3f6863506d6 0x68a324c50310aa 0x2a820d1c08303a6)) (q (w 0xd7c35b48558516 0x2bfc1ce4b0386ae 0xd8435b4aff8732 0xeac419435986b2) (w 0x2fa1b0c1f11632 0x2ce4452483385ce 0x2c1e249873508ee 0x2b4457f82610515))) (q (q (w 0xbda568c66904c3 0x24ac4104aff85ca 0x11e45b04b0b892e 0x9dc19e8c26961b) (w 0x2cbc3988297174a 0xb8c4178b910622 0x3d44754b0f8232 0x124c1bc8b0c81eb)) (q (w 0x200e08c880315aa 0x1bf61ad86fd05f5 0x88e28187ed0445 0x21b2475c03d092d) (w 0xe62586c1c90a06 0x5245684b158392 0x2c5e06480d9022e 0xfbc1f683a31921)))) (q (q (q (w 0x53402b8ad0963f 0x2c8602b815295a3 0xeca31fc65f0c7d 0x10041f546d38da6) (w 0x22c608b88b09653 0x2112590c1171641 0x79457648458232 0x23ac4014b2f83d6)) (q (w 0x92a401c11915aa 0xdbc4fe48eb97ba 0x2cba56ac39d0732 0x7943594b2f85c6) (w 0x11dc2494b3185ea 0x3a2283c5070927 0x2172599c65b0cea 0xb345584b39841e))) (q (q (w 0x2cee04980aa9563 0xbea4e4c11d1391 0x1b1243dc71510f6 0x37c33446c58d72) (w 0x20621acc359019a 0xb8c58e4819825e 0x6d259fc119167b 0x25457b81ad0a5e)) (q (w 0x29a6534831c8a5f 0x161a57bc0d502a9 0x35439846f38de6 0x2bde0dd8af69683) (w 0x5422f1c5e30bed 0x2dfc46e4b43818a 0x2d265818b70968f 0x113c270c4e10a81)))))) (q (q (q (q (q (w 0xdc415d839a96bf 0x1945624b499692 0x2d9e16b826a958b 0x244e48985ff0fc5) (w 0x1e02367c29f0d9d 0x2dce1ce83990592 0x139a270c45309c1 0x1745374b6596ca)) (q (w 0x262e02e898a96fb 0x125202ec05d11d1 0x111c29f449588f2 0xd7c161839c96ff) (w 0x18d414f85ca9703 0x2e0e2ff87ed0b97 0x2e1e27e84d90a79 0x261a16bc2d70a5d))) (q (q (w 0x136629f853d09b2 0x2c0a297c0df06c1 0x2e363728b7303da 0x3112583c3c5160d) (w 0xa6c51f4b938236 0x28fe59689630d82 0xeca5d2cb0316e5 0x2e9e1f683e9002e)) (q (w 0x2e225d6c36d0d5d 0x12525d3cba70daa 0xe8c5c486651726 0xf2c49d83e90756) (w 0x197c23c86e68747 0x1bca24ac0690ce2 0x1252247c3c3091e 0x24ec1f483ed002e)))) (q (q (q (w 0xa2c5b944958796 0x13845c646e78dca 0x255e4ab85748de7 0x2daa57ec0d515f9) (w 0x1bf417d82e7022e 0xd7406a82f7029e 0x1e1e3c3815496d7 0x2dae1ae80d516d6)) (q (w 0x19a25c6c3cb1135 0xdbc4fe80d3152e 0x2a5e0dd8399073a 0xc8a5d9c0d31605) (w 0x2e4c51c4bb5827e 0xdb43c086b30cd2 0x45c1e984969773 0xf2c5918be29777))) (q (q (w 0x2dae0dd8b6a979f 0xf4e08b83d31219 0x26ec4868633092d 0x17c1f549bb8232) (w 0x2cd4381865f074a 0x125c23b84290a1a 0x46449d88d3121a 0x237a1d2cb230796)) (q (w 0x1a94355865f01a6 0x15962b286c88a1b 0x2f6e1b783570731 0x233a583cb07092d) (w 0x237c3344bdd8376 0x8cc5da48df81a6 0x2ed646f86b68467 0x21225f0c0b51665))))) (q (q (q (q (w 0x244a5f1cb7706b2 0x199c35d4be78a06 0xd5417a4bfb85a2 0x2d8435281f10d5e) (w 0xc3c08e867d0442 0x301e171885d0dde 0xc6a605c1eb085d 0x129424d4c1d9586)) (q (w 0x2b3e09b8ace985b 0x18ea30dc1cb0c35 0x127c1b58c2f89f6 0x21342414c338636) (w 0x305e1078c16909b 0x194e3e586530fb5 0x28f420f86030921 0x30d61d48484947b))) (q (q (w 0xfb261eca8d07bd 0x3002510c1531442 0xbdc019805f05c6 0x30da600c14f02aa) (w 0x13c1914c37837e 0x3116031873c987f 0x15424f5c3a713d5 0x16fc31d4c498a32)) (q (w 0x13b44564c4d8a0a 0x17641eb858098bb 0x54c009814e98c7 0x20fc027822498cb) (w 0x319e13b8244809f 0x120c019801712e5 0x31a60a78155090e 0x54c01a80370af1)))) (q (q (q (w 0x4f40614c6d93ee 0x31de4ee839a98e3 0x54c174803510a5 0x31dc187831318ca) (w 0x195c2fd42e9935e 0x16aa521c5951486 0x26222d5c6b90e3a 0x28343f0445388a6)) (q (w 0x302c3018bec9313 0x130620384c0941b 0x2672331c6630a15 0x319617180d101ca) (w 0x316263bc52b0dd5 0x11d42414c5981a2 0x31ee21883de98f3 0x283263fc37713f1))) (q (q (w 0x13c42454c8181ba 0x24fe28b893e990b 0x2422643c40f0a9d 0x13a42a74c89842e) (w 0x32460a18abe9917 0x253a5f8c2c117e1 0x12a424d4ca38286 0x12ac098883c994b)) (q (w 0x329e29584a2907b 0x19a24ebc2c913ad 0x1782654c0cb01b6 0x32ae2c38581055e) (w 0x64a656c0671739 0x3144994cb1810e 0x2cae2dc8b2a9267 0x2a32642c4af1909)))))))) (q (q (q (q (q (q (q (w 0x19445054cb38a2a 0xbdc07281f4996b 0x32de1aa82e505ea 0x4a4099c133001d) (w 0x16d407188408253 0x32ee064865e9973 0x2f3e02f8057179d 0x2bd265ec5010dc9)) (q (w 0x10dc0544cbf859a 0x10fc24d4cc18162 0xe40a9443f8b02 0x13b41fe458180ae) (w 0xf5c48b4cc389ea 0x29e60de8a78922f 0xe72397c4ef0e5d 0x235a13ac27d04ea))) (q (q (w 0xb0c5ec48d780ae 0x6541a6819a998b 0x331e20083b2869b 0x8e23ccc4490f31) (w 0x1e32025c25b0096 0x3ec6424cc98772 0x9c413782fa990b 0x333609584a09997)) (q (w 0x2b1a1a1c1e10685 0x4ec0074ac78286 0x154a09dc49f0282 0x14546598ca518f6) (w 0x9bc4f245158952 0xfba659c5a712aa 0xf6c53a4ccf80be 0x13cc206855094eb)))) (q (q (q (w 0x105c01280b099a3 0x179a1e0c3bb0782 0x9a41324cd388ae 0x250e1e1894284cb) (w 0x1992522cc3d1489 0xf7261ec05f00ae 0x192a1eec83f009e 0x10c429342a7854e)) (q (w 0x248e2dc89228a4f 0x25e42d485c713dd 0x31342e08bea93df 0x158c2b3827b13de) (w 0x28e633d8a3893df 0x12125f5c09707f9 0x33560fb83a90032 0x18e2462c3a11189))) (q (q (w 0x10941f445cb8b96 0x335e28284470c6a 0xfa41f7803707a9 0x328e0e88ca299b3) (w 0x336e28284470a75 0x30c266ec13d0641 0x3ec41d4c3181fe 0x265e0be89969077)) (q (w 0x82a66fc3731629 0x15841cd420b89da 0x9c41cd45619856 0xdcc1748cdf19c3) (w 0x24c0564ce38392 0x339e13882e899cb 0x1532496c6591259 0x13045b2454d83be))))) (q (q (q (q (w 0x33ae1b98a8899d3 0x214a159c2b30bc1 0x17862ab89e118da 0xef601484170779) (w 0x105e3c483330ec9 0x28f2429c0d91975 0xa0415249e1883a 0x5441742a58696)) (q (w 0x1d2a1a5c8e901b2 0x1c3df4a3d83b2 0x160a676c7b51977 0xf6c61d42b38566) (w 0xf9c45185509877 0x2d522a8c889088a 0x252a451c17b0a26 0x32fc3e54b55828a))) (q (q (w 0x1a0a65fc7db0f12 0x204a5edcbdb16be 0x29fa560c9611582 0x5241cc4a7f83be) (w 0xc3c142831099df 0x32a423a8bec850b 0x17c34c869f0cb6 0x14646144cf180ae)) (q (w 0x202629188089853 0x20ea575c1d915d5 0x14b41ca483b895e 0x33260818cc8872b) (w 0x253a21fc3d7087d 0xe9c40d494f83a2 0x24e606489389037 0x30d2529c43914a5)))) (q (q (q (w 0x19c5e74c3581ca 0x1bce0e186f2979f 0x20fa64bcc970ec9 0x147c65a4cf38786) (w 0x30962278c24996b 0x15c1c586ed17e5 0xba67ac9a700be 0x10341a6819b0506)) (q (w 0x277c1224283881e 0x2a3e2758a8e93bf 0x249a546c5171519 0x179a643c519190e) (w 0x3744e24cf78b56 0xa5c14f857a99f3 0xfb466383ea99f7 0x4bc40e87e0998f))) (q (q (w 0x227267ec263065e 0x34062928cff839e 0x604003849d0f7d 0x3dc07d800f0f6a) (w 0x340e0d8817702ca 0x60400384a30f7d 0x3dc07d800f0f6a 0x14045b24d059a02)) (q (w 0x72c29f854109fa 0x1ed441d87cb16d2 0xffc25187bf018e 0x60404d83fd0e96) (w 0x5e40c181b50126 0x1f5a683c1b119fe 0x72c29f8a310746 0x191c3a58b690cb2)))))) (q (q (q (q (q (w 0xff42218097086e 0xee41da82890fa6 0x22c0fd802f0912 0x1f2c06387b50c2e) (w 0x23427a834c8747 0xe8c135809d07fa 0x6d406387b51076 0xcc467f81791a06)) (q (w 0x341c007814716c6 0xe8e0d8817702c6 0x1d2c5b484d50e01 0xee61348095069a) (w 0xee404f87670161 0xff43e5808d0506 0xe8c3df83950956 0x5dc0da8d07001e))) (q (q (w 0x33fc0d881791a06 0xf021d1c1630662 0xa0c1db809f0ece 0xbc00483f9076a) (w 0xa0e135808b03f6 0x15041cc84d50f05 0x25c3a58b690396 0x9ac045828307fa)) (q (w 0x12bc2558cec8507 0xdcc14187cb076f 0x33fc0da83a30fc2 0x5940a38b6302f2) (w 0x58c19883330fbe 0xa0e0d8817709b6 0xd3427983b90f95 0x9a404e83fd011a)))) (q (q (q (w 0xcc467f81b50506 0x6c40bb84db02c6 0x19e45a687ca813b 0x178a141c7db0caa) (w 0x16c451786571486 0xe62141c26b0506 0xdcc141840f0f06 0x51c5b183a30fc2)) (q (w 0x33fc04d83fd011e 0x72c0bc809904d6 0xccc3ef83b70f96 0x1d2c26d816302ca) (w 0x5dc04e800f0126 0x2da047c1b50362 0x72c3f081e306e6 0x340c0b08d0505f2))) (q (q (w 0x33fc02380c509b6 0x5e40da80930e96 0x3c0c887a705c6 0x1e5c0d8817701ee) (w 0x1efa023c08f01f2 0x5ac2568099818e 0x51c02387df082e 0x3ec3da84db0476)) (q (w 0x11e0d88177011e 0x1f7c20b84b31021 0x1f2c41e87bf000e 0x3c3da8181008e) (w 0x136c04780f701f6 0x5dc67f81470476 0x1da2023c1b102f2 0x193c32987e106ba))))) (q (q (q (q (w 0x144c645408f8a62 0x1f4c5fc87b48137 0x1fd204ec60b0c1a 0x145c21885530372) (w 0x153c494827e816f 0x2dc4e2874b03be 0x274391864f01ba 0x32942548951021e)) (q (w 0x18343da409d8a2e 0xff204ec09d016f 0x208c20785271012 0x12a428b864f0a9e) (w 0x3de3b281d70eca 0x27607b809d1061 0x151a07bca731479 0x153c58285550a22))) (q (q (w 0x121c23884d50f7e 0x1f4c30c861f17da 0x16743ed80f701ba 0x18343da860b12d6) (w 0x29cc3a541819062 0x1f6c305896b0302 0x60630687b50b3a 0x1d920c8c10f103d)) (q (w 0x2640c0828394ae 0x136a0c0c60d0f6a 0x7741d1c16d024e 0x325c3bd84170966) (w 0x203c06280e301ba 0x18343da88310c2e 0xccc1d143b78f12 0x21ac02543a38966)))) (q (q (q (w 0xee62b6830305c6 0x17241dc81430f4d 0x2bbc3df84a90302 0xe8c3b2860d0f6a) (w 0x14545e543a39062 0x12a42b683a30c3a 0x18343da8aef0f7e 0xee657787be8747)) (q (w 0xf0630687b50952 0x1e9a1dcc3b90f69 0x4dc3bd874b011e 0x3dc3b281dd03c2) (w 0x23e41885310ca6 0x23c4e887f50ec9 0x25ac1d181b90772 0x18343da860b1062))) (q (q (w 0x23e1db87890302 0x4d4007802b0095 0x12cc0ab83b9026e 0x6043068765082e) (w 0x23c060856d0f12 0x15b40a182388097 0x145449483fc81ef 0x3dc30e81d3190e)) (q (w 0x60430683c10772 0x24010802b0ada 0x12c0a3807f0212 0x185c407808f0182) (w 0x20c2025c7890c1a 0x1fe04e87e11526 0x8b457884030565 0x245c03f87a7065a))))))) (q (q (q (q (q (q (w 0x1fe0c084a9013a 0x1f4c03f8bdf0f7d 0x1f5c30687b50c16 0x207c3c483b70096) (w 0x1ed406387888097 0x12e02587bf0c1a 0x1ed402581910131 0x2b9a025c7890c1a)) (q (w 0x1e9a03fc0830206 0x4c40b5408f9852 0x71416788588133 0x3de031874a8183) (w 0x203a084c96b07dd 0xa2c38a41578c2e 0x121406886691152 0x39c61a865d074e))) (q (q (w 0x12c23881570f2e 0x55e1668b9481cf 0xff2073c0e7016d 0x38c5f6418189de) (w 0x103c1fe8a8f0ef6 0x20c4411854f086a 0x1f4c04e87bf08e2 0x75c25986410c16)) (q (w 0xff204ec0b70a3e 0x202464389270862 0x6460eb84b3107a 0x8e619780e70f4d) (w 0x1f5c498894b00f1 0x1e9c489812f1116 0x12cc025823b01ce 0x1f843df823903ae)))) (q (q (q (w 0x153c27d8191013a 0x119c234840f0fb6 0x197203cc1d70966 0xff458284d51636) (w 0x12cc30687b500f2 0x1e60c887bf03ae 0x1efc04e80e70fc1 0x29c04f409d8322)) (q (w 0x222c4ac81af0216 0x4bc197860f003e 0x133c04d809d0f4e 0x1e41fd8513151e) (w 0x201a03cc1d70966 0x13cc3bd84d501c6 0x13bc0c887bf0f6a 0x208c289851d07fa))) (q (q (w 0x12cc0eb80790aaa 0x119c1fe40799062 0x27e09887be813b 0x1e9c053c0e70f7d) (w 0x1e432787e1025e 0x29c40f80e78262 0x29e03c864f0fc2 0x646197894902d5)) (q (w 0x3c0768723072d 0xb340b389310322 0xcbc21681d7065e 0x194c25980a70f4e) (w 0x39c025853100f2 0x13a40c040799062 0x12c6408830814f 0x2dc3e980790eca))))) (q (q (q (q (w 0x1e661487be8097 0x134a025c60b0095 0x1d2a073c17b09d6 0x15cc4104181838e) (w 0x2a440589ce8323 0x5e409380c2838f 0x254049826b001e 0x20b211cc08701f2)) (q (w 0x5ec0cb84cd101a 0x8e4057846507fa 0x71e07c81c70112 0x3e440682ff02c5) (w 0xbf401742b383aa 0x103c206819b0566 0x185427b43a383aa 0x10cc0da82a50336))) (q (q (w 0x20a21dbc1d507fa 0xedc0bd8193054a 0x185c0b183350746 0x2ac05485310606) (w 0x133427b43a383aa 0x128a1dbc199035e 0xeda1dcc4330862 0xdc459c43b791b2)) (q (w 0x11ac3ed8c190b56 0x1efc1dc83b707fe 0xd4c1aa835b084e 0x1e5c3da8731000e) (w 0x1e2406280f901f6 0x75405584450a62 0x81420a43a38746 0x5e40bd826b07fa)))) (q (q (q (w 0x202c0c9819b001e 0x6a4023420586ca 0x27a425a41a9834e 0xae41528aa30362) (w 0x59420784f50162 0x64c1a981950c2e 0x1c63242a583aa 0xdac402885d0072)) (q (w 0x82c26687b5008e 0xd4c39882a507fa 0xcd40d48193032a 0x51c0b182050f2e) (w 0x24c04b809503aa 0x1efa023c3030c2e 0xdcc0d88b2f13d2 0x311c1b5837106da))) (q (q (w 0x1e5c39888270032 0x5dc0c9835306ca 0x1dc00787890166 0x754298804700e2) (w 0x98a023c093012a 0xd6c5ea41a98096 0x3a152c175040b 0x98a1dbc0fd01de)) (q (w 0x34444b43b98c16 0xb8c4248b7701ca 0x1e5c3c483b90fa6 0x29944628b888773) (w 0xb8c3c48b1d1726 0x7a423881a90f96 0x28dc5dc43c18f12 0xf061e087968807)))))) (q (q (q (q (q (w 0x19a4413835b0f01 0x2e6c17c840f81ca 0x1e5c17188370f12 0x2c721e0c3c108e2) (w 0xb8c3c483c10236 0x34417c43c18f2e 0x140c4c4441585c6 0x98c0d487cb09f6)) (q (w 0x1f842db8b6e8867 0x218c1e185890b0a 0x98c2c981a90f96 0x1fac106830b0866) (w 0xc3221bc7d70866 0x10dc41782e3081e 0x10cc2388857082a 0xee43ed83c10fae))) (q (q (w 0x1e2413188c70f2e 0xee61318617101e 0xa9a104c4d50411 0x3e446642a782f6) (w 0x174453143c1818a 0x10562928644881f 0x1f845808aef0fad 0x6a43e5827904c6)) (q (w 0x121408f820084f3 0x98c238860b12d6 0x9e43c481cd0772 0x11c41d388828403) (w 0x1e243e981a90f96 0xee467e87a684f3 0x10de65789a28867 0xf2c44084330ec9)))) (q (q (q (w 0x98c13c858f0fae 0x1f2c10087db0f12 0x110e13188310352 0x9e42c78be70fad) (w 0x6a43e58443039a 0x73610087db04c6 0x1f6c0d48be70f95 0x2bcc50a42798402)) (q (w 0x325c459444394c6 0x9e43eb84430eca 0x1e9c13185030c1e 0x1e240d487cb0772) (w 0x161c3eb4263839a 0x24241e183cb041a 0x8043ed82cd1102 0x1e240d487cb039a))) (q (q (w 0x98c21941a98eca 0x20ba063c0c70352 0x3a0d4c82706b2 0x1f6a0e6c07100d6) (w 0x2e2426c420195ea 0x4d4095800e84c7 0x11e02383a284f3 0x2f0a1d1c1d516d1)) (q (w 0xee61e585031242 0x1502219c7350d65 0x70c5278b5f145a 0xf043bd847309be) (w 0x18543da80c701f2 0x14fc4d98a348887 0x184c0e5896b184a 0x110c542874b16d2))))) (q (q (q (q (w 0x1ed406387bf0262 0xd4c10444678c2a 0x2dc429e81d50ef6 0x1b9440a874b1692) (w 0x25ac4d98a2b10a2 0x1ed46128789018e 0x18ac23386130c2a 0x732104c3690f4e)) (q (w 0x1d2c3bd84679332 0x6e40e581c302c6 0x31c3df81310412 0x18ac22186150f6a) (w 0x1ed4063809e8413 0x67424f409f8c2a 0x1efc0b484db0186 0xcc430a87b5018e))) (q (q (w 0x1ed406387bf0262 0x2d1426d419d8c2a 0x31c3df819d02da 0x67619886150f6a) (w 0x1dc5b486130211 0x2ef430a87b500a6 0x18543da80c70f7e 0x270c3bd41098662)) (q (w 0x6e454281cf16d2 0xcc408486150f6a 0x12ac3e5810902b2 0x1ed406387bf033a) (w 0xe8c2a041098c2a 0x18543da84df0372 0x56608480f90ef6 0x5740ac83cd0f95)))) (q (q (q (w 0x3f4077800f0662 0x8243e541598212 0x9e40ac816b0956 0x3bc26d833101fa) (w 0x1ed406387bf0212 0x11d42f9415d8c2a 0x121c66d819d88e6 0x137c0ae87e10782)) (q (w 0x5640b584ab0f96 0x9e426d800f0062 0x3e407e80ef0ef6 0x1efc1988109018a) (w 0x3be30a87b5018e 0x3f6243819d0905 0x7343a58b690e01 0x336c07e80c502c6))) (q (q (w 0x4d4018800d0fc2 0x18543da80c70f7e 0x5ac28c80408213 0x4d408487cb0956) (w 0x18543da80c70f7e 0x1dec26f87ca8083 0x58c0b580f90956 0x18543da80c70f7e)) (q (w 0x25143a382008213 0x5661e384250fae 0x1a8436f8c8d07a9 0xea40ac89d3114a) (w 0x21441f6896b074e 0x31c26b84dd16d2 0x20f43e541598e96 0x10c19087a702b2))))))))) (q (q (q (q (q (q (q (q (w 0x42402981cd008a 0x3bc3c482ef0082 0x1efc09a8031001a 0x10630a87b5018e) (w 0x42625585190275 0x1420acca890f96 0x83410b87d707b6 0xdcc06387bf1186)) (q (w 0xacc0e38a1882bb 0xaac209809100a2 0x6d405780a904d2 0x13ec04983af069e) (w 0x734193813502ba 0x241b981590e96 0x31c3df80ef0f12 0x324c00686150f6a))) (q (q (w 0x4243f08041028e 0x1ed406387bf0012 0x127c3df40098c2a 0x3630a87b5018e) (w 0x1f6c0e6845b0e95 0x1f4c2f9858d0166 0xfb444a83eb0842 0x162c2db858300a6)) (q (w 0x85c2db87d702ca 0x18ec3118039041a 0x13ec31c87ff1186 0x1e2400483b7001a) (w 0xdcc30a87b501de 0x2e045ed400d8fc2 0x293c0e185051592 0x73404180468083)))) (q (q (q (w 0x1043bd8999001e 0x1f2c67589850e96 0x31c3df800d0956 0x3bc3c48009076e) (w 0x1f841b986150f6a 0x1ed406387bf0262 0x2da40e0400d8c2a 0x18944f740418e96)) (q (w 0x13ec31c863b0bfa 0xfbc1e1844f0946 0x1f4c4b589b3112a 0x12ac02986130f96) (w 0xc7c0b3816306d6 0x343d38c93026e 0x51c3f08009076e 0x18543da80c70f7e))) (q (q (w 0x361b487a68013 0x293a048c2090011 0x3e40b0877b1132 0x18543da80c70f7e) (w 0xf9c60b82468213 0x26cc66a80cf01c2 0x268434e8473034a 0xaec4c886b30dca)) (q (w 0x2d241ab844708ae 0x1504612839b1702 0x293c26f81c31566 0x8e41c081b4819f) (w 0x3bc0238083010e 0x31c3df89e90012 0x2431586150f6a 0x424544874b008f))))) (q (q (q (q (w 0x3404880cf0ef6 0x1ed407787890012 0x1dec23382ef0c2a 0xbbc544874b019e) (w 0x343c480c70f7e 0x18543da80ef0012 0x1ed406387bf0262 0x250c1f440918c2a)) (q (w 0xffc22783a107fa 0x32fa067c0c70f7e 0x24c04a8235044a 0xbc403287d70e96) (w 0x10a420f896b07da 0xc0c3c4818b0846 0x6d40778009001a 0x1ed406387bf0262))) (q (q (w 0x1f2c048836b0c2a 0x11c3bd40e189f6 0x14c032874b0386 0x1efc09880ef0f12) (w 0x11e30a87b5018e 0x4260238a1f07d9 0x4c4004800d0a82 0x18543da80c70f7e)) (q (w 0x8d41128c5082b3 0x115c04980950fb6 0xf044b5815916d2 0x205423984d71366) (w 0xe540da80cf01c2 0x1efc31584fb0262 0x240068303018e 0xdac30a87b501de)))) (q (q (q (w 0x1dea067c7cb0122 0x38626a84df05da 0xf7c44a82250fa5 0x14f402384a30786) (w 0x1f6c1db823501c2 0x2da422b8093012a 0xe54077800d0606 0x2441b58131036a)) (q (w 0x1efc004862b13d2 0x11e30a87b5018e 0x137c3bd80f90211 0x4c4023853f0a76) (w 0x31c3df862b13d2 0x18543da8009001a 0x2542006c7cb019e 0x2400684ab013e))) (q (q (w 0x18543da80c70f7e 0x137c0204009901e 0x73c0ea87cb0ef6 0x18543da800903ae) (w 0x85c11287d68013 0x34c5f9400d841a 0x6ec4c58b490cd2 0xb4462686f28083)) (q (w 0x34c35d815500b6 0x26ac58186670cd2 0x4540888859130a 0x337c671835706be) (w 0x224a023c3730392 0x10402340918696 0x1502020cce3022a 0xf545c589870982)))))) (q (q (q (q (q (w 0x1ab436086e10e52 0x275411086a50d56 0x1b241a08b271826 0x2441388985108a) (w 0x21644d58ce3022a 0x72466f8373135e 0x102c4b940418082 0x11e1d3848717da)) (q (w 0x1bb4514409193d6 0x53c5be8154813f 0x30f459483ec819f 0x173438f87210d82) (w 0x3861e2824281a7 0x122a077c8e5061d 0xe1453540f9876a 0x56616e8b668213))) (q (q (w 0x26fa0aecca90d6d 0xdcc55941618c0a 0x706590838a833b 0x2a5a0e3c50116fd) (w 0x21c47842019162 0x9601282068413 0x17c6788603148d 0x192a103c15517da)) (q (w 0x2bd211cc4a30afe 0xa32121c64b0b6e 0x155c2b24279877a 0xa4414a857a8567) (w 0xbb63338cfb0736 0x92a193c3710ccd 0x19ba198c017003a 0x6ec1034385943e)))) (q (q (q (w 0xe8e08a8630840f 0x7ca1dbc4f10a99 0x25cc24241f399e2 0x12621e80488783) (w 0x2492107c20f13bd 0x44451d43cd8a36 0x108626f87b487ab 0x5940b380770669)) (q (w 0x263462e8b5a8887 0x119e276887e88b7 0x11c61c0852d0365 0x3a244c4ad093d) (w 0x4d451144a99446 0x12ce06387b4826b 0x52c12344b58f7e 0x44408a87f7105e))) (q (q (w 0x85c42e8b3d06ee 0x39e28980e686ef 0x171410d89ad0541 0x273214cc3790532) (w 0x4545d742a18696 0x11d423980170802 0x23440a7854102aa 0x137c06b88cb114e)) (q (w 0x11040d641bd837a 0x145c50041ad8362 0x133606a870a8883 0x133e3b780070ed9) (w 0x134e3de80070f61 0x2d9226cc0090ec9 0xd545ac44db96ba 0x2b241458ad489db))))) (q (q (q (q (w 0x10d621a846e89e7 0x1f2a27bc5251139 0x3d400745118096 0x3240e0451595be) (w 0x283c13041c181b2 0x149e3308aa08a37 0x1552209c4130869 0x7ac43d443588d2)) (q (w 0x33e0e080ce8a8f 0x1f4a0e0c9d90951 0x93466e44a99902 0x4dc244424d999a) (w 0x12240d089008913 0x4dc12681c11262 0x3ac3cb424d895a 0x153623d84b48913))) (q (q (w 0x219c605454f816e 0x15961b2819a8aab 0x18fa2c4c4ad0c41 0x19c471858b8b02) (w 0x174c1eb85848b1f 0xcbc12685108b0b 0xcb4563424d8f4e 0x32406c858e8b93)) (q (w 0x19c0e481eb02aa 0x1e5c64080b68b1f 0x1d9430587d301d6 0x3ae28887bf049a) (w 0x1efc07585c90f11 0x12342a740eb8f4e 0x76c55b40eb81d6 0x124e27e8492849b)))) (q (q (q (w 0x3e61fe8cc301f1 0x301a2e4c0971395 0x14ac09d45cd8522 0x47400c86688277) (w 0xbd417b867d0f02 0xb8c42e8311036e 0x178e01c8c648ba7 0xdcc549886505f2)) (q (w 0x30bc24d461985c6 0x178c186461d86e6 0xbd22f1c2e3061e 0xb840b681db0e46) (w 0x96c0f181fb0056 0x4ac007807516f2 0x18f424d849f0932 0x1f845808a4b0902))) (q (q (w 0xccc31080eb05c6 0xae2cb8b85095a 0x2474154857f04c9 0x96e43e858283f7) (w 0x182c3cb8cab03f6 0x7ee075862b0b2e 0x3ac015859704b5 0x4ac617849e84b7)) (q (w 0x18742bf8b79001e 0x7ec12d85b70bde 0x2e1421f802b06e6 0x1d9419984ad0c42) (w 0x165c075860f0f2e 0xdc42e7402b8a9e 0x16d43b941fb86e6 0x27245f1425b8f5e))))))) (q (q (q (q (q (q (w 0x9960f582e3041e 0x1f82154c6150f2d 0x14440758373081e 0x33ac39e42e18b26) (w 0x7ac21787b4881f 0x298c2db860d1906 0xb8458087e10b26 0x144401587890cba)) (q (w 0x3ec50687b485c3 0xb843cb443f818a 0x1d2a170c617101e 0x92c4288053049a) (w 0x153c30687b5074e 0xb34558877b087e 0x1e5c0f582e10fb6 0x144430b8789101e))) (q (q (w 0x2d92015c65d0056 0x12d2126c53f097a 0x1d9401584ad0962 0x2541c481b28057) (w 0x2b5c1b28cb085c3 0x10fe079817705c2 0xb840c9808715ad 0x10d60ef84348327)) (q (w 0x29ea240c6230cc5 0xd745a044998222 0x164e1aa8c268963 0x18ea2e7c05f11d1) (w 0x284445286b30b8e 0x183e4e68a928bdf 0x17ba30ac35517f1 0x261426e835506b6)))) (q (q (q (w 0xdcc307888d0fde 0xb8c0e485cf01ba 0x1e242cb8a628bdf 0xac41887d31902) (w 0x185460786b28b2f 0x334c2d38af50582 0x165c2db85d10fb6 0x7242f785cf0fc2)) (q (w 0x20c401580dd01d6 0x182c30687b50fa6 0x214c399402b8a22 0x165e35a86d281d7) (w 0x10ae24d842b1791 0x77427c45a78a2e 0xfec1fc854b0aa6 0x13e60dd869487f3))) (q (q (w 0x310a193c36d064d 0x129c0b3454b93ba 0x14b457445ef81f6 0x17c06c81508c1f) (w 0x86c10e815c8c2b 0x180c2af88b682bb 0x53a10dc0dd0c0a 0x31ea2afc15517de)) (q (w 0x21c47780a9008a 0x14ac0f340458092 0x187645f879683cf 0x291230fc1d514b9) (w 0xbda1fdc3fb0a42 0xe7414986fd117a 0x4142b245218732 0x17042ae85ea820b))))) (q (q (q (q (w 0x17061e589ba8acb 0x1bf2318c27b12a9 0x1e5a31ec1bb01aa 0xd9c3cb46138c26) (w 0x7e60fc879686cf 0x1e5a327c7e70f2d 0xc043cb43298652 0x194e40587968603)) (q (w 0x1e5a330c7e90f2d 0x3cc3cb41018202 0xbfe17f879681e7 0x1e5a0ffc1ff0f2d) (w 0xbbc19d4325864a 0xcde17783368677 0x1e5a19ac2ef0669 0xd943cb42fd85fa))) (q (q (w 0xda61b4879686cb 0x1e5a34ac9990f2d 0xbbc08546ab93b6 0x1ab660f87968217) (w 0x1e5a1a3c2ef068d 0x2b5c3cb45f18be2 0x1b4e177878e8d6b 0x1e5a1a6c2ef0699)) (q (w 0x243cb44c7898e 0x136626c87968013 0x1e5a177c2ef0885 0x64c3cb443f887e) (w 0x41608287968327 0x21644d58b031535 0x2c62221c1bb06e6 0x22da1d8c3b11082)))) (q (q (q (w 0x5c00a84850c0e 0xfee25583fa802f 0x1bce07286f905f5 0x1be61248b8f07d9) (w 0x19a2380c0d913e1 0x245435a470b8222 0xb841b2471f86ca 0x1c8c39841938326)) (q (w 0x1c86165885885c3 0xc32399c1d3169d 0x31140a9416182c2 0x1d1e1bd87ae8e6b) (w 0x5243328b5d1149 0x23c3df476781b2 0x1da63da808f8f96 0xbc20b0c21702c1))) (q (q (w 0x5860b0836b12de 0x2efa267c4cf0ef1 0xc9c1a24779859a 0xd1607285e3104e) (w 0x21723c1c2cf15e9 0x1e2a14fc29b053e 0x13c43e5478b92e6 0x6043b2478f8e46)) (q (w 0x1e5e0dd81528303 0x200a026c04d187d 0x4645d188850322 0x12420c8c0d90a06) (w 0x14042dd83d11216 0x12463288a8087a3 0x28923dec0370715 0x13ec51047e789ea)))))) (q (q (q (q (q (w 0x9ec2f447e9949a 0x17a61ad82c905ea 0x2bfa3f5c03d16d9 0x1e5438f47ef86aa) (w 0x20c080819a8fef 0x200e13788268fff 0x2962403c4490bcd 0x237c22148098956)) (q (w 0x3742f144438376 0x15945a88c389017 0x113c1f445658b72 0x33841cc480f8742) (w 0x207e071884c9023 0xa462ae82911871 0x107e20f8c2318bd 0x128a410c03101f9))) (q (q (w 0xe4402413d827a 0x394371482390ba 0x25d466c8475006e 0xe84462880f090e) (w 0x316407e46e388ae 0x121c2008c68901f 0x1e6622b87989053 0x19c40c5854500d1)) (q (w 0x34462c865f114a 0x28ac1c985ea80d3 0xfa4023897b084a 0x374034404788ae) (w 0xdc2d289b3008e 0xec2023c45707d2 0x17f466b406981ca 0x62e2b4856712f2)))) (q (q (q (w 0x27dc06d8ca917f9 0x22521d8c629138a 0x81a20ec3ef083a 0x147453b420781ae) (w 0x315c4fa878a8acf 0x16961d3821b03e2 0x6ec46b89af0885 0x44446f444386e6)) (q (w 0x227c5db85a48ce3 0x155c51c83a717f2 0x208c61345a585c6 0x1a941b88bac905b) (w 0x1405a8285100a 0x11e44a0483785c6 0x128a201c4030616 0x1d5a0adc49b02b6))) (q (q (w 0x2a5223cc0070552 0x4c3de449b8b72 0x196a3dec3ef07d2 0xa1241dc111022a) (w 0x20ec4708b9d006a 0xa1643486990d46 0x1e6a210c4210ef5 0x1ba42c346a391b6)) (q (w 0x1c3ce46e98b06 0xb8c142483b8f36 0x210601d898e907b 0x214212fc25f0f11) (w 0x1bc3c44845874e 0xac0958b1080df 0x16bc2fb412b895a 0x17362e6885c8bef))))) (q (q (q (q (w 0x1ae242bc33d13f1 0xe641ce836f0586 0x1342431cac91782 0x219e0da81b10126) (w 0xe6431e8293004d 0x5540a7839d0066 0x2f8231ec0d506ba 0x2014411886b8032)) (q (w 0x21f6262877a90f7 0xc9418e822706c9 0x21fe1b4875e844f 0x255a23cc4790eb1) (w 0x1d642958bd70786 0x1d5c3ae80070aae 0x22061c382a90c26 0x6d41348093046d))) (q (q (w 0x8de1c3852b1946 0x2b4321846b0cb1 0x41404a82af0546 0x330c0cf410589ea) (w 0x22043b1419f8a5a 0xa8e43f83691062 0x6d435680950611 0x13e4637851f070e)) (q (w 0x6ec31581b90606 0x2072156c2ad0546 0x1eb2156c2ad064a 0x1ee40448007020a) (w 0x1ab411b87c907fa 0x2afc27b861d0c1e 0xab43b88741070e 0x6ec0e481c50372)))) (q (q (q (w 0x29a43e141058546 0xe1c3e283190c26 0x1eb211bc1430f72 0x1f24156c0070552) (w 0xe1c11b831d0652 0x3a11bc1430f72 0xe1c19282270cc2 0x1ccc20a83fc844f)) (q (w 0x147c32882af8922 0x1f4c58d87be8613 0x2cb43d7431989aa 0x184c18c87ab0f62) (w 0x16dc045819b09e2 0x177432586b506ca 0xc660dc851f0202 0xed420c86130b65))) (q (q (w 0xed60468aa5096e 0x11a4206807d005d 0xbe0468101076a 0x1cfc3a480070e79) (w 0xd9c17e802e80fb 0xff42ea808d0336 0x40411383290632 0x4e40078309054e)) (q (w 0x8dc28f8143027e 0xa8c0a381c9020a 0x2352017c3870372 0x4e4113802f0212) (w 0x8dc28f8387027e 0xbe15181c9020a 0x50c1548831099d 0xa8c0dd8105005e)))))))) (q (q (q (q (q (q (q (w 0x23664d84d8805f 0x1fda082c4790ec5 0x147c25a874b09e2 0x7141c38233098e) (w 0x4bc0a1808d020a 0x426017802b0372 0x1c3d6819f1301 0x1ee435480830202)) (q (w 0x7140e487410f92 0x4241c381430056 0xbc0158105005e 0x1d6a082c3690286) (w 0x4141b48a1b10f2 0xe542ea41058212 0x5dc007808b0336 0x6c419f8365098e))) (q (q (w 0xe1c11982310a3e 0x23401781050372 0x1c57d87588117 0x1c7c1fe84f50eae) (w 0x17c40e587370c1e 0x60c01587630eb6 0x1efa084c1b909ee 0x1eb400389810a56)) (q (w 0x194c00781010fce 0x1f24307808707fa 0x4240e281c90e82 0x8c427b86b506ca) (w 0x23404583870466 0xbc082802b0372 0x10c59d402f86d2 0x22e15484b48087)))) (q (q (q (w 0x204327870717ad 0x50c28c8695063e 0x7243a0408b8116 0x72c3ad41058e6e) (w 0x126c3e34109838a 0x2d544b287c505ba 0x13640e487cd001e 0xdac040864f010e)) (q (w 0x1a54190831f041a 0x41401781b90286 0x416004808b0212 0x11e40e482ad0f71) (w 0x22e0458009020a 0x632082c0891675 0x22e26c8c9b0116 0x652084c3f30a15))) (q (q (w 0x29440808ca3010e 0x50c275817b001e 0x1ffa09fc5190d2a 0x27ec049807b0baa) (w 0xb741b382090162 0x1464651808708da 0x8ce38b89a4844f 0x71400482270e95)) (q (w 0x22c19281b9011a 0xd9c3ff422789b2 0x3a11bc867129e 0x289c1b287ff0086) (w 0x175411b88010112 0x10e236832315d6 0x27ec0d385d50331 0xd9404382dd0412))))) (q (q (q (q (w 0x66623683830102 0x6643ff86a90085 0x5dc07981968087 0xc5c0d740438086) (w 0x13c425a41998366 0x22c04682ff0086 0x1f2021c2270372 0x22c19480430552)) (q (w 0x10e11384d9038a 0x2c940cc8093027d 0x1f6194817b0a26 0x10d42348c49096d) (w 0xca42ea807d07fa 0x226c4b5876880fb 0x2f5c1e181c90f12 0x154c25b848d0c26))) (q (q (w 0xc0c03e851d08c6 0x23419280090372 0x10c017865509b2 0x1d2c154808b0652) (w 0x7243e584d9038a 0xdac119402f89b2 0xb041d38cf68087 0xd5462f8a2b0852)) (q (w 0x1bf4600851b102a 0x1c22b81c90a7e 0x215465b407d81ba 0x1b9434186a115c6) (w 0xfa401b8c9f13a6 0xa5426b84dd12ea 0x115c2f682c90bce 0x1a0c3508cb68117)))) (q (q (q (w 0x23626b84dd13a6 0x4fe2f1882301f9 0x12120ccc6511539 0x15a4569839905e6) (w 0x1b944bc871b0f02 0xe9c4d98c251456 0x329a0d9c2e30cfa 0x6ec60042278262)) (q (w 0x14a41ec423386ba 0xa8e0ed8a66846f 0x3e209cc13911ed 0x7642b340f98206) (w 0xbf63288440855b 0x145217fc02b1301 0xa54148430983a2 0x40e081819e8523))) (q (q (w 0x64a0cfc525054d 0x7a4597419383a2 0x5e06d8016852b 0x31b2153c0dd18c9) (w 0xccc3c443178aae 0x1e22194c6210633 0xb643c443338b3a 0xb6e16d878885b3)) (q (w 0x1e220fcc1f90f11 0x16443c4433f8b32 0xed62ca878886d3 0x1e22196c32d0f11) (w 0xb543c442df85be 0xb4e169878885ab 0x1e2203bc0770f11 0x1cc3c4407580ea)))))) (q (q (q (q (q (w 0x1b6036878880e7 0x1e220ffc1ff0f11 0xc943c4432b8656 0x94e1298788864b) (w 0x1e22114c2290f11 0x8b43c4422f845e 0x7f60fe8788845b 0x1e22101c2030f11)) (q (w 0x9443c4424f849e 0x8ae115878884a3 0x1e2212bc2570f11 0x9743c4425584aa) (w 0x96612c878884bb 0x168211ac23b0469 0x8ec03d43d98476 0xcee11d833a80f7))) (q (q (w 0xe6211dc23b0669 0x8d219ac39b19ce 0x16460142358556 0x129432885a68557) (w 0x10562ae8bfa881b 0x2b0423b8c6b0e51 0x10d659183cb147e 0xb7c220c1df12bd)) (q (w 0x18545b044638106 0x96223cc03d0796 0x3a248c22d076a 0x8c128849b99ba) (w 0xcac03a849a84a3 0x27dc01a8b9c8937 0x133e1958b96896f 0x12dc5b683551541)))) (q (q (q (w 0x15bc4b088130536 0x13ae1e38090896f 0x31d40cd83ff0059 0xd4c391847303be) (w 0xef45f48cb9090a 0x1f2c0a38791073e 0x13543da8cf90e96 0x1dec1f18cb8805b)) (q (w 0x1e440dc81df02aa 0xef667c874b028e 0x16f41648393004d 0xf8c2f385ed02aa) (w 0x12143ed83a907c2 0x106423985a30b5a 0xffc234808918ea 0x135467c874b0f96))) (q (q (w 0x51c3c883cf01fa 0x4f2164c77b078e 0x1b4039800f0a32 0xffe2a184a287c3) (w 0xb9c02b850d0ea1 0x6ec2da81550c0a 0x60c0a3879110fa 0x9dc17686988833)) (q (w 0x181436882f702ea 0x197c173817485db 0xbb457044698d36 0x13b425b84690d4a) (w 0x1e440aa805f00ae 0x2c2176c303028e 0x11424e83e107fe 0x146465182d9010e))))) (q (q (q (q (w 0x6e40e487cb0286 0x1e9c20c877b05da 0x1d2c2b6847b096a 0x5c14342ed99f2) (w 0x28dc5ea8174850f 0x1fc417185a506b6 0x51c3c884ed05da 0x131c1804287850e)) (q (w 0xb6403980b085db 0x2bdc1544085810a 0x3c47c83e18ef6 0x76405680850126) (w 0x31464a43ff896a 0xffc135817d0186 0x1aa400788f90ef6 0x24c04a84b500e6))) (q (q (w 0x7640588053015a 0x51c005807a8187 0x1f840dd82008017 0xd4428f877b06a6) (w 0xf820bec1b1032a 0x1e5a100c4b502f2 0x6540be877b021e 0x3c00880210402)) (q (w 0x76425a84ef0016 0x20402980930f7e 0x5fa005c09504d6 0x2c1fe84e90a26) (w 0x25c04a84b504d6 0x5f6343863e8017 0x181c17382e512fa 0x1f4c42488f503d6)))) (q (q (q (w 0x1efc146861106a6 0x1f4a0bfc26d096a 0x1dec26682018c22 0xaa40bf85a30512) (w 0xc0c00880230042 0x1ec0588053096a 0x2c4061800b028e 0x29c0ec80ad0126)) (q (w 0x12d40ec80ad012e 0xd743c3863c8017 0x29e0dd802381aa 0x2b655f83870471) (w 0x30e6548c790cd1 0x5fe16d82d504d5 0x8e647182ab10c1 0x48434c800303e9))) (q (q (w 0xd541ad866b0cce 0x87417b82f90516 0xb8c186880b061e 0x73c0988c768243) (w 0xaae36c8cc68513 0x238216ac5bb100d 0x180c08c88d30ae2 0x86010807a861b)) (q (w 0x4ce5cc813302d5 0xd46116892f1615 0x3a1f0c01903e9 0x10e460e43ff81da) (w 0xd6c61044198942 0x59c52d83fe893b 0x12de498813702d6 0xb9c5e380390c7d))))))) (q (q (q (q (q (w 0x7ac5bb836102a2 0x542266c8f500ce 0x133a01bc0370076 0x246c1ef403b845a) (w 0xac09b832f0942 0x4dc20c43df8872 0xca632683288833 0xca212cc2b904b1)) (q (w 0xb7c12f43298666 0x13ec1068a0684bf 0x13a62dc89531866 0x13be42189bd1245) (w 0x126a099cba10265 0x1004378449b845a 0x1016202895489f3 0x1436116832b1789))) (q (q (w 0x1bbc51b85cd0fc9 0xb8c6258823072e 0xed412e451386e2 0xcac45a425d845a) (w 0x7400d882e8a2b 0x7611683208037 0x2fd2182c3050805 0x100e16189fd0f02)) (q (w 0x147611683690b0d 0x9a12fc07304bd 0x2eea292c0050192 0x2edc53645438a06) (w 0x154e2ab89eb06f6 0xb122aec48909b1 0x216a162c3b50452 0x25b404e4567842e)))) (q (q (q (w 0x27625583fb0332 0xcfc2d782db0bf5 0x18c0e28a208333 0xcfe222846d0e96) (w 0x15c63bd8723103d 0x41c60a81f307dd 0x2924502827b0aa6 0x1f4c4b5881b0cda)) (q (w 0x9ee23083f883e7 0xfe628b8a8d1571 0x1f4a1a1c4af0685 0x1ed43b287a70b4a) (w 0x12a43b245878fae 0x17dc2cf44a98f6a 0x118623085d70bf2 0xf0c2c8c10f1695))) (q (q (w 0x145c10b81610626 0x11dc3808a7082c3 0x2a2189c7e30c0e 0x17ac15c80af0826) (w 0x3a054c5b7056a 0x285a15ac06f00ea 0xe1c37544138656 0x19a447645958a56)) (q (w 0x16560a185948b33 0x8c1e584fd19d1 0xf461e8886d10ea 0xc9411581450641) (w 0xc8630b8658828b 0x26e22cec60502e9 0x12d43d385a18642 0x16b61928a168b4f))))) (q (q (q (q (w 0x11fc2d583550e61 0x16ec16a841f0aae 0x12f43738a331456 0x309422b886d0a82) (w 0x19ba20fc2e3146e 0x2bd442e81210ae6 0x28dc22b8393071e 0xdac09045b385c6)) (q (w 0x1ddc0d985bb8512 0xb8c0a38a37083e 0xe622e6cc53091a 0x127442e88230b26) (w 0x1dd40f6828906d6 0x127662985cd0faa 0xe9c0348bb70121 0xb8c51b81210aae))) (q (q (w 0xfc428745939016 0x11fc3de44e789ce 0x9c4627450f81a2 0x1cc41b5880a8b9b) (w 0x1f5c3bd85b30512 0x314c24681470fb6 0x12762d387b5093a 0x54239879907dd)) (q (w 0x6c4178487090a 0x208c2c940e581ca 0x51c14485d786d6 0x16d43b887c5091a) (w 0x169c24e87ad05c6 0x1f224ec009096a 0x21b42a0875f097a 0x1f66128457083e)))) (q (q (q (w 0x28dc37e89830d65 0x13b446b834b0fea 0x1d843ea86d3083f 0x90a03ec2e300fa) (w 0x1cc4405836b0722 0x14ac3b0875f0b66 0x1f6246807d0392 0x1cf408888930e25)) (q (w 0x14c0a942438e6a 0x192c37580a9021e 0x16664d785988153 0x7442cc836b0151) (w 0x115c3b68a130486 0x72446b834b146e 0x1d5c3d887b30962 0x12d4171862b00fa))) (q (w 0xa9203ec5a7093a 0x1fc427685a501ca 0x1d6c1a385b5146e 0x1f43d687c50f8e) (w 0x1f624e85a705c6 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,8120885333),(4,1253428),(5,557137702884440296527190130713),(6,9408924970999840317479),(11,382835107062423557),(13,37936842579973),(14,1040432681274490920),(15,8302007711856162185364),(16,684629066171596841),(17,29139205857305),(18,8707908163810150654085),(19,18135842856281024290144260),(21,2040039),(22,64080336889137084575948825),(23,12281348129),(27,39034340671495),(29,1040449723704746024),(31,101167352086678),(32,4685932415214223163417),(33,7932924145064753831961),(34,69520577224711166858862737),(35,18777556473201942259867721708987293700),(36,15436669071),(37,2040033),(38,109414159147143),(39,1148550411634647175),(40,7305658333200229924999),(46,238713322386694149),(52,55531041890309),(54,79723788034088),(55,84121834545192),(57,79723788017704),(58,84121834528808),(59,84122371432488),(60,123709353812054),(61,684622468900487209),(62,631421964071232014728313610280),(63,4564086918820114972439842120597637),(64,12819292332),(66,7674624745369370665000),(69,279807093454712768913725628456),(70,2028481148843450010010625574797352),(71,117104431513654),(72,31133566480228441200312324),(76,7969961814928219381896),(77,9445746396066469290144),(78,77077913367027762010448025),(79,252565763055637102942576877574),(83,3557007385),(86,9408879931166014496918),(91,2039892),(92,9371648620262064889941),(93,10773348932546904498180),(96,572019278774214673),(97,14942277077601376845828),(99,712789),(103,15089828494601804316697),(105,2555860942179922658157415312334866),(112,53332153065480),(114,4169346996866811920389),(115,15101288605),(117,2068941968996903739531796521590790),(119,391851654649405462),(121,86321663205428),(122,8117526762517664342163),(123,9663881225),(124,8043753310768690602117),(126,414377900196921350),(128,86321663090740),(129,77077249207642526774820997),(130,62871706505693199774843015),(131,55531042119757),(132,12913153249393488019533),(133,954848892909838389),(134,69826572378191),(143,47833319546887),(144,17115838899642535749075121038485159960),(148,100615582834820),(149,136903627317395),(153,65289853400928323191906440),(154,1040450275608043655),(156,100615851245715),(157,140202229817476),(158,999917328065290387),(159,227806962269929492498805596184),(162,968374534258720808),(171,508962286787174408),(172,132503634845841),(173,999917328065306777),(174,255041339906525182220868722709),(176,633902377437118297076432035881),(186,88255274419400942389723140),(190,2069021205924277774537687931355140),(191,132503634845736),(192,83572548182049),(194,88859848225856477404135430),(195,9372026980913873535142),(196,51131451678741),(197,2576143348761518088008317100458020),(198,983092),(199,5719867316400044381368080398434316),(200,314466089639593440526574231573),(201,77077212061951150754242612),(204,9445818459157528158248),(206,572010483016982557),(207,77077876473536314042744989),(209,68007870329103000978653317),(210,52232909922324),(212,2029380564179484909574),(214,932349587209011350),(217,33853649628408403011739680),(219,47832447107091),(222,436895896790343705),(224,8523368657783106977924),(227,53332153065504),(230,84122438606985),(243,140754602877100),(246,62126098341920),(249,68912904252627718756532249),(252,95118829191208),(253,33551454981412405790564396),(254,125905692565544),(255,90718635196456),(256,1744996),(257,125905155432488),(258,1319588229816950830),(259,30528513198035281933213721),(260,72845455256526777952116878),(261,8080633258976881049740),(263,247725470450524196),(269,454917993894682649),(273,70126220505421030774784055),(274,1148550411634647206),(275,140202162569369),(276,127005338427432),(277,100616522227752),(278,127005875298344),(279,127004801294376),(280,127005875363990),(281,387338706958360596),(282,860287595594170409),(283,118761685901447),(284,30527517006295259758608388),(285,1116994424627699753),(288,572024229395554336),(294,240188478246083148698190348316),(295,101716033871912),(296,64986515060305552884154408),(297,128105520898088),(298,6789194543930004275240),(299,8560118009300832780328),(300,8560036937908456136744),(301,8412670146501176369202),(302,72846303856306410151280680),(303,72846340749784110129520680),(304,1819524076029780000),(305,1010278759882413210262051225629),(306,3726634146297037529117),(307,8892375604548789969060),(314,7315234848),(316,71334445664062866655125668),(317,633898146196781233204186701977),(319,1013431426824650909),(321,15101255704),(322,2069053393272030506674848195092484),(323,3800412123638958194713),(324,77077876473534115019464857),(325,222105442885678),(328,69825900978223),(330,215419098289421144135301373970),(332,572013781216280623),(335,61026586763311),(336,14646962521644095184919),(337,6789108968389319204997),(339,25995041347460474903633926),(340,1744948),(341,15052993570293917220868),(342,1153045214430617745),(343,77380661380305079206658205),(344,84023517582450822507331602),(345,31133566372131057174954012),(346,84122438541352),(350,1783487578738401321),(354,132506654728232),(355,32988368936977),(356,38053309758615594236190237905524064281),(361,97318524297256),(362,62129655570511),(363,42207877481547381159018757182532493448),(364,97318390079528),(365,132503030833192),(367,132503030603816),(368,85765598388244),(372,2287643987310893277206),(374,6936804524216718245940),(375,5030572426814613989120105539313717),(376,495452588557656105),(382,9408924968811555643564),(383,1148544913606688958),(384,846777896022474804),(386,31133049872302542757879812),(387,6510313489),(388,8117526762517462917254),(390,3800475183379724541977),(393,255044061059634071796221026329),(394,122060287959063),(395,463926289104052231),(396,136901614051368),(400,141303352131705),(402,101717106917416),(403,213859239911468),(404,9408961006404734492712),(405,101717107744808),(406,136901614297128),(408,37936372719621),(409,136905372803112),(410,279253415614423062),(411,1116994424628510773),(412,1116994424628510761),(413,1116994422614433833),(415,8892344075504383041561),(417,77380144799410671917932689),(418,16617094445005305050143476967828291605),(421,247727118711201797),(422,66497266479428222669914165),(423,76774980719648480066453646),(424,69822255308792517060386856),(428,2250741493063529701382),(432,55528894136325),(434,103915527053364),(435,103915459944500),(436,128108608659496),(443,4685936895723972141081),(445,56631627382820),(447,140200551833772),(448,17114325164),(450,8191322725117076349008),(453,224851335888900),(458,1148531717184946326),(465,30238247649287),(466,4649043430118823223321),(471,76774980719650129333895310),(472,2089338278755650026857008581517329),(474,132506789404712),(475,68010268680586249578455185),(476,6789226047682825166935),(478,8301759959443314221081),(480,25692551701197325070286852),(486,77380661380305078804144288),(488,279805582297411228478730403865),(489,495452589698260999),(490,2089231806845254059076751081005060),(492,1117024664621449257),(494,9408924972111030304974),(495,9187451444436650893462),(496,10773348923201055662101),(506,118478530806414892184436742),(507,224306412503116),(508,9408875429215721939150),(509,9408875429215923265689),(511,707149264137011332),(513,1819484489316114470),(514,2576145827361901158874360582635564),(518,9408924971561006063829),(519,64078381673879059237888041),(521,1148536114761637928),(522,314473646348316744244521140240),(523,136901613125656),(524,69521204589659405910728857),(526,454910296910757896),(527,255041339795835713877421793300),(528,116558702321757),(531,454893802491289620),(533,9445881510103007035607),(534,101167351906367),(535,55531914567716),(537,28412966755646681175474180),(538,2555860939762476887834575279169540),(539,269901155030468521481029885972),(540,118761685901462),(541,83021651173429),(543,77077212075463598836686900),(544,72846082459334432886194312),(545,69822679588889),(549,53330877554705),(553,508967237811183693),(557,9408852905719825146001),(560,42540468493657344861576027869608779817),(561,72846082373759442292351016),(563,8080633274370245238932),(564,118780651364664830150623236),(568,9408771817283475685518),(572,1764745439023238241396491630592018),(576,38387933104204405648506956),(580,8412152194057900466201),(583,70126220361300344066990130),(584,72846303851798961427906600),(585,53332421566486),(586,31133049948863736154619920),(588,436879402102587411),(589,69823399006939383589814312),(590,631421964071232014730461650984),(596,1026937273473998889),(600,30240126771225),(601,1736791),(602,1753300),(603,534855083523314630902953484438),(608,6241755206),(610,15944596504596),(611,86321663098932),(614,30527369432344319551021076),(615,968374536339922984),(616,86322065752196),(617,1035945576267456614),(620,426008),(621,240188780809624484977198759964),(624,508960089374457885),(625,62128917299217),(627,7099705005630095891171940699373596),(628,534855083523314625403381751911),(629,31133566480224592909615108),(630,46733204037657),(631,65289927034751441219412030),(633,1819524072003149856),(635,9408825870374608806038),(636,33853465129440271045009424),(643,69825095983126),(646,127005875183656),(647,15089855533794372001813),(648,2039904),(649,391846156621488175),(650,140200014716968),(653,38387564173826530413551648),(654,1040457421293019176),(656,27203708975711215706963988),(658,18135842856281024625795076),(659,30528586948983329910890516),(663,55528894210053),(673,4685936918815997894663),(674,6510329873),(675,66498890031566697129222185),(677,4169324483266855952406),(678,1753173),(679,2040022),(680,5192853998656005920948462152785940),(681,33853723433401847151951940),(682,3726625146244608368660),(684,213861857525859),(686,1026874047126208553),(687,1787959290783539220),(688,14905541220390194741280),(690,572019281995890735),(691,495452588020785193),(695,55528894341140),(696,85768081678389),(704,21442624430087),(706,8892375605649576943782),(707,8486529211181881819189),(708,9445854489604284416153),(709,16948752297899146146178560586592354308),(711,30831335079354787510427673),(712,1148541614467629079),(713,2089301140554840449876978726797318),(714,9408920467960707342496),(715,30226466282644251840389124),(716,279793189258080525361575149572),(717,572019281995980887),(718,88255274626568174516207620),(719,1117020816129425449),(720,9408920464662172459129),(723,9408920464661970624566),(725,4021840609816753848364),(726,1148536114760810536),(733,1563325062015885437339424328755788854248431764936614805528),(736,572013783363805209),(740,62568405198181712555810952),(741,110621398517234025747955790),(742,62127776178221),(743,29139205824517),(745,3726634149045950914598),(746,123709890871453),(747,472924228020093158599210369048),(751,391858251249369095),(752,2089338270595290063989420543066116),(756,508967234589573165),(759,64987621946012021313183894),(761,3320796782121629925382),(772,279805279438555332391464910852),(775,9408771827179080302737),(777,1876020),(778,29138736037893),(780,38386567995581362793119768),(781,53330340814865),(783,7969682573058819367045),(787,4169396558455630069788),(788,1677901841),(790,69827176570927),(791,4685972948162437439538),(792,4685981958108189401125),(799,252556090025577527100190015492),(804,70126220757660545743331415),(807,828757449729155124),(813,213856219611140),(814,2039908),(815,216055242866692),(817,3542202753600629358668),(818,218254266122244),(819,213858904293420),(820,222652312633348),(821,3318039),(824,122405768521960444662046726),(825,572019281996062807),(827,141304358772848),(828,62128917037073),(829,56631425687559),(830,55528894382125),(832,819252),(833,3320765255823988736044),(834,3350807),(835,391858250309730311),(836,2875675),(839,3318043),(840,3350811),(841,1576329145255452749),(842,118208037281844),(843,463924642387099655),(846,3252517),(849,7822239228153448603702),(851,3252519),(852,12282159236),(853,688180),(855,216057927548972),(856,819724957008699417),(857,217707194990636),(858,1148513574035103796),(859,222105241501740),(860,224854020571180),(864,216060075294796),(865,220458121805900),(866,33854018585804027250196524),(868,2250764014361342476316),(869,8191178622027588354190),(870,1567305453124837404),(871,4649079440771954163756),(872,54429382639636),(874,3252549),(875,3318085),(877,247720521641435143),(879,3252551),(880,3318087),(881,2292164854300498689402741293948981),(882,222657145061452),(884,9408884439713376944262),(885,77077876473537963310186646),(886,1842018978516606982),(888,33853465129440271045066768),(889,46733271146501),(890,3318097),(891,131948777963561),(892,8781690554583355826184),(894,29140078297108),(895,3318109),(896,238718270792998917),(900,3318111),(901,14942110411429681086468),(903,9408839379524223475862),(904,29017540467535421450190868),(905,62126433706001),(906,454900949786730537),(912,571987391997542417),(913,10469482549),(914,7969700589106596216967),(917,18135842856281025699545094),(918,29140279623709),(919,77380144799408472895103136),(920,32989040254996),(931,8412670117363044614180),(937,102266125295759),(947,16118796218247631296296920847959080966),(948,52782330183734),(956,572019281996029993),(959,62129655521297),(960,222105577119788),(961,62129789739025),(962,100616858026134),(965,250089580487348004608691716100),(966,59243416400319521383055493),(967,995412622080188469),(968,83568588398613),(969,46732935602205),(970,140203236507823),(972,508957891224018972),(989,22542538678277),(990,1842016232623218706),(1009,56631157776466),(1011,64382863906313925882445969),(1012,64983341832942181847015432),(1013,21460573363691889757585447),(1014,69825297276990),(1015,3959857172),(1016,382838957366747161),(1017,463909248217432086),(1018,382835107532316694),(1020,391843406298685460),(1021,572024230469492798),(1022,572017629976780822),(1025,270246217769164845),(1026,34088551882774),(1028,1013431976378949785),(1029,3173222820734921252885),(1030,10268893316),(1031,14647129172425581174790),(1032,4161118240),(1034,4649007398023202455628),(1035,140202229817494),(1036,1148519072331514009),(1037,55531511914532),(1040,608036532934787092),(1041,34088551882759),(1042,252558206272996199300352745478),(1043,32989040255012),(1044,27808430162463454560198676),(1045,3172948079714691497988),(1046,2068959301668795535373010177687591),(1047,30240126828564),(1048,2039860),(1049,3025504733163744821267),(1050,140202162692249),(1051,30829637780736124196659219),(1052,572013781216305193),(1053,963886880704634934),(1054,252569994295902161458660843524),(1055,1148550411634647238),(1056,3173159765939943784452),(1057,572019281996005438),(1058,454916894382956561),(1059,69822679760934),(1060,454896551270432809),(1061,65288783381671362859958405),(1062,414377898989232148),(1063,38085295888482371839295534),(1064,53330877685777),(1065,1769943792292634630),(1066,14905424104259827433478),(1067,69826370838587),(1068,69822679744544),(1070,34088551882790),(1071,454917442998018089),(1073,1842042070140002336),(1074,69822679785510),(1076,722987209224346665920328048644),(1077,25388807397082652425232390),(1078,62128917299232),(1079,8301953676907440742550),(1080,572010485164728345),(1081,62128917282848),(1082,62128917282841),(1083,633898146676441616215547707565),(1085,207992666979528472166406488085),(1091,120411020517526),(1092,43985163067417),(1094,55531511914516),(1095,414377898519330836),(1096,360325356336767013),(1097,2250741493062791380996),(1098,55531042029576),(1101,38487470710809),(1103,382836208453320729),(1104,553977392339886100),(1105,8302021207809422663822),(1106,217709342736460),(1108,571987392802971689),(1109,141303955308656),(1110,140202498285725),(1111,508962286787174438),(1113,53329065615380),(1116,71333560125763489279221905),(1117,67404108418090684514402440),(1120,69825297104947),(1121,572008833883758630),(1124,56628070391815),(1127,22542136057876),(1129,391858252256043033),(1130,140203706269879),(1131,30238717452295),(1134,38387896282777701094899756),(1136,30240126844950),(1139,22542136057878),(1140,238708374114467845),(1141,1955571067137462280200),(1143,62870636653085369849487502),(1145,999903581619470359),(1146,454892702174330905),(1148,117110270566547),(1149,140203706269883),(1150,4868332964280174423327107244474504),(1151,140204444410009),(1153,454896551404675113),(1154,34156250045217882449068076),(1155,62126567981073),(1156,26391030841369),(1158,495452589698629654),(1159,62127104794641),(1160,26391030841351),(1163,1040455223477985487),(1164,60480052568102),(1167,38387490413869084560539692),(1169,572019281995808830),(1173,127004733988935),(1174,9408956502255888744559),(1177,972894630654484501),(1178,14905230449475850674213),(1179,62126970707985),(1180,29139474259987),(1181,56630687752199),(1182,56631157776406),(1183,1148541614467752086),(1184,56630687973398),(1187,999917329071923353),(1190,60480052453414),(1191,8191178622027387027601),(1193,55617339886213690410459230),(1194,572019282331623472),(1195,9408839381169665228870),(1197,62129655119889),(1198,1148550411231920273),(1201,56631627538470),(1203,140754602934335),(1204,1153061707238981804),(1205,15301517381),(1208,69825297080375),(1210,62128917086216),(1211,508960089911697440),(1212,4132561614353581309996),(1214,31131979875570177766735876),(1215,118210252177591),(1218,69825498669118),(1219,1837530776884428881),(1222,1013428127954239645),(1223,3173083187703512612868),(1225,9445818460806795624557),(1226,4685972947612547407904),(1227,118210050556051),(1229,88520954478620),(1230,212944427136656475319624056836),(1231,454889953395154949),(1232,59380406648917),(1235,15089819488501457166344),(1236,88520953921552),(1237,69822679752751),(1239,34088551653395),(1240,463926290647785513),(1241,53332421550148),(1242,572010485097168925),(1243,572010485097603104),(1247,463924642386993193),(1248,391843406902665236),(1250,1677885457),(1251,454910296977645593),(1252,391843407506776071),(1254,1787959290313760772),(1257,1837521980522930254),(1259,62129789444141),(1260,118209782145156),(1264,56630687965263),(1265,382828510462550021),(1266,59380540940324),(1267,56631426277455),(1268,14967038078),(1269,59380540940373),(1270,55531578957860),(1273,8523595835),(1275,56631627014151),(1278,222105241526313),(1279,69822209974304),(1281,38386863166017186210103340),(1282,50583642480708),(1284,53332488609824),(1285,1153061708514517214),(1286,454910295165706260),(1287,1824027674583752780),(1288,1783495277937418316),(1291,140202162454711),(1294,14462706768234515324934),(1295,122060220317767),(1296,8191322686629538373640),(1298,66498484090639526938181777),(1301,53331616104480),(1305,463924644199129120),(1307,56628540227631),(1308,463924641380319239),(1309,2089231806845254059076751080964100),(1311,311994743623349231121865490508),(1312,7674638256168252850309),(1321,69521204589642911155667092),(1322,8486515702584237539465),(1323,15101255833),(1325,7969961814377993674887),(1327,1035946675980648582),(1328,972878684850626695),(1335,1842020078028251140),(1336,28413077566733106960080900),(1337,62126970576913),(1338,1040450275608289415),(1340,436878302859436054),(1341,53327991848980),(1342,6715317451105015078933),(1343,77077913344508114605678737),(1345,1153061708313141311),(1347,8486204891529061244949),(1348,53330475032593),(1349,69827176546359),(1352,69822679760918),(1353,69822679785494),(1356,29140413816852),(1357,34088887230489),(1359,32988570296337),(1361,69823015346224),(1363,1819524072472936480),(1364,7584202769),(1365,62129789599785),(1366,1819487788119498793),(1367,72845344589573134576918664),(1368,508960087763918877),(1369,53330475188253),(1370,105009870503965),(1371,7969961801733610045576),(1373,100616455241791),(1374,90719708946482),(1377,126457663250599),(1378,2751758353),(1381,828762946816933920),(1382,7969822186296669437985),(1383,1148541614467506329),(1384,314470924088358176448539860996),(1388,86321931657350),(1389,8301958157414907936913),(1390,255032272667680624427061526532),(1391,66498779238544706290983045),(1392,88859848212345678522023942),(1393,1842018980395655174),(1394,110016271317446433922424869),(1398,16617114660564635238629881849370001412),(1402,62129789739056),(1404,1148550411231936702),(1406,824249994830913561),(1411,4169419075903608242180),(1412,53330340872217),(1414,572019281593294873),(1415,30830818381368988665061396),(1417,463926291520200745),(1418,53330475188249),(1419,38387564128767440972865557),(1422,463901001544704022),(1423,250091091976681944363867111428),(1425,56630687506451),(1427,33539064520742),(1429,572019281996038231),(1430,60480052568151),(1432,119685870012375052243550249),(1433,25388475337673277540712452),(1434,4649011904371877331020),(1435,508962289807368260),(1438,463901001746030614),(1439,3800421122591875735577),(1441,81915294171144),(1443,314473646348514927370023092268),(1448,62127776063527),(1449,34156213138218936416452684),(1451,382851053470777349),(1453,123709689569425),(1455,53331481591837),(1456,30829305680793252013326340),(1458,3431499767861163425820),(1460,9664471121),(1461,3689740657049234284569),(1462,17531416839961858464342022),(1463,572017632325853246),(1465,1819516375891632160),(1466,999917878961954963),(1467,454892702778335252),(1469,954848886466486293),(1471,53332622827552),(1472,24741763350557),(1473,110621398472192531379150926),(1475,436899197472735261),(1476,1783478785128718412),(1478,463918594938707993),(1480,391847256133115929),(1481,1787976884513071108),(1482,454892702644117512),(1485,463904850171043881),(1486,382835107062530056),(1487,463901001410486280),(1490,14905478148554867605533),(1491,247617327813474943094565208134),(1492,7969822190145161560211),(1493,65289927187904618030112904),(1496,77379554490085665703985309),(1497,2250709958520020836358),(1498,143614948827487289742920400902),(1504,224854221955118),(1505,572013783833829438),(1507,31131795439656287464644612),(1508,1035949974583173326),(1510,463926292661051433),(1511,3800470679780029833225),(1512,122602056810576),(1513,53330475089945),(1515,122060220711095),(1516,26391030824985),(1518,22541934731284),(1522,60480052510807),(1524,382843355748802585),(1525,119860458823823),(1526,55531042127892),(1528,279791980332242902930960867332),(1531,140203706269759),(1532,454910295635566617),(1535,69825901322327),(1536,3173110225794890932244),(1538,55528357437448),(1539,252570296601175567708568535080),(1540,454917444138770437),(1542,53331481591816),(1544,2271751207637107473953484406128649),(1545,8523726907),(1547,17531453724441157293981700),(1548,62129655382057),(1549,62126568210473),(1554,53332018831392),(1555,30829748429675369062522886),(1556,123709488275639),(1557,222109872152620),(1558,1013431976379195590),(1560,8117540287059971874949),(1563,29139809837073),(1564,67627347927078),(1565,1044962121572868231),(1566,218254735982601),(1568,53332488618013),(1573,279256165937225769),(1574,572019281593229374),(1577,53332018634781),(1578,999917329071677590),(1580,1787975784867209222),(1581,391835709247488007),(1582,140202431127709),(1583,62128782958640),(1584,62126567923729),(1585,1148545463832207567),(1587,274745968568901670),(1592,968374535534575763),(1593,441403896880578610),(1594,3542193746400837730332),(1596,50583239294995),(1598,1148550411634614455),(1599,69826370822199),(1602,1013427027301343385),(1604,463901001410486297),(1607,382836208453361669),(1608,140202162446502),(1612,454892702174257172),(1614,15053115172981817532478),(1616,7305658334849832984711),(1617,8191322743263783526545),(1620,1824004580007124998),(1622,382835108136296470),(1623,29140078370836),(1625,572019281996062765),(1626,140203907670241),(1629,14362288213),(1630,14942299601101434576972),(1632,7637744768020833730696),(1633,121510330744989),(1634,24741763383321),(1635,11953940565910712549380),(1636,69218862224589580804358277),(1637,29140346839060),(1639,43985028718597),(1640,77379554490081266919276701),(1641,62129789829217),(1643,572024229395554372),(1644,12027736550504988786756),(1645,69825498677327),(1646,968375087236694163),(1647,572010483016982553),(1650,7674638256168252833927),(1653,572010482681323537),(1655,279256163923714069),(1657,1148550411634647111),(1658,1842018980529963033),(1659,279807698028244488926941003820),(1660,46732801155089),(1661,56629546967087),(1664,9408825870374407446678)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2708329 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18ac40a841b1791 0x309400386170976 0x150443684bd09f6 0x2a625a849d08ae) (w 0x2a4121c1c90ec9 0x1f435587db093a 0x14ac32c842a80fb 0x1eb400387b90c2e)) (q (w 0x185c24e84bb00fa 0x2a64d9855280fb 0xa963d384130969 0xd121a3caaf07f9) (w 0x209c398839d04de 0x7d43684345800e 0x28ac51983a908fe 0x1dc1a3408d811a))) (q (q (w 0x4c427b839505be 0x26a40908b6906d6 0x1a740468541060e 0xd141ad83550d66) (w 0x1f5c3bd81b3146e 0x17941718793096a 0x1f40048007028e 0x13dc1fe408d854a)) (q (w 0x2abc2eb8121872a 0x1d2c16f80770262 0x1c0a387d70ef6 0x6e4152807d096a) (w 0x2404681c30396 0xa960a18816811b 0x107a1a2c6fd07a9 0xb8c3b287d70f22)))) (q (q (q (w 0x12d2121c243068f 0x12ec12187a7054a 0x1e9a121c08d0c2e 0x25ac05442a58b5a) (w 0x72461286130fa6 0x90c2f287650fae 0x31ca03ec08d00fa 0x62442a408d897e)) (q (w 0x1a0c3728b6506da 0x2a6171867d011a 0x4e203ec07d0f69 0x1f2a0afc2b502be) (w 0x20243d3407d80fa 0x1f425a81898a2e 0x156c2dd877a8487 0x28dc3c98147000e))) (q (q (w 0xdac2c9439585c6 0x1f4c2ab8a390512 0x51c00383950ef6 0x90c25a879305c6) (w 0xcac5d542438fae 0x50c1c381208513 0xf1c07e802d0592 0xa1c3c883bd079e)) (q (w 0x60c3d385310eca 0xf1c0348090805b 0xa1c3c887d3079e 0x90c016c02d0eca) (w 0x29c3bd406980fa 0x90c03480918eca 0x81443440698fae 0x1d9407284ed0fe2))))) (q (q (q (q (w 0x161c3c9855b0fb6 0x1f5c1718a370606 0x1a625a824300d2 0x19944e682eb017d) (w 0x11cc26184850752 0x16ac16a86e501fa 0x11d461e41218d66 0xe84228871107de)) (q (w 0xe8c09083f107e6 0xf3c3f941218d66 0x36c654815d139a 0xdb43c086b30242) (w 0x50400740db86e2 0x25416981b51482 0x3394007412183b2 0x1ad404382d9010a))) (q (q (w 0x1a540cf8b5b0242 0x19c2090c1d90a2e 0x35c2628ba511ae 0xdc4090877b0376) (w 0x27ac340415d86d6 0x21c0cfc28d0b46 0x4841c081f906ce 0xe5c54d82b90ef6)) (q (w 0x1c4c152874b02ba 0x1dea0ecc7db0eca 0x10bc10381e305da 0x184c3e9896b0aae) (w 0x8163d38145064a 0x9f40ae895b0e95 0xacc298838d01b6 0x67a06dc36d06e2)))) (q (q (q (w 0xe040fc808705b2 0x36c630874b0242 0x2ed206dc3530306 0xd5c0f688d70222) (w 0x6ec06b84c506be 0x1d9410280db0ef6 0x1f6c00481d906a6 0x1a403e84b50fae)) (q (w 0x36e28b86ea80d3 0x4860c980730345 0x1e043598ca90abd 0x5761b8838f11ae) (w 0x2e72034c0690f69 0x1a6432d80570cf6 0xbec30282e703ea 0x1d9406e8bf905ee))) (q (q (w 0xbf413686f3159e 0x12ac21541938fae 0x1d940cfc5170ca2 0x1a40c987a70fe2) (w 0x1c8a0c9c4b500fa 0x1a40cf87d7005a 0x9fa016c19300fa 0x12ac1fd809d04f6)) (q (w 0x22e20cfc5170ca2 0x16bc0fe874b05b6 0xc0c2c389c503ce 0x1e443b28651005a) (w 0x64c1a98723033e 0xb625a807d00d2 0xdec4ae83b10e95 0x7cc3e9896b09aa)))))) (q (q (q (q (q (w 0x145c2f2833f0332 0x19440f3826d09b2 0xb4034807d0fae 0x1a628b8af8805b) (w 0xb63da802d0969 0x25d400a8013105d 0xa840a740138036 0x340430783fc802b)) (q (w 0xeb459b407d83aa 0x6660e18b868327 0x1d1c13a840912f1 0x22c4d0419f93ca) (w 0x10442374047808e 0x21c0588cc1051a 0x317c1b681fa8117 0x76622b83848347))) (q (q (w 0x115c1d3804707dd 0x1d843ad875d0026 0x121c2398798808f 0x22a0f9c38517da) (w 0x1d2c398807706a6 0xdac0fe86791016 0x1dec3228969039e 0x1e4c3ca86170cb2)) (q (w 0x185c4968af4840b 0x123429582050572 0x1f6c3b2802d0f4e 0x4c40ec87d2840b) (w 0x8143ed852b008e 0x29ea023c7cb0f4e 0x20120ecc0dd062a 0x13b40ae852b062a)))) (q (q (q (w 0x37441787f104ee 0x1e9c30b81470976 0x1d92023c4b5008e 0x816023802d0076) (w 0x24e457a81e304b1 0x1f6c0198053024a 0xcc00b84690cfe 0x12341818155029e)) (q (w 0x160c2db855b01ba 0x724016822d06d2 0xb6404542438f96 0x1d0c12d894f03a2) (w 0x21b44e28bed09f6 0x53c087815500a6 0x37417b83530392 0xb9c49c847503c6))) (q (q (w 0x5c181848d131e 0x7240aa814f0066 0x1e2a045c24301ba 0x1f4461283a71456) (w 0x53c00b80330116 0x90c06e81c902aa 0x1bec61e841c8117 0x11d423984e518ea)) (q (w 0xe9c5f68193090e 0x22c3e387c30436 0xb4116824315fa 0x12d4023820501ba) (w 0x7ca045c283008f 0x201441e810f074e 0x1e4c276815d01ca 0x37441787f104ee))))) (q (q (q (q (w 0x1f6c28b856d0f4e 0x12d4023802d0116 0x7ce0a180ac8117 0x11c28b808b005a) (w 0x543594047896a 0x8164f482fe8117 0x18ac3d3885d06d6 0x11c112822d041a)) (q (w 0x202c4464243805a 0x1f4456836b09aa 0x1dc16f8aaf07fa 0x72c3a5813118c6) (w 0x1f2c3bd81b30372 0xec3d387930fa6 0x123401683b50bca 0x8b42c1403b8eca))) (q (q (w 0x11c121803a8367 0x90e1168c908077 0x18ac3e589e903b1 0x185c01d81470976) (w 0x145c505403b896a 0xec65d81d98ca2 0x182201dc02d008e 0x22023c01308ae)) (q (w 0x193c21042598076 0x13643e5837f10ea 0x8b466e81c1063a 0x9643d384bb064a) (w 0xec3ed802d0c2e 0x7fc12f874a8383 0x744b589d90896 0x1f2c3d383250c26)))) (q (q (q (w 0xb40e083b509b2 0x28c1cd401d8076 0xfdc37289a70f02 0x2c2051c1c9089a) (w 0x2c60e8808705b2 0x184a051c4550145 0x28ac1fb41c18076 0x33d4612896b1366)) (q (w 0xec26c81c90c26 0x7625a87cb003a 0x8bc036814100a1 0x2143a9422f87b6) (w 0x20c039870f0156 0x8bc263800f0242 0x77c073843f16b6 0x81c539877b0e96))) (q (q (w 0x1f6c4b584d90fa6 0xec00e85170382 0x12d201dc4b5005a 0x74016803b03b2) (w 0x114c49584c0803b 0x15140d18782805b 0x172201dc2cf0cf2 0xc9c33a40ab85b2)) (q (w 0x39e00c80e910f6 0x317c1b6827503f5 0x19e43bf87830a7e 0x3a60e582cf08ba) (w 0xe2404a82d3056d 0x1ed204ac5db0452 0x13ec538401d803a 0xe6c55683988243))))))) (q (q (q (q (q (q (w 0x32bc0f686b28347 0x7243fa89e3139a 0x2e6a0e0c0dd09da 0x14ac3eb81fb92ce) (w 0x7430b86590b4e 0x241467b4229896a 0x3460688c7884b3 0x8a212dc67b131d)) (q (w 0x74c2ca41898312 0x62411487a70122 0x127c2a480da8313 0x2cf40fd836b021e) (w 0x8a428b81891736 0x36e25a87d7003a 0x6263d38137015a 0x622114c1db1449))) (q (q (w 0x316401341898a56 0xa9c11f882e84bf 0x1be41b5805910ba 0x115c57a85b70c96) (w 0x624166848d01b6 0x62629587cb003a 0x9ee17a847f1121 0x1e9c2db852b11a9)) (q (w 0x9fe00e82cd15ea 0xa0e30b833b142d 0x62413f879f003a 0x9fc0e0876484ff) (w 0x305a0e0c01d0312 0x13b44848cad0222 0x7946478287859a 0x9fc0e0875b113e)))) (q (q (q (w 0x6263ed801d0312 0x7cc3d341c194ae 0x36e0c4851701b6 0x227c38081e5050d) (w 0x36c0e082e30eca 0x273415e40db803a 0x12d406d87da8313 0x191a004c00901b7)) (q (w 0xdac57a85b713d2 0x1f2c3b2865917a6 0x743158617059a 0x70652b80098012) (w 0x32420f9c13114a5 0x1e9c1668909041a 0x9fe0e0801d0eca 0x1f5a143c1c10ec9))) (q (q (w 0x7413f82cd1912 0xf6c2c8428d850e 0x19c18084c71686 0xa861668bd903c6) (w 0xd9460d85db17ed 0x145c06d82a106a6 0xce400e828d0012 0x7413f83030382)) (q (w 0x2f72004c2870c2e 0x243b2877b01ae 0x263ed801d0382 0x35e36d8ca9119d) (w 0x12d206dc1310c3d 0x10c1cd40098012 0xb8c10781a88087 0x7061aa86ce8353))))) (q (q (q (q (w 0x89a004c0090f69 0x73c0da80ad0092 0x1e9c3bd8765026e 0x2b625a862b13d2) (w 0xd743e581c30739 0x89e06e88b2841f 0x1f2c107827f815a 0xd8a107c01d06d6)) (q (w 0x1a7406186c709be 0x15413b81f70d3e 0x32441068249048a 0x278c19e84b50f4e) (w 0x12240e48b090ab6 0x13643e5801d018e 0x10a41784055841e 0x274c1f383e30a7e))) (q (q (w 0x11d4068838f090a 0x1ae456e882b04be 0xcc12281e50d66 0xdb45cf8b3d042e) (w 0xce1718c8f06e2 0x18ac01982050fad 0x123402a836b003a 0x724657808a8067)) (q (w 0xdb400e803301ba 0x1b22019c05506e2 0x2c240de800d18ce 0x2401984d90912) (w 0x1541b8836d003a 0x1f4a019c4b5091a 0xcc3e54055801a 0x1a603480088067)))) (q (q (q (w 0xce019836b096a 0xe6c5e981c30159 0x152045c0330f96 0xb8c42e880b16ee) (w 0x74003800909b2 0xcc3e5805597a6 0xe1c3d3408b8116 0x17ca045c08b015b)) (q (w 0x13c11a40c380b2 0xcc02a404f844a 0x1a202ac7cb0116 0x1a625a8055015a) (w 0x58428b8a0b0fad 0xcc00e80690ca2 0x134a045c0550012 0x242db85d10ace))) (q (q (w 0x194432041f7803a 0x1a404581f70012 0x15428f803300aa 0x156629827e8067) (w 0x1e9c1c3801d0f96 0x2f343d040698c26 0x15400e408b8f46 0x74045838700ab)) (q (w 0x1c00e87cb0aba 0xc4268406980d2 0x97c0ea81b10546 0x27a43a583470ef6) (w 0xe441c6810f0d66 0x2e6c59e836b06da 0xb0c15d82cb0c56 0x8ec3c98c8f0066)))))) (q (q (q (q (q (w 0x1f5c30b801d0606 0x19a465484988117 0x7dc006840283ef 0x13640e486db13c6) (w 0x7401980090116 0x7de29581fa8117 0x83e3eb89b10fa5 0x74045855d003a)) (q (w 0x1a43e584b5000e 0x314c056827e80d3 0x152045c01d0c26 0x1c00e855d015a) (w 0x81202ac7cb0116 0x1a400e862b009e 0x1a602a83030012 0x240c213838d1015))) (q (q (w 0xcc03487d30aba 0x12d400e8055000e 0x29fc04840558f96 0x1a628b874b013a) (w 0x1a426a85d50ae1 0x194415c861708c2 0xbf4019801d0596 0x1a043d380550012)) (q (w 0x12d402a800903b2 0x22e5e687d680d3 0x156c4f5859f1325 0x185c3eb874b08da) (w 0xb2c00486510572 0x1540348033003a 0x15432885171416 0x1362034c4b50012)))) (q (q (q (w 0x7ec201839101ae 0x1f5c3e9800d02c2 0x145c00486510066 0x27600e805500d2) (w 0x584201839101ad 0x22c3eb84d9042e 0x240198651013a 0x76400e805500d2)) (q (w 0x7625a800900aa 0x1ed2019c12f00f9 0x15641a801d803a 0xb8c51b834514f5) (w 0x18c60840698392 0x22e154801c80fb 0x2760368073001d 0x19a206bc0550ec9))) (q (q (w 0x17a41c687810a4a 0xdac32385b715ea 0x13ec171859903da 0x139a0b0c1c910da) (w 0xb0437d8705174a 0x26bc5e98c3d0cd2 0x12f400e847b0c56 0x17c02b81c910da)) (q (w 0x13ec51087a712ce 0x123443a845710da 0x1f6c06b81c90642 0xcac20c41fb8f96) (w 0x16840fd4205894e 0x896145802683f7 0x1b403984d10329 0xb7c55784f50112))))) (q (q (q (q (w 0x1cc41aa8068846b 0x1e02034c1c90696 0x2c541ce882704de 0x1a406486690516) (w 0x235c171834b146e 0x1f2c0e487d70f4e 0x2012122c08b01ae 0x26343bd425f97ee)) (q (w 0xa1e3d3827f8962 0x12941fc8c2d0862 0x30a400e80d703f6 0x7415481fb003a) (w 0x80e1018cc883f7 0x582146c0230ed5 0x58600981c911ae 0x26bc42e8823008d))) (q (q (w 0x185c32c81608543 0x1543b287a70fb6 0x43c12f41618f96 0x97e2ec83d70946) (w 0x116c3b581bb0519 0x24fc08786290e76 0x1540b08755003a 0x4ec62e80f8851b)) (q (w 0x35c258801d0ef6 0x5840fd84a5122e 0x7ea09dc28d003a 0x150209dc13b0486) (w 0x4ec1544161849a 0x3dc510413b803a 0x16c42fa844508d6 0x7243bd8c5d07fa)))) (q (q (q (w 0x1e9c3b2825f0962 0xed400e88350ba2 0x174447d826b02fe 0x3de122813b058a) (w 0x1f2a0fdc9cd11c1 0x802045c08b01ee 0xe1c3eb89570aae 0x22c00e8bd70786)) (q (w 0x1032045c08b0486 0x7409d808b03b2 0x19c47588ce8117 0x19a43c081a281ef) (w 0x239c36d82c30222 0xb8c38081c901ee 0x1e9c02a87650277 0xa0c04540558116))) (q (q (w 0x15600e8055128e 0x1f2a022c04517ad 0x15600e82a900aa 0x35424584f10ef5) (w 0x19c1cf8151018a 0x129404580d71136 0x30b41e1893f021e 0x74154801d00aa)) (q (w 0x3ec11440558a56 0x35e07f800e8117 0x1ed43f089770a35 0x3fe3ed805510da) (w 0x68e3db8c530ef9 0x4f205cc0b90f6d 0x14c15a83ed0786 0x334c205851a827b)))))))) (q (q (q (q (q (q (q (w 0xe6c1488bc083b3 0x8a637e8c2b0732 0x24e2121c0550fc1 0x1e2c34e8c3d0176) (w 0x15c00b85051422 0x2ee1f383c0802f 0x3002122c53f088e 0x146c4364017802e)) (q (w 0x5d43008414849b 0xea41d3839b057e 0x336461583550516 0x143c11486fd0a42) (w 0x150461289b707ee 0x283c34e86df0453 0x30942f2848d1422 0x7d4447425f8a0a))) (q (q (w 0x58a141c88d0dfa 0x4fa146c32b026e 0xa343d3413f86e6 0x4e439d42a59352) (w 0x4fc1528077056a 0x60c2468283018a 0x203c000869d08b2 0x14cc2828c251422)) (q (w 0x214007413984be 0xc43aa8ca316ea 0x1cdc407813f03a2 0x8a422284590a66) (w 0x283c28284fb091a 0x309450886df0d3a 0x14c430b81390976 0xc612180ff0bca)))) (q (q (q (w 0x21637285611405 0x18142e583cf0d2d 0x11fc13782f50c02 0xd6c37e839d15c6) (w 0x1c9c1fb853d010a 0x26dc29f84470dca 0x17940188139984a 0x5d2018c24301fe)) (q (w 0x2ba05ac665016a 0xc43da40af97d6 0x309424680168063 0x5e12280dd02aa) (w 0x55402f80570486 0x2ba122c0dd184a 0x1ed2057c1d1155e 0x68a018c031048a))) (q (q (w 0x179411441a380aa 0x13fc28286e50d3e 0x8a66128a110dbe 0x26a406280770519) (w 0xa0c3b5874f0e72 0x1a7c246813f18a6 0x203c00084ff0dca 0x14cc2828c251422)) (q (w 0x68c246822908b2 0x68c09c80ff0062 0x68e01880ff0bca 0x5c05c8a0901f9) (w 0x55402f8057184a 0xc402a81a316f6 0x156c0cf87b0802f 0xecc195813d04ba))))) (q (q (q (q (w 0x37c3de86a304de 0x67415c8c2b019a 0xd7439683990a42 0x1b5450784fb0bca) (w 0x26d428283f71422 0x1edc2a0876d16be 0x9cc0c7413d80aa 0x14cc1b78c2b019a)) (q (w 0x1cb409e83990a42 0x1414361868d06ba 0x1edc4da8b5f141e 0x1a8a09ec76d00aa) (w 0x6740ea80c5051a 0x26d4042835d0dfa 0x1543db853d0eda 0x1164223873d00ee))) (q (q (w 0x1db45af813d0a7e 0x1d5c5bd8232810b 0x123400b876d010a 0x2b6200bc03101fe) (w 0xff2018c0c51042 0xb7c55780af08ca 0x3fe11584ce810b 0x1dc15183ff0519)) (q (w 0x8bc3eb413d8656 0x1f6c3a58953027a 0x6e409887a70656 0x1cc20c7c5350396) (w 0x202c2c9829f104a 0x21941b980390c76 0x27cc1718a910c32 0x67e195831e8073)))) (q (q (q (w 0x8b4115813d0e89 0xa3455e8254827b 0x247c09e8cdd056a 0x230431d817f04da) (w 0x67c1b5837d0102 0x63c09887a70656 0x135c26e89f30072 0x72c0dc848d0a6a)) (q (w 0xa340af81668073 0x4c401887a70656 0x336c0dc848d027e 0x5c12187650072) (w 0xe60bb82b48063 0x4f61bc829f0c75 0xc201cc0390361 0xc63da80170392))) (q (q (w 0x5fe31a88a10c75 0x5c01881c30ef5 0x16e422b86f6802f 0x90c00b87d70fb6) (w 0x63e55d88c08063 0x16dc02c82cd0df1 0x13fc5088b53101e 0x15b466d853b0dc6)) (q (w 0x10da0cfc4570ab6 0x274c26b84dd0a1e 0x1bdc60c85bf033e 0x123400b84570ab6) (w 0xc63ed82430062 0x138c54486330f05 0x17f466b89d2833f 0x283442f881b0a1e)))))) (q (q (q (q (q (w 0x115c3e9896b03d6 0x68e0188243002e 0x26cc38a827d0315 0xe9c40d89ed0ad2) (w 0x5c0d187d103d6 0x32ba018c0310486 0xa74341418b8a1e 0xd6c1f681a50846)) (q (w 0x309405282f306aa 0x2b1403284590a8a 0x72c165861b1512 0x82429486ca80cb) (w 0x7440a18465012e 0x14d443189d2814b 0x62c4e941a38a0a 0x137426b85c3123e))) (q (q (w 0x180413d8c388317 0x18ec31a817f071e 0x4e44f985390316 0xe4c464418b8346) (w 0x17ca07ec84d01fa 0x14c1f783ed079e 0x150407e80c502c6 0x218c1fb40fd81a2)) (q (w 0x69627f844f0a6e 0x30e1f480c307d9 0x3f406183c302b5 0x34427d84ff034a) (w 0x232440740fd99b6 0x56e37288a513fa 0x5bc464880f0d15 0x188c4c284cb0722)))) (q (q (q (w 0x14ec227815b08e6 0x336c07e813913e6 0x1944d4818b01a2 0x17cc09180be80cb) (w 0x1a0c14d86011222 0x5fc2e58b8319b2 0x27f436e8173195e 0x1a44342850f0e4e)) (q (w 0x135c4e986e50d82 0x4e429c89f309ba 0x5cc41940bf8346 0x19ac34786650246) (w 0x1acc1d4847d00b2 0x171c1f483ed0d6e 0x3f6657817f084a 0xdd41c78c591661))) (q (q (w 0x335c64e83c90c02 0x3f423f850f07d2 0x4e44f98539017e 0x2fe26b84dd0346) (w 0x13fc0d28a1f0185 0x280a061c13709f6 0x164108824b03ca 0x22944fe880f1222)) (q (w 0x92a02cc9f30dca 0x23741c883e703ca 0x16431189851366 0x30c09c853b089e) (w 0x19405f80d119b6 0xc42f2848d002e 0x4dc0a382430306 0x89c05f40598f4e))))) (q (q (q (q (w 0x164113876480cb 0x62c0324059802e 0x5c02a80b909be 0x16401885e5091a) (w 0xc402c85708063 0x327429c83ec8063 0x8fc11e8bc10736 0x21940d186191896)) (q (w 0x12343f088a906e6 0x5c11384dd00aa 0x336c09f40598062 0x19624682270486) (w 0x5ec0bb81cd015d 0x5c02c80648173 0x208c44940318062 0x16645483731896))) (q (q (w 0x1ed2032c1790359 0x2b44bf40bf8062 0x1e9c19687a70fc2 0x73c04c40c38fbe) (w 0x3f609582b50133 0x212091ccf513a5 0x170c31d408583a2 0x8ac02841398a0a)) (q (w 0x73c529405180da 0x56e1968a16827f 0x5be3fa870b16e5 0x241457a8bf10fe9) (w 0xbe40f7816f06aa 0x235c06e87d30b9e 0xb0412c416f85c6 0xd6c1aa890515ea)))) (q (q (q (w 0x115c0b7855b0fe2 0x1d9425680fc82df 0x93406140fd882e 0x108407e81c902de) (w 0x135c3ed802b0fae 0x1f7c30687b509ba 0x56e0ad87e08187 0x273438c85a90ac5)) (q (w 0x1f4c4b585570b9e 0x7f413c856a82df 0x1fd20b9c2db0b5e 0x17941a9817302de) (w 0xac3eb81c90666 0x79c3f8826d0f6a 0x13743f0815b0f4e 0x1794455860d0f6a))) (q (q (w 0x105c2c4876482b7 0xccc2f288ab02b6 0x5be196842c82b7 0xfc0b989eb0fa5) (w 0x4e41a9835b12f2 0xcb40a1816f0732 0x1f5c19985e50f4e 0x5be3da81c90056)) (q (w 0x5bc1b981390245 0x18343da84d709ba 0x56c01587d70392 0x183407e84208247) (w 0x30e3ef80c30246 0x3f63ae80fb0ee5 0x48e256832f096d 0x2ada09cc0b70fbd))))))) (q (q (q (q (q (q (w 0x21443a581db039a 0x56e25680c50256 0x73c091c1370245 0x19742ad84a882df) (w 0x56c2aa417388f6 0x5cc30587d312d6 0x1f7c09c847b0842 0x1392061c5110186)) (q (w 0x10ec277408d811a 0x114651413986e6 0x1ea022c1d10a46 0x30c3ef4025804a) (w 0x30e1d48cce80f7 0x16620adc3c70a15 0x5ce1b98a93022a 0x328a024c04917ad))) (q (q (w 0x1240da41778a32 0x5e607882b48093 0x26720c1c35d0339 0x62e17180cd01be) (w 0x38e071835d1099 0x5ac0b380ed0569 0xe84626868281db 0x120c243835508e6)) (q (w 0x1d920ceccaf109a 0x68e03d87db10ea 0x922024c1430091 0x1f7a0d2c2130522) (w 0x2b320d1c1a30a22 0xc6425685410262 0x1f6c22b812b056a 0x68c3ef807b0a22)))) (q (q (q (w 0x294c062819c835b 0x38c33c89a90262 0x1f643d888a906e6 0xeba0cec4ad0056) (w 0x24c0ea88fd17a2 0x294c56c823700d6 0x1d340ea8c410efa 0x67441c8131060e)) (q (w 0x115c01584ad0606 0x5bc3ba406b8c1a 0x48a0b7c02b0f46 0x1df43a6819d83b6) (w 0x5bc18387790f52 0x1ae22b806b1882 0x1e7c09b832f09d1 0x1ac3e287cd1072))) (q (q (w 0x6b4025802b095a 0x1ae03d87df0346 0x5be01588390fa9 0xc1c3bb89a90245) (w 0x5bc3d280b701c6 0x1f7a05bc7dd0f8e 0x1ec03580b70096 0x12e0d687df0346)) (q (w 0x1e9c3a5819d0ef5 0x68c47f804a80d7 0xb744a7404b8fbe 0x1f4a022c523008a) (w 0x18343da80dd111a 0x1f7c03d87650c16 0x297c0858168816f 0xad430681310132))))) (q (q (q (q (w 0x4ac256802b0632 0xdcc5cd87d68133 0x26401587e10f4e 0x38c183806a8133) (w 0x183404c87b50606 0x26641a806b8a22 0x2a1c071c1db03e5 0x21145068745018a)) (q (w 0x26401587b10f9e 0x12b403583290c16 0xca432681f68217 0x42e08584ad00d6) (w 0x31453e80e30e75 0xac3d08a0d108a 0x12b403583290c16 0xae04c810b0f6a))) (q (q (w 0x1ae256813707bd 0x2dc035802b0a21 0xae03d87df0096 0xaba025c22d0c91) (w 0x1e12035c651070e 0xb1c615407b845a 0x7c421940998732 0xad40b140b783de)) (q (w 0x22e661808a81c7 0x35a085c32b06a1 0x23e407140d781e2 0x3ec195812f039e) (w 0x48e1c182d681c7 0x6541a682811175 0x73c07d84f50116 0x1dc042408b8112)))) (q (q (q (w 0xe601c81648257 0x75c00f81790265 0x1aa00fc4af0656 0xd6417c406b8a3e) (w 0x1994131413385ea 0x138408b811314de 0x16e42cd840482df 0xac2a74195859a)) (q (w 0x32bc112402b8fbe 0x1842de8b330cd2 0x4745cf811b15ea 0x1861718b1d059a) (w 0xaaa0cec52d12d1 0x2f1c42441a394de 0xa6c2bc41ad980a 0x6d62998ba68363))) (q (q (w 0x79e27e8501147d 0x7ea0c8c191161d 0x235c0f8c6b3184e 0xe64137829306da) (w 0x7ce1a5839d104e 0xfb20fbccef05ed 0x336201bc057006e 0x146c28286e1080e)) (q (w 0x21d4586886d04c2 0x1f843ed81c908ae 0x7f602b83ec83f7 0x16e443a81d910d9) (w 0x7ec3f087db0392 0x1eda0ecc7650f96 0x7f20fdc02b0062 0xc442a5804708f2)))))) (q (q (q (q (q (w 0xa8458781190192 0x1543d387bf05c6 0x5ba0fec02b08ae 0x35453c815500be) (w 0xf0c28e87d282df 0x5bc0b084c1005a 0x8b422b8873038e 0x7f43eb87bf0392)) (q (w 0x76402a800908f6 0x7242c0402d8056 0x364064829716c2 0x2c3c08c8b910622) (w 0xb43ed416f85c6 0x233c4998872805b 0x244ba839f0392 0x185c0ec80550972))) (q (q (w 0x1f6c015802d00ce 0xac02a87be805b 0x2423d83d103fb 0x724015802d03b2) (w 0x235c075402d8fb6 0x3ae1718b0f0232 0x112422884771669 0x11e41f688d3092e)) (q (w 0x3240a688e1052e 0x76658781191722 0x8461e284491111 0x18544a084770b2d) (w 0x1d9401687ca8427 0x173419e81f0805b 0xd2c0f681f30b32 0x11ec298876911ae)))) (q (q (q (w 0x111413f876883db 0x7b623d853103da 0xa1c3a5809b16b5 0xac30b83030caa) (w 0x7140dc802d094a 0xb423d85310ed2 0x2ea0f6c02d03da 0x1eda05dc44908a2)) (q (w 0x16641aa835b02ba 0x235c1a581f302e6 0x156437f808c82bb 0x101c0fa86990d3e) (w 0x11d4068848517da 0xdc4c782e71272 0x2ea01bc0dd0186 0x1bf401b805700be))) (q (q (w 0x8c06e814f02aa 0xb4298815d0f6a 0x11243c5402383da 0x217410d819316a2) (w 0xe3c1ad81f1050a 0xb8c3f880e50746 0xde27680dd0376 0xe3c1c986270fd9)) (q (w 0x6ec5f48485090e 0x9a40c3408d81ba 0x1e9c1b4822d1946 0x23401b851912d6) (w 0x1f5c3da877b0e96 0x7140dd85310fc2 0x8e01681ed0046 0xde5ad810507f9))))) (q (q (q (q (w 0x162011c0230f7d 0x154202cca930222 0x2341e183d70baa 0x1e9c3b48bd701ba) (w 0x6ec02c877b0a32 0x19545ec80f703d2 0x1f843eb87bf059a 0xb429886170046)) (q (w 0x246405a40238056 0x5461e821f05ce 0x215c359869d0d4e 0x53c600805700be) (w 0x1da2046c5b902aa 0x129423d85310272 0x11442408842816b 0x15941ba862d0892))) (q (q (w 0x30044eb808c8177 0x2ec05a87b501ba 0x9a046c5b90a62 0x9e0aa805700be) (w 0x2d6665863105f5 0x1efa061ccb30401 0x236011802d011a 0x2a2c491862302b5)) (q (w 0x15da072c5b906e6 0x1fea082c5750fd6 0x18142fe82f7071e 0x1adc38480e5020a) (w 0x2ec2dc8c1302fe 0x2a4c3b440e58a62 0x14c407280dd0292 0x41606e87b481cb)))) (q (q (q (w 0x3944eb80c3016a 0x234011802d0b72 0x2d64eb80b4811b 0x15ea046c08d0fc1) (w 0x2d2061c3cf0432 0x114457240b58b72 0x24e41668aab12aa 0x1ae4335871d024a)) (q (w 0x2d439588570d6e 0x30c1bb806702a2 0x39629880bb0b72 0xb34609893517b1) (w 0x39406c80c90cd2 0x16e406185310176 0x234011802d0fc2 0x149c100402383fa))) (q (q (w 0x12d417b86010c5a 0xda046c7e1091a 0xc2435480931146 0x274046835315be) (w 0x74c27888f9055a 0x19544e280910e96 0xb430b8b0f0f4e 0xac011848d096a)) (q (w 0x32bc2668200806f 0x123425a80371382 0x17043f040378046 0x215c0ca8b6c811b) (w 0x18142fe82f70c5a 0x2cac05a894d07a6 0x1f842dc8673021a 0xde0118037011a))))))))) (q (q (q (q (q (q (q (q (w 0x2ec2046c6110969 0x2d622284510242 0x2ee06480d915a1 0x1f4a05ac0b5163d) (w 0x2c5c28380b5011a 0x1dec0e986550176 0x3642468617096a 0x43401b80c901aa)) (q (w 0xac011802d0fc2 0x2d60ec80ea806f 0x2c44a7807f0d51 0x147c47c8b5b013a) (w 0x1d2c0e98c5d09e2 0x2c3c3d389c50122 0x8c01b8009005a 0x1844004407f8056))) (q (q (w 0xd8431f40bb8056 0x44c05d87d303d6 0x19c4e08c5b02a2 0x1fe011803700fe) (w 0x2c410186a9129d 0x317447c8b5b013a 0x1dec1d287a70a3e 0x18ac29887d316d6)) (q (w 0x2db205dc02b0012 0x2f3c1aa8151022e 0x16f41d2856f0a4e 0x2ec2ab8b2d12c6) (w 0x243c3a5862b0a62 0x13ec37540bb8796 0x11440878313015a 0x233c44481510372)))) (q (q (q (w 0x2ec0338b3f0422 0xb403f856d0796 0x70203fc023006e 0x2aa448380bb86b6) (w 0x1aa2061c1c50e26 0x2c44a7834d0106 0x317447c8b5b013a 0x3960ef84f10a3e)) (q (w 0x2d43d380c30e96 0x1dec062862b0a62 0x2d6015800901aa 0xac01b82010011) (w 0xb405a806702ae 0x2d601b802300fe 0x14c41d280e50f4d 0x2601580090c56))) (q (q (w 0x3dc5ca81490425 0x8444448451059a 0x1d2c0048067171a 0x1dec05a83cb121e) (w 0xb403f80c501aa 0xac0118037000e 0x8e0a581a28013 0x263b280090fb5)) (q (w 0x1efc5b481810fd1 0xb603180a10f96 0xde3d380410f95 0x241438519067d) (w 0x95a01bc0370f7e 0x211c3a5820d05be 0x20bc0f187b519f2 0xcdc08283b505c6))))) (q (q (q (q (w 0x2430b80370fae 0xaa01bc7a70056 0x1fe3df80418486 0x2863ce80550f51) (w 0x1fa05ac2430f7d 0xb6c03d4037806e 0x263c49c81e30922 0x14c02b805f021e)) (q (w 0x30e1818155029e 0x3960a9884107d5 0x21c11a820b07f9 0x50c03d81d1018a) (w 0x2440e4874b0186 0x8b42c287cb005a 0xdc00487d7076a 0xb400b87ca805b))) (q (q (w 0x99a016c7bf0056 0x22541f587d3073e 0x128c02982510786 0x50c651822f0162) (w 0x11b411683b50a32 0x1ed40488cf90e96 0xb43eb80091852 0x1e9a016c7bf006e)) (q (w 0xde3eb81910096 0x20c04386a900f5 0x12e23682df0016 0x2641cd82bf0515) (w 0x1ec334826d1856 0x23a4064810f022e 0x18c4e281c50c52 0x18c025874a80c7)))) (q (q (q (w 0xdc3e586b10122 0x2424687d7076a 0x6cc3d34037805a 0xed43f085d102de) (w 0x32d43e5404b8fae 0x1f5c01b87e10096 0x1ec2016c009005a 0x162a01bc02b0062)) (q (w 0x24e447a806700ba 0x1c0402c404b83d6 0x2fc015405985c6 0x1efc3e5861100c7) (w 0x26609d87a680f7 0xc0c2c740b1805a 0x1f2c03d87d30162 0x1643d3407b805a))) (q (q (w 0x21c012844080b3 0x1d2c01f82dd0b5e 0x43c0488cf90676 0x30ec03c87b5195a) (w 0x1efc02c86170b1a 0x12a2012c0090056 0x1641818025011e 0xb43eb807b0a62)) (q (w 0x232012c02b016a 0x5f201fc025091a 0x133442480d90c0e 0x12c49c8c050726) (w 0xfc3e981eb172a 0xb403386b10606 0x33cc3e9403f804a 0x174473804b0046)))))) (q (q (q (q (q (w 0x26418181c9119e 0x1f5c063802d0012 0xb6012803f0fc2 0x17443d38a831721) (w 0x1f2c63e85e50cee 0x1f5c01f87e1005a 0x5fa012c009004a 0xf1c2b9845f0212)) (q (w 0x30f400d83ef07d6 0x28ec37a8709002a 0xd5414580690d66 0x1cc443289af04ee) (w 0xb8c14c8373105e 0x18bc5e94015938a 0x5d416885571232 0x1abc5b6869d0d7a))) (q (q (w 0xdd45e9401b8d66 0x2f400d402d8522 0x9c4c7835505ce 0x1bf40a78015138a) (w 0x7240aa805f00ae 0x167433d401b805a 0x544092800113ee 0x1da2000c69d187a)) (q (w 0xb9c0ba818509d6 0x1a9c0008003000a 0x1adc359866b0d3a 0x1c443b44001804a) (w 0x17f42ff862313ce 0x17141ba863b0c6e 0x242f2801b002a 0x540008025014e)))) (q (q (q (w 0x1fbc00485e50036 0x5dc3d34001804a 0x27143e5877b0e96 0x29c000826d0f7e) (w 0x1794012801b002a 0x235c44940018012 0x72406480d919be 0x1b5c1d94003805a)) (q (w 0x30ac60680e50bc2 0x2c2458a807d06de 0x72406480d901ba 0x331a002c003005a) (w 0x19a461e83cf062e 0xa2c00ac6b30dae 0x36406e800506aa 0x1601681c90192))) (q (q (w 0x2b842bb83e51329 0x15c42986a5043e 0x6c12d81528037 0x2c2413782f50c0a) (w 0xc002835b1022 0xb40e480c901b2 0x208c44981f68007 0xb8c14c83731522)) (q (w 0x331a002c0c901b2 0x6e36b8669079e 0xdbc615807d0bc2 0x9e1cc839d06ea) (w 0x27fa00ac0150d6d 0x561aa80150522 0xc06e80050ed1 0x242f280250002))))) (q (q (q (q (w 0xb8c51b83d48003 0x6000807e8007 0x1f043dc806b0edd 0x24f42e18766800b) (w 0x2c8c281854317ca 0x71c26d402d97fe 0xfe28181c910e2 0x1aa4007886f00a1)) (q (w 0x21c04180890102 0x23e416f846d0016 0x1f2c3d387b50e96 0x12344e2877b007e) (w 0x29c2e08bff000e 0x54013400b8056 0x181c0118940802b 0xe7413782f513ca))) (q (q (w 0x2c8c00a835b04ea 0xac1e5800701b2 0xfb428484f8802b 0x5240a6893d07d6) (w 0x2c0168015038a 0x2e1e585e517fe 0x18142ab869f02e9 0x45c02f8bcf0cd2)) (q (w 0x2c8c3fc814f02aa 0x1ac3d340158392 0x29c1d287e10ef6 0x5600580150f96) (w 0x33ec23b89e701a5 0xc34469893d121a 0x2c8c1e581191722 0x10a40d880d2804f)))) (q (q (q (w 0x2504486860308ee 0xb659183cb127a 0x45c011885307e9 0x5406c8027005a) (w 0x1c1e585e50016 0x9400480010056 0x7946658bd88003 0x18dc311850a8017)) (q (w 0x1c24484857302fe 0x1cac145838f0726 0x2c46783cf078e 0x564598067034a) (w 0x1cac17b86050cf5 0x117c36680d0804f 0x23241988665198e 0x1acc36b86f50dfe))) (q (q (w 0x27143f7828b0726 0x222444d8401014e 0x22cc26688cf002a 0x2c1bb81a5004e) (w 0xa00ac06702a2 0x2b6a001c2e30e02 0x12467281a70042 0x21c47780af07fa)) (q (w 0x294022851905ba 0x1d343e6846d02ee 0x28400280550efa 0x27143f781c90006) (w 0x43c0058015014e 0x179446781510372 0xac012856d0012 0x6a001c00100ce))))))) (q (q (q (q (q (q (w 0x19c4be86b711ea 0x1606480d901ba 0x1324285868902e1 0x304c58a83490b86) (w 0xb944f9836f0c4a 0x794662400b86aa 0x19c0d2800b000a 0xc03f80c901aa)) (q (w 0x33a001c001004a 0x140c1fb86f1038a 0x100418985e517fe 0xf2c44489e1171a) (w 0x19dc5d887b4800b 0x29c3e5877b0fc2 0x1c46781b90a6e 0x100418984fb088a))) (q (q (w 0xf2c44489e1171a 0x2e2f2802b000a 0x2c06c84350045 0x27842008005005a) (w 0xf2c5c680071112 0xac01280010006 0x1b92000c0090bca 0x2d7c4da8a0f16fe)) (q (w 0x2a8a002c1c30007 0x2a9a004c35b1006 0x160e1835d000a 0x1cc2000c0010ec9) (w 0x2192005c82707c2 0x1eda00ac373105a 0x295c000401b803a 0x51c0c58a988043)))) (q (q (q (w 0xdcc41182e30002 0x1f2c01087be8047 0x4a403a884a8043 0x96000832b01da) (w 0x1e9a013c1310001 0xb600087cb003e 0x1234016850d1075 0xb601580210002)) (q (w 0x3ec0cb81a70071 0x1c8c3c784fb069e 0x144c09e810f06a6 0x301c0eb8a93051e) (w 0xc0c31583730fa6 0x401087cb095e 0x12cc010402d805a 0x32d43f0402d805a))) (q (q (w 0xe63ed87cb005a 0x4003801f0035 0x93c374403f8056 0x1bc078812702ce) (w 0xb82022c001056a 0x12600080c501f6 0x4b4470820d0dd1 0x40228165021e)) (q (w 0xad41298ba8808b 0x1124372404b8002 0xd42ef83ed08ee 0x309c3848693007a) (w 0xdb41b88781160e 0x203440288e10022 0x1140258165021e 0x75c3f087d30cfa))))) (q (q (q (q (w 0x1e9c02482e3091a 0x6c2578039007e 0x43e58007005a 0x46308802b0042) (w 0x40b3817902d5 0x123400884b48037 0x1e72008c7d70042 0x5a2016c0010a1a)) (q (w 0xd619581370936 0x151439d81d505dd 0xd4098849f09f6 0xb4253813501ae) (w 0x4401580010c2e 0x2ad43be402d8ada 0x38c40c831b0e46 0x8b4000832b025e))) (q (q (w 0xd62b680110f4e 0xd4281810b0f4d 0xb42b680110002 0x70c5af8cbc805b) (w 0xdb40738493016e 0x301c41b830b0f02 0x144c17a82f70ba6 0xb8c33e8001028e)) (q (w 0x2ac0ce40358022 0x1dc04a87e707fa 0x19643ed803b0e96 0x15b400885310c2e) (w 0x73c01680490056 0x130201ccc5d0002 0x15140e38161091e 0x1d2c5b481cb060e)))) (q (q (q (w 0x317401c83b50256 0xd41a9835d0e46 0x18443f087d30cfa 0x11ec2b680110002) (w 0xac05a802d05c6 0xbd443582f6806b 0x1efa01cc001028e 0xa6c31d84fb18aa)) (q (w 0x208c01c8355002a 0x43c0c18009108e 0x15b40088001100a 0xb41b982e308f6) (w 0x11c3ed4015806a 0x46c08e88c3076a 0x5454985030446 0x15b4008803506e6))) (q (q (w 0x5c25a8015805a 0xac2b68011002a 0xe74137800a802b 0xfdc34e8bc1104e) (w 0x14dc22781e71712 0x14041718a3708ae 0x155c054400b89fa 0xfa41838407036a)) (q (w 0x51c280800b092a 0xb8c51b893b0002 0x113c427400b8796 0x11dc24a89e108ae) (w 0x2c3f18be50a8a 0x40a387d7146e 0x2e171847b002a 0xa415a8725001d)))))) (q (q (q (q (q (w 0x1c8c0cd80f50916 0x75c25783530f1e 0xbbc3a540298002 0xe64087886b037e) (w 0x40a38617061e 0x209c17182f70606 0xc1456e402d8056 0xd40f78200806b)) (q (w 0xbdc4138019005a 0x12449d81d70052 0x12bc00882e308f6 0x1efc00587cb0002) (w 0x1cbc1e683fc8017 0x194425781d70136 0x1f8428a80008023 0x7e00f87ca8033))) (q (q (w 0x2e00580190f4d 0x1e3c39180f50569 0x75c016816506a6 0x87408787cb095e) (w 0x2f0c42e80ef0a06 0x1e9c02483730796 0x11ec00a80010fae 0xee400f40198016)) (q (w 0x400c832b0016 0x12d43df80150fae 0x6601582430017 0x129c024813f0ef5) (w 0x43c24680230002 0x6400a800b1526 0x5c00540198f4e 0x1234010802b0032)))) (q (q (q (w 0x6844a340198016 0x5c253801b040a 0x4dc195802b002a 0x5e00580010032) (w 0x6409b801514a9 0x2b6200dc00b0002 0x640e7828d01fe 0x200fc0010016)) (q (w 0x9400f801902be 0x7e0008019039e 0xcac14481b91595 0x2c0008019026e) (w 0x8452d8a5e8043 0x4dc00a877106ba 0x5c00580010032 0xd740104015803e))) (q (q (w 0x5400d82891336 0x5c00580010032 0x5425587ca802b 0x2e0058001002e) (w 0x2c3b588390ee9 0x5e207879a802b 0x663b681830f35 0xdc01888390f35)) (q (w 0x17ba00dc02b0016 0x2e04002401f839e 0x400f80150386 0x2c01386170476) (w 0x26a2002c01b0056 0x6e427985450006 0x35c62a816709f6 0x4c40058001026a))))) (q (q (q (q (w 0x2c30b823b0002 0x2b62001c0050056 0x4c40ed816714c2 0xc01880170032) (w 0x2c30b823b0002 0xac02a87e10056 0x3c1ed8ca08007 0xa2c33582b10166)) (q (w 0x4c4151820d1896 0xb8c43288a906e6 0x6c3cd80170032 0xc253803103f6) (w 0x51c30b823b0f96 0x154246800b0002 0x68402640038056 0x297c250894714a6))) (q (q (w 0x184407e4005826e 0x140628b771532 0x2c0a38ac3031e 0x13ec09b84390942) (w 0x3a002c001128e 0x1d2a00ac8f901f2 0x1f4200bc00103aa 0x7ac15c82cd10ee)) (q (w 0x15f42bf82470492 0x9ac0d58323041a 0x8c4005899718e2 0x1d2a00cc001026e) (w 0x14c00c800f01b6 0x1c8c30d801702ca 0x221c3088657002a 0x185c0028a7501ae)))) (q (q (q (w 0x251c015800b00aa 0x409b84390942 0x1043e580630006 0x425380628007) (w 0x452b87cb0006 0x1661b800a8007 0x1b1200ac20f0015 0xc3df8b6f01c2)) (q (w 0x5c0098b92802f 0x58c35980530f7e 0xe44d480fb06aa 0x33ac3bd8215021e) (w 0x244328a9306e6 0x445488390306 0xc171847b0016 0x4cc3dd8b328013))) (q (q (w 0xdb44df82950da2 0x2e6c51b83cb036e 0x51c00a87d7001a 0xc3df89c90002) (w 0x2382009c00b05c6 0x13c296843d11e6 0x2c1ee883f001a 0x11c2006c0030f4e)) (q (w 0x23ec10481590172 0xff42968465012e 0x2b141a9874b0fce 0x343e981eb1206) (w 0x12400081cf18ba 0x11ec3d380130ba2 0x37c576400d8016 0x6a4289836d019a)))))))) (q (q (q (q (q (w 0x70c5598a991702 0x343bd872304ca 0x1efc3f087db1392 0x1e9c11d800905c6) (w 0xac00580030c2e 0xdac081864a801b 0x43c40688050106 0x14c37c40138002)) (q (w 0x16dc3a5801302c6 0x18457a87d701d2 0x51c3df87e108ae 0x11ec00582cd0012) (w 0xc3bd80fb039e 0x8ec0068ab10002 0xac00586170f4e 0xd7407d877a8013))) (q (q (w 0xdcc0878c4b02ce 0x3600580011526 0x43f080110fb5 0x1d2c54f877a8023) (w 0x30c403884f10f1e 0x1240b3816d101a 0x43e581d7095e 0x75c0068011059a)) (q (w 0x8ec00487cb095e 0x1e9c00586170002 0x1a1c59940098056 0xbec30382e70756) (w 0x51c0f588490e2a 0x12d2006c00b0002 0x1efa004c0090006 0x19413540118006)))) (q (q (q (w 0x25c23282090102 0x119c3f383fc8027 0x2c0f58ac4802b 0x7340918012802f) (w 0x3ec09788f9002a 0xe00081db0006 0x1f9c00180ad0065 0x1d2c0ed800d06a6)) (q (w 0xc0c30887d3002e 0x3ec00880070012 0xe000802b0ef6 0x1d2c56281eb0401) (w 0x180c5a3400d8016 0x217c589835b0bfa 0x1f8430887d30a8e 0xd0c1db867709f6))) (q (q (w 0x12bc1cf800d08da 0x1f6c0018c8509e2 0x43bd80110016 0x67c05d87828007) (w 0xc0c3a5861b1512 0x363e5800b0012 0xcc307808b0c8d 0x409781db070e)) (q (w 0x22bc10686488027 0x1de43e983d90fae 0x73400987e10c22 0x3457a85b711f2) (w 0x185c00087cb0cb2 0x179401580110012 0x2a006c00b059a 0x4642839f126e))))) (q (q (q (w 0x2b7c1df40138ef6 0x1f4c2a383530fce 0x12bc009874b0c22 0x340ee8c8509e2) (w 0x43bd80fb0006 0xecc08f40038016 0x334172838b1092 0x148434186d501be)) (q (w 0x71c15d83f7114a 0x70c3968b5f1702 0x2c003819906ba 0xac00887cb0006) (w 0x14c0d6863e801b 0xb940b282390d0e 0x212406280cd0c0e 0x1f4c0f5852f1932))) (q (w 0x1d2c0f0812f0c22 0x24181800506ba 0x3425780030016 0x1c3da80110002) (w 0xaa4000c02b0022 0x7 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,53),(1,213),(14,17114497145),(23,12281348129),(33,7932924136817946787865),(54,79723788034088),(57,79723788017704),(62,277313379838514095941587451913),(64,12819292332),(66,8892312514568165326888),(78,80274080735272),(79,252565763055637102942576877574),(81,240187571588616416826824531985),(96,572019278774214673),(99,712789),(114,212946240488411344872430174212),(121,86321663205428),(128,86321663090740),(131,55531042119757),(162,968374534258720808),(196,279791980332242901281693425668),(198,983092),(222,436895896790343705),(252,95118829191208),(255,90718635196456),(259,30528513198035281933213721),(279,1040449721154461736),(288,572024229395554336),(372,2287643987310893277206),(384,846777896022474804),(402,101717106917416),(410,279253415614423062),(526,454910296910757896),(528,116558702321757),(545,69822679588889),(561,72846082373759442292351016),(580,8412152194057900466201),(620,426008),(678,1753173),(777,1876020),(807,828757449729155124),(815,216055242866692),(817,3542202753600629358668),(818,218254266122244),(819,213858904293420),(842,118208037281844),(851,3252519),(853,688180),(857,217707194990636),(868,2250764014361342476316),(886,1842018978516606982),(888,33853465129440271045066768),(912,571987391997542417),(948,52782330183734),(966,59243416400319521383055493),(1022,572017629976780822),(1032,4161118240),(1044,27808430162463454560198676),(1048,2039860),(1057,572019281996005438),(1068,69822679744544),(1098,55531042029576),(1101,38487470710809),(1127,22542136057876),(1131,30238717452295),(1156,26391030841369),(1205,15301517381),(1208,69825297080375),(1219,1837530776884428881),(1231,454889953395154949),(1235,15089819488501457166344),(1237,69822679752751),(1239,34088551653395),(1243,572010485097603104),(1251,454910296977645593),(1254,1787959290313760772),(1257,1837521980522930254),(1265,382828510462550021),(1282,50583642480708),(1287,1824027674583752780),(1288,1783495277937418316),(1294,14462706768234515324934),(1427,33539064520742),(1451,382851053470777349),(1497,2250709958520020836358),(1540,454917444138770437),(1583,62128782958640),(1599,69826370822199),(1620,1824004580007124998),(1640,77379554490081266919276701)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2708329 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x184a002c0011061 0x426c40078002 0x16c2dc82d08013 0x199435f89a70442) (w 0x284450789d30d4e 0x25c463f8b270482 0x9c426e86c90682 0x1afc168400b8002)) (q (w 0x28c3768ca9130e 0x14f42a085051052 0x26ac13881150016 0xcd41cc89af037a) (w 0x7241b98859136e 0x36000864e8017 0x632008c0010601 0x434a40138002))) (q (q (w 0x5e00086aa802b 0x122200cc0010d91 0x4079401b8002 0x860008100803f) (w 0xba011c00103fd 0x419240258002 0xa600081f8804f 0x512015c001040d)) (q (w 0x12f431c40018002 0x110c3bd402d8c46 0x86010800e805f 0x2d5a018c07308c5) (w 0x1c0c386865f0dda 0x15d421186630a16 0x4542fe85ff0c46 0x1ff431b89af1086)))) (q (q (q (w 0x5ec04240338b72 0x504049806d035e 0x16c0aa403583a2 0x273435d8bb305a2) (w 0xba43598667022a 0xe644d5827106ae 0x1e9a01bc37310b2 0x2e003801b0016)) (q (w 0x2c9c63f8573013d 0x6444a8155083a 0x204446b89ab00fa 0xdcc4d788590732) (w 0x1f2a00cc3a70886 0x2e00b80090016 0xc7c007800d0101 0x40138143002a))) (q (q (w 0x150428288288003 0x4421080c50a7a 0x2041cc802906a6 0x50c000831f06d6) (w 0x11ec004801b004e 0x1c0058025002e 0x153400b400b8f96 0x7c010400b8016)) (q (w 0x1ff40c48c5e801b 0x462df8c7f0c76 0x4431b85fd1811 0x31c00b40118b7e) (w 0x1f4a005c00b002f 0x6ec01b401b800e 0xc401a800e803f 0x6400a81c50e96))))) (q (q (q (q (w 0xc00f87b50ef6 0x2c28c80090036 0x7e0e287208033 0x41c378802d1409) (w 0x19c4e383a7083a 0x6400187b5003e 0x6c004800b0a62 0xac3bd401986e6)) (q (w 0x1e9c3b4896b0002 0x2c2988001800e 0x6e00d80090032 0x19c46780cb01c9) (w 0x1da4012896b13c6 0x6c29880070f4e 0x1efc00c80090016 0x85c50e40198fb6))) (q (q (w 0x6e4cf82490cbe 0xeea00cc0170031 0x3c011878d19a2 0x1f5c04e822f001a) (w 0x1ed40198519002a 0x1d2c017800303be 0x2c298862b0caa 0x6406083730bca)) (q (w 0x363d380070012 0x242444d82150035 0x1ed4008896b00ce 0x243e989af0006) (w 0xdcc00c800d059a 0x1f4a006c7a7000e 0x2400585310002 0x10a000c0070606)))) (q (w 0x2400c8001059a 0x1efc002800d004a 0x743f04001802e 0x980010006) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h36 h44 h52 h58 h59 h62 h64 h79 h100 h122 h126 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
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
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4013 u62 62) u126 126)
  have u81 := (R (R Z4014 u62 62) u126 126)
  have u33 := (R (R Z4099 u62 62) u126 126)
  have u97 := (R (R Z4100 u62 62) u126 126)
  have u53 := (R (R Z4158 u62 62) u126 126)
  have u117 := (R (R Z4159 u62 62) u126 126)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2708329 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z924,(R u37 Z1906 37),(R u57 Z2925 57)⟩,⟨(R Z270 u5 5),(R u85 Z1104 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3427⟩,⟨Z502,(R Z1335 u89 89),Z2387,Z3749⟩,⟨(R Z669 u69 69),(R u79 Z1595 79),(R (R Z2641 u113 113) u123 123),Z4018⟩⟩,⟨⟨(R u65 Z63 65),(R Z959 u17 17),(R u37 Z1961 37),(R Z3103 u123 123)⟩,⟨Z353,(R Z1154 u151 151),(R (R Z2220 u105 105) u123 123),Z3496⟩,⟨(R Z534 u15 15),(R (R Z1391 u89 89) u123 123),Z2420,Z3821⟩,⟨(R u79 Z760 79),(R u36 Z1723 36),(R Z2699 u100 100),Z4057⟩⟩,⟨⟨(R u65 Z116 65),Z995,(R u101 Z1999 101),(R (R Z3258 u123 123) u125 125)⟩,⟨(R u65 Z434 65),(R u32 Z1191 32),(R u37 Z2284 37),Z3555⟩,⟨(R u79 Z556 79),(R u21 Z1456 21),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3909⟩,⟨Z792,(R (R Z1762 u97 97) u100 100),Z2815,Z4132⟩⟩,⟨⟨(R u36 Z157 36),(R u21 Z1044 21),Z2045,Z3320⟩,⟨Z477,(R Z1232 u96 96),Z2344,Z3649⟩,⟨Z607,Z1517,Z2560,Z3936⟩,⟨Z821,(R u36 Z1819 36),(R Z2856 u117 117),(R (R Z4167 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R Z932 u81 81),(R u37 Z1911 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z288,(R u85 Z1111 85),Z2154,Z3443⟩,⟨Z509,Z1355,Z2399,Z3755⟩,⟨Z684,(R u79 Z1599 79),(R Z2645 u123 123),(R (R Z4032 u62 62) u126 126)⟩⟩,⟨⟨(R u65 Z68 65),Z969,(R u37 Z1972 37),(R (R Z3129 u53 53) u62 62)⟩,⟨Z400,(R u85 Z1159 85),Z2255,Z3503⟩,⟨Z541,Z1424,(R u79 Z2426 79),Z3825⟩,⟨(R u79 Z765 79),(R u36 Z1727 36),(R (R Z2777 u53 53) u62 62),Z4064⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R Z1014 u28 28) u52 52) u148 148),(R u36 Z2017 36),(R Z3262 u123 123)⟩,⟨Z462,(R u32 Z1197 32),(R u37 Z2291 37),Z3602⟩,⟨Z566,(R Z1470 u157 157),Z2480,Z3915⟩,⟨(R u32 Z796 32),(R u36 Z1772 36),(R Z2827 u53 53),Z4138⟩⟩,⟨⟨Z162,(R u85 Z1060 85),Z2052,Z3325⟩,⟨Z481,(R u57 Z1248 57),Z2356,Z3665⟩,⟨Z615,(R (R Z1548 u96 96) u126 126),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3943⟩,⟨Z897,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R (R (R Z2881 u52 52) u64 64) u184 184),Z897⟩⟩⟩,⟨⟨⟨Z35,Z942,(R u101 Z1934 101),(R u122 (R u121 Z2980 121) 122)⟩,⟨(R Z298 u69 69),(R u21 Z1130 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3449⟩,⟨Z515,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2409,Z3769⟩,⟨Z705,(R u32 Z1614 32),Z2677,Z4042⟩⟩,⟨⟨Z88,Z980,(R u101 Z1985 101),Z3227⟩,⟨Z405,(R u85 Z1169 85),Z2265,Z3519⟩,⟨(R u79 Z545 79),Z1434,Z2435,Z3870⟩,⟨(R u79 Z773 79),Z1732,Z2795,Z4117⟩⟩,⟨⟨Z139,Z1029,(R u36 Z2023 36),Z3298⟩,⟨Z469,Z1205,(R u101 Z2317 101),Z3613⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R (R Z1496 u89 89) u125 125),Z2485,Z3922⟩,⟨(R u79 Z805 79),Z1782,Z2837,Z4144⟩⟩,⟨⟨Z178,(R u21 Z1078 21),(R u57 Z2067 57),Z3352⟩,⟨Z489,Z1293,Z2368,Z3689⟩,⟨(R (R Z640 u5 5) u15 15),(R u32 Z1558 32),Z2610,Z3952⟩,⟨Z903,(R u37 Z1873 37),Z2901,Z903⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z946,Z1957,(R u122 Z3089 122)⟩,⟨(R u79 Z343 79),(R u21 Z1141 21),Z2201,Z3488⟩,⟨Z522,Z1375,(R u79 Z2415 79),Z3813⟩,⟨Z721,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2686,Z4049⟩⟩,⟨⟨(R u1 Z102 1),(R Z988 u81 81),(R u101 Z1995 101),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z417 1),Z1182,(R Z2274 u100 100),Z3525⟩,⟨(R u79 Z550 79),(R Z1445 u96 96),Z2450,Z3896⟩,⟨Z777,Z1758,Z2811,Z4124⟩⟩,⟨⟨(R u36 Z151 36),Z1038,(R u36 Z2029 36),(R (R Z3316 u96 96) u126 126)⟩,⟨Z473,Z1220,Z2333,Z3641⟩,⟨Z598,Z1506,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3930⟩,⟨(R u79 Z812 79),Z1809,Z2849,Z4153⟩⟩,⟨⟨(R Z190 u100 100),(R u21 Z1082 21),(R u57 Z2080 57),Z3415⟩,⟨Z497,(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2380 u126 126),Z3742⟩,⟨(R u79 Z647 79),Z1571,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3958⟩,⟨Z920,(R u101 Z1889 101),Z2910,Z920⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z925,(R u37 Z1907 37),(R u57 Z2926 57)⟩,⟨Z284,(R u85 Z1107 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3428⟩,⟨Z503,Z1341,Z2388,Z3752⟩,⟨Z671,(R u79 Z1596 79),(R (R Z2642 u113 113) u123 123),Z4025⟩⟩,⟨⟨(R u65 Z64 65),(R Z960 u17 17),(R u37 Z1969 37),(R u57 Z3117 57)⟩,⟨Z372,(R u85 Z1156 85),(R (R Z2222 u105 105) u123 123),Z3498⟩,⟨(R Z537 u15 15),(R (R Z1393 u89 89) u123 123),(R u79 Z2421 79),Z3822⟩,⟨(R u79 Z761 79),(R u36 Z1724 36),Z2753,Z4058⟩⟩,⟨⟨(R u65 Z117 65),Z1001,(R u101 Z2000 101),(R (R Z3259 u123 123) u125 125)⟩,⟨(R (R Z455 u89 89) u105 105),(R u32 Z1193 32),(R u37 Z2285 37),Z3560⟩,⟨(R u79 Z557 79),(R u21 Z1458 21),Z2466,Z3910⟩,⟨(R u32 Z793 32),Z1765,Z2823,Z4133⟩⟩,⟨⟨(R u36 Z159 36),(R u21 Z1046 21),Z2046,Z3321⟩,⟨Z478,(R u57 Z1239 57),Z2347,Z3651⟩,⟨Z612,(R Z1525 u62 62),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3937⟩,⟨Z883,(R u36 Z1822 36),(R Z2858 u117 117),Z883⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z934 u81 81),(R u37 Z1913 37),(R u122 (R u121 Z2974 121) 122)⟩,⟨Z290,(R u85 Z1112 85),(R Z2165 u105 105),Z3445⟩,⟨Z510,Z1358,(R Z2404 u15 15),Z3756⟩,⟨Z690,(R Z1601 u96 96),(R (R Z2646 u113 113) u123 123),Z4033⟩⟩,⟨⟨(R u65 Z69 65),Z970,(R u37 Z1973 37),Z3211⟩,⟨Z401,(R u85 Z1166 85),Z2256,Z3505⟩,⟨Z542,Z1428,(R u79 Z2427 79),Z3854⟩,⟨(R u79 Z766 79),(R u36 Z1728 36),(R (R Z2778 u53 53) u62 62),Z4114⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1015 u28 28) u52 52) u148 148),Z2019,(R (R Z3263 u123 123) u125 125)⟩,⟨Z463,(R u32 Z1199 32),(R Z2299 u173 173),Z3604⟩,⟨Z567,(R u85 Z1475 85),Z2482,(R (R Z3916 u62 62) u126 126)⟩,⟨(R u32 Z797 32),(R u36 Z1773 36),(R Z2829 u53 53),(R (R Z4139 u62 62) u126 126)⟩⟩,⟨⟨Z172,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2053,Z3326⟩,⟨Z484,(R u57 Z1251 57),Z2359,Z3666⟩,⟨Z616,Z1553,(R Z2590 u113 113),Z3945⟩,⟨Z898,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R (R (R Z2884 u52 52) u64 64) u184 184),Z898⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z943,(R u101 Z1935 101),(R u122 (R u121 Z2981 121) 122)⟩,⟨(R u79 Z331 79),(R u21 Z1131 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3469⟩,⟨Z516,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u79 Z2412 79),Z3773⟩,⟨Z718,(R u32 Z1620 32),Z2678,Z4043⟩⟩,⟨⟨(R u1 Z90 1),Z982,(R u101 Z1986 101),Z3231⟩,⟨Z406,(R u85 Z1170 85),Z2268,Z3521⟩,⟨Z546,Z1440,Z2437,Z3871⟩,⟨(R u79 Z774 79),(R Z1737 u33 33),(R (R Z2801 u117 117) u126 126),Z4120⟩⟩,⟨⟨Z141,Z1035,Z2025,Z3307⟩,⟨Z470,Z1214,(R (R Z2325 u105 105) u125 125),Z3632⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1500,Z2486,Z3923⟩,⟨(R u79 Z807 79),Z1785,Z2838,(R (R Z4146 u62 62) u126 126)⟩⟩,⟨⟨Z179,(R u21 Z1079 21),(R u57 Z2070 57),Z3375⟩,⟨Z491,Z1305,Z2370,Z3690⟩,⟨(R (R Z642 u5 5) u15 15),(R u32 Z1560 32),Z2613,Z3953⟩,⟨(R Z904 u17 17),(R u37 Z1875 37),Z2907,(R Z904 u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z954,Z1958,(R u122 Z3090 122)⟩,⟨(R u79 Z344 79),(R u21 Z1142 21),(R (R Z2217 u105 105) u123 123),Z3489⟩,⟨Z528,(R Z1388 u89 89),Z2416,Z3816⟩,⟨Z723,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2688,Z4054⟩⟩,⟨⟨(R u1 Z103 1),Z989,(R u101 Z1996 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z420 1),(R u32 Z1187 32),(R Z2275 u100 100),Z3545⟩,⟨(R u79 Z551 79),(R Z1446 u96 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3902⟩,⟨(R u32 Z789 32),(R (R Z1759 u97 97) u100 100),Z2812,Z4125⟩⟩,⟨⟨Z152,Z1039,(R u36 Z2030 36),Z3317⟩,⟨Z474,Z1221,Z2336,Z3642⟩,⟨Z601,(R u32 Z1511 32),Z2541,Z3931⟩,⟨Z814,Z1811,Z2850,(R (R Z4163 u62 62) u126 126)⟩⟩,⟨⟨(R Z191 u100 100),(R u21 Z1083 21),Z2117,Z3417⟩,⟨Z498,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2382,Z3745⟩,⟨(R u79 Z648 79),(R Z1579 u15 15),(R (R (R Z2619 u52 52) u59 59) u179 179),(R (R Z3959 u62 62) u126 126)⟩,⟨Z921,(R u101 Z1895 101),Z2911,Z921⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z926,(R u37 Z1908 37),(R u57 Z2927 57)⟩,⟨Z285,(R u85 Z1108 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3430⟩,⟨Z504,Z1352,Z2390,Z3753⟩,⟨Z681,Z1597,(R Z2643 u113 113),Z4026⟩⟩,⟨⟨(R u65 Z65 65),(R Z962 u17 17),(R u37 Z1970 37),(R u57 Z3118 57)⟩,⟨(R Z378 u136 136),(R u85 Z1157 85),Z2250,Z3500⟩,⟨(R Z538 u15 15),Z1422,(R u79 Z2424 79),Z3823⟩,⟨(R u79 Z763 79),(R u36 Z1725 36),Z2765,Z4061⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R Z1011 u28 28) u52 52) u148 148),Z2011,(R (R Z3260 u123 123) u125 125)⟩,⟨Z459,Z1195,(R u37 Z2287 37),Z3598⟩,⟨Z558,(R u21 Z1461 21),Z2473,Z3911⟩,⟨(R u32 Z794 32),(R u36 Z1770 36),Z2824,Z4134⟩⟩,⟨⟨(R u36 Z160 36),(R u21 Z1050 21),Z2047,Z3322⟩,⟨Z479,(R u57 Z1242 57),(R Z2353 u62 62),Z3661⟩,⟨Z613,Z1532,(R (R (R Z2563 u52 52) u58 58) u178 178),(R (R Z3938 u62 62) u126 126)⟩,⟨Z894,(R u36 Z1825 36),Z2859,Z894⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z936,(R u101 Z1932 101),(R u122 (R u121 Z2975 121) 122)⟩,⟨Z291,Z1128,Z2170,Z3446⟩,⟨Z511,(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2406 u15 15),Z3757⟩,⟨(R Z692 u142 142),(R u32 Z1608 32),Z2674,Z4034⟩⟩,⟨⟨(R u65 Z70 65),Z971,(R u37 Z1974 37),Z3225⟩,⟨Z403,(R u85 Z1167 85),Z2259,Z3506⟩,⟨(R u79 Z543 79),Z1429,(R u79 Z2428 79),Z3866⟩,⟨(R u79 Z771 79),Z1729,Z2791,Z4115⟩⟩,⟨⟨(R u65 Z129 65),Z1020,Z2020,Z3295⟩,⟨Z465,(R u32 Z1200 32),(R u101 Z2304 101),Z3608⟩,⟨Z576,(R u85 Z1481 85),Z2483,Z3917⟩,⟨(R Z799 u15 15),(R u36 Z1774 36),(R Z2830 u53 53),Z4140⟩⟩,⟨⟨Z173,Z1076,Z2057,Z3327⟩,⟨Z486,(R Z1256 u17 17),Z2362,Z3668⟩,⟨Z617,(R u32 Z1554 32),Z2594,Z3950⟩,⟨Z899,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R (R (R Z2885 u52 52) u64 64) u184 184),Z899⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z944,(R u101 Z1936 101),(R u122 (R u121 Z2982 121) 122)⟩,⟨(R u79 Z334 79),(R u21 Z1133 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3471⟩,⟨Z520,Z1372,Z2413,Z3774⟩,⟨Z719,(R (R u32 (R Z1627 u28 28) 32) u160 160),Z2680,Z4046⟩⟩,⟨⟨(R u1 Z91 1),(R Z983 u81 81),(R u101 Z1987 101),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z408 1),(R u85 Z1171 85),(R Z2270 u100 100),Z3522⟩,⟨Z547,(R Z1442 u96 96),Z2439,Z3872⟩,⟨(R u79 Z775 79),Z1756,(R (R Z2804 u117 117) u126 126),(R (R Z4122 u62 62) u126 126)⟩⟩,⟨⟨Z149,Z1036,Z2026,(R (R Z3312 u96 96) u126 126)⟩,⟨Z471,Z1215,Z2329,Z3635⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u32 Z1501 32),Z2487,Z3924⟩,⟨(R u79 Z808 79),(R Z1791 u33 33),Z2839,Z4150⟩⟩,⟨⟨Z181,(R u21 Z1080 21),(R u57 Z2074 57),Z3412⟩,⟨Z492,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2373,Z3694⟩,⟨(R (R Z644 u5 5) u15 15),(R u32 Z1562 32),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3954⟩,⟨(R Z906 u17 17),(R u37 Z1879 37),Z2908,(R Z906 u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z956,(R u37 Z1959 37),(R u122 Z3091 122)⟩,⟨(R u79 Z346 79),(R u21 Z1143 21),(R Z2218 u105 105),Z3491⟩,⟨Z532,(R (R Z1389 u89 89) u123 123),(R u79 Z2417 79),Z3817⟩,⟨(R u79 Z754 79),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2691,Z4055⟩⟩,⟨⟨(R u1 Z104 1),Z990,(R u101 Z1997 101),Z3245⟩,⟨(R u1 Z421 1),Z1189,(R u37 Z2278 37),Z3546⟩,⟨Z554,(R u21 Z1449 21),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3907⟩,⟨Z790,(R (R Z1760 u97 97) u100 100),Z2813,Z4126⟩⟩,⟨⟨Z155,Z1040,Z2031,Z3318⟩,⟨Z475,Z1224,Z2340,Z3644⟩,⟨Z604,(R u32 Z1512 32),Z2547,Z3932⟩,⟨Z816,(R (R Z1813 u97 97) u100 100),Z2852,Z4164⟩⟩,⟨⟨(R Z192 u100 100),(R u21 Z1085 21),Z2122,Z3420⟩,⟨Z499,Z1325,Z2383,Z3746⟩,⟨(R u79 Z656 79),(R u79 Z1591 79),Z2630,Z3960⟩,⟨Z922,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z2923 57),Z922⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z928,(R u37 Z1910 37),(R u57 Z2928 57)⟩,⟨Z287,(R u85 Z1110 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3441⟩,⟨Z508,Z1353,Z2394,Z3754⟩,⟨Z683,(R u79 Z1598 79),(R (R Z2644 u113 113) u123 123),Z4030⟩⟩,⟨⟨(R u65 Z67 65),Z967,(R u37 Z1971 37),(R u57 Z3124 57)⟩,⟨Z386,(R u85 Z1158 85),Z2253,Z3501⟩,⟨(R u79 Z539 79),Z1423,Z2425,Z3824⟩,⟨(R u79 Z764 79),(R u36 Z1726 36),Z2766,(R (R Z4063 u62 62) u126 126)⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R Z1013 u28 28) u52 52) u148 148),(R u36 Z2016 36),(R Z3261 u125 125)⟩,⟨Z460,(R u32 Z1196 32),(R u37 Z2290 37),Z3601⟩,⟨Z565,(R u21 Z1462 21),Z2478,Z3914⟩,⟨Z795,(R u36 Z1771 36),Z2826,Z4137⟩⟩,⟨⟨(R u36 Z161 36),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2051,Z3323⟩,⟨Z480,(R u57 Z1245 57),(R Z2354 u62 62),Z3663⟩,⟨Z614,Z1543,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3939⟩,⟨Z896,(R u36 Z1831 36),(R (R (R Z2880 u52 52) u64 64) u184 184),Z896⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z941,(R u101 Z1933 101),(R u122 (R u121 Z2976 121) 122)⟩,⟨Z293,Z1129,Z2188,Z3447⟩,⟨Z512,(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2408 u15 15),Z3765⟩,⟨(R Z695 u142 142),(R u32 Z1609 32),Z2675,Z4041⟩⟩,⟨⟨Z87,Z972,(R Z1983 u167 167),Z3226⟩,⟨Z404,(R u85 Z1168 85),Z2262,Z3517⟩,⟨(R u79 Z544 79),Z1430,Z2429,Z3868⟩,⟨(R u79 Z772 79),Z1730,Z2792,Z4116⟩⟩,⟨⟨(R u65 Z130 65),Z1023,(R u36 Z2022 36),Z3296⟩,⟨Z466,(R u32 Z1202 32),(R u101 Z2311 101),Z3610⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u85 Z1487 85),Z2484,Z3918⟩,⟨(R u79 Z804 79),(R u36 Z1775 36),(R Z2832 u53 53),Z4141⟩⟩,⟨⟨Z175,(R u21 Z1077 21),(R Z2058 u100 100),Z3328⟩,⟨Z488,Z1288,Z2366,Z3670⟩,⟨(R (R Z639 u5 5) u15 15),(R u32 Z1557 32),Z2607,Z3951⟩,⟨Z901,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2894,Z901⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z945,(R u101 Z1938 101),Z3052⟩,⟨(R u79 Z335 79),(R u21 Z1140 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3475⟩,⟨Z521,Z1373,Z2414,Z3810⟩,⟨Z720,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2682,(R (R Z4048 u62 62) u126 126)⟩⟩,⟨⟨(R u1 Z92 1),(R Z985 u81 81),(R u101 Z1988 101),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z414 1),Z1180,(R Z2273 u100 100),Z3524⟩,⟨Z548,(R Z1443 u96 96),Z2444,Z3895⟩,⟨(R u79 Z776 79),Z1757,Z2806,Z4123⟩⟩,⟨⟨(R u36 Z150 36),Z1037,(R u36 Z2028 36),(R (R Z3313 u96 96) u126 126)⟩,⟨Z472,Z1218,Z2330,Z3639⟩,⟨Z593,(R u32 Z1503 32),(R u57 Z2490 57),Z3929⟩,⟨(R u79 Z810 79),Z1808,Z2840,(R (R Z4152 u62 62) u126 126)⟩⟩,⟨⟨Z184,(R u21 Z1081 21),(R u57 Z2076 57),Z3413⟩,⟨Z496,(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2376 u126 126),Z3696⟩,⟨(R u79 Z645 79),Z1566,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3957⟩,⟨(R Z908 u17 17),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2909,(R Z908 u17 17)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z957 u17 17),(R u37 Z1960 37),(R u122 Z3092 122)⟩,⟨(R Z349 u69 69),(R u21 Z1144 21),(R (R Z2219 u105 105) u123 123),Z3495⟩,⟨(R Z533 u15 15),(R (R Z1390 u89 89) u123 123),(R u79 Z2418 79),Z3820⟩,⟨(R u79 Z757 79),Z1712,(R Z2697 u100 100),Z4056⟩⟩,⟨⟨(R u65 Z115 65),Z992,(R u101 Z1998 101),Z3257⟩,⟨(R Z429 u137 137),(R u32 Z1190 32),(R u37 Z2281 37),Z3550⟩,⟨(R u79 Z555 79),(R u21 Z1452 21),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3908⟩,⟨(R u32 Z791 32),(R (R Z1761 u97 97) u100 100),Z2814,(R (R Z4131 u62 62) u126 126)⟩⟩,⟨⟨(R u36 Z156 36),Z1041,Z2035,Z3319⟩,⟨Z476,Z1227,Z2342,Z3645⟩,⟨Z606,(R u32 Z1514 32),Z2551,Z3933⟩,⟨Z818,(R (R Z1814 u97 97) u100 100),(R Z2855 u117 117),(R (R Z4165 u62 62) u126 126)⟩⟩,⟨⟨(R Z193 u100 100),(R u85 Z1103 85),Z2135,Z3424⟩,⟨Z500,(R u122 Z1327 122),Z2385,Z3747⟩,⟨(R u79 Z660 79),Z1592,Z2639,Z4017⟩,⟨Z923,Z1905,(R u57 Z2924 57),Z923⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
