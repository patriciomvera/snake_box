import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2753257 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1835104) (lf 57349) (lf 57349)) (lf 11879702671) (lf 14430052505) (lf 9445881521099734106334)) (node (lf 15944059559941) (lf 12819341499) (lf 69825498701911) (lf 3326247)) (node (lf 1253401) (lf 954875284611965060) (lf 9076870068535266394310) (lf 3359063)) (node (lf 56627600613383) (lf 5302181903) (lf 2023635) (lf 3473789))) (node (node (node (lf 4630814725) (lf 125358553464916) (lf 4630814725) (lf 4630814725)) (lf 3288703017) (lf 6376104027) (lf 3219847)) (node (lf 1543675923) (lf 4094009373) (lf 140202699579599) (lf 3391797)) (node (lf 50029725442067) (lf 127008023060679) (lf 1049465172316979368) (lf 3490145)) (node (lf 1333091880732508168) (lf 53331750395977) (lf 3080313) (lf 85772107743256))) (node (node (node (lf 4765048839) (lf 126459138850916) (lf 4765048839) (lf 4765048839)) (lf 102266662445202) (lf 68725718605909) (lf 3227913)) (node (lf 46731190542357) (lf 1564735) (lf 1859683) (lf 3506497)) (node (lf 1288063580033433614) (lf 13490495625) (lf 1957999) (lf 3506535)) (node (lf 1433773) (lf 14295916691) (lf 16980599003) (lf 109961632350236))) (node (node (lf 40133852274697) (lf 846777897163571348) (lf 139103053766813) (lf 3490073)) (node (lf 99516071190661) (lf 46734412161093) (lf 130307497435301) (lf 3457353)) (node (lf 55528894275589) (lf 7315628109) (lf 7449747505) (lf 3391859)) (node (lf 11611185293) (lf 1540282755446358086) (lf 141304224653501) (lf 126455112319016)))) (node (node (node (node (lf 1106053) (lf 2064508) (lf 1106053) (lf 1106053)) (lf 16040452263) (lf 15101239449) (lf 9445881518900173848766)) (node (lf 95118293082253) (lf 16845889723) (lf 8523620447) (lf 3457321)) (node (lf 1261021641035644936) (lf 47834058006599) (lf 9076870068535266164902) (lf 3490135)) (node (lf 127005338443943) (lf 14027448519) (lf 2056371) (lf 3383707))) (node (node (node (lf 11074183301) (lf 139652204838996) (lf 11074183301) (lf 11074183301)) (lf 401449) (lf 6376087635) (lf 3293443)) (node (lf 82814444134824463330082835) (lf 68723570810909) (lf 1585320401457348688) (lf 3522869)) (node (lf 1286173) (lf 963883583378350214) (lf 7315693613) (lf 3309923)) (node (lf 101716705222823) (lf 6510223433) (lf 3080313) (lf 109961363914776))) (node (node (node (lf 11208351879) (lf 136354877866086) (lf 11208351879) (lf 11208351879)) (lf 29140480991253) (lf 53332555767837) (lf 3293455)) (node (lf 29139004465157) (lf 8523341871) (lf 1876069) (lf 3227973)) (node (lf 123705863938201) (lf 181425459019852) (lf 8523735119) (lf 3211631)) (node (lf 1417261) (lf 1744981) (lf 1144052860663316666) (lf 125354795368476))) (node (node (lf 79791760533807327459983364) (lf 101716973658265) (lf 123709890863261) (lf 3490077)) (node (lf 117110136283269) (lf 55530236715013) (lf 1062975421309026468) (lf 3195211)) (node (lf 99517413531813) (lf 14027432077) (lf 1657385143260282928) (lf 3424633)) (node (lf 8707709976289488437388) (lf 14430134471) (lf 1139548160517701820) (lf 1474612)))) (node (node (node (node (lf 872488965) (lf 123158724870216) (lf 872488965) (lf 872488965)) (lf 1450033) (lf 16711950537) (lf 141304358969569)) (node (lf 9961593105863934074886) (lf 4094124085) (lf 69825364418639) (lf 3195179)) (node (lf 10805780629) (lf 56629748359175) (lf 128108608659625) (lf 3195229)) (node (lf 126455515504774) (lf 16040714439) (lf 1126035161941164210) (lf 3506559))) (node (node (node (lf 1105927) (lf 136353804124246) (lf 1105927) (lf 1105927)) (lf 1466419) (lf 14832853203) (lf 3449251)) (node (lf 15944596496403) (lf 139100906021021) (lf 193520556818512) (lf 3244349)) (node (lf 51131384569877) (lf 44535120453641) (lf 68726792429613) (lf 3424613)) (node (lf 8560081976655523119240) (lf 1008921229322191048) (lf 8523849851) (lf 125354526933016))) (node (node (node (lf 1122313) (lf 139654889193596) (lf 1122313) (lf 1122313)) (lf 1387137825643986964) (lf 68725718556749) (lf 3178773)) (node (lf 83417800140907063963435012) (lf 4228358193) (lf 59930162274341) (lf 3162439)) (node (lf 29140078370853) (lf 14631420108) (lf 13503584176538181550126) (lf 3375473)) (node (lf 4094009381) (lf 1531270608053633044) (lf 68726792364093) (lf 139648446742556))) (node (node (lf 110512261111943) (lf 101716906541208) (lf 139103053717661) (lf 3178789)) (node (lf 1677910035) (lf 11953940561512800755716) (lf 61029808136231) (lf 3342667)) (node (lf 125905424130181) (lf 15906480269) (lf 1007699) (lf 3539321)) (node (lf 7449485359) (lf 15101255893) (lf 69826438225983) (lf 123157382692916)))) (node (node (node (node (lf 2483134469) (lf 138551887888456) (lf 2483134469) (lf 2483134469)) (lf 3288719377) (lf 1117015867253227720) (lf 141304157634784)) (node (lf 7674638247921714299016) (lf 68723570860061) (lf 140202833862875) (lf 3326251)) (node (lf 6789122479188201341064) (lf 12027664488512367419398) (lf 136904835899593) (lf 3375457)) (node (lf 26940786647049) (lf 1712209) (lf 17114783975) (lf 109960827043856))) (node (node (node (lf 4764803079) (lf 126458870415456) (lf 4764803079) (lf 4764803079)) (lf 1378133375302656018) (lf 1810525) (lf 3358983)) (node (lf 46731190509587) (lf 139100905906333) (lf 17248821469) (lf 3375425)) (node (lf 8117414155484147122316) (lf 1477220814650114056) (lf 130307497500845) (lf 3359079)) (node (lf 385069) (lf 5704933395) (lf 8523833403) (lf 139648178307096))) (node (node (lf 22541666164741) (lf 103916265447589) (lf 105181121531399715726917660) (lf 3375385)) (node (lf 99516339626131) (lf 175926021685296) (lf 1603340847750348836) (lf 3342663)) (node (lf 55528088969221) (lf 7315529805) (lf 131407076245678) (lf 3482023)) (node (lf 90673421238059478307602444) (lf 14295802005) (lf 1711436585126035516) (lf 116559507521576))) (node (node (lf 92919001391241) (lf 4094124059) (lf 53332690034775) (lf 3326245)) (node (lf 47830433718279) (lf 125907571875973) (lf 1612349146650951718) (lf 3424597)) (node (lf 1026915284316102788) (lf 6376005711) (lf 679987) (lf 3342715)) (node (lf 4228243471) (lf 15101255881) (lf 1720444884026638398) (lf 139650057355316))))) (node (node (node (node (node (lf 155653) (lf 1867876) (lf 155653) (lf 155653)) (lf 16040468655) (lf 16711868569) (lf 9445881521099734106302)) (node (lf 42333143965709) (lf 12685107379) (lf 6510338135) (lf 3375401)) (node (lf 13745439023113) (lf 1026932878649892996) (lf 9076870068535266394278) (lf 3408215)) (node (lf 1324083581899038726) (lf 7449862223) (lf 2023603) (lf 3506557))) (node (node (node (lf 13221568645) (lf 126458065109076) (lf 13221568645) (lf 13221568645)) (lf 3288702993) (lf 6241869907) (lf 3227907)) (node (lf 3422724115) (lf 8389107757) (lf 1008928926708973774) (lf 3424565)) (node (lf 10404369013426366930962) (lf 127007083520135) (lf 1941613) (lf 3514795)) (node (lf 1333091880732491784) (lf 5436448841) (lf 3080313) (lf 92369177608216))) (node (node (node (lf 79187223900077411688054791) (lf 136354743648356) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 1482805) (lf 51133398294557) (lf 3326217)) (node (lf 29138736029701) (lf 516155) (lf 6913040483) (lf 3522881)) (node (lf 1288081174635429910) (lf 8560226109437932765320) (lf 8523735143) (lf 3178861)) (node (lf 1532077) (lf 14698602707) (lf 16980598971) (lf 116558702215196))) (node (node (lf 40134926016521) (lf 828761849185206420) (lf 139103322218709) (lf 3522841)) (node (lf 117110136316053) (lf 55530505183301) (lf 1062977070778040516) (lf 3490121)) (node (lf 10773132750418941878276) (lf 6241755149) (lf 7315529777) (lf 3252619)) (node (lf 15906218149) (lf 1540282755446358038) (lf 1153060609606910172) (lf 136350717116456)))) (node (node (node (node (lf 1204357) (lf 2080894) (lf 1204357) (lf 1204357)) (lf 12819226767) (lf 16711852233) (lf 9408965512754617893054)) (node (lf 112710479126669) (lf 12550824091) (lf 69825364451415) (lf 3506473)) (node (lf 153933305790472) (lf 56630151028807) (lf 9076870067985174806694) (lf 3539287)) (node (lf 127004935774343) (lf 14966989007) (lf 1859795) (lf 3408255))) (node (node (node (lf 13221666949) (lf 123159664394326) (lf 13221666949) (lf 13221666949)) (lf 401425) (lf 8255168603) (lf 3326211)) (node (lf 12013756563) (lf 95509714816837451367415836) (lf 1585320401457348688) (lf 3359035)) (node (lf 33537051025429) (lf 1646665) (lf 8389501005) (lf 3342691)) (node (lf 101716168319113) (lf 5436416017) (lf 17249018041) (lf 116558433779736))) (node (node (node (lf 11208417415) (lf 138553901154406) (lf 11208417415) (lf 11208417415)) (lf 33538661720085) (lf 68725987057741) (lf 3326223)) (node (lf 46731190509573) (lf 1040447) (lf 59930162520133) (lf 3260741)) (node (lf 123705863938193) (lf 1695949) (lf 8523735087) (lf 3285391)) (node (lf 3288703013) (lf 51132995510293) (lf 2072701) (lf 126454307012636))) (node (node (lf 79791760605864921497911300) (lf 136901614280873) (lf 139103322218653) (lf 3522845)) (node (lf 7822122132367603810436) (lf 55531042086981) (lf 1062977070777794724) (lf 3244363)) (node (lf 125905692598437) (lf 15906480325) (lf 202317522141232) (lf 3449251)) (node (lf 1433647) (lf 14967038151) (lf 1153060608667254972) (lf 109963242962996)))) (node (node (node (node (lf 1409359877) (lf 125357748158536) (lf 1409359877) (lf 1409359877)) (lf 3288719401) (lf 15101141145) (lf 141304224751841)) (node (lf 113261375774854) (lf 4094124061) (lf 6376054863) (lf 3244331)) (node (lf 12416393365) (lf 56630687948871) (lf 136904835915977) (lf 3277149)) (node (lf 1384489) (lf 13893165199) (lf 17114800375) (lf 3539327))) (node (node (node (lf 1006706695) (lf 138552827412566) (lf 1006706695) (lf 1006706695)) (lf 3959857203) (lf 14967070931) (lf 3482023)) (node (lf 29138736029715) (lf 103915996946589) (lf 193520556802128) (lf 3277117)) (node (lf 10478020865789331144716) (lf 44535120437257) (lf 13429788191944442740780) (lf 3457381)) (node (lf 8560118005452542083208) (lf 1728595) (lf 8389615707) (lf 126454038577176))) (node (node (lf 22541666164743) (lf 11363464594523139899412) (lf 51132995575837) (lf 3227925)) (node (lf 83418980732527781374738436) (lf 175926021685296) (lf 1603340847750594628) (lf 3211591)) (node (lf 55528357437477) (lf 1679437) (lf 140203773452495) (lf 3408241)) (node (lf 3020201997) (lf 1531274456545656852) (lf 1711436586065690716) (lf 98967321215016))) (node (node (lf 92918464454789) (lf 1531963) (lf 139103053652125) (lf 3227941)) (node (lf 47830433718291) (lf 11953940565911115702276) (lf 1612349146651181126) (lf 3359055)) (node (lf 125906229502117) (lf 8707854109071898083468) (lf 1007667) (lf 3187075)) (node (lf 4228243495) (lf 14430150857) (lf 1720444884832075870) (lf 125356405981236)))) (node (node (node (node (lf 4630618117) (lf 139651399532616) (lf 4630618117) (lf 4630618117)) (lf 401455) (lf 1008923978503880856) (lf 3162371)) (node (lf 7674638256168252850312) (lf 4094074925) (lf 140202833862871) (lf 3391789)) (node (lf 1946378259) (lf 12027736546106405347334) (lf 136904835899561) (lf 3408225)) (node (lf 10920688686960707141640) (lf 53331750412361) (lf 17114783959) (lf 123154966773776))) (node (node (node (lf 1543626759) (lf 136354475212896) (lf 1543626759) (lf 1543626759)) (lf 12550840499) (lf 53332555817045) (lf 3383707)) (node (lf 46732801122323) (lf 851282596235411612) (lf 15101304993) (lf 3408193)) (node (lf 8117414157133615890572) (lf 1477224663142154248) (lf 139104127393965) (lf 3408231)) (node (lf 483373) (lf 6107619411) (lf 8255135803) (lf 92369446043676))) (node (node (lf 40133852209157) (lf 101716973625493) (lf 105181121517887267174711324) (lf 3408153)) (node (lf 117110136283283) (lf 21475344432) (lf 130307497681093) (lf 3375433)) (node (lf 29140078338053) (lf 6241755205) (lf 139654017433774) (lf 3506545)) (node (lf 11879686309) (lf 990909030104334484) (lf 141304224768237) (lf 117659019165736))) (node (node (lf 110512261177481) (lf 8254890043) (lf 69825498701915) (lf 3211559)) (node (lf 5838659603) (lf 125908377247941) (lf 128108608413863) (lf 3473749)) (node (lf 1368103) (lf 7449747535) (lf 1666398938913718322) (lf 3391869)) (node (lf 7449600047) (lf 16711950551) (lf 141304358985967) (lf 1638472))))) (node (node (node (node (node (lf 155655) (lf 1884262) (lf 155655) (lf 155655)) (lf 12819226791) (lf 15101239497) (lf 9445881521099733975230)) (node (lf 9887797121270329483268) (lf 12685107355) (lf 69825498701903) (lf 3408169)) (node (lf 1261021641035644936) (lf 1026937276964839556) (lf 8781695141208057757862) (lf 3424599)) (node (lf 1324114368627269638) (lf 7449731087) (lf 2056419) (lf 3539325))) (node (node (node (lf 11074117765) (lf 136353669906516) (lf 11074117765) (lf 11074117765)) (lf 401453) (lf 8255152219) (lf 3252619)) (node (lf 3422740499) (lf 8389107741) (lf 1843297) (lf 3473717)) (node (lf 120407060603027) (lf 127008023109831) (lf 8389501029) (lf 3539297)) (node (lf 101716168335525) (lf 6510223437) (lf 3080313) (lf 98966247473176))) (node (node (node (lf 11208302727) (lf 138553766936676) (lf 11208302727) (lf 11208302727)) (lf 33538661834789) (lf 53332555767885) (lf 3326221)) (node (lf 46730922074117) (lf 8523341883) (lf 194620404039779) (lf 3547567)) (node (lf 1288081174635429902) (lf 647245) (lf 7449927759) (lf 3260781)) (node (lf 1532079) (lf 14430134419) (lf 17114816731) (lf 117658213859356))) (node (node (lf 40134926082057) (lf 846776247694688404) (lf 123709890928797) (lf 3293467)) (node (lf 99516339626117) (lf 55531042054213) (lf 1062977070778040484) (lf 3539273)) (node (lf 10773348923201055662084) (lf 14027432133) (lf 202317522370640) (lf 3375481)) (node (lf 15906349229) (lf 1540278906820018198) (lf 1153060609606910140) (lf 138549740404776)))) (node (node (node (node (lf 1204359) (lf 116561655005256) (lf 1204359) (lf 1204359)) (lf 16040583343) (lf 14295834777) (lf 141304359002361)) (node (lf 918828891648401540) (lf 16845856923) (lf 6376087639) (lf 3522857)) (node (lf 153933305774088) (lf 56630687899719) (lf 136904835916005) (lf 3359067)) (node (lf 127005338427527) (lf 16040730831) (lf 1859763) (lf 3441023))) (node (node (node (lf 13221798021) (lf 125358687682646) (lf 13221798021) (lf 13221798021)) (lf 97318524493969) (lf 104576584825608357357961242) (lf 3350935)) (node (lf 7748434236364146507923) (lf 103916399665309) (lf 193520556818524) (lf 3178813)) (node (lf 51129237069845) (lf 44535120453701) (lf 8389500973) (lf 3375461)) (node (lf 6789194545579406164104) (lf 6510223377) (lf 1153058410315186360) (lf 117657945423896))) (node (node (node (lf 13356032135) (lf 139653412798566) (lf 13356032135) (lf 13356032135)) (lf 1387141674136125476) (lf 53332555702301) (lf 3522833)) (node (lf 46732801187861) (lf 8523341871) (lf 59930162520101) (lf 3293509)) (node (lf 123156108116120) (lf 1794253) (lf 69826438291535) (lf 3309935)) (node (lf 4094042157) (lf 1531274456545771588) (lf 68727732019293) (lf 136349911810076))) (node (node (lf 92918464454791) (lf 136901614280857) (lf 139103053717709) (lf 3359007)) (node (lf 7822230218758660702340) (lf 55531042021381) (lf 1892455) (lf 3260747)) (node (lf 99517145063557) (lf 13758931085) (lf 202317387923504) (lf 3473785)) (node (lf 3288719399) (lf 14430036119) (lf 2089087) (lf 116560312827956)))) (node (node (node (node (lf 2483101701) (lf 126457259802696) (lf 2483101701) (lf 2483101701)) (lf 26941189333009) (lf 16711950489) (lf 141304291885280)) (node (lf 10035389090457605750796) (lf 8389107771) (lf 8523604055) (lf 3260715)) (node (lf 12416458905) (lf 56630151012359) (lf 136904835915945) (lf 3342685)) (node (lf 26940786663461) (lf 16040845519) (lf 16712130791) (lf 92368640737296))) (node (node (node (lf 1543577607) (lf 139652339056726) (lf 1543577607) (lf 1543577607)) (lf 3557187603) (lf 16846119067) (lf 3514795)) (node (lf 46730922074131) (lf 139100905971885) (lf 15101321437) (lf 3326269)) (node (lf 10478164998020038557708) (lf 1477224663142154308) (lf 139104127590605) (lf 3506533)) (node (lf 8560118009301034123400) (lf 5839167571) (lf 8389615675) (lf 136349643374616))) (node (node (lf 40133852209159) (lf 1387141674136010772) (lf 68725718556701) (lf 3277077)) (node (lf 83418980840616371454885892) (lf 175926021685296) (lf 1603340847750594596) (lf 3227975)) (node (lf 29139809902597) (lf 5436448837) (lf 140203773452463) (lf 3441009)) (node (lf 7315234853) (lf 14295916741) (lf 1711436586065690684) (lf 1376296))) (node (node (lf 92919001325701) (lf 4228358203) (lf 8265136760400524181660) (lf 3260709)) (node (lf 1677910023) (lf 125907840344261) (lf 1612349146651181094) (lf 3375445)) (node (lf 125906229436549) (lf 1695823) (lf 811091) (lf 3219847)) (node (lf 3154436111) (lf 16711868629) (lf 1720444884832075838) (lf 126455917625396)))) (node (node (node (node (lf 2483200005) (lf 117661971955796) (lf 2483200005) (lf 2483200005)) (lf 3288703017) (lf 1117015867253227672) (lf 3187075)) (node (lf 7674638256168252833928) (lf 4094074909) (lf 140202833862863) (lf 3309875)) (node (lf 3959660571) (lf 12027736550504854511622) (lf 128108474212521) (lf 3440993)) (node (lf 1333091880732508196) (lf 5436465225) (lf 16577781975) (lf 125353990062096))) (node (node (node (lf 2617434119) (lf 138553498501216) (lf 2617434119) (lf 2617434119)) (lf 12148170899) (lf 68725987057755) (lf 3178761)) (node (lf 15944596496389) (lf 1135011022429913260) (lf 17248821409) (lf 3440961)) (node (lf 4228079639) (lf 1477224663142137864) (lf 130307430383788) (lf 3424615)) (node (lf 483375) (lf 5839151123) (lf 13946306041455445753914) (lf 98966515908636))) (node (node (lf 40134925950981) (lf 103915996881045) (lf 139103322218715) (lf 3424537)) (node (lf 99516339658901) (lf 21475328048) (lf 130307766132933) (lf 3408201)) (node (lf 55528894341157) (lf 7315497029) (lf 7449976913) (lf 3539313)) (node (lf 12685025453) (lf 1761367) (lf 141304224768189) (lf 123156577386536))) (node (node (lf 110512261243017) (lf 4228341811) (lf 6510338139) (lf 3227943)) (node (lf 5838659591) (lf 125907840311429) (lf 127008828350631) (lf 3490133)) (node (lf 25841275035655) (lf 6375989319) (lf 2056439) (lf 3416479)) (node (lf 11879702695) (lf 15101255833) (lf 141304358953199) (lf 1736788))))) (node (node (node (node (node (lf 141838207991812) (lf 2031736) (lf 141838207991812) (lf 141838207991812)) (lf 11745419407) (lf 16711950549) (lf 9445881521099197104318)) (node (lf 86321394720901) (lf 12819325107) (lf 6510338127) (lf 3424553)) (node (lf 153933305790484) (lf 1630279) (lf 9076843046387410583718) (lf 3473751)) (node (lf 96218610196615) (lf 100949364644900102929432590) (lf 2056403) (lf 3359103))) (node (node (node (lf 13221601413) (lf 138552693194836) (lf 13221601413) (lf 13221601413)) (lf 3288670225) (lf 6241869851) (lf 3260675)) (node (lf 5570224147) (lf 68723570810925) (lf 53332690051153) (lf 3506485)) (node (lf 102265051635858) (lf 127008023044231) (lf 7315693645) (lf 3162467)) (node (lf 128104447402149) (lf 53331750395921) (lf 3080313) (lf 1245208))) (node (node (node (lf 13355786375) (lf 139653278580836) (lf 13355786375) (lf 13355786375)) (lf 33538661834773) (lf 68725987057749) (lf 3244303)) (node (lf 46732801155093) (lf 516143) (lf 15504023779) (lf 3178821)) (node (lf 88521223381137) (lf 745551) (lf 7449927727) (lf 3309933)) (node (lf 12483674284) (lf 14698569875) (lf 17114816699) (lf 123155772080156))) (node (node (lf 79790579942186610048679940) (lf 846777897163456660) (lf 139103322218701) (lf 3326235)) (node (lf 117110136348821) (lf 46734143692805) (lf 1044961022799544484) (lf 3162443)) (node (lf 10773348927599370608644) (lf 15906513101) (lf 202317522370608) (lf 3408249)) (node (lf 15906218125) (lf 1540282755446259734) (lf 1153060609606779068) (lf 139649252048936)))) (node (node (node (node (lf 9798992004) (lf 117661166649416) (lf 9798992004) (lf 9798992004)) (lf 16040452239) (lf 16711852185) (lf 141304359002337)) (node (lf 3154255887) (lf 1548349) (lf 8523604059) (lf 3162411)) (node (lf 10268893321) (lf 47833655336967) (lf 128108608659657) (lf 3178845)) (node (lf 95668787273862) (lf 14966972615) (lf 1728691) (lf 3473791))) (node (node (node (lf 7231862348606289805445) (lf 126458199326806) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 97318390276241) (lf 14967087323) (lf 3416479)) (node (lf 1220629) (lf 139100906021045) (lf 1585320401457348688) (lf 3195197)) (node (lf 51129237020685) (lf 40136939708425) (lf 68726792429645) (lf 3391845)) (node (lf 8560118009301034123428) (lf 114912724066449) (lf 2056315) (lf 123155503644696))) (node (node (node (lf 7305658333200028598407) (lf 139654620758136) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1387141674136125460) (lf 68725987057693) (lf 3490067)) (node (lf 46732801122309) (lf 12819316910) (lf 55531981545509) (lf 3342661)) (node (lf 1351717) (lf 1794255) (lf 69826438291503) (lf 3342703)) (node (lf 7315267629) (lf 1531274456545771540) (lf 68727731888189) (lf 138548935098396))) (node (node (lf 92919001325703) (lf 136901614182553) (lf 121510330736797) (lf 3522847)) (node (lf 1237015) (lf 11953868503918762827780) (lf 56631493189671) (lf 3293515)) (node (lf 125906229469349) (lf 15906611405) (lf 1007715) (lf 3506553)) (node (lf 4228259887) (lf 9076798001593970114710) (lf 69827243663423) (lf 117659824472116)))) (node (node (node (node (lf 4630585349) (lf 136352864600136) (lf 4630585349) (lf 4630585349)) (lf 3288719401) (lf 16711753881) (lf 141304291852512)) (node (lf 6493974569610265067656) (lf 68723570860085) (lf 8523604047) (lf 3309867)) (node (lf 12416393353) (lf 56630687883271) (lf 128108608430249) (lf 3318163)) (node (lf 22542605918217) (lf 16040714383) (lf 16712130775) (lf 1179664))) (node (node (node (lf 2617319431) (lf 125359358771296) (lf 2617319431) (lf 2617319431)) (lf 3959840787) (lf 9224371956933029675162) (lf 3547567)) (node (lf 29139004465171) (lf 139100905971869) (lf 15101305041) (lf 3350935)) (node (lf 8117288054694580748428) (lf 12101424440460528091144) (lf 139104127590573) (lf 3539301)) (node (lf 8560118009301034107016) (lf 6107603027) (lf 8523833435) (lf 138548666662936))) (node (node (lf 40134925950983) (lf 101716973740197) (lf 68725718491165) (lf 3293461)) (node (lf 99516071190675) (lf 21475344444) (lf 1603336999258325028) (lf 3293511)) (node (lf 55528894308389) (lf 6241787981) (lf 131407143362735) (lf 3457393)) (node (lf 7315365933) (lf 14832804037) (lf 1711436586065559612) (lf 109962437656616))) (node (node (lf 110512261111941) (lf 4094124083) (lf 1826911) (lf 3309861)) (node (lf 5838675991) (lf 125908377215173) (lf 1612345298024710182) (lf 3391829)) (node (lf 810742502202318980) (lf 5436465223) (lf 811059) (lf 3309947)) (node (lf 7449468967) (lf 14430150809) (lf 1720444884831944766) (lf 136351522422836)))) (node (node (node (node (lf 4630683653) (lf 123159530176596) (lf 4630683653) (lf 4630683653)) (lf 26941055115281) (lf 1117015867253129368) (lf 3195139)) (node (lf 1204243) (lf 8389107765) (lf 140202699612375) (lf 3375413)) (node (lf 6107144219) (lf 127007486189767) (lf 136904835670185) (lf 3473761)) (node (lf 1333088032240467976) (lf 6510223439) (lf 2039929) (lf 139647641436176))) (node (node (node (lf 4764917767) (lf 139653010145376) (lf 4764917767) (lf 4764917767)) (lf 12550824083) (lf 53332555816989) (lf 3211529)) (node (lf 29139004497941) (lf 1135011022429847708) (lf 9445746397716005126304) (lf 3473729)) (node (lf 6375858199) (lf 13490512069) (lf 138554371571884) (lf 3457383)) (node (lf 163831125229612) (lf 14430150867) (lf 17114833147) (lf 1277980))) (node (node (lf 22541666230281) (lf 846777897163571364) (lf 139103053766869) (lf 3473689)) (node (lf 117108525703317) (lf 1613893) (lf 130307766132901) (lf 3424585)) (node (lf 55528357404677) (lf 5167947789) (lf 7449976881) (lf 3359091)) (node (lf 15906250925) (lf 52232641372183) (lf 141304224653533) (lf 125355600674856))) (node (node (lf 7379454317793297612932) (lf 94905178124558541550665754) (lf 53332690001999) (lf 3309863)) (node (lf 83573018345606) (lf 125908377182341) (lf 131407143297191) (lf 3539285)) (node (lf 56628003282983) (lf 7449731143) (lf 2023651) (lf 3441021)) (node (lf 12819243183) (lf 16711868617) (lf 141304358887647) (lf 1753174))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf82429c30d07c1 0x1f3242ac31308fe 0xa3c14e85e908e2 0x21663b5871c90af) (w 0x5b4133485b8cba 0x16c42fb485d81ca 0x21861da83e290bf 0x218e2e985710799)) (q (w 0x18c4319877f0df6 0xb9426c87310e66 0x15c42fb48658a4a 0x21a628b834290cf) (w 0x1d4c435c77d0e5d 0x18ec38083e690db 0x120c437c10b0cb2 0x21ce24183e690e3))) (q (q (w 0x1c0243ac0c7049d 0x21e636d88778f12 0x1c6c43dc77d0ef5 0x21fe25685d310fb) (w 0x22060298059000d 0x1962441c5430be9 0x221e1f1888590ee 0x178a444c57907c5)) (q (w 0xed41e7488b8b7e 0x223e3c48786911b 0x93a448c87b0ea5 0x224e2bc829d017e) (w 0x222a439c0f710e5 0x130c27948958c1a 0x103c20b880c912f 0x205c20688249133)))) (q (q (q (w 0x102c3d548999132 0x226e44c87b50f52 0x227620b84151021 0x227441d8413102d) (w 0x1ea420887ae913f 0x1d9244fc89f0f6a 0x22862d287870f12 0x228e38087890de9)) (q (w 0x1d12452c77d0d75 0x16fc2f347458e96 0x22a63c48718914f 0x22b625888ab8f0e) (w 0x1d7e31d875f0af5 0x1c1a457c76b0d45 0x135a458c73f0eb2 0x1df437b48b38aea))) (q (q (w 0x169245bc71b116b 0x1c0245cc6310ed2 0x22ee25588a99152 0x1c8245ec3210a0d) (w 0x230636088bf8e46 0x231616c88c38962 0x12ba463c8a50d41 0x232e3c888c9917e)) (q (w 0x17ca466c76b0df1 0x23461f088cf8ae2 0x234e1e988b70955 0x1ff246ac5bf0bc9) (w 0x1ae246bc7fb081a 0x183c45348d98f12 0x23760b481c691b7 0x17a246fc58304c1))))) (q (q (q (q (w 0x148c2f448e186e2 0x183440d48e38872 0x1e243a848e59032 0x23a62b784d691cf) (w 0x19a2475c5890bc9 0x18d43b746698c6a 0x12c2476c7210b4a 0x1c5c37748ef8e32)) (q (w 0x23c60df83490d2e 0x3a479c23d04c1 0xe1446840db81b6 0x18b434c43858702) (w 0x1c6c2594699837e 0x23d62bb84d691a3 0xb6a47bc2b70bcd 0x230416d48f98582))) (q (q (w 0x9a43ea48fb8962 0x1df435048fd8fd2 0x1bf439186a691ff 0xf44481c2511203) (w 0x1ccc3ac86fa920b 0x242626b83d1120f 0xf42485c8b70965 0x18bc3c386f710ce)) (q (w 0x243638c871b0c76 0xb7246cc8d90f0d 0x242c1e9490f918e 0x244e39186fc9223) (w 0x24562c9860d0b59 0x17aa48bc26b0b59 0x1dac3b449198a46 0x168c48ec6bd1237)))) (q (q (q (w 0x1d9a490c2db123f 0x16941e88923916a 0x249e3c48738924b 0x10da494c5b70bed) (w 0x10e42f3492b8b82 0x24be2308350925b 0x6fa498c57907a1 0x239c3c346978d2e)) (q (w 0x6d2499c5f511cf 0x24de28b89358316 0x10da49cc46b11ed 0x1682092c3c7024a) (w 0x15cc12843c79246 0x24f622781349277 0x2436244890d0961 0x95249fc76b0efd))) (q (q (w 0x25060ab8229121e 0xb724a1c5250bb1 0x9b43f449458452 0x1dea4a4c7a7128f) (w 0x252e16b88a5914a 0x14fa4a6c22b05b9 0xbdc273494f86d6 0x254e2bc824e92a3)) (q (w 0x1c124aac2a505b9 0x255e3c687058ed6 0xa7416e495987c2 0x257616582da92b7) (w 0x1c744afc76b0dbd 0x258e258833b12c3 0x188a4b2c5bf0c01 0x1c34989678ec6)))))) (q (q (q (q (q (w 0x139c0f1853e92d3 0x78c0db496b89c6 0x71a4b6c53f03be 0x1dac34342b5856a) (w 0x25c621c83da92df 0x12c24b9c2af0569 0x259c37549758e3a 0x12c24b3c349000e)) (q (w 0x1dec2eb4977917e 0x21f42eb49798c5e 0x1baa4bec4b312f7 0x15bc26a497f8ec6) (w 0x260e24083e09303 0x261637b877d0db9 0x13924c3c53509c5 0x170c2c849898a6a))) (q (q (w 0x71c4c6c23f1317 0x139417e816b001e 0x71a4c7c53509c6 0x24ba4c8c2b10572) (w 0x81c049492f88e6 0x26560ab84d69327 0x12c44cbc8ab0bed 0x18aa4ccc2cb0912)) (q (w 0x77c4a7462b8c5a 0x5bc27281b709ce 0x17142c8462d84d6 0x14fc0e186150482) (w 0x25ac1e183010016 0x134a4cdc62d06a2 0x1cbc1e6899d8aea 0x138a4cfc62f0dee)))) (q (q (q (w 0x268e1e689a185be 0x12b2384c7230e11 0x269e22389a58e32 0x269c31d870107c1) (w 0x269e2418307076a 0x3c479c0d911e5 0x55c0ce49a990ba 0x1c0431d89a49357)) (q (w 0xed44d6c3e1134b 0x26c62d885d2935f 0xf3a4d9c5c10b21 0x71a4dac449019a) (w 0x17042e183510a76 0x24bc4c885eb0bce 0x26e61d484b0936f 0x174c4ddc87d0965))) (q (q (w 0x9ac4d787ee937b 0x111c18385ad07d6 0x63c27d859508ee 0x12b23f7c04d040a) (w 0x26fe22389af916e 0x26fc1e783b50ffd 0xfac0638477088e 0x149440147ef8fde)) (q (w 0x27061da83e0937f 0x138c4e085251059 0x1c043bd85d30a46 0x1c6438d863b0c5e) (w 0xfac20d833f095a 0x11dc3f786030b5e 0x13ec2528595060e 0xf243d384fd09fe))))) (q (q (q (q (w 0x252c2eb47ef888e 0x231c16b494b853e 0xea425948c7849e 0x111c4a587e89383) (w 0x270e06387e89297 0x16b40c7826b1295 0x18242d782c1040a 0x1342ca87ef0c02)) (q (w 0x12b23f7c4ff09f6 0x2694439494b92f6 0x171c10282ce92f7 0xca41c786010c12) (w 0x2716026881d0816 0x18024e3c3eb0c11 0xb3c14489c987d6 0x27164e289c7040a))) (q (q (w 0x175429184e5137d 0xb5c35d862f0ef6 0xb6a4e5c7e9053e 0x171425149cd8452) (w 0x273e3048603071e 0x16441c784330945 0xb3c14482870c02 0x27141ee89cf040a)) (q (w 0x13f427f84a50b2a 0x7f40d4818e8513 0xa263f782888353 0xa7c16e88a50ba9) (w 0x1a2c11481a08867 0xea419d86e30c6a 0x21ca4e2c0650fdf 0x1b6c4e7c63b0e02)))) (q (q (q (w 0xc1c1d480650676 0x274e20587fa93a3 0x27463ea89d10ffa 0x17cc2ea855d0961) (w 0x18d43c3877b0e42 0x1aec360863b0c5e 0x21c24eac5b10d72 0x27443ff487181ee)) (q (w 0x275e39186e293a3 0x157c2ea49d98d16 0x18bc3c3877b0be6 0xb7438c871b0c76) (w 0xa7c1d489d50962 0x12042d887e90ff6 0x275620587fc8f0f 0x2744135880b0f0e))) (q (q (w 0x18dc33147878ffe 0x1fba4e8c10d0cc7 0x276e032817b060e 0x1e1c4eec3f50ff9) (w 0x8a429284328f0f 0xa243c387a693bf 0x2786032833a8f0f 0x16b24f1c3ad0961)) (q (w 0x1e1e27d85950f0e 0x1ffc4f2c3210ff5 0xf3c1e983b505ca 0x27a617283cc93cf) (w 0x1dfa3dec0c10f79 0x174c1e989eb919a 0x1394273852305be 0x175c2b883ce93db))))))) (q (q (q (q (q (q (w 0x18d43bf86fd13df 0x1a8e35186a70c62 0x200c3c1891313cd 0x16c414f89ed0bae) (w 0x13f42d681a51016 0x245c3f480c7088e 0x1a37ec59509f6 0xf3a4f3c6250c46)) (q (w 0x1dfc2bc86310df2 0x27c635185d7049e 0xed41e788a31305 0x27d614f89f093e7) (w 0x1dfc4fbc5250ba5 0x2b237cc6f90c62 0x164400785c9086a 0x71412b825b02ea))) (q (q (w 0x16b42e5818f04e2 0x5ec4e287de815b 0xea429289bc84af 0x134a21ac7e70b62) (w 0xf342ba89bd8a4a 0x27e631786f70e5e 0x27ee03283390dba 0x111c12b82e5086a)) (q (w 0x13944a784e684af 0x1340c780ad0382 0x106c1f483ed0b96 0xf2427e84a50b2a) (w 0x1e1c37e82570656 0xc1c27d87a70512 0x12044d28982815b 0xfb6292881284af)))) (q (q (q (w 0xc8425684810ffd 0x1dec317871b0ff6 0x111c2d889bf0ba6 0xa244058787015a) (w 0x1c6c24484ac886b 0x148c2e9877b0c5e 0x129420d833f09c6 0x27942d884470792)) (q (w 0x1e1c05684351016 0x2b627e84fb0512 0xce2144c02d02ed 0xb943f9443580ca) (w 0x31c4fa46fd8fd6 0x200c17287fa8f0f 0x27d61ae85d293cb 0x216625988590d0d))) (q (q (w 0xcda346c6370d19 0x3a4fec4b312c2 0x6240e349ff847a 0x172c25286149403) (w 0xcea056c5ed015a 0x28160328a038752 0x6fa354c6370d51 0xdac180496992d2)) (q (w 0x139c504c023140f 0x282e0b7862d09ca 0x16442e481c5031d 0xc041e2823d069a) (w 0x138c272802d001e 0x258425945c9809a 0xeb442c819a941b 0x27143cc822900be))))) (q (q (q (q (w 0xea403089fc8337 0x2640cd87d70f2a 0x171c0e3820703fa 0xd941b685910b92) (w 0xc0403f83c5047a 0x53c0b78173001e 0x138c27282df005a 0x1726026817b060e)) (q (w 0x66c25983a90fad 0xd9c10381fd0132 0x171c29f81c706e2 0x28143f3419b82f6) (w 0x1b7438d819b1036 0x16bc2e9877b0c5e 0x1fc1e2823d0b22 0x53c0b98175001e))) (q (q (w 0x148c2e5804d060e 0x63c0e0853e80ff 0x282c03f84e706d6 0x1fe2e5804d0b92) (w 0x66e0a782df09cd 0x15cc103c6a3049d 0x1e1c14f80c70b93 0x171c11f85908f0f)) (q (w 0x216622387868f2b 0x2b403f89fd8fd2 0x1e9c27e84fb0b2a 0x1fe22383210792) (w 0x282e22387870f4d 0x6fa507c3a91221 0x279448846938d26 0x182a508c4470752)))) (q (q (q (w 0x27ac1e74a138582 0x174a50bc5d3142b 0x28443fd4a198ae2 0x15bc2694a118642) (w 0x287637583489437 0x71a508c07f1421 0x27fa50fc2b3055a 0x27fe133826102da)) (q (w 0x1efa510c8a50bb1 0x62413589ff143e 0x15c42eb4a23809a 0x1bdc3bd83cd144b) (w 0x7ec2a84a278c5e 0x1aec3a982db0ace 0x16cc2e9877b0c5e 0x1d241cf83a50692))) (q (q (w 0x1894375861f0c42 0x1d643ab46218c46 0x15b4312c71f0c47 0x11dc30546eb8966) (w 0xb6c25685af0582 0x1dec35e871d0ba6 0x1a14343862f0c62 0x1bac31088810342)) (q (w 0xfb63eb83ed0452 0xea4310ca0d1405 0xcd23abc0650d0f 0xb94440c4b312c2) (w 0x1d5c3ef8a0d8752 0x5ec2ca84ed07da 0xb944fd43ed888e 0xfb440d88470fce)))))) (q (q (q (q (q (w 0xc8427f83071446 0x30405a80af088e 0x1bf41d4888087db 0x284405683ed0fd6) (w 0xc1c223807f1416 0xcd203fc3210f4e 0x183442340ad85ca 0x283447243ed908a)) (q (w 0x16fc4e443ed87da 0x1d5e40d88190dfb 0xc1c37e8a0d1089 0x2394506884691cb) (w 0xfb618383ed0eae 0xadc47b858904c9 0x2bc063814f0ff2 0x197c345810d033e))) (q (q (w 0x1b8437186330c6a 0x6243f380650672 0x211c3e882e5136e 0x10e40bd830710a2) (w 0x70c16746358892 0x18d437e88088dc7 0xc8427f85950eae 0x8bc0e34635864a)) (q (w 0x1fe413589fe91cb 0x202a4e4c0af018e 0x18d440489fb8c1a 0xc8427f859507da) (w 0x71c29c84e487db 0x17142e381a506a2 0xfac1028601031e 0x14e602685ad138e)))) (q (q (q (w 0xdac18080231335 0x71a31ac4e509ce 0x5c40b5800f0f2a 0x1f940c483e90c6a) (w 0x20644288539138a 0x5ec2528595060e 0x13f427f84fb009a 0x263229cc3250642)) (q (w 0x5ac00781c7078a 0x1124488463582e2 0x164414581390fa2 0xc041e1802b004e) (w 0xb7c4e481c706a2 0x177c2ed85370a6a 0x18d427284e70bc2 0xea44e287e70312))) (q (q (w 0x1654183860d1036 0x13f427d804d02f6 0xfb429c83250642 0x112450741398792) (w 0x1f4406382df0f2b 0x6944db87f909ce 0x16542d68189122e 0x266c4ed87e69337)) (q (w 0x14e409c87570dfa 0x13fc27d859507da 0xc9419083c909fa 0xfb643586dc8273) (w 0x94229cc2291355 0x18bc35086f71262 0x15b431b875c8dfb 0x27143ea46378d86))))) (q (q (q (q (w 0x1fec3abc17b060e 0x71a4cdc7a70642 0x262e0b4823d1316 0x135c2ba89c307a1) (w 0x1b7431786f70e5e 0xea44f28803015a 0x18d44c5872f8ff6 0x1342ca8307001e)) (q (w 0x6240a7832109fa 0x5b40b8872e8c6b 0x53c1f4899b0c6a 0x18d63d38321060e) (w 0x1642397c0c704a1 0x28322eec25f0bba 0x1fec3df88030892 0x217401584e71317))) (q (q (w 0x13418382b513fe 0x177411e823b001e 0x1d6437042b5809a 0x1f224cdc65f0bbb) (w 0xcdc22482df09ce 0x1c741d480ad0966 0x18cc370865d0c62 0x1ef219bc7fb0cbe)) (q (w 0xcdc0864631818e 0x2ac12043378c62 0x264404481e88157 0x8bc0db8051066e) (w 0x17a4497898a866f 0x71c2e185910506 0x243219bc307066e 0x1fec4f283a90596)))) (q (q (q (w 0xdac039802f015e 0x8fc29e800f06e2 0x10dc1a846338386 0x18cc0e380ab0a76) (w 0xcdc2ef85db0b22 0x1340c484fd09f6 0x164414581c6866f 0x177c2ed8537086e)) (q (w 0x18ce4c784e506a2 0x13431983370f2d 0x13ec27e8189056a 0x1b864cd810c866f) (w 0x200c03080c7015a 0xeb431987fb0fd2 0xfac1f482b5066e 0xc8427e804d060e))) (q (q (w 0x165427d8189064a 0xcde16f8910856b 0xad21f4c98507a1 0x1fc09c86350b56) (w 0x112419b41398f4e 0x18c44c587bf09ce 0x245c3fd89b70752 0x165418381890272)) (q (w 0xc9419084fd09f6 0x1e9a09cc6350f4e 0x280a09cc1390eae 0x12ca15ac0650dc2) (w 0x139219bc10d10b6 0xb7c1e846318a6e 0x4e43fd463389ce 0x15cc2fb41398642)))))))) (q (q (q (q (q (q (q (w 0x1b8645a865a8c6b 0x1a3abc4450799 0x26a23dec61d0c36 0x4e4404490d84d6) (w 0x1bdc1e7407f80fe 0x1d6434441398c5e 0xbc24c7c65f1317 0x186c30e86c70a72)) (q (w 0x14c02c80f3000e 0x1bd4086810707a2 0x31c1da86590d06 0x112425649a9888a) (w 0x2716354872e9387 0x111c4bdc48312f5 0x1b8408349c9860e 0x27243ff49db879e))) (q (q (w 0x27263d3807f1012 0x31c18389f30ffd 0x27cc4bd883493e7 0x1aa4f9c60d060e) (w 0x187431e89a9075a 0x5c19980070c36 0xf4425880f301f2 0x1bd438c8107021a)) (q (w 0x260c380863b0cb2 0xc1c1da89fb0902 0x186e4f980c702f6 0x1af430ec76b0cb9) (w 0xb6c4d4c1070cbb 0x186e30d87fe93e7 0x202c3ea82cb1399 0x21cc380863b0d72)))) (q (q (q (w 0x1efc15b890d13ff 0x186c3f4804d060e 0x1e9c03f89c90c1a 0x186c224897a8c37) (w 0x1aea30dc7a7060e 0x1ffa09cc2db0272 0x180a30dc07f0c36 0x26bc4da490d8b7e)) (q (w 0x9ac3df87e90892 0x81423b818f136e 0x202c2df86030c02 0xc1c3ff83b51306) (w 0xc7c2d684ff009a 0x16544e4861b0836 0x12941e4807f09f6 0xed44c1497b8e02))) (q (q (w 0x283e22487be935f 0x81423b89b7095a 0x1654405890d12ca 0x26dc0c489fe9423) (w 0xed412b84490f7e 0x28442f683070ffe 0x186c20d831f09fe 0x12941e4807f1392)) (q (w 0x25ec31d87190f4e 0x30c02d810c80ff 0x12c44e787188c37 0x1fe03f87fc92f7) (w 0xd424dbc3f50ffd 0xb5a22fc46d08be 0x1340c7446d8596 0xbfe17f84e69393))))) (q (q (q (q (w 0x174a4ffc65d0215 0x1752508c62f0ef6 0x30c0864a23853e 0x13420583289453) (w 0x28b618388729457 0x120c2584a2f8ffe 0x1c0431d87191463 0x18ee1d487ff145e)) (q (w 0x28be12785730bad 0x18be31786a10ef6 0xc9418f863b0ff5 0x18ec1fa8a2a8c77) (w 0x12c203fc07f0f4e 0x1a861f3863b9152 0x1f9a3bdc99b0215 0x1c923edc7db0902))) (q (q (w 0x1a9c517499b93a2 0x230425949d18f06 0x26bc1d4863a9457 0x18ee24087fd0ff6) (w 0x2b2517c3a90d41 0x18c3f74a338db6 0xa2614484e2946b 0x1fa51bc7890d05)) (q (w 0xc1c31d4a398806 0x28e403f840f0ffe 0x26c51a879e8c77 0x206c08a81170fce) (w 0x16b44b2826f0352 0xe241c9863b13f6 0x5ec51c8329071e 0x13ec02683070b2a)))) (q (q (q (w 0x1e5a08ac07f09fe 0x105c08a411793c6 0x242c4da411580fe 0x20220d4c3b50892) (w 0x3341034115822a 0x26941f342078552 0xb2c2fb43898906 0xa3414585908727)) (q (w 0x18ee24189ac851b 0x4563ff89a70229 0xb62142c2850579 0x1b0416e42bd8456) (w 0x1c8625987210e46 0x1fc485c40f0ff9 0x1fe03f8403022a 0x159a08ac78313ed))) (q (q (w 0x20024d2c5f311ce 0x18241c783290822 0x1340c78205138e 0x182416089ca934f) (w 0x20042088329071e 0x1342d785bf1012 0x272e2088328938f 0x6944e38601071e)) (q (w 0x13f403f89a7122e 0x13427f859509f6 0x20021c7c07f1002 0x1fc1c784fd87f6) (w 0x202c27d85950b5a 0x1d6432f810c871f 0x159a27dc1a10d12 0x27ac1e649a78a46)))))) (q (q (q (q (q (w 0x1a340ce49c78bb2 0x1d6432f810a946b 0xb72344c1a10d12 0x184440049a99352) (w 0xe3e03f838f1016 0x1cb2103c455040d 0x12541c94a398f12 0x28ee2bb84d48727)) (q (w 0x19427d4a3d84a2 0xc9418f841a89f7 0x290603281a0947f 0x13ca499c9330acd) (w 0x29161f28a438aea 0x2232523c0c10f7d 0x150c2f94a4988aa 0x293622a83ce9497))) (q (q (w 0x47608e811f11e1 0x41208fc8e70ad5 0x131c28348e78dc2 0x71a527c5950a1a) (w 0x261419e4a518aaa 0x239e47383d094a7 0xf4252ac93f0e61 0x1c0252bc2e51166)) (q (w 0x198c0824a59946e 0x285650a85d6820b 0x1cea52dc5b108aa 0x53c1334a5d8efa) (w 0x29861c8855a94bf 0x23c2531c3ed0671 0x13da532c54d0a9e 0x1dac3aa4a678aea)))) (q (q (q (w 0x29ae3a8856a94d3 0x13ca536c86d0acd 0x1dac3984a6f8ade 0x29c648384d28e63) (w 0x1cfa539c5230bc9 0x297437b473f8eb2 0x1ce651b87388def 0x1cca51bc5250ba9)) (q (w 0x37413347338eb2 0x1b7e53486de8eb3 0x2bc2f3858904c1 0x29761e683d10872) (w 0x53c2c48a7309b1 0x1da2539c26704c2 0x16842eb893f927e 0x29de43b876494eb))) (q (q (w 0xed453cc5a107c6 0x29f6450885e94f7 0xf3a53fc2df09ad 0x208a491c5a11246) (w 0xed44174a818a86 0x28e43804a839046 0xb941f284d70e03 0x141a51cc4c3061a)) (q (w 0x22442b64047808e 0x161430148918ba6 0x97a542c5990a16 0xeac19e4a878b1a) (w 0x2a2e2c682629513 0xafa315c62b000d 0x5d41314a8d838a 0x2a4646c85f8951f))))) (q (q (q (q (w 0x2932549c4c309e9 0x1da21e3c3b5078e 0xfa419c476994d2 0x29a62a1856687d3) (w 0x1b0a52fc28f14bd 0xb6616c86c38d8a 0x13da54ac3ab0ad9 0x2a661868a978986)) (q (w 0x12541c9895707c5 0x16c42eb4a9b8b62 0x3400480ea953b 0x1cf63b5873c953f) (w 0x19ba3b5c0cd1499 0x16c41c9466f8d8a 0x2a8e16589209543 0x2a9640482a50f7d))) (q (q (w 0x25fe1a4897f0d91 0x1b0c16d4aa785e2 0x181c2be86089553 0x940f081788afb) (w 0x1260248992804b 0x24da055c28b0155 0x12441c2417980e2 0xa2e314800683c3)) (q (w 0x1a1c2c61f000d 0x18e402140078c4e 0x2a632780a88087 0x6fa303c68f037d) (w 0x1a540df46098d22 0x76634d81d8837f 0x9fa11cc69d0471 0x1b9c1a4427f8d56)))) (q (q (q (w 0x189e37483488c3f 0xd22314c6ed0691 0x1bc41a446398dde 0xe1e37983868693) (w 0x1312216c70d0859 0x1ca4262464f8e56 0x131639384c48d1f 0x16f22bdc7610af5)) (q (w 0x1ddc2de46918ef2 0x19b63c4866c8b7b 0x9fa021c7890085 0x1e241c3427f8f12) (w 0x10b63c4842c870f 0x15ea0ecc77d03b1 0x1c8c330457b8efa 0x2a639180a88cc3))) (q (q (w 0x1932335c6c50cd5 0x1dcc368464d8d8a 0x181e3b986068d2b 0x131230fc7730c3d) (w 0x1dd435744c58ee6 0x1a763ba87108d37 0x18221c2c7750709 0x1dd431346098eea)) (q (w 0x19063b186408c4f 0x19ca329c7630ca5 0x1d8c33e46738ec6 0x1aae3b186c88cfb) (w 0x19d2357c7630da9 0x1d2c36546758e96 0x1e3a580068d8b 0x18a20dfc74b037d))))))) (q (q (q (q (q (q (w 0x1c5c32446298e96 0x195e38b86568c93 0x1b32332c7170cc9 0x1c5c36b46c98e2e) (w 0xa2e38b828a8d97 0x192a31cc7170c71 0x1adc33c464b8d6e 0x199e35b86668cf3)) (q (w 0x190a340c6b70d01 0x1adc35a46438d6e 0x191635b86448d6b 0x942316c51b0c59) (w 0x55c51e46b78aee 0x176429184e88d9b 0x1b4648f82dc89d3 0x93236ac15709b1))) (q (q (w 0x1f3a36bc15711ea 0x25a2373c29d053e 0x554374c2350466 0x1b5a376c255049e) (w 0x135236bc8ff10d6 0xb742b786bb10d6 0x1bbe0ab852513be 0x127624c849d06a1)) (q (w 0x1bc629e81e50bcd 0x1bce0b7823d04c5 0x1c362d2891d05ad 0xa7436847118596) (w 0x8ac2928a948e2f 0x1c9e14e87108e47 0x135c0e7835d11e1 0x834167472989aa)))) (q (q (q (w 0x1cae2df89650c0a 0xef43a5c30f13cd 0x18e23b0c3e307ce 0x202a3b1c493091a) (w 0x8ac49047738596 0x1dde0b682628eeb 0xf6a378c6f10bc5 0xa7c377477985be)) (q (w 0xa3c16e46ef8452 0x56436382ee8efb 0x1e2626a84d30c3e 0x111c22583a9073e) (w 0x17642b6856f0b66 0x21ac43d8623146e 0x149416e86bb0d7e 0x9409d48f58452))) (q (q (w 0x15bc2e9491d84ce 0x247e435887b09aa 0x24de1dc83b712cd 0xcf24c9c0c107a5) (w 0x30448849df8752 0x21f44e04a3d8892 0x1b841e94a958bb2 0x1a340d146e1821a)) (q (w 0x149c1d286ea9557 0x99c0a784d6955b 0xf4c1e680af0aea 0x24da557c8b510d6) (w 0x24c41274ab180a6 0x27c2498c8ff116a 0x6044b445c98b92 0x16fc30249f182fe))))) (q (q (q (q (w 0x2ad62a085669567 0x11ec4944ab78a46 0xe7c1d283489573 0x2af62c485e89577) (w 0x22404582650a7a 0x15b2012c13b004a 0x12b2471c4b311c6 0xaac21f8abf88fa)) (q (w 0x1a643038abb0d5a 0x11dc30046ad84ea 0x1645584ac18a82 0x1124060810d079e) (w 0x2b0e3a685509563 0x1d1e31c87470a65 0x11ec55c88ab0959 0x3d43154ac58876))) (q (q (w 0x43408580c5016a 0x16a2564c663158f 0x11ec25647698ed2 0x672566c43b1597) (w 0x166c5594acf830a 0x2b4e21c891895a3 0x2afa56ac4b30ada 0x3c40834ad78876)) (q (w 0x219c1e74ad9816a 0x1c6c38c88b5111e 0x127c1a84adb895a 0x14c56c89e695bb) (w 0x287455d8ac900b2 0xe941cf866315ae 0x1dc42df88e315bf 0x1db4311876f117e)))) (q (q (q (w 0x2b52570c7fd0b52 0x188c570861715be 0x1dc43b7876d117e 0x2b863fe84a50b52) (w 0x1aca571c0510345 0x2ab20dfc2ab037e 0x2b8440346b3888a 0x11c40738024955b)) (q (w 0x1e7e3e8879f004b 0x963cb80250f7d 0x2b2a003c0070ca9 0x5641774acb887e) (w 0x1e7a570c4d309aa 0x25723cfc1931546 0xb1c3564ae58d86 0xb6c16e82a10d5b))) (q (q (w 0x1b0c2e582430f3e 0x188c56a83ad0ee2 0x16a43b788bf0eda 0x99401683028f3f) (w 0xf6c2c483f306d6 0x11c407385e70bd6 0x185c3cf814d077e 0xb655684a50202)) (q (w 0x16fc47183ad0049 0x1db4311876f117e 0x1ab2012c1930b52 0xc0e47185cb0486) (w 0x9416e82a105b6 0xb42df87710d86 0x1db4311876f117e 0x14f2012caad0b52)))))) (q (q (q (q (q (w 0xf6c181836b0392 0x39c16d82dd0bd2 0x1294080814d08e2 0xb401285bf077e) (w 0x1dc43b788bf0d86 0x2ab42d4876d0c46 0xdbc2f340258ffe 0x53636f833c805b)) (q (w 0x201a181cae50e49 0x2c41454025804a 0x130c2a184f28d5b 0x2ab61cf84b28f3f) (w 0x2ac635984491562 0x2b560d184d10ad9 0x2b9603283a9067a 0x1b42573c6c305b9))) (q (q (w 0x964038025051e 0x2ba603282e50679 0x2bae46a85230ac9 0x42a576c3a50965) (w 0x25c2577c05301ea 0x43425982df015e 0x25c603283a9067a 0x12ca012c2290049)) (q (w 0x16c451b4af1888e 0x9ec34c8aba95e7 0x17642e984b30b66 0x1494223891e95eb) (w 0x15ac1c184b095ef 0x1e2257ccabb0692 0x12ca3c4c56f0b66 0x130c0c24adf95be)))) (q (q (q (w 0x14a40a9819d09aa 0x2b2415580530372 0x10ec57c86810d6a 0x2ac4359824315be) (w 0xb6c13a86630d1a 0x22d4361884505ba 0x1d9c435876f117e 0x16a43b686230ee2)) (q (w 0xb6c0fd8af48d67 0x2bdc29281530ace 0x2b7a35ac44710f6 0x1dbc45f86b3088e) (w 0x2be2359c5a90ee2 0x7ec34c8af5087a 0x159c14a82a3074a 0x149416e82db0ada))) (q (q (w 0x8a435988271042 0x22fc43d87710d86 0x1d9c3b686230ede 0xbba359c0250b52) (w 0x20860d184d900b2 0x154434c827514f9 0x2ac40fd82da9563 0x2b84261882102a6)) (q (w 0x187c31386c70e92 0x174c21e84a715f2 0xe7c1d28789146e 0x1494572856d0ace) (w 0x1d9c43d886b0d86 0x1a343b788bf13ae 0x16a43b686230ee2 0x208616382da8f13))))) (q (q (q (q (w 0xa64558c5b50bad 0x2b262cd860a8533 0x1e244b883f31025 0xf241df82291012) (w 0x275c3b886630d66 0x942d4876f117e 0x8a435a87888d67 0x188c359882d1066)) (q (w 0x1dbc3b686c3117e 0x942d487710ece 0x7c42fa4025900e 0x7c42fc46b383de) (w 0x18ac36746b583de 0x17623c4c01f05de 0xbac4cf482d839a 0xa54558452f8a5e))) (q (q (w 0x1e00380d492e3 0x2a4a06ac03f09ed 0x43256fc1f103da 0x1db2570c059018a) (w 0x169c26a8ae58e66 0xbac49b4af58986 0x196257cc3cf07a6 0xe0c27940438086)) (q (w 0xf406a4afb86fa 0x2bf6331877081ab 0xbba57fc5a70216 0x130c2694b0186aa) (w 0xd6c1b084d89607 0x2d4058845a960b 0x287431489e70e26 0x9942c485e6960f)))) (q (q (q (w 0xb142dc85f69613 0x2c361b084d29617 0x1402587cafd0b51 0x130c06a4b118642) (w 0x2c561df83da9627 0x178a099c2930265 0xdec2f94b178a46 0x175258cc4850962)) (q (w 0xb5a58dc531039a 0x13343af4b1d858a 0x286c2ea4b1f8b9a 0x2c8605080069437) (w 0xb5a591c5d109b1 0x2c6a592c2950586 0xf3a58dc5311302 0x20b2053c0b5014e))) (q (q (w 0x1640d1482d839e 0x19840834b2782b2 0x4344c781a29653 0x2cae0a784d8931f) (w 0x2cb61aa8359133d 0x259a597c5b90be9 0x2b8456b8aef15b2 0xc743578a1c9663)) (q (w 0xb1c15189689667 0x2c945708aef15b2 0x42a4b4c2db05ba 0xa5458e4b3590b6) (w 0x84c10e8696963b 0x12c44b0833c966f 0x2ce636182d692c3 0xf3259dc3bf07dd))))))))) (q (q (q (q (q (q (q (q (w 0x1af416b4b3d876e 0x19740864b3f8c3a 0x2d0644785f88cbb 0x2b82548ca9105b5) (w 0x170c2f44b438cc6 0x2d1e1748338968b 0x2bbc56c8ae113cd 0x2d2616f833895df)) (q (w 0x18e25a5c17d0341 0x1c625a6c48508f6 0x23042564b419682 0x2d4630688d4969f) (w 0x42a5a9c0650ff5 0x1b0c33182db027e 0xb9457489610dca 0x2d5640183a90452))) (q (q (w 0xb2c11483a911f5 0x2d543fd48fb8912 0x27760128b5313ba 0x12b25a9c5250ad9) (w 0x113c2564b55888e 0x3bc18383ee96af 0x43442d84b096b3 0x2d76223880896b7)) (q (w 0x2d7e557828f144d 0x12ba4fcc44713f1 0x16cc2e944af8c4a 0x288651082dc96c3) (w 0xb725b1c2a30a5a 0x8240c74b65914a 0x920c7c5070a02 0xf3a012c9dd07fe)))) (q (q (q (w 0x2d9e25689dd916e 0x25945b4c20d0ab1 0xb45a84b6b95a2 0x2db645f84ac805b) (w 0x1efa5b7c53d16a1 0x2dc621c844911ee 0x22ae25688ab0be5 0x9825b9c5b10be5)) (q (w 0x2a425bac0e7143e 0x1ffa5bbc4890596 0x10c42c84025804a 0x2dee1c6855a96f3) (w 0x12b210cc2191041 0x23b42594b7d91da 0x2e0656f82da96ff 0x12c25c1c67302c5))) (q (q (w 0x10418c4afb95f6 0xdec1bb84f2970b 0x121c2584afb95f6 0x2e260ea8162970f) (w 0xf4a5c5c7670b49 0x140a5c6c2ed018a 0x164c2f68501071e 0x2e3e45f876e871f)) (q (w 0x24ca5c8c0dd04c1 0x248a499c5250b62 0x2d7c5c54b93876a 0x5343914b5f85ca) (w 0x149450d414d8756 0x2e5617283389717 0x258a023c045008d 0x15c41f14b97861a))))) (q (q (q (q (w 0x12b445483e29733 0x2e7629184d29737 0x2e7e2d08b8f0961 0x1dac15485711295) (w 0x111c256871b116a 0x2e7e1d48b9e8ed7 0x2125d0c3ad0ad9 0x120c5cd40858c8a)) (q (w 0x8ac1d686ea8c8b 0x151418584f29747 0x2e9e2a185f8974b 0x12ca5d4c2cb0912) (w 0x24425d5c56b0c4a 0x29542ec4bad85ca 0x252c2b88b9a975f 0x2ece54584e69763))) (q (q (w 0x2ed63de86c705e1 0x23c24ddc9bb0bb1 0x17dc1bf854b0b72 0x21dc44783e10bf2) (w 0x299e5338852976f 0x140a5dcc5950b59 0x168203fc50100fe 0x21dc1f14bbb8eca)) (q (w 0x143426384e2977b 0x2f0606c800e977f 0x266438c85711779 0xb944c94bbd8962) (w 0x265e4cb84ac9327 0x165428684c700fd 0x165428685ac9787 0x2f1e2a485f2978b)))) (q (q (q (w 0x2f2607980f90c55 0x2f2e50e83490ec2 0x152418481e1070d 0x13ca0f0c88f10ee) (w 0x130c4de43879162 0x26f62c98ab29163 0x2f3626182e51211 0x291643b89271489)) (q (w 0xf425e7c4630bd5 0x3945474bd194e2 0x2f4e17283d2951f 0x2f025eac4c309a9) (w 0xeec5cd4bc181ca 0x2a525ebc43d08f2 0xb7254ac44b0a56 0x17d2416c2a3105a))) (q (q (w 0xf3a5ecc5b11142 0x1692214c4210852 0x2b942d04bdb94ee 0x2f76263859095cb) (w 0xafa594cb290d4d 0x289c4684bdf83ca 0x2f8645a83cc91a3 0x2f8e060844907a5)) (q (w 0x93a5f2c4811385 0x2f6c1f24be79202 0x154c18f850097d3 0x2f6c1f04beb8b32) (w 0x9a40b7826697db 0x2fc614f82d697df 0x1d9a5f9c59d1621 0x93a5f0c5a517c2)))))) (q (q (q (q (q (w 0x13841ed4bf5819a 0x2fe623885e897ef 0x1cda5fdc2f709d5 0x15842fc4a35946a) (w 0x2ffe309893897fb 0x2f8a600c885020d 0x9b41304be3916e 0x26f630689bc9807)) (q (w 0x3016352873309ad 0x270438d887b1285 0x2702603c29f1287 0x14f2604c8b50e36) (w 0x2440a24c0b86d6 0x303e0c58506981b 0x3046269886d0ac9 0x164c3008b690c09))) (q (q (w 0x2da60f3853e8c03 0x139a609c2290da1 0x2f9c1e84c15898e 0x12642e2843697cf) (w 0xe2c1c6857c982f 0x8ac1d5856a8717 0x306e0f2853e9833 0x176260ec2290ad5)) (q (w 0x188c2b44c1f853e 0x308e23b84b09843 0xc042f0802b04cd 0xfd427384e51312) (w 0x17e2612c26b02de 0xb0416b4c27915a 0x30ae24184ac9853 0x2b9a616c17b0341)))) (q (q (q (w 0x150c5484ae78452 0xa7416a4c2f8452 0x30ce16082d49863 0x1b4261ac24b0da1) (w 0x30e61148c37853e 0x10e423b8399097d 0x134c21c8b169877 0x30fe124857a987b)) (q (w 0xb5a554c2c11551 0x35c1314c418262 0x19f40c24c4382de 0x311e1ec84e6988b) (w 0x97a624c2030ab5 0x26ba625c16f0476 0xed45f449af8626 0x31362cc850097d3))) (q (q (w 0x2a6418681970671 0xd842108348989f 0x13dc0fb818298a3 0x26445a24c5389e6) (w 0x33c3154b45838e 0x111c5134c558176 0x79414081c698af 0x93a62cc5e70bc6)) (q (w 0x7542ec46e98dd2 0x83c1cb855883ab 0xa9c0ea824c98b7 0xc6a0eac87b11fe) (w 0x228443342a786ee 0x12541658bdb07c6 0x2c3e58781069143 0x41a51cc3b51471))))) (q (q (q (q (w 0xc344384b3f967e 0x3a43bb487180ca 0x1dde0778b0e81d3 0x135a5edc2a50e19) (w 0x2bf40864c5d85ca 0x3dc4504afd8b4a 0x317e160870c9143 0x2b6a630c52309a9)) (q (w 0x233c1f14c638912 0x31960ba8300919f 0x17a2633c1730c61 0x1b4421c8523051e) (w 0xeb4634c4b30ada 0x131c5884c6b8456 0x150423b857c9623 0x164c30885ac98db))) (q (q (w 0x16c424085f298df 0x31ce223888c98e3 0x140c63ac3910651 0x31e6147891898ef) (w 0x31ee1b881e70a79 0x1f608c807d0831 0x179a63ec44515d9 0xd5c22d4c7f88e2)) (q (w 0xddc2b889829903 0x24041e74b199632 0x2da61b88b689907 0x2f7203fc59500fd) (w 0x9a46214bdd8b2a 0x3216228852e9887 0x2daa016c5bf0059 0x72c58d4b6b8b36)))) (q (q (q (w 0x2d8e1128b629637 0x30920f0c49103c1 0x12045de4c258a36 0x14142bf8508977b) (w 0x142611e8c428a0b 0x2cb2016c60d0059 0xe740f04b2d86ae 0x10ec222834883c3)) (q (w 0x265626189949887 0x2fda356c0bd0d59 0x179c2f58b090b0e 0x2fde07382b708e2) (w 0x161c0f18c0b07b5 0xadc47b8b090bd6 0xf42643c47101ce 0x31ec09d4c3f987e))) (q (q (w 0x942645c5eb1913 0x183c4b24c8d82c2 0x32464808254991f 0x324e2e0846111ed) (w 0x17743998c4f09ad 0x27a437a86fb124e 0x310a627c4c3076a 0x325e1e88c9598aa)) (q (w 0x3cc1f24c9993d2 0x32761868c9b877a 0x2182602cc0504a1 0x2932442c107110a) (w 0x15cc2bc85d713d6 0x6dc0fe88e4993f 0x23960b78c4b0366 0x130c650c30d09e5))))))) (q (q (q (q (q (q (w 0x119e23383509947 0xdc0c14ca588ba 0x2e461348b90994f 0x259a654c0f307c5) (w 0xf840798cab8626 0xc341f24cad90c2 0xb8c29384d2995f 0x11041e64cb18aea)) (q (w 0x32ce3158bb50692 0x22d422889f50799 0x194406849f590f6 0x9a403e4cb58f7a) (w 0x9a60e5816680fb 0x32de24484831069 0x164265cc5550a09 0x28da2fec5fd0bf6))) (q (q (w 0x2ebc5ea49819302 0x1664528850a975f 0x32ee306896494a3 0x32f60f681f70ad5) (w 0x1d1a5e3c571178d 0x32fe2b2856b039e 0x17e2456c8ad1495 0x14a4478411f823e)) (q (w 0x330626b84d506ba 0x330e2db848b0be5 0x331607b848d07c5 0x23c2663c6d90635) (w 0x1e12664c48b0922 0x8cc43a42d985b2 0x1bc429b85e290eb 0x33362c583da9997)))) (q (q (q (w 0x12b2667c0f70215 0x23c2668c4b106ae 0x1e43cb4cd38736 0x122431a88c699ab) (w 0x18a43894cd78596 0x18aa66dcc8119b3 0x2dc0a181450076 0x51205bc0c9025a)) (q (w 0x315409181430076 0x1c3c05b8c810176 0xdec1a4861f0cce 0x19b425684b119a2) (w 0xee36088bf0d72 0xb5a05bc50f1621 0x2ae442f85f90076 0xb2c24485f70b72))) (q (q (w 0x19fc0c1403b99ae 0x28406a828b0193 0x19b607e83e28287 0xb2c01d8b390f25) (w 0x2c463de863c90bf 0xa2c33b4b3980d6 0x19f40c14cd782ca 0x164c65d4cdd8d26)) (q (w 0x17e266fc80b1012 0xea42b54ce18922 0x11e421d8b6699c7 0x164c2ca884c99cb) (w 0xe6c184833499cf 0x31c05f87c299d3 0x79c0f2813a99d7 0x298e53184d283cf))))) (q (q (q (q (w 0x934127801d19ad 0x17cc1bc856499af 0x188c3b2888f0a92 0xc241f04ced8eda) (w 0x31543274cef8922 0x2212678c30d061e 0x71415d4cf381ee 0xc9c2834cf58382)) (q (w 0x32d267bc59d0316 0x11e450e4cf98142 0xa745fa4cfb88fe 0x33f6170896697eb) (w 0x125467fc0f707c5 0x140c02685009a03 0x2874357831a809b 0x341606381089a07))) (q (q (w 0x1352683c52d11e1 0xb946274a35946a 0x34261868334989f 0x331a685c5990c05) (w 0xa242724cc78c56 0x272e1fd89ca8513 0x135253fca7f07b5 0x33ca686c1d103ae)) (q (w 0xa6c34c4d0f818e 0xa8c4784d118522 0x299e1868a669a27 0x1b42588cb1100d1) (w 0x11042e94d1583a2 0x15746514d178b66 0x3dc4374ca3815a 0x346e2c1825e9a33)))) (q (q (q (w 0x67268ec0650345 0x249c5334d1f93e2 0x1a643a74a6790ee 0x348e2a388f09a43) (w 0x1752692c24b05b9 0x22d44d14d278b62 0x15bc4938ca09347 0xea425888ad0e32)) (q (w 0x32ba694c4810a86 0x27e438d4d2b90ee 0xa2c33f4d2d9382 0x2702698cc531a5f) (w 0x1ccc2694d338872 0x214c2ba8ca09a6b 0xea424084a89a6f 0x159c16888829a73))) (q (q (w 0x21ec3a8878f146e 0x149439d89270e7e 0x24c269dc5b10a86 0xfb419a4d3d818e) (w 0x111c6964d3f89a6 0x128c3004d2d85ca 0x2d3e5a782dc9a83 0x350e294852711e1)) (q (w 0x27a232ec65d05b9 0x351e2e98d4593d6 0x1e7a4acc9591495 0x1cf46504d3b9a76) (w 0x292c4ac878d0aea 0x93239ec30d0a86 0x266c4e0495982ae 0x27043128ce29337)))))) (q (q (q (q (q (w 0x352e17283d09a93 0x134a5afc44716bd 0x259a5c4c4d71712 0x8cc1264d4d8166) (w 0x2c8600f8b209a9f 0x354631586cf05e5 0x2cf617284411679 0x68a6a9c9f109ed)) (q (w 0x135a6aac153043a 0x2a5a6abc15905da 0x2cba6acc181062e 0x2f1c1f04d5b858a) (w 0x1641454d5d86ee 0xcf26b0c10d1abf 0x8a42b64d6380ca 0x16cc21085d29acb))) (q (q (w 0x12c421e8aba9acf 0x7344784d69895a 0x35b62d88a4a9ad7 0x12c26b7c22505a9) (w 0x19043494d719576 0x35d61b085649ae7 0x23c26bbc4450965 0xd5c2b64d798436)) (q (w 0x174c1ab85649af7 0x188c3b3887b0a56 0x14942b24d7d8eda 0xb2416286969aff) (w 0x360e53788829b03 0x361612a81510dd9 0x25126c3c37f0691 0x37403e4d89853e)))) (q (q (q (w 0x362e2b784f480fb 0x23c26c6c5431496 0x11e41a4437b86f6 0x7cc0fd84f49b1f) (w 0x2abe1728aae9b23 0x26d2459c2e51165 0x1aa445a8bf50af2 0x365606789e69b27)) (q (w 0x365e02980f90211 0xe46ccc0410341 0xde42b54d9b8636 0xa846c04d9d8706) (w 0xfc67c4d9f8da2 0xed453d83e11b43 0x368e2d3876510ee 0x159c59685291991))) (q (q (w 0xb1416485f10ad6 0x4c0ac81a29b4b 0x36a607b8b0e9b4f 0x1a5a6d5c60f1565) (w 0xa2c0f9827503a2 0x248436881a10346 0x59a6d6c10301f2 0xf3268ac19d1a2a)) (q (w 0x159c1ac8c51176a 0x19dc68a84f10ad6 0x367418b828b0c56 0xed46d6886107ca) (w 0x1d9c45a87710d1a 0x2d4062876510ee 0x169c3b686230452 0x18ac18b83e49b5f))))) (q (q (q (q (w 0xd45f44db19792 0x1a340c083170342 0x33825f4c5a70ee2 0xbc455386c91b02) (w 0x9f413b82d499c3 0x31442694db38472 0x10ac50e82eb079a 0x36b443083e506fa)) (q (w 0x22d43b8868d076a 0x1d9443b876710d6 0x1d7c05a80c50b4e 0x36c414589e71b66) (w 0x21dc3b886c3076a 0x2d406285a70eca 0xf325f4c4c317d2 0xb5a586c2eb161a))) (q (q (w 0x16d414a875f04fa 0x3141da828b0d2e 0x1c4c22c4db5816a 0xd1c22c46298c52) (w 0x36e6321806a9b6f 0x36a4121822917d1 0xf940298d9897d3 0xb4a6cccbc90c56)) (q (w 0x6f4155c1f30556 0x40c6aa81a1030a 0xf941be8d9a9b77 0x1b646d683b510c2) (w 0x1dc434683b51b32 0x3142d3876510ee 0x14c0854dbd816a 0x17526e0c0f91b7f)))) (q (q (q (w 0x67c2b784cd052a 0x19ec0c28db50d26 0x40c07c89e7070a 0x84c10e80b5018a) (w 0x11042d98a74899b 0x29ec1148dac9b6b 0x3142d387710d1a 0x8a46dd4dc3816a)) (q (w 0x279c1c286b10cf6 0x108458346b181f2 0x2ba44f4830f165a 0x275c3b388b5076a) (w 0x36ee1be80c50ede 0xf946dd82291b79 0x1a3436183b50d62 0x169c3b288770ee2))) (q (q (w 0x3046e180b5018a 0x1ac61218da917d2 0x1b0c3b284cd1b59 0x31443d87710d1a) (w 0x13362d38767016a 0x36f46cc8b3d0691 0x22d43b8868d076a 0x2d4062876510ee)) (q (w 0x8a42d38767190a 0x1ac426683e506fa 0x169c3b28877076a 0x13366d48be91b86) (w 0x12b41bb843b1439 0xed425883e119a2 0x310c5968b7e8d63 0x279c358847f19f6)))))))) (q (q (q (q (q (q (q (w 0x2fa643b80f91792 0xf941898cc50691 0x130c6d88b0d01ee 0x1d9c43588b5076a) (w 0x36b62d3876510ee 0x1b641a48b3d0635 0x236c45087e69b7b 0x371615b846b1b87)) (q (w 0x17526dec62b1b79 0xe46674dc78a62 0x37143f28c851b7a 0x3dc43083e506fa) (w 0x198c1da87dd1b5a 0x21dc3b388b50ee2 0x2d406285a70eca 0x13346d480c10f76))) (q (q (w 0xd2417583cc899b 0x11fc23c862b1886 0x42c43083e50072 0x31405a84cd17d2) (w 0x1dc433183b51b52 0x1d9443b8767116a 0x13362d3876f117e 0x2ba46dd8b2d1b79)) (q (w 0x275c3b388b5198e 0x2d4062837d0ede 0x9f613e8238965b 0x67c0d181ed0309) (w 0x36b6020819e97d3 0x36ee07c805307ca 0x6ee0b381bb0471 0x19dc2128be90ebe)))) (q (q (q (w 0x1941848bcb0cf6 0x2ed41c2828b0c9e 0xf8407c80f31792 0x141a6dec35b10ee) (w 0x16bc2f94dc582f6 0x2b845da4dc98bd2 0x2b846de4dcb861a 0x372e1ad8dca9b7b)) (q (w 0x36f26e6c5b50ba9 0x90c1e783d11b96 0x22d43b8868d0cc6 0x21dc1da83e10ece) (w 0x3e407985a70eca 0x6e40c24dbd94f6 0x2fa413481670342 0x372c1868dae9b97))) (q (q (w 0xe14145867b0cee 0x90c6de80c50206 0x3cc3b8868d099a 0xed41f08a7b01f2) (w 0x36f62d3876510ee 0x2ed44f083790691 0x2b841ef80f31792 0x198c6cb83cf06b6)) (q (w 0x275c6de84290ee2 0xed41e884cd0ede 0x2c3c2d38767116a 0x373e11481a29b2f) (w 0x366431582691b75 0x9e40a04d998cf2 0x2cdc04882c305ae 0x16f43af40918426))))) (q (q (q (q (w 0x36cc13a84ef04f3 0x24436889211a2a 0x191c1458cc70cee 0x333c577805300be) (w 0xd2422883571ac6 0x275c33786630d86 0x2d46cc83e50ede 0x1a343b28877018a)) (q (w 0xed412185a70ee2 0xdf421084950796 0x365c07b8dbd07ca 0x13342d3876510ee) (w 0x19dc6e545bd876a 0x36ee1c2828b0cf6 0x27c43af882d0d21 0x34546d9827509de))) (q (q (w 0x1b0c04886d11242 0x17c662887b0cde 0x36643b38aef0c8e 0x331c14586770d1a) (w 0x1d9443b83e500a6 0x90c05a80c5076a 0x1dc43318ccf00ca 0x13342de84950b4e)) (q (w 0x3dc1f2837d1b2e 0xed42d3876510ee 0x9a40d0405f9b7a 0x7440d14269833e) (w 0x5c1978bb48b7b 0x345600b810c8c8f 0x1ac6cbc22b0ad9 0x191c31f835506ba)))) (q (q (q (w 0x333c01c832f070a 0x188c3b88663099a 0x36a405a80c50eda 0x1d9443b80f707ca) (w 0x133602f83b50b4e 0xd2431580390215 0x108443b83e506fa 0x1f9415b8dc29b7b)) (q (w 0xf3421c8dbd08a2 0x1dc433187dd099a 0x2d40628767116a 0x21846d480c10f76) (w 0x169c3b2887701ee 0x2dfa02fc05f076a 0xd2462183cd06aa 0x11e408580390c56))) (q (q (w 0x22d43b8866300be 0x36a405a80c50ece 0x21841da83e506fa 0x169c3b2887701ee) (w 0x13364f8853880bf 0x2c2c59b8d9f1241 0x36f614e82549b3f 0x29ea6e1c4f10bf1)) (q (w 0xdfc4784dd181ee 0x37043154dd396e6 0x2cb26eaccc50692 0x375458684c31b7e) (w 0xed407b83e506fa 0x21ac45a87710cc6 0x169c3b288770ece 0x36bc18d4b2d816a)))))) (q (q (q (q (q (w 0xdf4667806500a6 0x1b6433180f707ca 0x1a343b288771b32 0xed405a85a70ee2) (w 0x36a46e880c7165a 0x169c3b8866315c2 0x36664f386b0965b 0x310c6d7c3770961)) (q (w 0xa6c0ae82549b7f 0x17e42128d869ba3 0x361e1458d810bee 0x2dcc53e81fb1ba5) (w 0x374e0638da894fb 0x17e02f8b2d0fa6 0x371a6eac88f0725 0x236c40d4dc78546))) (q (q (w 0xa2c1148db29baf 0x36ce261875f014a 0x6140de81b90555 0x2fa40348227033a) (w 0x1a6c3408643099e 0x29436986d90ebe 0xfc6d98cc70636 0x110c220887707c2)) (q (w 0x17c1da8347084a 0x1a34361876514f6 0xb9417685a70ee2 0x6560ca8a92837b) (w 0x3072155cb3705a5 0x18aa267c37706fe 0xfc189834901f6 0x190c2678d028c87)))) (q (q (q (w 0xd6c2d3876d0c46 0xf8417282ed007e 0xed42d3876510ee 0xf441e781bd14f6) (w 0xed42d38767116a 0x19c433e8dca837b 0x373a321c61f143a 0x372a34dc0170042)) (q (w 0x131432786710d02 0xd6c07d8bb48c9f 0x10943214db3807e 0x36ec052864f0ebe) (w 0x36cc184832f061a 0x1a6c01f835b076a 0xf843b8868d14f6 0xed42d3876510ee))) (q (q (w 0x193e0b3819c8c87 0x259a6d9c2951b99 0xf426e7c2e70612 0x1d9c45a83cf0c86) (w 0x6f60de83b50b4e 0x23c2321c62b1b0d 0x340a6c3c31302fe 0x9ec3af4dd99b5e)) (q (w 0xd6c34d8aa684f7 0x114c4b34ddb8876 0x68a6eec0cb0886 0x8a46efc013003a) (w 0x370a6f1cda31bc3 0x1a4c33e8be90596 0x377c0cf8213043a 0x370e01f8013003a))))) (q (q (q (q (w 0x20043df860f1271 0x1a346f14de58b7e 0x1a26f1c5a70ee2 0x61459b81a1012a) (w 0xc4c0a282c70586 0x37741bb83810612 0xe14145863f0cf6 0x378c065812f025a)) (q (w 0x1934337868d0142 0x21dc1f0803f0ee2 0x29ec1da85a70eca 0x4b60de805f012b) (w 0x4be1bb837f0ac9 0x1a4a1c0c2e10691 0xa6c12a4215842a 0xb4431a464d82a2))) (q (q (w 0x8412882550346 0x7dc3494de3802e 0x17e4125829b033a 0xa2c59b82cb05aa) (w 0x379e06780bb13ce 0x19341ad8de30c85 0xa2c6cf464387a2 0x28401f8dc319f2)) (q (w 0x1a3402f81bd1616 0x21dc1f0888f0ee2 0x29ec1da85a70eca 0x5440e682549b3f) (w 0x370c35a86929b87 0xdfc2db83489b87 0x191a6f1c5f90bee 0x9540d185771a1a)))) (q (q (q (w 0xb34349815104a2 0xb365858dc31bc6 0x84c16886991bc5 0x16dc1bf86288c8f) (w 0x682686c5f70bf2 0xbc4197830d030a 0x360434986c90cfa 0x2fd43238d0d0592)) (q (w 0x370e5858de68c8f 0x373c67885b70ebd 0x2ec1da82e505c2 0x7c1728dba9bcf) (w 0x1aa434682cc9b77 0xd6c447886b0ee2 0x1d9c45a83cf07a2 0xf8401f862b13ce))) (q (q (w 0xed42d3876510ee 0xc345f442cd94f6 0x8d41664de9865e 0x1aa40ab82ed04a2) (w 0x22d41da83d10ee2 0x191a6f5c5a70ece 0xf8401f868d1616 0xf441ad8a7b10ee)) (q (w 0x1d9c45a83b5079e 0x1aa41278765111e 0x29f2323c5a70ee2 0x93c3238441052e) (w 0x55c0a882cd046a 0xf843b886a902aa 0xf3c1e8835b10ee 0x223c3b388b5076a))))))) (q (q (q (q (q (q (w 0x190a323c5a70eca 0x191c321c251046a 0x223c3b886a90d1a 0x1d9443b83e1007e) (w 0x22d41da83cf14f6 0x370a323c5a70ece 0x1a343618647007e 0xed443b83e10ee2)) (q (w 0x169c3b2888f14f6 0x19f45f446479b3e 0x29f60cf86931b0e 0x370e42a8853154d) (w 0x37b62dc82750bed 0x6846c081f70bf1 0x18e4478832f0d6a 0x37b4222843b1a06))) (q (q (w 0xdfc1848ce09bdf 0x8d41278dc31bde 0x1a340aa8151059a 0xf8401f87710d52) (w 0x10ec1e88a7b10ee 0xed41e78deb088a 0x1d944478767116a 0x1a341e786430b42)) (q (w 0x1d9c45a87710d52 0x21dc1f0803f111e 0x29ec1da85a10eca 0x31546df84ac859b) (w 0xfc3b788bf059a 0x16843b2887707c2 0x191c6cf8a7b076a 0x2cdc16382d4859b)))) (q (q (q (w 0x8cc12286438d26 0x373c34784250ebe 0x279c1458bb5061a 0xd6c1da815502ae) (w 0x2c440d14647807e 0x19ec59b82191bd2 0x279c1c2828b0d26 0x109c6064ce1807e)) (q (w 0xb4453e8649068e 0x68c0f68b37044e 0x8cc6708017033e 0x1934323825104aa) (w 0x1a34361803f06b6 0xf443b886a90cde 0xf843b388b5079e 0xed42d3876510ee))) (q (q (w 0xc24178422794f6 0x1c3c389861f0d8a 0x1a3a1a3c35b08b2 0x191e184830d0c72) (w 0x2a9c36383130989 0x173c3af864705e2 0x9e21a3c35b068e 0x9e618486470c72)) (q (w 0x6f453d80fb044d 0x279c321422780be 0xb0c13f44c58516 0x2ec2128427098a) (w 0x92c1248151019e 0xa4421286908c87 0x1a4a324c24d0ebe 0x14ca10bc221042e))))) (q (q (q (q (w 0x110450e422186c2 0x87c10a469188a2 0x2cdc0ec84c4842b 0x7661458233048e) (w 0x87e14d82911a3d 0x8540f68b11033d 0x353a10ac9e70d26 0xb1c34944c5852e)) (q (w 0x2c440d046c58586 0x1a4c0a2808f03ea 0x1b1416982930256 0xcbc6dd408f93ce) (w 0x66419e412b861a 0x1b1422c82d506ae 0x3340a8824b0c86 0x6661e58c550e2a))) (q (q (w 0x67416a82c70309 0xb4e1198247166e 0x31541da81990c92 0xb5a0ccccf1061a) (w 0x279c0a8824b0d8a 0xfc05080cf0c87 0x29f61a28db68c93 0x13bc3af82470da1)) (q (w 0x8cc13f4247833a 0x87459b86c50522 0x279c2128427048e 0x2cdc68f427f8516) (w 0x764126829b0522 0x9fc22c836306c2 0x9fe53e8cc70516 0x1d9c1da81990c92)))) (q (q (q (w 0x1aa434686c30eca 0x16843b789d70ee2 0x1c5414589e7019a 0x33c1c2867b18aa) (w 0xd220ccc0a1007e 0xa7c6da8451099e 0x16843b686230332 0x14e20ccc03f18aa)) (q (w 0x9fc3498331197a 0x2fa414f829b0522 0x6640ab89950dae 0x1b0c3b283b50796) (w 0x21ac3b886a90d1a 0x16843b686230ece 0x315438a89e7019a 0xfc06783850cf6))) (q (q (w 0x16ec15541998142 0x92c3af8dcf0d8a 0xb846f481510492 0xa2c4f383b519e2) (w 0x9fe06783850cf6 0x3382155c0a10c85 0x9341b1c29b0522 0xd741af82ab03b2)) (q (w 0x284067827f176a 0x2cdc12341d9807e 0x9342b9823305a6 0xf340ec815706c6) (w 0x1b0c3b283b50332 0x22d43b886a90d1a 0x19ec14585a10ece 0x28401f80cf070a)))))) (q (q (q (q (q (w 0x7cc0fa81448333 0x27c410a819c828b 0xb3402f819883b3 0x1d9443b83e1044e) (w 0x66653d83b50b42 0x4ac04ac0950799 0xa4c16b412b876a 0x279c04786c5166e)) (q (w 0xa84368408f8516 0x2846d1808f043a 0x1dc4337868d0d86 0x1d9443b83e1007e) (w 0x23e53d83b50b42 0x4ac047801f0129 0x1a3411380a100be 0xfc3b388b50ee2))) (q (q (w 0x16843b2887707c2 0x23e0cc8a7b076a 0xc341a486810309 0xd6c5da40958612) (w 0xf32095c3cf07a2 0xd742ec41998702 0xf841968a3083eb 0xf32113c3b510ee)) (q (w 0x1d9c45a8227192e 0x29ec01f876f117e 0x1d9443b83e10612 0x93a113c3b50b4e) (w 0x373c11a827904f6 0x31541e883b50c8e 0xed421d84451886 0x36bc6ed42478612)))) (q (q (q (w 0x1dbc45f87710d1a 0x169c3b2887707c2 0x1ac213cc227076a 0x33c4f3876f117e) (w 0x21dc1f0803f0142 0x29ec1da85a70eca 0x2840678d9884f7 0x9fe1da83e1007e)) (q (w 0xed413c827b07a1 0x9e62d38767116a 0x33c5da83550951 0x9e41e783cd0142) (w 0x1d9c45a876f117e 0x1d9443b83e1007e 0x89c53d83b50b4e 0x3682096c12d011e))) (q (q (w 0x21dc1e683e1003e 0x29ec3b38765116a 0x2df2113c3b50b42 0x32f2096c08f025a) (w 0x85436c89ab054e 0x18ac14581d90d2e 0xb940eb82350466 0x1b34128825505da)) (q (w 0xfc13d815707a2 0x1d9443b83e114f6 0x1a34354876d0c46 0x17c047886b0ee2) (w 0xed42d38767116a 0x8a46d341d9825a 0x23c02f84491b46 0x1a340ec81bd025a))))) (q (q (q (q (w 0x23a02fc5a70ee2 0x373a02fc05f16fa 0x3152047c2e1061e 0x23c1a483e501fa) (w 0x123405d83b505c2 0xe46d6412d8926 0x31540dec0fd07ca 0xed4249848d0692)) (q (w 0x129c38b862883b3 0x19341ad87470ada 0x36741e783d10852 0xd742b642798452) (w 0x2a9c155c35504f7 0x12340678d9d025a 0x18a41b08d7a859b 0x123416683cd05a7))) (q (q (w 0xb360668d9d076a 0xb4a1afc28f1865 0xb32169cd9d0842 0xd22166c22910ee) (w 0x6f213dcabb04f6 0x9ec1b1cc55186a 0x36743b288770d1a 0x1db431182790452)) (q (w 0x1dc43548767116a 0xe0623c83b50b4e 0xe041e683631885 0x36743b288770d1a) (w 0x1db431182790452 0x1dc43548767116a 0x9e416683b50b4e 0x1dc4354805f076a)))) (q (q (q (w 0x188c3b28767116a 0xf9213cc5a70eda 0x9143af42cd81fa 0xd8e02b833a848b) (w 0xbb462882350c55 0xf3c1e886cd04a2 0xe061da849302ae 0x21ac1c082eb03b1)) (q (w 0x6f43548767116a 0x1a343b2887702ae 0x10961da85a70ee2 0x2c142108cfb08b1) (w 0x279c38a8425079a 0x33406780bb18aa 0x9e40ab81bd0702 0x1aa4346805f076a))) (w 0x1d9c43588b50ee2 0x9e62d3876510ee 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,25389360799403214108672004),(18,8412530502476195242009),(22,1148557009912176828),(29,1720444883153944629),(33,84929621543246900267909127),(35,9076843046387410083975),(36,13825794191),(38,9076870068535266394247),(47,6198650996004206845993),(62,41210611658986026595257867047414210710),(63,9187550532977523703905),(66,15089778950056423038980),(71,27204041057644087159070738),(72,67132504866394727958152198798056751110),(74,222855504012178968678792224774),(83,12544200348019135275027),(84,129660319644891343849947155),(85,12081062043),(86,12101519022650443767878),(91,9076870067985376272585),(100,1819479540909793286),(106,1612345298024325127),(109,959366236432547972),(116,7859141737249454235781),(130,1950072384023330824),(138,1927609368179417180),(139,193523710959710),(142,2878034374362090676251),(143,4685968442363652587568),(146,9224371956933029240979),(149,6896266878942124277306173086023684),(150,846779702069532270404494073877),(151,202317387915335),(153,10478016362189703774220),(156,3394583760615021871124),(161,7261357683375770661288368354271236),(162,1288081173628903450),(166,4612140922126490279944),(188,8523301086745796616327),(199,74357498236005667501834374),(202,108202919603131817482592293),(204,1010261834146143828061303980105),(205,1044961022798503973),(212,3579060210201847570461),(221,1000343807017002160010809196548),(222,103374078441400680801665031),(223,37478951172067865758367772),(234,15385147558008279416877),(236,56830500648282739198170905870862680085),(240,1860056470931497033),(243,8744747577974843482260),(250,14020088496555383365692),(259,562996686222671901),(266,402906286662854293418835332236383812108292),(267,217707195015209),(268,21475221521),(271,6003848276767061554015248245211140),(272,13429788191944442880044),(275,2454404322577741740229152429244437),(284,1819486138784964626),(290,124826092322162294972129317),(291,309074350567722972650396740886675271846058392417640454),(299,4685909894469455069254),(308,732948758531360015135107252228),(316,50779459761328094678786089),(317,123324010841229073163264048),(318,1819488887564034066),(319,7140254960792178694737978718347285),(322,1135011022027194523),(324,71335183677961894102401192),(325,222652312633348),(326,1108009767241474203),(332,1711436584052023325),(339,12027736547755672788998),(341,202315307458608),(346,3578997151558109700116),(350,175926021685265),(358,1540278906820018183),(361,111225750629473961313173532),(364,209461126332464),(383,8560320698775009263749),(385,23690469424),(411,3579082725447514095624),(419,37726126181547741106013351828446088737181460037636),(420,224306412503116),(431,175934679785520),(433,12101424440460527869959),(445,33551012273072582468943916),(448,484618588932469481424292322325559364452358),(450,216055242866692),(451,1544795152240623686),(452,436899747228860438),(453,1153061706366836926),(455,9408961004756541432034),(457,210015244730455),(483,4612231001816760033300),(500,25692699261640218597556232),(502,2924873),(532,1531276106215890964),(534,124826092304153396034289690),(537,563017030878797872),(538,12101392913613734617113),(559,139103053717710),(563,1139534415615705294),(566,21475876924),(590,140202833862860),(599,1661881595122647120),(610,1387177408666705956),(614,6003848288856504240121924827627524),(628,940903649198873063455611125820),(637,2693440830086247030804),(638,16711868512),(642,1071984270166769830),(644,1031423831812808851),(663,15385147562958699274317),(668,1333121018595975206),(701,1878068121400131634),(702,1153061708313116862),(734,10920747237604623458312),(740,4612100396326377136148),(750,3481929),(766,9482775003198496850098),(768,77380661420850670529659086),(771,213858904293420),(772,216057927548972),(781,1261048031395127301),(782,3449113),(783,213861052039244),(784,3579082725450735730696),(785,3481969),(786,3023201),(787,216060075294796),(788,37480242601799905253621788),(789,224851335888900),(790,76171514145718916993065096),(791,15385147558008749203476),(792,9335097462319832473764),(793,841869352861222924863956205588),(794,1720444882952634419),(795,176478864670768),(796,222657145061452),(797,436899747228958790),(800,3252489),(802,436899747228958742),(805,3350799),(806,1387137825308483604),(807,6004316229888901275515296751599620),(809,3252501),(811,3318037),(814,270242367599181832),(816,3514649),(817,3547417),(818,3318043),(819,3350811),(820,3514653),(821,3547421),(822,1540282755446358023),(823,3547423),(825,3252517),(826,3285285),(828,3350821),(830,3252519),(832,3350823),(835,436899746289336328),(836,1771072099553237975048),(838,3547433),(839,222108194734179),(840,1783494178157273166),(841,217707194990636),(842,3187015),(843,222105241501740),(844,224854020571180),(845,162732351758341),(846,3219805),(848,3579091736498750930966),(849,11400650838089163833364),(852,3547445),(853,3252549),(854,1823973793681547270),(855,3252551),(856,119696644189960585003851861),(857,1720444884831576111),(858,1720444882952527919),(859,1387163114612752404),(865,3547457),(866,26575626284),(868,3318085),(869,3318087),(870,107605761626495690282967060),(872,8120664112),(874,13134568224770857803817),(875,15385039458423552778281),(879,3023177),(880,3394583752915957219336),(881,12819218605),(883,138548934582325),(884,762589200042650530362150666244),(885,486442092244631600),(886,762589200042650530363560067078),(887,68726255165481),(888,9445872513899271258316),(889,8449437547607555735699),(891,2941269),(892,1535796200598184028),(894,15384967400829044949012),(896,2924887),(898,3449175),(900,3514711),(902,8120680508),(904,8523817020),(912,436899746759016496),(913,1657393389127671825),(915,69827108970525),(916,7220787912409933663545093641322532),(917,9445881522749001416890),(919,11363577184513824161817),(920,3449189),(921,3481957),(924,2941225),(926,4686022490507923087433),(927,3481959),(930,3285357),(931,37480722248671019093557292),(933,14647106647829904506884),(939,12544222866021097775172),(940,6936804533563037032601),(943,1860053722890649650),(944,119998505593084561550655492),(945,222657480679500),(948,3022969),(949,4612122919273994035229),(953,2080831),(954,8120680465),(955,83021248274452),(956,990909030103941189),(957,180871340670984),(958,21476384816),(963,563000536660877337),(964,25390246441303524251942918),(970,3579051196404717559828),(975,1612358492500041798),(990,213856219611140),(1005,9371909852130196578344),(1015,3578997151558109806600),(1040,21475229743),(1046,1711543788650594349),(1065,12618036868861838114889),(1066,12618036870511105556559),(1067,626473226892776360600414953525),(1068,563003285439946777),(1069,2892057),(1070,6936804533563372576901),(1071,69825498415157),(1072,1540282755446382614),(1073,114860497212369227316109380),(1074,4612140932572992053284),(1075,1720444882952806462),(1076,69823140833611887920095368),(1077,3416421),(1078,3023205),(1079,3468379737509561810952),(1080,3800466176181677662233),(1081,1540284404713701401),(1082,11363577188362718978073),(1083,3383639),(1084,2810185),(1085,3416445),(1086,3121505),(1087,4612235516962065334364),(1088,3579082725450735730756),(1089,1720444884832018494),(1090,3468379745755899019284),(1091,1265563178176757782),(1092,1540282755446104086),(1093,1153061709319864540),(1094,1531274456680013844),(1095,3383679),(1096,4612235516961729675312),(1097,1387154318519672857),(1098,1148557009912430812),(1099,1612349146651205702),(1100,84120693276744),(1101,65976335400984),(1102,136899466100808),(1103,65977140707352),(1104,69827109249049),(1105,2810197),(1106,3121473),(1107,1153061709319733436),(1108,2892119),(1109,4686022494356415168604),(1110,4686022490508124471376),(1111,3449141),(1112,1603350193733673028),(1113,13134536690778379984932),(1114,3416405),(1115,2892117),(1116,3448953),(1117,1544788004811014224),(1118,74357498236005668642955430),(1119,3514721),(1120,2892097),(1121,176478126587984),(1122,3579091732649252192304),(1123,279256165802983444),(1124,1932097572764876880),(1125,1724931989905834064),(1126,3449173),(1127,115465033918161135642271766),(1128,37782510945685361694113852),(1129,29319919527918515213860884),(1130,1153061709319864508),(1131,10268344392),(1132,3137857),(1133,1148557008301686972),(1134,837769048171552933),(1135,1112492474403037332),(1136,9335178522163913654413),(1137,911230263721344474257608540208),(1138,574473396168393918636818047112),(1139,25692699239097478362071048),(1140,1603349094087557156),(1141,1153060608666992819),(1142,2891897),(1143,226505905651792),(1144,3320765255823988736044),(1145,846777897163399315),(1146,563005485268566057),(1147,9445872513898734067869),(1148,21476401200),(1149,69825498521641),(1150,101715093651496),(1151,3416373),(1152,2793781),(1153,1535756613347213332),(1154,25692699239112873404039188),(1155,2924885),(1156,30528992889958886600376340),(1157,16711360596),(1158,9445881522749001547966),(1159,20737130544),(1160,3579082728199984545812),(1161,3514709),(1162,1148557009912398008),(1163,9445854497302006636713),(1164,1153060607593250925),(1165,3449209),(1166,4624934140076169162931527503552660),(1167,15385147566807594008612),(1168,8120680496),(1169,544986138151632916),(1170,544982289659494420),(1171,3383655),(1172,1720444882952871998),(1173,9335052421375286984858),(1174,1153060609606516829),(1175,139103053660317),(1176,15384967400829514850324),(1177,4686036005155565453360),(1178,70126220762169645747732615),(1179,3136320334185749331972),(1180,9445872513899069612189),(1181,1387176308752285716),(1182,85838345315539249942134796),(1183,3121529),(1184,454896551270359060),(1185,4612140935322240884796),(1186,21475328041),(1187,136901614051380),(1188,136901613223960),(1189,4612235510914550038588),(1190,21475328017),(1191,138554371514540),(1192,8560320698775009566884),(1193,1387154318989631508),(1194,175930249445405),(1195,3137879),(1196,11363649245956354228265),(1197,175925417607197),(1198,21475876912),(1199,3449161),(1200,3579091732649990455304),(1201,3579091732649990471688),(1202,9445881522749001547998),(1203,3320765255821304053764),(1204,96724396308848297212452889),(1205,9298203974172413624516),(1206,76171071437359852419358856),(1207,3449129),(1208,208915598639163),(1209,139100905971886),(1210,230903952162896),(1211,235851754487888),(1212,1878069772278267964),(1213,3579091736498750930969),(1214,4612235510914415722556),(1215,178676679950412),(1216,114861087508179586625536036),(1217,12618144956902162448454),(1218,2793801),(1219,9335097462319832735940),(1220,9335097462319832735908),(1221,3481897),(1222,9335160511064274591891),(1223,1771072098453726330888),(1224,139100905914525),(1225,102762421323924269040902169),(1227,4686022487209388245054),(1228,69827176439888),(1229,3579082721599223398408),(1230,1603340847750471748),(1231,15385071001765033975876),(1232,1062977070778040389),(1233,1032513327947685111154065711186),(1234,4686022494357153366064),(1235,202326045212720),(1236,270242367599198228),(1237,10920927384338698674214),(1238,3579091739247999860806),(1239,103367843513969610435764303),(1240,1711437685778645084),(1241,9335160511064878760114),(1242,12544222866021097578525),(1243,16711852118),(1244,193520556818505),(1245,4612172460519632535612),(1246,1148557009912316094),(1247,15301845101),(1248,193520556802121),(1249,1585320401457291293),(1250,15975263202941212065817),(1251,37782916774054983438467132),(1252,109413085282471),(1253,1121520016099434630),(1254,21475344425),(1255,1860039978257006617),(1256,15790975927630359339028),(1257,16711852104),(1258,16711753812),(1259,3514697),(1260,2695465),(1261,3394583760612538630164),(1262,1589821251701587988),(1263,1477234008990973960),(1264,12101424440460527869977),(1265,193520556818449),(1266,125357748035653),(1267,218254266122244),(1268,12544240884268099321929),(1269,3121493),(1270,4706086072895540145821421006397460),(1271,114860497212360430753120276),(1272,31131979875570177766735876),(1273,279249566853939220),(1274,15385147574503101579341),(1275,1711436586065633372),(1276,15385147562959034818628),(1277,141304224751742),(1278,810716658913681433),(1279,176473294159880),(1280,1040433780048076967),(1281,1477234008990990344),(1282,12101501001654193168409),(1283,1067469673342738564),(1284,1067469673342738569),(1285,684615869347307573),(1286,3726679202636424093766),(1287,85768417288277),(1288,1878069772278399068),(1289,9408965512754617892927),(1290,37783433282889047305846804),(1291,37783433354950489835978772),(1292,1711436585126035539),(1293,114861087508179586625601596),(1294,217709342736460),(1295,103915996954781),(1296,563009333223718960),(1297,1711436586065690677),(1298,1711436584052219964),(1299,15385147558010427047996),(1300,1261037034399662085),(1301,176478126571600),(1302,1540340480477945881),(1303,3579091736498281168918),(1304,193520556761168),(1305,15200572027033648439366),(1306,32644723813277031559643172),(1307,1711436586065633340),(1308,31133566489239492302766102),(1309,1603340847750209572),(1310,3579051200253008257049),(1311,8523404684932469547160),(1312,10920801280799883444249),(1313,1612349146651058246),(1314,15237506057473788264470),(1315,85767611424789),(1316,12544348967910376710164),(1317,1720444884832018526),(1318,12544348966810663755796),(1319,1121523316177813670),(1320,77077544414117043620905126),(1321,1535771458297954312),(1322,3121509),(1323,107606942186582415551791124),(1324,2810153),(1325,38388006841633956014825492),(1326,6896653167013176954001666823831620),(1327,828761847171096613),(1328,139654017376430),(1329,32644723813290777401393160),(1330,38387490413869084560539692),(1331,15237474527328594370598),(1332,1657394489109307440),(1333,226506777952304),(1334,196270208417840),(1335,1612356293946564678),(1336,1535786853340037188),(1337,7221171720671603680784827072421956),(1338,563017031751532604),(1339,3088727),(1340,544987237797478422),(1341,544987237797502998),(1342,12839492374438441771036),(1343,881479806750528373025441333284),(1344,1035944471051493460),(1345,1035945576267300947),(1346,77380661366797577248817318),(1347,1022420481855627428),(1348,1477220814515478536),(1349,1022418282630906004),(1350,1135011021691650204),(1351,8449437547608159789189),(1352,572017632124321840),(1353,1612349146651205670),(1354,563003284903239740),(1355,1612345298226036774),(1356,13208332683068834390054),(1357,572025877991931926),(1358,1711437685778513980),(1359,954848893111279751),(1360,210015244755031),(1361,8523817008),(1362,16912711741),(1363,30226466255621554296102916),(1364,29059702832),(1365,1950085029682249736),(1366,193520556802127),(1367,1032498819066746063026261762121),(1368,1711436584052031547),(1369,9445881522749001416894),(1370,202326179414064),(1371,202326180470832),(1372,1720444883154198590),(1373,224306882363473),(1374,1139540462862303411),(1375,193520556802139),(1376,9445881521099733065823),(1377,14905536726140107472942),(1378,572010485097603134),(1379,1842126184926879752),(1380,9408965508355497582782),(1381,1585336894333083677),(1382,1585336894333083733),(1383,732949363068038787095003955206),(1384,9445881522747390746814),(1385,1153060605445120093),(1386,911213333151293993680575471624),(1387,193520556793941),(1388,153937332346899),(1389,38386973864503724162400276),(1390,1148540514956067020),(1391,1612345298225864751),(1392,1261054627659587589),(1393,1333140809469730852),(1394,2924665),(1395,29058629673),(1396,99135643833552435346219033),(1397,111230621286068629181153360),(1398,193520556802125),(1399,1788082989398564889),(1400,1585335794821406800),(1401,1711437685778587708),(1402,544994935452770340),(1403,15385147562959034818596),(1404,841829755485587614731245502468),(1405,13209454080476299665487),(1406,66522131365896),(1407,66522131382280),(1408,11953868506667541897220),(1409,1603340847884836932),(1410,1603336998922854436),(1411,2515249074903823188992562502352900),(1412,77380587498732848476881044),(1413,210015244501051),(1414,107606942186589563183054925),(1415,66522131382292),(1416,21761550277852453192908804),(1417,1612345298225651719),(1418,990910129817288852),(1419,1153060609606778989),(1420,945892588104301574292467490895),(1421,14021128846212858257453),(1422,175930384293947),(1423,1022576255403432186992226877477),(1424,25389988096791959916683270),(1425,107599010086635118155767844),(1426,21475860539),(1427,10920927381589449711621),(1428,169876224393236),(1429,1603372184301772868),(1430,544983389372227609),(1431,1720444884026376251),(1432,871594416043331936725246484505),(1433,30830929201458765682499590),(1434,194065480204296),(1435,222105241526313),(1436,21762140573662811898560516),(1437,9076798001594171441302),(1438,12544348975607361216585),(1439,279256163923705876),(1440,1589840494832894014),(1441,1950105370647273477),(1442,9335115471767049961629),(1443,12101519016052702380037),(1444,1477288984572379144),(1445,10920688690259443122183),(1446,1824027674583752780),(1447,436900847075950640),(1448,1148557009912430780),(1449,1657393389127729200),(1450,1585335794821480533),(1451,1585335794821480477),(1452,9076798001593969074199),(1453,3579091732646768836616),(1454,138544975421525),(1455,455616642962588512647180361801),(1456,1711436585126035547),(1457,8389361709),(1458,25568968752),(1459,3579091739247865643028),(1460,16913375373),(1461,77380661434351023514378446),(1462,235851754487900),(1463,77078356174455572153204908),(1464,77380587633836983369572437),(1465,1720444885033402462),(1466,7859141737249454276765),(1467,69826371133488),(1468,9224480046622755741874),(1469,139654017458350),(1470,66526963810396),(1471,66526963794000),(1472,13209309965288424849455),(1473,14646949005897947717636),(1474,12027664488512367419431),(1475,193520556703823),(1476,881501563282706316697627066372),(1477,14021128846212858413116),(1478,12544240884268098854917),(1479,3088737),(1480,6936791021115223023769),(1481,544986138285875220),(1482,12101519022649973981192),(1483,31133418946813199999639560),(1484,1540298698834763798),(1485,3579091739247999860758),(1486,1603411766250586180),(1487,66526963810377),(1488,1657384043010195473),(1489,59380138213393),(1490,1612345298024783945),(1491,1720444883556876350),(1492,210015244574817),(1493,495449291499372592),(1494,30528956027997586645917716),(1495,37782916823603376103587876),(1496,37782510954696409709248534),(1497,70126147029240945290018964),(1498,30225949719762040749342724),(1499,8376949631491195938415345142317100),(1500,1153058409375654072),(1501,3375225),(1502,572010484829126678),(1503,1121526065091354820),(1504,99516339626118),(1505,1121527164602982497),(1506,1153058409308528824),(1507,1720444882952806479),(1508,1842020078028251140),(1509,6936816844380297962602180143947780),(1510,31133566480230643780583444),(1511,9445872506202488479932),(1512,32644723813297375276466196),(1513,12544240884268099248148),(1514,1603340847884836900),(1515,563003285842878486),(1516,572025880273862718),(1517,68727597416477),(1518,9224493560170953719986),(1519,1135037410910355612),(1520,544986138151632964),(1521,13023838211936606199833),(1522,12987079838376353505309),(1523,25692699239116721896177684),(1524,89471357796387604540751878),(1525,9408884439714182586569),(1526,544987237797478470),(1527,8449455562006065258644),(1528,175930249560117),(1529,8781695141208057897161),(1530,1387155418031472669),(1531,9445872502353392214173),(1532,9335178530960543547549),(1533,8707908163812835532964),(1534,14093884481149256319025),(1535,9335178538108174377117),(1536,188567922065428),(1537,9187325324955051303060),(1538,30528992813381748808515604),(1539,4612140935322240884789),(1540,187473242849353),(1541,130307430326444),(1543,74357498236005667501842567),(1544,4058770140507771895876),(1545,8120664105),(1546,1044962122512498852),(1547,9408852908469007302810),(1548,202317522083857),(1549,138554371571901),(1550,202317522141225),(1551,1711436585126035509),(1552,1914090322020401200),(1553,193529012559952),(1554,5213205741062439599101694346436777),(1555,4685968444013859700798),(1556,21476401212),(1557,193520556802135),(1558,1333157302144147464),(1559,572013783833624617),(1560,1441185969176182813),(1563,68727597342768),(1564,68727597342761),(1565,9445746363622755115089),(1566,881490688558824548731148017732),(1567,8458606640825314068308624958464037),(1568,1441203012210237461),(1569,1837521980522930254),(1570,1787985130246430726),(1571,8560320698775009263765),(1572,139654017433777),(1573,8449455565305607004329),(1574,9408911461862038323398),(1575,31133566511758590756855849),(1577,108209708004949294739423238),(1578,1842018980395655174),(1579,15385147560759206117436),(1580,9445872513898734149806),(1581,16040902799),(1582,13134536697925339783204),(1583,12818784316),(1584,1603411766250586148),(1585,4685909894469320687636),(1586,69218825511269061470101669),(1587,9335097462319832539309),(1588,911230263721344437423969009712),(1589,111234163051921928396480529),(1590,1153061705090981983),(1591,1148554809748234424),(1592,14093884498193632993367),(1593,12544348973408069525524),(1594,1076477972109123718),(1595,4990047236500344315685013342699654),(1596,1153060607592603709),(1597,15906668685),(1598,193520556744781),(1599,9445872513898264363165),(1600,105181121517887267174752284),(1601,1391662868097286164),(1602,1878069770868924493),(1603,9445872501803636400285),(1604,71637267518359673010102420),(1605,633901773084911518938060529812),(1606,11363649242107861958661),(1607,9408979023553500029150),(1608,1535760461839237140),(1609,1153060607526084765),(1610,29319882602901320300142598),(1612,56494238584414953737772551930726752262),(1613,1540278906014343187),(1614,12618036865012607426579),(1615,37782326446705681365180436),(1616,13208364209366475923529),(1617,7261914759720098289922675789340742),(1618,139103322218702),(1619,1324083581899038729),(1620,12617996332616565071891),(1621,255042852133805447216663412740),(1622,465523393665058907057361380230751223595012),(1623,12618036865013211799574),(1624,1603336998251765833),(1625,462804790228361884578406481622531705978884),(1626,15717068780756244143063044),(1627,139652338819167),(1628,9408884439712303276198),(1629,9408979025203304448222),(1630,202315508604967),(1631,911161349673182041492402323532),(1632,881443836964103230413219414052),(1633,1720444884026613847),(1634,1540281106178916377),(1635,30830486416546749686530052),(1636,38386900045993434027507756),(1637,9445872513898734256301),(1638,1022438075987951764),(1639,153937466564616),(1640,193520556818509),(1641,240187571441019956135555612716),(1642,92919001325584),(1643,6247229764068414440926157362839558),(1644,191870819483724),(1645,307037240588872628475169177628),(1646,2140029502325107515398),(1647,1121527163998158972),(1649,1657385142522028080),(1650,3579078225700204462100),(1651,136905774579814),(1652,12101501009351378804804),(1653,954848886466486293),(1654,1697926886695206991),(1655,12618144951404268740681),(1657,423386199433093140),(1658,103915929854108),(1659,8560329705974398263431),(1660,15717068780757343856017412),(1661,1783478785128718412),(1662,222854899623056136557652131844),(1663,1540282755446358041),(1664,1540300897388216345),(1665,30830929165428868883472390),(1666,10330559516384411435016),(1667,37782953658532082909397038),(1668,12101528030949210136644),(1669,9445881521099197178046),(1670,63473212971787544124152450113423786012),(1671,423386199433322521),(1672,224854221955118),(1673,37782252628212985899728942),(1674,1261045830492782597),(1675,1711436585126027349),(1676,423386198426460168),(1677,1112492474403037348),(1678,10920801280799883427865),(1680,201764276387884),(1681,33551491928951996283306028),(1682,1441181021038223381),(1683,1711437685778645052),(1684,572013784035156041),(1685,15237474523479968129046),(1686,563005485268770889),(1687,162179173105668),(1688,886396201584064465941450244100),(1689,193528878342217),(1690,1914089222039158852),(1691,108211478923908318638039113),(1692,12987079838376689066057),(1693,572025879065829446),(1694,15384967400829514850329),(1695,32644723813294625893433412),(1696,5192928283521914412884799887425742),(1697,4021845121114304888878),(1698,14056873898312282554441),(1699,309521886043794948981476966473),(1700,495449291499315248),(1701,12544240880419607224340),(1702,222852783928994738480156295172),(1704,30226244885681618611650564),(1705,7261357683376656186071449692422148),(1706,1333121018059104264),(1707,13134536697925339521029),(1708,13208332683068834127879),(1709,210015244632123),(1710,115465033918152339079438415),(1711,14942047361034562379782),(1712,122414069597323811247767558),(1713,12101424440460393652249),(1714,202317387923497),(1715,1711436585126060123),(1716,1837662170403053662),(1717,27203708975711765798461486),(1718,1720444885033345118),(1719,175926021685293),(1720,1837662168523980890),(1721,145689183371308),(1722,1657385142253649997),(1723,1585320400853270605),(1724,3320765255823988760620),(1726,1697925787183595597),(1727,1657393389731881040),(1728,222109872152620),(1729,115465624213971494951764030),(1730,93089501958331363368271878),(1731,2089311044680134223620899460161575),(1732,175930249486377),(1733,1612356293946564646),(1734,14094924830806597419046),(1735,15052980065543490486348),(1736,1612345298024652847),(1737,15976758422209103831069),(1738,14647097629632178044934),(1739,202317387923473),(1741,807226369888206533188024401961),(1742,202316515500080),(1746,8458675966978782049625494228820016),(1748,66526292156436),(1749,9408979023552627589310),(1752,1012738319093439253095324467204),(1753,208915598770235),(1754,563016479982395452),(1756,123615321566895229081010180),(1758,1387137824704405524),(1759,123323420545420914487631943),(1760,1261055727171215367),(1762,9076843046387410583591),(1763,1711436586065633325),(1764,945862663279975253389777682526),(1765,49187399595453175129190779770353270788),(1766,1711436585125773371),(1768,1387164214124453908),(1769,544983389372325913),(1770,227057674960983),(1771,76472860116360346400178248),(1772,7139660749573321725711879493967878),(1774,28110661603829374198628358),(1775,1333091880732368901),(1776,162730472546309),(1777,123324527485173324740878398),(1778,1148557005347880988),(1779,562167573412603534570866997347470645829638),(1782,1720444882952626235)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753257,get4 s2753257 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753257 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x84c212cd9d0691 0x55432686ed0c56 0x109e127823504aa 0x23c402b8b371695) (w 0x3072267caa70c72 0x133c2ddc3790706 0x5541198427099f 0xa7c3268255049e)) (q (w 0xf3c1e8842908a2 0x188c3b886a90d1a 0x169c3b388b50eda 0x11440ec4427876a) (w 0x17641ae84248c87 0xa7c4b88b371b6a 0x1db4311876710f6 0x33c62a828b0b4e))) (q (q (w 0x109621383cb0176 0x36d42ec835d099d 0x21ec3b8868d12e2 0x169c3b686230ece) (w 0x33c0968aa6899f 0x54412584ce8c8f 0x1dc43468877037a 0x169c3b283cb084a)) (q (w 0x9e421380cf076a 0x124c1a4442580be 0x15c19c44cf98aa 0x92c6094339861e) (w 0x109c21283cd0c86 0x21dc3b8868d00be 0x1d9c45a82790eca 0xe02212c3b50b4e)))) (q (q (q (w 0x55c64281bd03b2 0x1a3402f83b5084a 0x21ac45a87710d52 0x169c3b288770ece) (w 0xcbc6e541d984f2 0x29413cc3e5195e 0xb5a052c2f10c56 0xc11c827d04ee)) (q (w 0x19dc33f86c7014a 0x21dc31c861f0692 0x10a43b8868d0d86 0x22d41e783d106b6) (w 0x124c1da85a70ece 0x6ee33b81ba8007 0xbc41be837906c5 0x6f40dd86c90c72))) (q (q (w 0xd6c00180050002 0x275c1e783d10852 0x1d9c3b7868d116a 0x21dc1da85a70ee2) (w 0xe5dd81d900be 0x2a608d80fb0151 0x87459b811d0265 0x2fa40cf81a302fe)) (q (w 0x18ac01080170036 0xd24314867f0152 0xb4a00dc35b0c72 0x16ec00d40a98452) (w 0x1dc4335868d0ede 0x10a43b686230006 0x22d41e783d100be 0xe1da85a70ece))))) (q (q (q (q (w 0x4553830f0599 0xbc436486768037 0xd401e833b04d2 0x41be837907ca) (w 0x9a401e83e48237 0x2a9c33b830f00ae 0x46e000811b0c72 0xf44214835b0006)) (q (w 0x22d443b89d7079e 0x1d9c3b2876f0d1a 0x17c1da85a70ee2 0x8a4634400383b2) (w 0x17c2418002823b 0x2a409886d08007 0x169c3b686230452 0x124c08d89668153))) (q (q (w 0x19fc13c4131891a 0x46c55380a10cee 0x124c00f81310ec6 0x8a41558133891a) (w 0x21dc3b8868d0377 0x188c3b789d70eca 0x22d405483cd0eda 0x2a61da85a70ece)) (q (w 0x377211cc58509c5 0x2a402f42778172 0x17c241800303b2 0x16642aa8c8e8007) (w 0x9e6009833c8153 0x9e213ec53702ed 0x7c42a8427986ae 0xb360e88ace8557)))) (q (q (q (w 0xf9401e803504d1 0x195430f867506fa 0x1400080d10ca2 0x111c5c9426990ee) (w 0x64c241805e865f 0x17641ae813286c7 0xed422a82a5079a 0x1dc434681d900be)) (q (w 0x21dc3b3887b116a 0x169c3b789d70eca 0x6ec02f41338326 0x21dc3b8868d03b2) (w 0x188c3b789d70eca 0x1d9c45a83cd0eda 0x6ee1da81930b4e 0x1d7c0ce84ef0d1d))) (q (q (w 0xa8c2e78b3702ce 0x18e43398c13052a 0x28c1f2837d0d22 0x7641da8cb519f2) (w 0x21dc3b8868d165a 0x17c21085a70eca 0x9a46f084510326 0xed40dd842108a2)) (q (w 0x1a3459681d900be 0x64c2d387650ee2 0xd1c1f241338266 0x19fc07d86ab014a) (w 0x4c450e83490cee 0x21dc08d84930ec6 0x1a343b281d91826 0xf443b789d70ee2)))))) (q (q (q (q (q (w 0x2924197805f0852 0xed409983cf08a2 0x64c2d38767116a 0x4cc34d83d0814b) (w 0x1dc43468767116a 0xc05283b50b4e 0xd41f240038326 0x297c2ec40a58342)) (q (w 0x672098c91f0237 0x23c4099cd8715be 0x33e41f2837d1a06 0x16d42688531037a) (w 0x17c6da85d70bb2 0x1a340c98b2d03b2 0x21dc642887b0ee2 0xbb44f48765124e))) (q (q (w 0x16843b388b5079a 0x32d20b3c003076a 0x132c0de875f0146 0x21dc2158d6709a2) (w 0x355c2618be88377 0x3440008013003a 0x8dc099869684d3 0x13542e685310ebe)) (q (w 0x682099c4c3124e 0x190459b821900d2 0x361c50e863911e2 0xf941be82379a06) (w 0x292197c0050142 0x181c59b837d02fa 0x32d432886570c3e 0xa8c0dd832f01a2)))) (q (q (q (w 0xf344b8816705da 0x2cb41da8b9313d2 0x1a3436181d900be 0x321443d88b50ee2) (w 0x1d9443b80030ece 0x8da052c1930b4e 0x4cc0a984d11b66 0x18e407d83e51a06)) (q (w 0x124c002842110ee 0x1b0c02f8b2d076a 0x21ec43587710d1a 0x169c3b28767190a) (w 0xb9417680a50326 0x36cc59b40d18006 0x6f41f284d11b36 0x1abc4f380fd1ab2))) (q (q (w 0x3442498a1d0c72 0x1a341da82ed05ca 0x1d9c642887b0ee2 0x1d9449388770006) (w 0x17c05284210b4e 0x2c7c26940d18326 0x252099c4c30266 0x2440ce82d503e6)) (q (w 0x13645f485d100c6 0x192c50e867d0c72 0x10841be8d030692 0x2cdc163892080c7) (w 0x2c7c50d829511e2 0x18e4099806302a6 0x28405183e506fa 0x19bc34686c3000a))))) (q (q (q (q (w 0x9a2031c42110ee 0x1a42048c6530cfa 0xf4403180910926 0x2cb40ec83b501a2) (w 0x21ac45a87710d1a 0xc3b38c8510f6 0x17c05285a70eca 0x7cc34940638326)) (q (w 0x8544f38921033a 0x32c2688531037a 0x27a41e685d90172 0x11541528299078e) (w 0xc59683b500c6 0x21ec45a87710d1a 0x169c3b288770ece 0x24613b83d080c7))) (q (q (w 0x3f41f282291b35 0x18c40440959ab2 0x2e404a89e680c7 0x21dc3b8868d1bca) (w 0xf3c1b18765124e 0x287435782ed13d2 0x22d41e682eb0926 0xc1da85a70ece)) (q (w 0x202c0c9805f091a 0x64c0ec87e900c6 0x28e2a18c1c812b 0x64c02f84950129) (w 0x29620989e4812b 0x166440284c309a6 0x178c15785230e56 0x202c30785bf11b6)))) (q (q (q (w 0x200421c84c908ee 0x1d9c435800300c6 0xd8c04a87a70b4e 0x1fa40c98b2d00be) (w 0x2482031c19303b2 0xc02f82291b4a 0x169c3b686230ece 0x4c2001c0630326)) (q (w 0x31c491405f90f6 0x168402f876680c7 0xa3c274405f8a4a 0x2560b782671516) (w 0x3462c1823b0e55 0x4c63f480c70f4d 0x4ce4b8882d0d2d 0xb5a0b3c0d518a5))) (q (q (w 0x4ce09986d103de 0x6ee3f48c1f1011 0x42c315803907c9 0x7661da80b51792) (w 0x25640480951005 0x8560b7851d1765 0xd2211bc5730499 0x198c5bf81d906aa)) (q (w 0x7c3b288770ee2 0x16843b388b5079a 0x1e9a134cb93076a 0x7c249834903b2) (w 0x198c3b388b5079a 0x16843b288770ee2 0xa662468b93076a 0xcbe11285290ad9))))))) (q (q (q (q (q (q (w 0xc3ea805f0129 0xb7c43d8b93015e 0x16843b388b5079a 0x1e43cc405f876a) (w 0x4ce1458132812b 0xa6202fc05f1011 0x17c121800311fa 0x9942c684e680bf)) (q (w 0x1f540b7851d051e 0xd7440187fb0bb2 0xc02f82eb05c2 0xb7c43d8b93015e) (w 0x16843b388b5079a 0x144460a405f876a 0x17e02f88088533 0x13ac27985111009))) (q (q (w 0x191c401837d0706 0x15bc126814f09a2 0x148c2eb8db50ae6 0x1f543f481bb053e) (w 0x21ec3b886a90006 0xf3c3b2892710ee 0x1d9c45a83cd05be 0xd1e1da805f0b42)) (q (w 0x21ec1a3835d0375 0x16843b388b5079a 0xb5202fc3b500be 0x6ee1268cd70396) (w 0xd1e148829b0d2d 0xd2202fc05f1011 0x31c3f8436383b2 0x8dc2eb437d8f5e)))) (q (q (q (w 0xf1e0578b928703 0x15542a9846718b1 0x16fc2cc8c8f1566 0x11e413444258c1e) (w 0x379402f426988fe 0x1d9c45a83cf0182 0x1e9c13483b50b4e 0xc3ea42699016)) (q (w 0x10a618783e4884f 0x120c052c0a51001 0x135a215c2690992 0x10ac5f044678986) (w 0x344131442b876a 0x183c1e3848d82de 0x1f5440088fd1006 0x10ac12180031016))) (q (q (w 0x9a402f84770906 0x1fcc06387b080bf 0x22d409883ce84d3 0xed402f85a70ece) (w 0x224045853c8857 0x1fea265c13b0bd2 0x1fa44008413025a 0xf3c1e6876510ee)) (q (w 0x17c2d38767116a 0x17e241842b076a 0x4b63ee84130fad 0x762215c991114d) (w 0x21dc1b141d9818a 0x1dc43b280c50cc6 0x17c21085a71b52 0x11443d383638926))))) (q (q (q (q (w 0xd8a274c80900be 0x13a43d38de508a6 0x20021b1c48300be 0x26fc59544e98906) (w 0x13be5f782671006 0x26c2c2820b0c15 0x2804116855514a2 0x13bc15682b3143e)) (q (w 0xeac1968797021e 0x37420987fb0732 0x43e2cc83070292 0x13be5f789e509dd) (w 0x15442888d7f1005 0x287c50081eb1972 0x43c27782ad0566 0x201418380dd0826))) (q (q (w 0xed407783e5195e 0xc3ea84130ff6 0x1d9443b876710d6 0x43e2d0876d0c46) (w 0x3c28487231005 0x1d403c806f0f2e 0x1db4311810f0232 0x52420987fb0b42)) (q (w 0x1f5447e87bf01ba 0x5bc14c410f8006 0x1d8c3a6810e8533 0x11dc249845508a2) (w 0x43e02f836309d2 0x28e4277c4130ff5 0x12341318803029e 0x7fc1c5453d8c1e)))) (q (q (q (w 0x61c1b381ad06a2 0x9dc48441ff982e 0x2940a780fd0986 0x1234131853d1006) (w 0xc3ea8493076a 0x166440280d11bca 0x10e446d82af0e56 0x296307847700be)) (q (w 0x49c25f806f03fd 0x38412e8111001e 0x1cac2c080a501ae 0x4a42f182af12e6) (w 0x16fc6f2860f11b6 0xc3ea88fd1012 0x120c02f843908ee 0x29608784e906c6))) (q (q (w 0x1fa2068c60f0855 0x3dc08340a5814a 0x6e268801a821f 0x8cc0e582c711e1) (w 0x2fd412a86d10e1a 0x3342d087710d52 0x374c0524111853a 0x124c08841278f4e)) (q (w 0x7fe0a487be8223 0x3f41f2830f09dd 0x18aa1b1c3b5099e 0x8d401085d50036) (w 0xf4412782550ae6 0xa7c249834906c6 0x1aa421083b508a2 0x1d9c43d88b50ee2)))))) (q (q (q (q (q (w 0x49c2d3876510ee 0x6e02f80a509d2 0x8943a282210ac9 0x18a416987130706) (w 0x10841ad82e508b2 0x2a440242d38ff6 0xb4c19a830d01a2 0x12fc20983990ff6)) (q (w 0x11dc00d88090c1e 0x1dbc4eb84a50872 0x7fc2d3876d0c46 0x1efc02f84e9024e) (w 0x29421081108037 0x6e02f801b08a6 0x202a02fc3dd196d 0x5bc265401b8036))) (q (q (w 0xadc13082670b12 0x2f2468a83d0814b 0x1e9c6df83b503b2 0x22d443b88bf07c2) (w 0x1d9c3b2876f0cc6 0x2df42d08a7b0ee2 0x91a088c01b076a 0x91c1848c9905ca)) (q (w 0x45a093c447076a 0x167c1ee807d028e 0x3bc1e487e9094a 0x22fc00187d50f7e) (w 0x112453d85a10ede 0x1f600d811116fa 0x48c0a2854709e9 0x954119829b11e2)))) (q (q (q (w 0xf4401082510d6e 0x279c681866718aa 0x3ec35883771576 0x1dc4354866f1462) (w 0x22fc4938767116a 0x21dc1f0803f0ede 0x29ec1da85a10eca 0x2df422484450876)) (q (w 0x1aa43b388b5024e 0xf8453d803f0ee2 0xed42d0876510ee 0x1f600d8b7d00fa) (w 0x2432088ca470f4d 0x3dc3d341178aaa 0xd0a093c01b14f6 0x32c099414586ce))) (q (q (w 0xed41e782a50142 0x1b0c3b3887b116a 0xf3c11385a10ee2 0xfc3b388b50202) (w 0x16843b2887707c2 0x3352099ca7b076a 0xcf40a481190756 0x1f5420987fb0f7e)) (q (w 0x2bc1e58cf90026 0x23f422a803f0202 0x14020a4c0ef0006 0x287c2cc85550a22) (w 0x5bc5f788051516 0x1fec4f287bf061a 0xc3ea83070826 0x76406e87be83b3))))) (q (q (q (q (w 0xed447e814907a2 0x22d440084550006 0xf843b789d70ece 0xed42d0876510ee) (w 0x4ce3f4813314f6 0x2014545851109cd 0x1fec4f2830d02de 0xf341f0814985be)) (q (w 0x1d9c3b288b510ee 0x23f420983b50b42 0x200421383c70006 0x1fa400d807d024e) (w 0xc240a4809083b3 0x3f445a887707c2 0x1fec2d087670eca 0xed420988091bca))) (q (q (w 0x7644008a7b084e 0x23f400d807d0266 0x2fb20a4c003024e 0x6b4100804f060e) (w 0x25cc007806f030e 0x38440488db04ba 0x29ec077814901ae 0xc1da88fd084e)) (q (w 0x4cc0ec88010872 0x13e00d807d024e 0xed4184808f0121 0x13c3f440918886) (w 0x35e010812a809f 0x23c2ea84d10255 0xf442b982350042 0x36d41da824f04aa)))) (q (q (q (w 0x52603e88008267 0x6b666b82910d2d 0xf320ecc5411831 0xed4184808f0d22) (w 0xb5c11186c48403 0x72c16e42238da2 0x279c10084ee844f 0x36d409980bb019e)) (q (w 0x22d43b886a9053e 0xfc2d3876710f6 0x8641a382228267 0x141c0c489908403) (w 0x11ac28884c711b6 0x82c04d42238b32 0x28042aa822d150a 0x322c15889910572))) (q (q (w 0x1e5c03c833d0732 0x2794100810100ce 0x11ac18688050446 0x20243df87fb0c1e) (w 0x275c3b886c30006 0x2bc18385a70ede 0x18fc4f3828b019a 0x104c05d80cf070a)) (q (w 0x4cc00187d503fe 0x21dc1f0803f019a 0x29ec1da85a70eca 0x13c0a481270036) (w 0x15b43a482aa83ff 0xb9c19683850aca 0x148c097812d061a 0xfc3b686231116)))))))) (q (q (q (q (q (q (q (w 0x7fc1e883cf0872 0x1f943078767116a 0x21dc1f081330006 0x29ec1da85a70eca) (w 0x1f402781270036 0x6c53d80fb0292 0x2794111880480fb 0xcac18688090f7e)) (q (w 0xed41e8830709de 0x8d404784ee825b 0x1f40968bf50886 0xf8409987710d52) (w 0x6c53d876510ee 0xf441e78149024e 0x1d9c45a83b503fe 0x1f4200dc04f0b4e))) (q (q (w 0xbb44b3404f8892 0x6e00d880a80fb 0x33445e483770691 0x120406284b1159a) (w 0x2342c488e0824f 0x4ec13080a502d2 0x662046c85d04ce 0x32c05c82770c56)) (q (w 0x2e61738cfc814b 0x18aa096c4950035 0x17d2099c0b5018a 0x14440d941498a96) (w 0x223c55041998316 0x7fe00d85a10eca 0x3432105c3570679 0x2941e68cf904f2)))) (q (q (q (w 0xe4c16585b70172 0x275c4478767116a 0x7fc1f0803f0ede 0xed46778a7b0142) (w 0x6c2d0876510ee 0x1062052c12d0202 0xf741e480a5094a 0x3432052c32b0b3e)) (q (w 0x2a8416580fb0122 0xd6c19684b1007e 0x22d40528b9307a2 0x1dbc45f888f0ece) (w 0x1d9443b83b507c2 0x6c0968a7b0b42 0x24427788008123 0xddc5d48d02814b))) (q (q (w 0x2df4222843b0962 0x223c3b788bf014a 0x21dc1da83e1007e 0x4b453d85a10eca) (w 0x1e9a048c0910036 0x246048801b1142 0x2492052c16f1829 0xb52111c24306fa)) (q (w 0x152c2b342478d66 0x378c033820a84bb 0x104c3fd82cb0402 0xa2c4f3862b0c7e) (w 0x2ec067803f070a 0x223c4eb83d107c2 0x1dbc36188b510ee 0x29ec3b887670eca))))) (q (q (q (q (w 0x6c00183b50b42 0x82e080812d0122 0x21dc45f827f07a1 0x1d9c3b2876f116a) (w 0x82c40085a114f6 0x82e0968091076a 0xc6c14d854f0359 0xd5c586833d0376)) (q (w 0x15bc2fc8de300ce 0xe4c16582010ae6 0x18fc369870f14fa 0x1ef414589e70c56) (w 0x334067803f070a 0xf441f080c70176 0x21ac43b888f13ae 0x1dbc36186a9116a))) (q (q (w 0x29ec3b887670eca 0x6c00183b50b42 0x12940ff812d0122 0xfc3158dbe8007) (w 0xf441f080bb019e 0x1dbc45a8877117e 0x168453d87670eca 0x6b60968091076a)) (q (w 0x82c0d680030445 0x3432001c091076a 0x1c9c0d6c35b0596 0x21dc1f0888f0036) (w 0x4b41da85a10eca 0x12940d641bb8122 0x223c048801b0e4e 0x16843b2887707c2)))) (q (q (q (w 0xc0ff812d076a 0x22fc51881ba835b 0x21dc1f0832d0ede 0x4b41da85a10eca) (w 0x17e20ddc00303fe 0xea100cd8114ca 0x18a431c82010536 0xee6ec831306b6)) (q (w 0xea100c1bb09dd 0x112421d835b1616 0x223c45f83e1007e 0x29ec3b2876f10ee) (w 0x6ec10088010b42 0x4b4048801b076a 0x1072001c00303fe 0xf741e48003035a))) (q (q (w 0x4f421640038b3e 0x379c05c8de30ae6 0x2ec1e682e119de 0xf8401f8c55111e) (w 0xee1da83cf10ee 0x1fec2098b7d1001 0x1d9c3b288b50076 0x4b400d85a114f6)) (q (w 0x24400180630f4e 0x7440b24003876a 0xcd200dc251049e 0x31dc283403b86ae) (w 0x298428140638a2a 0x31ba048c5150a0e 0x2da4017412d8a36 0x18942b5402f89d6)))))) (q (q (q (q (q (w 0x218409383e0827b 0x49e1da8709117e 0x18a20d6c0f71535 0x11244ee41bb86b6) (w 0x5320ffc3b517ca 0xf420a6c2e500c2 0x183445342018172 0x1cfc3c88d8c8417)) (q (w 0x27b2111c7070e12 0x13dc13bc56f0982 0x9fe37b879e84f3 0x18c2155c5151771) (w 0x351454e42b982d6 0x18a2169c2a508aa 0x30244f4436385d6 0xf1e2a18a6e8717))) (q (q (w 0x71a209c2b70eb1 0x18c40e344198a6e 0x109e0018806883b 0x25cc6258a870839) (w 0x10760d981b703fa 0x34d2215c6f913d1 0x27a421586fb0ade 0x1054213442b8a4a)) (q (w 0x2004223842a8887 0xed440487fb13ca 0xe3a229c4430992 0x10aa22cc5150aaa) (w 0x10ae1728447076a 0x1d603a806f001d 0x287c0e3823b1721 0xe2e224838a891b)))) (q (q (q (w 0x111c16f8523138d 0xa3c40084e709ca 0x5bc5f784151516 0x3741da88030a36) (w 0x2f7a265c453084e 0x2a2c13184e50476 0x133e0b7851b17de 0x20140bd830d04f1)) (q (w 0x1bc49381990366 0x384526800f0dea 0x142422a84cf015e 0x200c3df851b02de) (w 0x139213cc3b50ff6 0x132c13c44d1940e 0x99a13cc453084e 0x18b2265c0dd143e))) (q (q (w 0x1bd449384f70982 0x105441e8449079e 0x3c0cc884b061a 0x1f3c26780af01c2) (w 0x6cc0bd81fd0996 0x5bc2848075036e 0x9e440c88450a36 0x66621383b508a6)) (q (w 0x66213cc9e719f5 0x20020ccc427082e 0x114e3fd88051a52 0x1fec3df838b1001) (w 0x105420983b50997 0xc3413f83d0899f 0x13be186879e84ff 0x30aa29ec18b001d))))) (q (q (q (q (w 0x1b0c3ae45818e36 0x133e26788028b77 0xc3426b83ed0159 0x1bc0da43ed8986) (w 0x163428180630406 0xadc2468b910312 0xfb440285150996 0x1fec4f288010752)) (q (w 0x1be20a83b507ba 0xfb6539890714b9 0xcba246c02d16dd 0x1cb44358bb70ea6) (w 0x173645b8d38865f 0x53c03745cf93d2 0x109c0cc84cf02d2 0x249c0a18a988ba3))) (q (q (w 0x28e426b80cb0e5a 0x20143df84c3179a 0x53c0c982e5076a 0x7ac15b84270b2a) (w 0x1fec0cc88df12e6 0x109c0cc84cf0ba2 0x1f040ff88108ba3 0x7fc41c46319036)) (q (w 0xed45e68ce70f96 0x1bc2c986310b2a 0x174405780dd082a 0x6642678169029e) (w 0x22a44c1406f884e 0x1bc40144cf9a72 0x10760b7841c80df 0x1bc28d850900ea)))) (q (q (q (w 0x109c20b8199084e 0x202469d880480df 0x1d63fd8805061a 0x6661da82e504fd) (w 0x6ba03ac0751005 0x24213fc189045a 0x2a1c42e80d90a7a 0x1efc13f8a1f04ce)) (q (w 0x1e9c0a682d30f2e 0x14542f688090ff6 0x109c03a806f076a 0x40c1e840759006) (w 0x1cd443b8913195e 0xc342698a630e5a 0x14544df88050986 0x279440587a718de))) (q (q (w 0x2461da88090ff6 0x1bc21380751006 0x1bc1ee83c90836 0x1bec3998b8a80eb) (w 0xb941e889130f06 0x664425427f876a 0x164c3fd827f10a2 0x2bc68d828f0b2a)) (q (w 0x109c03a858304c6 0x3e421440759006 0x244c1a483d10266 0x1cb439a887703c2) (w 0x219426c84510882 0x20243d38091137e 0x1bc21382e5076a 0x1d63fd8075029e))))))) (q (q (q (q (q (q (w 0x200a048c1050e15 0xf241ee841b00ea 0xadc1f6407580de 0x328a082c0af0222) (w 0x1bd437d89270bba 0xc340828bd107a2 0x184c15588050986 0xf2420d82e5076a)) (q (w 0x34a43dc410587ba 0x1bc08284268333 0x1d640187fb00ea 0x2943168a0909c9) (w 0x4160b7851b098e 0x139413fc1e5129d 0x146c545826709ce 0xac50342d382de))) (q (q (w 0x2e21f6c4e709ca 0x1c2401883d1193a 0x1cec3a0800f116a 0x12442458a8f01b2) (w 0x150c39e87bf1942 0x202440585b114b6 0x1e9c40280af076a 0x1304543828f0ff6)) (q (w 0x4b416983ed0b1a 0xf24082816f0a36 0x160c1f68262820b 0x184c08242d38afe) (w 0x5bc16989170836 0xf741e480750a36 0x104403ac06f084e 0xc144344105884e)))) (q (q (q (w 0x80c6248b7b0696 0x62c0bc83230a0a 0x183448b417980e2 0x1bc3d343058b26) (w 0x99c11d88dc8853 0x14f650f850984c2 0x36c45aa8c7d1b1d 0x2014381871b10aa)) (q (w 0x6d40a7818915ee 0x31429e822d036e 0xed40578111016a 0x33ec1518b828aff) (w 0x2d5463e85d905da 0x1c6c3c18bd109aa 0x22d4489856f0e66 0x15fc1e78a170df6))) (q (q (w 0x26fc5d1879700f6 0xed44048803088e 0x10a4400851f0326 0x109c0378075020a) (w 0x160e22389da8aff 0xa2c40280c91b19 0x3c0f5803102f2 0xadc42e88f30a7a)) (q (w 0x147c0c983c90222 0x1e443a080af0bda 0x3144008481024e 0x147c0bc40c9816a) (w 0x1a041838c5282f3 0xb7c1cc8c430686 0x1c641e884b115f6 0x1c1c43b88b50e7e))))) (q (q (q (q (w 0x36045db45d18e06 0xf4448486f502be 0x26bc656863905da 0x339424084450ba2) (w 0x20145b384c3076a 0x3c018807102f2 0x1efc15b885d11e6 0xed41e4880303fe)) (q (w 0x12042f6851f0326 0xc1440580c91002 0x414214857f0a3e 0x326213807500de) (w 0x2a2c082c3410c59 0x2920afc16f042a 0x29628f84c7020a 0x13d20bcc52b1a0d))) (q (q (w 0xa3c0bd85d90aba 0x1e5c03d88e50366 0x2942598805075a 0x244c493871b0f06) (w 0x9dc1e786f5116a 0x2bc1da8809088e 0x5bc208815f1002 0x32421380750a3e)) (q (w 0x57e379800e814b 0x36600780d90f7d 0xf4c04180811769 0x3e433588b5026a) (w 0x2f945cd87250e36 0xed440587970902 0x8f412f828f0892 0x36409480eb013e)))) (q (q (q (w 0x20040af80af0792 0x1dc03d84110f4e 0x29420e830500e2 0x147c06484c902de) (w 0x1bc21380750656 0x1d653883cc80df 0x1d4489856f0229 0xb6a03bc525079a)) (q (w 0x1bc3f440818b76 0x20e2b78cc080df 0x2960f086db19d1 0x201a064cc3d0799) (w 0x1fa4001806f04d6 0x3ae695865880df 0x30fa03ac2e500e9 0x32bc51c8703116a))) (q (q (w 0x45626182e5076a 0x15ec1e8824909ad 0x91a0afc8b510d6 0x37440b086e90592) (w 0x1e2c37f86a904aa 0x8561e889310d76 0x1bd2123c21b04b9 0x9161e88909048a)) (q (w 0x93a124cbc90691 0x21dc3b1825d9112 0x1964112869711fe 0x26a416182c70cb6) (w 0x114407b8b3f020e 0x22bc3aa42778f0e 0x10a60108930883b 0xed420a81ad0f4d)))))) (q (q (q (q (q (w 0x202421386111016 0x217a2bfc6190af7 0xb9403b45d1853e 0x18b636e80ac80ef) (w 0x33ca0ffc0cd03fd 0x21e419a46318906 0x15ee2bd88008c83 0x202a321c1fd0321)) (q (w 0x23c62b45d18ba2 0x26b438d80fb0b66 0x120c5aa86451296 0xa7c1da87fb0c8f) (w 0x1e9c0378417088e 0x15fc037857b10b2 0x2da409d457b9012 0x114422088f08aff))) (q (q (w 0xea445d88528c93 0x46420b80948c97 0x4662a48cc6812b 0xc34429856f070d) (w 0x150c24086538e7a 0x195e1d684b28cab 0x1972333c9e70d89 0x2222030c0610456)) (q (w 0x21dc478824f0926 0xb0c163822511fe 0x2cfc4d4865b0cb2 0x32ba32ec0f7020e) (w 0x110c3d346759802 0xa7c06382768887 0x2024221806f04ef 0x10ae21587fa8887)))) (q (q (q (w 0x105c3d346819002 0x1a0621386810d1f 0x164c34dc51b0b59 0x1e9c2e8880304de) (w 0x1bc213857b1002 0x2164400457b8d02 0x2024221806f0af6 0x18e2ca80628887)) (q (w 0x185a2bdc3171955 0xc3c64c45d18bda 0xb52340cce9015a 0xd8c1e746b18c6e) (w 0x23fc45a8bf507a2 0x1f6175807c86c7 0xa6c34c8ce51ae1 0x91410a46b7876a))) (q (q (w 0x8d403e85770ae6 0x1a4c2938246842b 0x323431589e70692 0x1bfc14d82910d52) (w 0x1f603e83d117ce 0x6ee1e881bb079d 0x9e2122c28b1b01 0x1d4c03e427998fa)) (q (w 0x2a4203ec21506c6 0x8ac5d042158a96 0x15141c3885486c7 0x111421d8c430af6) (w 0x11ac0684387876a 0x1bce1658ba681a3 0x95237bc49519e5 0x23fc45a893101ae))))) (q (q (q (q (w 0x1be616e86bb01af 0x14d417a82390bc5 0x1c3e30988008473 0x17a389c443084e) (w 0x110c21387130c1a 0x2ef45fe895c8e2b 0x1c2c36187130596 0x1c5443087090f22)) (q (w 0x152c10d8b768e2f 0xa6c148828b0d2e 0x1c4c391c85f01fa 0x1c5c03780cf0176) (w 0xbb43a382468e4f 0x2aec1cf862b0d32 0x1c643a883d10962 0xa442228bb70dea))) (q (q (w 0x3ec6728adb0536 0xed442f82cb01fa 0x1c4c22185cb00de 0x4f44f142478e2a) (w 0x91a389c3ad0456 0x183440587170e4e 0x802123c4270886 0x1c6c38c88b503c2)) (q (w 0xed467283a90962 0xf341d186288403 0x1c5637a86db066a 0x2012329c5430ca5) (w 0x4c438bc26f0556 0x109c12183b50ca6 0x227c24a806f048e 0x1c9e03780c70006)))) (q (q (q (w 0x195421382470e2d 0x2ea232ac3b50e4e 0x3bc43087090f22 0x1c4c3cc8147012a) (w 0x19543e088150a86 0x109c13784170556 0x1bc06680af048e 0x31c3d38727092a)) (q (w 0xed433a409580de 0x195634787fa8557 0x1bdc33ac7170f4d 0x109c1da84950ca6) (w 0x1bda389c095048e 0x109c3898655012a 0x1c4e32a8426812b 0x16bc45a886b0191))) (q (q (w 0xed465781150e06 0x32208ac4c305ca 0x22d4435815f0b5e 0x225c2a381428193) (w 0x454064873b1532 0xc341da82e50986 0x157444b4115819e 0x32436e873b015a)) (q (w 0x32617284c317a2 0x20040a1c4150f4d 0x2a46528c5882bf 0x20142df8ab30aa6) (w 0x172c405880119be 0xaaa38bc47719ce 0x57c38b80c701ee 0x110c2138247012a))))))))) (q (q (q (q (q (q (q (q (w 0x1bc0af8d0f00de 0x40420d415f884e 0xf741e486750557 0x32233ac4a50656) (w 0x9bc34d8803022a 0xed440587a70b26 0xaac33a830d0326 0xf24195815f094a)) (q (w 0x110c213806f07ba 0x350204ac095048e 0x326378834b069a 0x1fea08ac0950e25) (w 0x91e400815f8822 0x91a155c9910bcd 0x45406384438c62 0x1be213806f012a))) (q (q (w 0x1094054845d18b1 0x12c204ac5bf1566 0x18ca054c5650c4a 0xb944824115829e) (w 0x240c1e7442582ae 0x17ac29186d48c4b 0x19d621c83cb0c67 0x46234dc4170ff5)) (q (w 0x17341e74119807e 0x146440145cd876a 0x15dc27947138ff6 0x180c1ca8ab28e2f) (w 0xed42e743958b7e 0x300c26f88ea8b9f 0x10bc30044df84ce 0x137c06e8475069e)))) (q (q (q (w 0x16fc136802d0bce 0x31d40c746038a1a 0x1cee3118ce28e4f 0x10943a2c5771211) (w 0xc1c0bd8a4e884b 0x262c1f0819f0e93 0x67e34f86a510ee 0x2fa40d1867d042d)) (q (w 0x55c17284248d4b 0x2460488cae884b 0x1bec35487330d99 0x31c318474d8dfe) (w 0x1e6629a85e28eb3 0x27c23f2c6a904a9 0x1d7c2948a930466 0x130c37a874d124e))) (q (q (w 0x95463c86cc8fe7 0x14c1cf8b06908b 0x2e6c2588c7d159a 0x198c06283b50216) (w 0x218443b87190e16 0x155c0e348658902 0x1e8c20b87d690d3 0x33c6418c8c914f)) (q (w 0x22be0978d029153 0x33c17687451151 0x152c2a480828e8b 0x20e58585f90bee) (w 0x9f6271827d09cd 0x3632454c5550a05 0x1b3245bc927111e 0x22d443583cf15a6))))) (q (q (q (q (w 0x340c748bb91fe 0xbb4315838691bb 0xed426181571212 0x71c50088a885db) (w 0xbd44c343878b32 0x237e23085e69153 0x942470c03f198d 0x11e425548e58c6a)) (q (w 0x227644e82708957 0x1ec2475c0c716cd 0x1d341e749038dee 0x227644e85ac920b) (w 0x139246cc8d90c69 0x354a0edc28903b6 0x241e2bb82350466 0x326248fc46b11b5))) (q (q (w 0x275c4898ce90672 0x211a491c2e5076a 0x154c1a849258e9a 0x253e2ca89251976) (w 0x14e4289831f1b89 0x211c40d83510b0a 0x253c2918b510bca 0xc7e37f868d0b2a)) (q (w 0x1ebc01b80f300f9 0x105c29c81570346 0x122c40888370452 0x11dc18f84810922) (w 0x172c1da83e107ca 0x1bd443b86ff0d1a 0x105c47587b880fb 0x1ec24a7c81b107e)))) (q (q (q (w 0x20dc20b896791d6 0x2d4429189051026 0xf3c18f8477129e 0xed4482431f876a) (w 0xed42408b66920b 0x14e42898dc4929f 0x17942c2894f1022 0x1a342ca89050a46)) (q (w 0xc1c1da83cf0dfe 0x105c2408966930f 0x261c4b3c813106e 0xed41e7807d063e) (w 0x206c20b87b880fb 0xf844708860863f 0x11dc4e686b910ee 0xe542a982c11976))) (q (q (w 0x165427683b5063e 0x105c13448e186ea 0x29641f149879026 0x331c020803f1356) (w 0x95e240822904ae 0xdf6408841706f9 0xdd4470898704ae 0x31c06780bb06a2)) (q (w 0x2b9a4cac4ed076a 0xf3c03e86ff051e 0x213203ec3b5132a 0x31845a844cd899a) (w 0x18941488577099a 0x1ccc346815704aa 0x1bfc354864d0df6 0x189411a8745079e)))))) (q (q (q (q (q (w 0xed440184cd82ae 0x8d43f94995929e 0x1d1431285430ae6 0x20dc41c8157099a) (w 0x18961da83cf132a 0x13dc0f583170dd9 0x8cc42089f11322 0x5540ab8577046a)) (q (w 0x18941478255049e 0x1bd435489270c9a 0x18961da83cf0dfe 0x1cdc0c08b111555) (w 0x148c5ea8a351746 0x130c114880b16a2 0x31c05d80cf100a 0x2dda3a2c80102ae))) (q (q (w 0x265611487f38a86 0x1d144d7c801100a 0x11dc5b647459006 0xb0416a872b0d82) (w 0xac41478351072a 0x200440582290b26 0x11cc03e86250e8a 0x1f44d7843908c2)) (q (w 0x189621c846108e6 0x17ac01685231249 0x9540ab88028e8b 0x170403e4925851e) (w 0x1aa449285e70e8a 0x1f61da83cf0dfe 0x9523a2c3b512cd 0x1d140ab890518f2)))) (q (q (q (w 0xf3c37f86a900fa 0x1d4c55a407d876a 0x144c45d807f12cf 0x16fc40d883f0452) (w 0x17ac2f385230b0a 0x27361478940938f 0x27761da89c7938e 0x20dc20b86310f61)) (q (w 0x260a4eec9dd1026 0x1c0c3a981bd115e 0x111421d88bb0d0a 0x148c0ab84ed076a) (w 0x2044289889c93db 0x27342ca85eb13da 0x22d4570812a913b 0x4ae3c9878b0cc6))) (q (q (w 0x20dc20b87590f61 0x1f44ee889d1026 0xa3c3f2407d8c4a 0x55c1e784cd0dfe) (w 0x1d7c11a82ec899b 0x2f5451a872d0302 0x20fc42682290986 0x179c29185af0b7e)) (q (w 0x27340ab83b50bd6 0x322176c3b5099a 0xf7417688470b7e 0x260c52588ae8193) (w 0x1c0c3a9878b037a 0x111421d88bb0d0a 0x13360ab83b50902 0x150c45d87530acd))))) (q (q (q (q (w 0x241426688390452 0x17ac2f385230b5e 0x2692266c9cd076a 0x17ac2f385230b5e) (w 0x20dc4ca88408eb3 0x189403e80c9099a 0x3262518cba80fb 0xd3406485551321)) (q (w 0xc7c2df85e70de2 0xc7e2ca83dd11c2 0x315434688770379 0x310c39b872d0ebf) (w 0x1d642a482570cea 0x2ec06783b50902 0x15aa39bc22902ae 0x95c1cf8549095e))) (q (q (w 0x217a12bc4810452 0xc7c1be8737051e 0x33c06384ed130e 0x21ac4b3431f8176) (w 0xd2c1a68bd50192 0x164c2f186f10a46 0xf74402880b0b7e 0x1f418f822902ae)) (q (w 0xc7c4d788030c4a 0x1d3203ec62500fa 0xa743e88b510a46 0x1aa40ab8255051e) (w 0x8a44ad40c98dfe 0x1bfc36180c90f92 0xf3c21c89c68193 0x1f2218fc3b50192)))) (q (q (q (w 0xc7c1bec837136a 0x36f218fc3b50192 0x253c37f87c70d52 0x2272257c3b5079e) (w 0x18960ab84af0872 0x20dc3e484490e89 0xc7e03e831f0c4a 0xf3c1be843905d9)) (q (w 0x1332064c3b50192 0x3240ab84af0872 0x20dc0ff87c885db 0x1f418f80c905da) (w 0x32406687be8193 0x33cc3d8407d80fa 0x57c03e40c988ee 0x7fe2ac890c80fb))) (q (q (w 0x1f52176ca6d17a9 0x2edc35c407d80fa 0x217c4ae82cb0536 0xc7e222843b0902) (w 0x200411483b5129e 0xdf603e861313f6 0x12be34287030379 0x1e3434687050379)) (q (w 0xed418f44cd8f26 0x1fcc12b45598452 0x2ec06783b50ab2 0x27ec401870f0452) (w 0x1f63ea807d06fa 0x71c1ba81eb11e1 0x17042e1853706a2 0xa6c14885e70bd6))))))) (q (q (q (q (q (q (w 0x3cc26486f9051e 0x221412bc3b501f2 0x26a211cc5190472 0x178c147853504ae) (w 0x8e440d85bf0bce 0x33944758439088a 0x2b8413c4239876a 0x3e407986630e36)) (q (w 0xf3c4ed86ff116a 0x170c20c4257876a 0x8a4241823884f3 0x23fc3368d848473) (w 0x7ac35c86bb10ee 0x1e84147899105ba 0x2d9c21c84490bce 0xed440585bf082e))) (q (q (w 0x2d9a11cc2390452 0x8e43fd437d876a 0x245441f42398906 0x40413885190822) (w 0x1f411c889f0ff6 0x3e407986f88473 0x8e220cc3b51352 0x105c098423993f6)) (q (w 0x11cc2f145c38ff6 0x170c11c46258a6a 0x179c147865c8473 0x18342df8439088a) (w 0x170e06383b519ca 0x1f742e1848311d5 0x1f5c3f38411114e 0x360211cc3b50472)))) (q (q (q (w 0x17cc2fb85490c72 0xa6c2f385af0256 0x3cc1148419051e 0x339421c844501f2) (w 0x12041da88eb110a 0x1fec3ea84c90d1e 0xc5c11183e08257 0x1bdc44f42238302)) (q (w 0x4ae03e82390256 0x4ae09580c70ca9 0x2aec38f82211841 0x1adc6728b670e86) (w 0xed416486070d32 0xa4414d84810b96 0x2f0c2a08b768443 0x12046178419900a))) (q (q (w 0x310c5b345c38452 0xb2411086990a92 0xed414d82910b86 0x217c11484810992) (w 0x170e34c8d708443 0x1d1a110c2210fa9 0x17ce60e856706b2 0x88630982211001)) (q (w 0xa2c1a3854b16ed 0x195611480bb019e 0x8a424082230831 0x462111c3b50caa) (w 0x260c43085f9174e 0xb5435c8877111e 0x2ec06783b50446 0x201208cc2290902))))) (q (q (q (q (w 0x88e2a085431786 0x1f542f687730231 0x4ac30988010442 0x1f63f4807d0472) (w 0x360208cc10104e1 0xb6c16e828b0b7a 0x1b0434580f90206 0x49c05a80c510ca)) (q (w 0x40e24082290b96 0x22d4492892d1119 0x49e3ae87530d52 0x249421c88c90d4d) (w 0x15b42918b510bc6 0x109442385bf024e 0x49e1d48229076a 0xb7c13e80090e4d))) (q (q (w 0x30743a988b507a2 0x14342638bc30a82 0xed41ee8595024e 0x28c2093c3a90656) (w 0x1932095c75b117e 0x10ec38587470d52 0x192c4298545088a 0x8861da84250b96)) (q (w 0x243414782c11189 0x884673884d16a2 0x15b42b585230a82 0xea411481270256) (w 0x15c6978184824f 0x1d6c29c81a3197a 0x211c0ab89230d16 0x8a41d480bb019e)))) (q (q (q (w 0x2d441af890c8473 0x15b42b585230a82 0x1c9438f86c30c46 0x8a41d482391462) (w 0x32521afc59509da 0x10661e5833919d2 0x1d6c4af88bf0952 0x2f0c2a08c1d0eaa)) (q (w 0x19021afc3a906be 0x192c18688530796 0x20142dec3a9076a 0x3072093c12706be) (w 0x26f42a082c10102 0x11dc02f85931976 0x17e09382290752 0xea41da82e50d01))) (q (q (w 0x1c744af871b116a 0xd444c888de824f 0x2f0c31285530aaa 0x16fc51881270fbe) (w 0x49e1d481a90f76 0x8942a2823311e1 0x15b42b2824f03d6 0x188c291828f1322)) (q (w 0x1c1c2f185e70d52 0x10e4222843b0e16 0x1f8432588530b7a 0x1eec2df83b5024e) (w 0x1f9c24183a90352 0x9c45dc405f80be 0x211c2868415024f 0x1ee21afc3b5084a)))))) (q (q (q (q (q (w 0x20fc1af80c7082a 0x1094401435f80be 0x66c4c74641876a 0x12d43cc83508337) (w 0x154c40080950932 0x190428684c7071e 0x4c204ac5bf0b2a 0x25424cc801082a)) (q (w 0x17aa04ac35f00be 0x9e64c885e704f2 0x1bb402b81810341 0x9e42f381eb051e) (w 0x22d4326888d0872 0x1c2c381868d0d52 0x1054064860083d7 0x11ac2df86f10696))) (q (q (w 0xc340f583e08193 0x8a41da8cf30f66 0x83406841eb8b7e 0x7ac23b8cbb137a) (w 0x164c40080c9082a 0x241a064c3b5084a 0x1cfc3268bf505ce 0x1c0c38386a91262)) (q (w 0x31620f5c29d0e16 0x8341a5834f08ea 0x11dc65d89bd0c02 0x20e418681eb07c2) (w 0x16fc1da83c90f8e 0xe540ff41eb8b26 0xf84451888c83ff 0x201462c830d0872)))) (q (q (q (w 0x164c2df83b503fe 0x21dc4298804869f 0x236c21c888d0dea 0x7ac1da834f19ea) (w 0xa0614082ba869f 0xaee2df88db1996 0x1bfc3618c310f7d 0xd2c15d8439111a)) (q (w 0x11dc4de86010582 0x3240f58229069e 0x25440584990b7e 0xc7a02fc7d500be) (w 0x2561da85cd0452 0x17ca064c22916ed 0x1bec35486230c9a 0x194a0f5c2290dfe))) (q (q (w 0xc7e41c82bb892a 0xd3e02f80951001 0xd7e1da84251205 0x49a13ec30104f9) (w 0x17c1af81278a1a 0x29021a7c34f082a 0xc1c3468a4f02f6 0x1941e883e90dfe)) (q (w 0xd3c15d880486bf 0x173a1a7c05f076a 0xc0c69c43e98ab2 0xce443c89828607) (w 0x2941a48c55061e 0xc0c1e584450876 0x378a052c229076a 0x279c29485270d8a))))) (q (q (q (q (w 0x12bc1f086d518aa 0x22d443b888f0e66 0x55c1da86f50df6 0xce605d80cf05ca) (w 0xc241ce81e11465 0x1b5c14786748933 0x29440044b590d6 0x612052c05f069e)) (q (w 0xa2c198867f197a 0x12bc29c81a307c2 0x12d434287030ea6 0x33c1da833913d2) (w 0xb940ab82290176 0x15662f8856a896b 0x49c13484950969 0x1054276834f00be))) (q (q (w 0xaec3d94127814a 0x49c20a80c7076a 0x1f5402f834f014a 0x15040958c1c80bf) (w 0x1834309883f1786 0x338c110856c814b 0xed442987070c46 0x213465b83a90452)) (q (w 0xf742128847014a 0x184c41f83a9076a 0x15c50140a58c1a 0x11fc23c80b9011e) (w 0x22fc20c83cd0952 0x1d543ad88b512be 0x2ec1d483b50ea6 0x13b45e18238811f)))) (q (q (q (w 0x213465b85bc824f 0x23c6718541024e 0xf7441f8229014a 0xd7a052c60d0c26) (w 0x143411480650336 0x10943098837098e 0x78466181ba824f 0x1d4c3a888b5111e)) (q (w 0x2aac37f419b876a 0x53c04e83d100a2 0x76c0a3808905be 0x1e6c5df84e50512) (w 0x159c60c83990a46 0xed4094819b183a 0x131c28682290b96 0xb8466188f08337))) (q (q (w 0x24c444781e10c9a 0x1d4416282c90d52 0x15ac08f875d0ea6 0x67c12a411f8452) (w 0xb7c19984e7029e 0x330a0cfc4c70a1a 0xf4449881eb0f16 0x172c08f839d033e)) (q (w 0x95208fc3b5084a 0x148c0a78567083a 0xf4416f8bbf09ce 0x47c248848b03d6) (w 0x172c0cd87c7053a 0x20dc263850d0452 0x47e1da8425012a 0x1a3445a81150339)))))))) (q (q (q (q (q (w 0xf8208ac70b0e06 0xc1c0bd8115092a 0x47c2a085010a06 0x143426381270f5e) (w 0x25441b82290b2a 0xed42128613014a 0x184c1da8095063e 0x5443af4095814a)) (q (w 0x1d1c1a486e50db6 0x111421d84190a92 0x23c1818c1d0ada 0xea411485cb076a) (w 0x29b4582408f87d2 0xcc460e41158a4e 0x1c1431181a307c2 0x1e4c3c6878f0d1a))) (q (q (w 0x8a408a86291986 0x47e4368d64822b 0x49e29383a3160a 0xd1c14584cd0725) (w 0x91416a419b82ae 0x66c36b86bb095e 0x66e0ab82290a52 0x66c36a8dd50e59)) (q (w 0x152c09386290b6e 0xed419c89e9022a 0x55c05d80cf0b96 0x334047849905ca) (w 0x15245354115892a 0xa22093c39d03c2 0xe8c29187470392 0x66e1148c1d0ace)))) (q (q (q (w 0x223c0cfc2cb0bf1 0x49c2e5819b0ea2 0x15c05c419b8452 0x21dc34687150342) (w 0xc1c0bd83e10e16 0x66c2a085010a06 0x2ec06685cb076a 0x131c1148127011e)) (q (w 0xcc46168a4e8337 0x188c1f08c1d060e 0x1e343c7868d0e0a 0x6ee1148cc30f26) (w 0xf8438487910725 0x6ec2a08501060e 0x1434263819b0b6e 0xed432988390b2a))) (q (q (w 0x45424a808f106e 0x17c30980a5012a 0x25610d8346811f 0x2ef407d80fd0401) (w 0xea430687e70902 0x23c02f86130fba 0x2ec3918bbc814b 0x1f741d480a5019e)) (q (w 0x184c306808f0fce 0x3dc048405f80be 0x17c3f4408f80ca 0x2304518405f80fa) (w 0x27644ef407d92ba 0x1f2048c0131bbe 0x1b1203ec2290752 0x201a052c2c7188a))))) (q (q (q (q (w 0x151469140fb80be 0xebc0458372822b 0x22e29a82f508e6 0x68c14d80370149) (w 0x1a3416e82db0a72 0x2960ab82290d86 0x87a0cdc8c305b9 0x236446341bb8496)) (q (w 0x356c6c341c985aa 0x4ac6b241db9986 0x167405b41eb8a46 0x8061dd8cc4816f) (w 0x339210fc455193d 0x2fc6d442218776 0x23615b808c8473 0x6ea122c3791ab9))) (q (q (w 0x24dc65941bb9bbe 0xaee15b88f284d3 0xf6c27081e31815 0x9842c485e90b1e) (w 0xadc073826708e2 0xc0e5fb8c8685ab 0x2d9a18fc0f70c89 0x20043d383b504ae)) (q (w 0x18342df88f70872 0xed409c425784da 0x10bc55982c10452 0xb42f3843908ea) (w 0x4e630685bf0792 0xa3c199c0f71351 0x95c09c83398f4e 0x4e6114859504da)))) (q (q (q (w 0x104c5a881e30919 0x2aa45594257856e 0x2d9c1e784770dfe 0x204412b87c10892) (w 0x4e45dc85130836 0x16541da83dd0792 0x202c0af82290c1a 0x324c31283508273)) (q (w 0x8ec5bc835082bf 0x25cc0e3802d0bce 0x71a1a7c60d0b7e 0x10c45598bdd050e) (w 0xb42f38475085e 0x155430685bf0b2a 0xce428684c7071e 0x24541368c670792))) (w 0x143c50d098e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,8120885333),(3,25389360799403214108672004),(13,762659319474213650280250245124),(18,8412530502476195242009),(22,1148557009912176828),(23,623991905946860888497117528197),(29,12101482989454908506180),(33,84929621543246900267909127),(35,9076843046387410083975),(36,13825794191),(38,9076870068535266394247),(39,9371648620262064889941),(47,76473745379914302614069333),(48,328795759824764945),(49,616563963369094323334083297414),(55,11342110805),(58,32644723813301223768604745),(59,4612140932572992127049),(62,572010484829069353),(63,9187550532977523703905),(64,24763678768),(65,945893789097904141987157098532),(66,15089778950056423038980),(69,9335083938325132976273),(70,626464157587698287280706003092),(71,31133049957880831081127956),(72,29319144656560684773056517),(74,222105442885681),(81,1657394488773574697),(82,1950114720522870825),(83,12544200348019135275027),(84,495455339148984400),(85,12081062043),(86,12101519022650443767878),(91,1071983720276877513),(92,27203967239142594794635270),(100,69826371133481),(104,1148557008301310109),(106,1612345298024325127),(107,69288037731723697356571476103392280582),(108,815233455163998236),(109,959366236432547972),(116,7859141737249454235781),(117,10367534088020646502422),(125,9334863241596990316629),(129,626436046852235393774483873813),(130,623997043881729379004184961193),(135,153937466564628),(136,85772108210197),(138,4095641104608263618604),(139,77380661434359820211175599),(140,101716906541081),(141,940890047122979238019804659749),(142,911230263721344437423969009705),(143,196270073970729),(146,9224371956933029240979),(147,572004986734059568),(149,202866405597264),(150,9408960999808268959913),(151,202317387915335),(152,98966247743509),(153,1842018978516606982),(156,344407132231159704341471543981316323483668),(158,194071184932912),(161,16711950360),(162,71637415024765417651994760),(164,1720444884831682607),(166,4612140928723895656465),(175,77380587633863378964226205),(179,108209708004949294739423255),(188,4612176960270029504558),(199,74357498236005667501834374),(202,108202919603131817482592293),(204,76772397819651454069710872),(205,436900846270644272),(207,210015244632158),(212,3579060210201847570461),(214,572025877991931929),(221,732891635347541693605376860178),(222,103374078441400680801665031),(223,37478951172067865758367772),(228,38386863039906499495591956),(234,15385147558008279416877),(236,202326179127313),(237,63473212937127338386015147041113841703),(240,1860056470931497033),(243,8744747577974843482260),(245,1067406443839881257),(250,14020088496555383365692),(255,77380661434359820144066734),(256,188022595969049),(259,562996686222671901),(261,1148557009912299708),(266,572008833883701295),(267,217707195015209),(268,21475221521),(271,4612068857384486019092),(272,436899197473169428),(273,1121522209820368993),(275,175925887344677),(283,1387176309222187044),(284,544983387224645657),(290,14094852773211485642831),(291,16710893640),(292,27204041026120535947534340),(299,631425893781140036083468443801),(302,846844077627690166491336065044),(308,56494725369673081465992047972109565956),(315,562997787881807897),(316,9445872502353861918877),(317,123324010841229073163264048),(318,42041541452770861791971978035911262340),(319,138554371514557),(320,860291444757594268),(322,1135011022027194523),(323,2843689419944885612739023611890862804485668884),(324,71335183677961894102401192),(325,222652312633348),(326,1108009767241474203),(332,1040457421158785193),(339,12027736547755672788998),(341,9445872513898734010525),(346,3578997151558109700116),(348,9335097462319832473769),(349,1139511872942481555),(350,175926021685265),(358,6004321182253853368238137487466502),(361,611612505554079163135789801636),(362,1139527816062607517),(364,209461126332464),(374,4058770141607484588068),(383,8560320698775009263749),(385,1153060607123431581),(386,9408979025202364457129),(399,436899747228958745),(407,59319375428013835603689782201798983742),(409,391846156151496724),(411,3579082725447514095624),(419,222105442885678),(420,224306412503116),(423,5172640921855763447547356891168940),(433,202317388062737),(445,33551012273072582468943916),(446,3579091739247999885332),(448,114859316620739711664037924),(450,216055242866692),(451,77077581330138582339649705),(452,436899747228860438),(453,3726679198787932069917),(455,9408961004756541432034),(457,210015244730455),(458,9445881522749001294014),(483,1612358493842235462),(502,70126147164364328548991125),(521,9334881263145278742681),(531,16643711061),(532,126033652911562739270451205),(533,7379260634969089433685),(534,124826092304153396034289690),(537,563017030878797872),(538,12101392913613734617113),(545,9186870408609014161428),(553,1035951073020338263),(556,9408961000907847622825),(559,139103053717710),(563,1603338098971279396),(566,21475876924),(582,9408979025202096079020),(590,140202833862860),(597,12986944727639021772880),(599,15348082927576656674823),(610,1387177408666705956),(613,8265042150716038881362),(615,38386973855493775927353414),(616,574473397570472579475550011524),(623,42540427931311599748106577288874893460),(628,15033163863),(631,13208440770560342548553),(637,2693440830086247030804),(638,16711868512),(642,1071984270166769830),(644,6936804533563708219540),(663,15385147562958699274317),(668,1333121018595975206),(670,6789217066326523355284),(684,13577375647635077586992),(701,31133160660864922755940356),(702,1153061708313116862),(703,76171071383307859187179668),(704,228704928890967),(705,37782510914158511343714324),(733,3023169),(737,106389051217825513915924524),(740,4612100396326377136148),(743,38387121451967112855330889),(744,141303889002623),(750,3481929),(766,9482775003198496850098),(769,348491518001472825071759753756517206499481),(771,213858904293420),(772,216057927548972),(781,1261048031395127301),(782,3449113),(783,213861052039244),(784,3579082725450735730696),(785,3481969),(786,9445872513899338244253),(787,216060075294796),(789,224851335888900),(790,15348145979623324852294),(791,15385147558008749203476),(792,436896998315204628),(793,7221171720672784290375957158993961),(794,1720444882952634419),(795,176478864670768),(796,222657145061452),(797,436899747228958790),(801,126455716831366),(802,436899747228958742),(803,309514329667063492947154116668),(804,37782363340203724858834988),(805,31133418946815949248544841),(806,1387137825308483604),(807,6004316229888901275515296751599620),(809,4685936917166730920009),(811,193520556802065),(816,3514649),(817,3547417),(818,3318043),(819,283750966988161028),(820,3514653),(821,3547421),(823,3547423),(825,3252517),(828,3350821),(830,3252519),(835,436899746289336328),(836,1771072099553237975048),(838,3547433),(840,1783494178157273166),(841,217707194990636),(842,3187015),(843,222105241501740),(844,224854020571180),(845,16711360584),(846,3219805),(848,3579091736498750930966),(849,11400650838089163833364),(850,89464274048504916468629510),(852,3547445),(853,3252549),(854,1823973793681547270),(855,3252551),(856,486432744382365744),(857,1720444884831576111),(858,1720444882952527919),(865,3547457),(866,26575626284),(868,3318085),(869,3318087),(870,107605761626495690282967060),(872,8120664112),(874,13134568224770857803817),(875,15385039458423552778281),(879,3023177),(880,3394583752915957219336),(881,12819218605),(883,138548934582325),(884,762589200042650530362150666244),(885,486442092244631600),(887,68726255165481),(888,9445872513899271258316),(889,210015244574814),(891,572004987136319508),(894,15384967400829044949012),(896,2924887),(898,3449175),(900,3514711),(902,8120680508),(904,8523817020),(905,136904834842696),(907,1612349146650951731),(912,436899746759016496),(916,7220787912409933663545093641322532),(917,9445881522749001416890),(919,11363577184513824161817),(920,3449189),(921,3481957),(924,2941225),(925,1914090321282146352),(926,4686022490507923087433),(927,3481959),(931,37480722248671019093557292),(932,1121523316176773159),(933,14647106647829904506884),(939,12544222866021097775172),(944,119998505593084561550655492),(945,222657480679500),(948,3022969),(949,4612122919273994035229),(953,2080831),(954,8120680465),(955,83021248274452),(956,990909030103941189),(957,180871340670984),(958,21476384816),(963,563000536660877337),(964,25390246441303524251942918),(970,3579051196404717559828),(975,1612358492500041798),(990,213856219611140),(1005,9371909852130196578344),(1010,1950091627557322772),(1015,3578997151558109806600),(1040,21475229743),(1046,1711543788650594349),(1058,59156893428488453847937601113900220436),(1065,12618036868861838114889),(1066,12618036870511105556559),(1067,626473226892776360600414953525),(1068,563003285439946777),(1069,2892057),(1070,6936804533563372576901),(1071,69825498415157),(1073,114860497212369227316109380),(1075,1720444882952806462),(1076,1076487318427615404),(1077,3416421),(1079,3468379737509561810952),(1080,3800466176181677662233),(1081,1540284404713701401),(1082,11363577188362718978073),(1083,3383639),(1085,3416445),(1086,3121505),(1087,4612235516962065334364),(1088,3579082725450735730756),(1089,1720444884832018494),(1091,1265563178176757782),(1092,1540282755446104086),(1093,1153061709319864540),(1094,1531274456680013844),(1095,3383679),(1096,4612235516961729675312),(1097,1387154318519672857),(1098,1148557009912430812),(1099,1612349146651205702),(1100,84120693276744),(1101,65976335400984),(1104,69827109249049),(1106,3121473),(1108,9335097462319832735945),(1109,4686022494356415168604),(1110,4686022490508124471376),(1112,1603350193733673028),(1113,13134536690778379984932),(1114,3416405),(1115,1860056472005361702),(1116,3448953),(1118,74357498236005668642955430),(1119,3514721),(1123,279256165802983444),(1125,1724931989905834064),(1126,3449173),(1127,115465033918161135642271766),(1128,37782510945685361694113852),(1129,29319919527918515213860884),(1130,1153061709319864508),(1131,10268344392),(1133,1148557008301686972),(1134,74357498236005667501834387),(1137,911230263721344474257608540208),(1138,945879281988037223644999745556),(1139,25692699239097478362071048),(1140,1603349094087557156),(1142,2891897),(1143,226505905651792),(1144,3320765255823988736044),(1146,563005485268566057),(1147,9445872513898734067869),(1148,21476401200),(1149,69825498521641),(1150,101715093651496),(1151,3416373),(1152,2793781),(1156,30528992889958886600376340),(1157,16711360596),(1158,9445881522749001547966),(1159,20737130544),(1160,3579082728199984545812),(1161,3514709),(1162,1148557009912398008),(1163,9445854497302006636713),(1164,1153060607593250925),(1165,3449209),(1166,4624934140076169162931527503552660),(1167,1148557008301424797),(1168,8120680496),(1171,3383655),(1172,1720444882952871998),(1173,9335052421375286984858),(1175,139103053660317),(1177,4686036005155565453360),(1178,70126220762169645747732615),(1179,3136320334185749331972),(1180,9445872513899069612189),(1181,1387176308752285716),(1182,85838345315539249942134796),(1183,3121529),(1184,454896551270359060),(1185,4612140935322240884796),(1186,21475328041),(1187,136901614051380),(1188,136901613223960),(1189,4612235510914550038588),(1190,21475328017),(1192,8560320698775009566884),(1193,1387154318989631508),(1194,175930249445405),(1195,3137879),(1196,11363649245956354228265),(1199,3449161),(1200,3579091732649990455304),(1201,3579091732649990471688),(1202,9445881522749001547998),(1204,96724396308848297212452889),(1205,9298203974172413624516),(1206,76171071437359852419358856),(1207,3449129),(1208,208915598639163),(1209,139100905971886),(1210,230903952162896),(1211,235851754487888),(1212,1878069772278267964),(1213,3579091736498750930969),(1214,4612235510914415722556),(1215,178676679950412),(1216,114861087508179586625536036),(1217,12618144956902162448454),(1218,2793801),(1220,9335097462319832735908),(1221,3481897),(1222,9335160511064274591891),(1223,1771072098453726330888),(1225,102762421323924269040902169),(1227,4686022487209388245054),(1228,69827176439888),(1229,3579082721599223398408),(1230,1603340847750471748),(1231,15385071001765033975876),(1232,1062977070778040389),(1233,1032513327947685111154065711186),(1235,202326045212720),(1236,270242367599198228),(1237,10920927384338698674214),(1238,3579091739247999860806),(1240,1711437685778645084),(1241,9335160511064878760114),(1243,16711852118),(1244,193520556818505),(1245,4612172460519632535612),(1247,15301845101),(1248,193520556802121),(1249,1585320401457291293),(1250,15975263202941212065817),(1252,109413085282471),(1253,1121520016099434630),(1255,1860039978257006617),(1256,15790975927630359339028),(1257,16711852104),(1258,16711753812),(1259,3514697),(1261,3394583760612538630164),(1263,1477234008990973960),(1264,12101424440460527869977),(1265,193520556818449),(1266,125357748035653),(1267,218254266122244),(1269,3121493),(1271,114860497212360430753120276),(1272,31131979875570177766735876),(1273,279249566853939220),(1274,15385147574503101579341),(1275,1711436586065633372),(1276,15385147562959034818628),(1277,141304224751742),(1278,810716658913681433),(1279,176473294159880),(1280,1040433780048076967),(1281,1477234008990990344),(1282,12101501001654193168409),(1285,684615869347307573),(1286,3726679202636424093766),(1287,85768417288277),(1288,1878069772278399068),(1289,9408965512754617892927),(1290,37783433282889047305846804),(1291,37783433354950489835978772),(1292,1711436585126035539),(1293,114861087508179586625601596),(1294,217709342736460),(1295,103915996954781),(1296,563009333223718960),(1297,1711436586065690677),(1298,1711436584052219964),(1299,15385147558010427047996),(1300,1261037034399662085),(1301,176478126571600),(1302,1540340480477945881),(1303,3579091736498281168918),(1304,193520556761168),(1307,1711436586065633340),(1309,1603340847750209572),(1310,3579051200253008257049),(1311,8523404684932469547160),(1312,10920801280799883444249),(1313,1612349146651058246),(1314,15237506057473788264470),(1317,1720444884832018526),(1319,1121523316177813670),(1320,77077544414117043620905126),(1321,1535771458297954312),(1322,3121509),(1323,107606942186582415551791124),(1328,139654017376430),(1329,32644723813290777401393160),(1331,15237474527328594370598),(1332,1657394489109307440),(1338,563017031751532604),(1339,3088727),(1340,544987237797478422),(1343,881479806750528373025441333284),(1344,1035944471051493460),(1345,1035945576267300947),(1347,1022420481855627428),(1348,1477220814515478536),(1349,1022418282630906004),(1350,1135011021691650204),(1352,572017632124321840),(1353,1612349146651205670),(1354,563003284903239740),(1355,1612345298226036774),(1356,13208332683068834390054),(1359,954848893111279751),(1360,210015244755031),(1361,8523817008),(1362,16912711741),(1363,30226466255621554296102916),(1366,193520556802127),(1367,1032498819066746063026261762121),(1368,1711436584052031547),(1369,9445881522749001416894),(1371,202326180470832),(1372,1720444883154198590),(1373,224306882363473),(1374,1139540462862303411),(1375,193520556802139),(1376,9445881521099733065823),(1377,14905536726140107472942),(1378,572010485097603134),(1379,1842126184926879752),(1380,9408965508355497582782),(1381,1585336894333083677),(1384,9445881522747390746814),(1386,911213333151293993680575471624),(1387,193520556793941),(1388,153937332346899),(1390,1148540514956067020),(1392,1261054627659587589),(1393,1333140809469730852),(1394,2924665),(1396,99135643833552435346219033),(1397,111230621286068629181153360),(1398,193520556802125),(1399,1788082989398564889),(1400,1585335794821406800),(1401,1711437685778587708),(1402,544994935452770340),(1403,15385147562959034818596),(1404,841829755485587614731245502468),(1406,66522131365896),(1407,66522131382280),(1408,11953868506667541897220),(1409,1603340847884836932),(1411,2515249074903823188992562502352900),(1412,77380587498732848476881044),(1413,210015244501051),(1415,66522131382292),(1416,21761550277852453192908804),(1417,1612345298225651719),(1418,990910129817288852),(1419,1153060609606778989),(1420,945892588104301574292467490895),(1421,14021128846212858257453),(1422,175930384293947),(1424,25389988096791959916683270),(1425,107599010086635118155767844),(1426,21475860539),(1427,10920927381589449711621),(1428,169876224393236),(1431,1720444884026376251),(1432,871594416043331936725246484505),(1433,30830929201458765682499590),(1434,194065480204296),(1435,222105241526313),(1436,21762140573662811898560516),(1437,9076798001594171441302),(1438,12544348975607361216585),(1439,279256163923705876),(1440,1589840494832894014),(1441,1950105370647273477),(1442,9335115471767049961629),(1443,12101519016052702380037),(1444,1477288984572379144),(1446,1824027674583752780),(1447,436900847075950640),(1448,1148557009912430780),(1449,1657393389127729200),(1450,1585335794821480533),(1451,1585335794821480477),(1452,9076798001593969074199),(1453,3579091732646768836616),(1454,138544975421525),(1455,455616642962588512647180361801),(1456,1711436585126035547),(1457,8389361709),(1458,25568968752),(1459,3579091739247865643028),(1460,16913375373),(1461,77380661434351023514378446),(1464,77380587633836983369572437),(1465,1720444885033402462),(1466,7859141737249454276765),(1467,69826371133488),(1471,66526963794000),(1472,13209309965288424849455),(1474,12027664488512367419431),(1475,193520556703823),(1476,881501563282706316697627066372),(1478,12544240884268098854917),(1479,3088737),(1480,6936791021115223023769),(1482,12101519022649973981192),(1483,31133418946813199999639560),(1484,1540298698834763798),(1486,1603411766250586180),(1487,66526963810377),(1489,59380138213393),(1490,1612345298024783945),(1493,495449291499372592),(1494,30528956027997586645917716),(1495,37782916823603376103587876),(1496,37782510954696409709248534),(1498,30225949719762040749342724),(1503,1121526065091354820),(1504,99516339626118),(1505,1121527164602982497),(1506,1153058409308528824),(1507,1720444882952806479),(1508,1842020078028251140),(1509,6936816844380297962602180143947780),(1511,9445872506202488479932),(1513,12544240884268099248148),(1514,1603340847884836900),(1515,563003285842878486),(1516,572025880273862718),(1517,68727597416477),(1520,544986138151632964),(1521,13023838211936606199833),(1525,9408884439714182586569),(1528,175930249560117),(1529,8781695141208057897161),(1532,9335178530960543547549),(1533,8707908163812835532964),(1535,9335178538108174377117),(1538,30528992813381748808515604),(1539,4612140935322240884789),(1541,130307430326444),(1543,74357498236005667501842567),(1544,4058770140507771895876),(1545,8120664105),(1548,202317522083857),(1549,138554371571901),(1550,202317522141225),(1551,1711436585126035509),(1553,193529012559952),(1554,5213205741062439599101694346436777),(1555,4685968444013859700798),(1556,21476401212),(1557,193520556802135),(1563,68727597342768),(1564,68727597342761),(1565,9445746363622755115089),(1568,1441203012210237461),(1571,8560320698775009263765),(1572,139654017433777),(1574,9408911461862038323398),(1575,31133566511758590756855849),(1577,108209708004949294739423238),(1578,1842018980395655174),(1580,9445872513898734149806),(1581,16040902799),(1582,13134536697925339783204),(1583,12818784316),(1585,4685909894469320687636),(1586,69218825511269061470101669),(1587,9335097462319832539309),(1589,111234163051921928396480529),(1590,1153061705090981983),(1591,1148554809748234424),(1592,14093884498193632993367),(1593,12544348973408069525524),(1597,15906668685),(1598,193520556744781),(1599,9445872513898264363165),(1600,105181121517887267174752284),(1602,1878069770868924493),(1604,71637267518359673010102420),(1606,11363649242107861958661),(1607,9408979023553500029150),(1608,1535760461839237140),(1609,1153060607526084765),(1613,1540278906014343187),(1614,12618036865012607426579),(1616,13208364209366475923529),(1618,139103322218702),(1619,1324083581899038729),(1620,12617996332616565071891),(1623,12618036865013211799574),(1624,1603336998251765833),(1627,139652338819167),(1628,9408884439712303276198),(1630,202315508604967),(1631,911161349673182041492402323532),(1632,881443836964103230413219414052),(1633,1720444884026613847),(1635,30830486416546749686530052),(1636,38386900045993434027507756),(1638,1022438075987951764),(1639,153937466564616),(1640,193520556818509),(1641,240187571441019956135555612716),(1644,191870819483724),(1645,307037240588872628475169177628),(1646,2140029502325107515398),(1647,1121527163998158972),(1649,1657385142522028080),(1651,136905774579814),(1653,954848886466486293),(1654,1697926886695206991),(1658,103915929854108),(1659,8560329705974398263431),(1661,1783478785128718412),(1663,1540282755446358041),(1664,1540300897388216345),(1666,10330559516384411435016),(1668,12101528030949210136644),(1669,9445881521099197178046),(1672,224854221955118),(1673,37782252628212985899728942),(1675,1711436585126027349),(1676,423386198426460168),(1678,10920801280799883427865),(1680,201764276387884),(1682,1441181021038223381),(1683,1711437685778645052),(1684,572013784035156041),(1686,563005485268770889),(1688,886396201584064465941450244100),(1689,193528878342217),(1691,108211478923908318638039113),(1693,572025879065829446),(1694,15384967400829514850329),(1695,32644723813294625893433412),(1697,4021845121114304888878),(1699,309521886043794948981476966473),(1700,495449291499315248),(1701,12544240880419607224340),(1702,222852783928994738480156295172),(1704,30226244885681618611650564),(1706,1333121018059104264),(1708,13208332683068834127879),(1709,210015244632123),(1711,14942047361034562379782),(1712,122414069597323811247767558),(1713,12101424440460393652249),(1714,202317387923497),(1715,1711436585126060123),(1716,1837662170403053662),(1717,27203708975711765798461486),(1718,1720444885033345118),(1719,175926021685293),(1721,145689183371308),(1722,1657385142253649997),(1723,1585320400853270605),(1724,3320765255823988760620),(1726,1697925787183595597),(1728,222109872152620),(1729,115465624213971494951764030),(1732,175930249486377),(1733,1612356293946564646),(1736,1612345298024652847),(1737,15976758422209103831069),(1738,14647097629632178044934),(1739,202317387923473),(1742,202316515500080),(1748,66526292156436),(1749,9408979023552627589310),(1753,208915598770235),(1756,123615321566895229081010180),(1760,1261055727171215367),(1763,1711436586065633325),(1764,945862663279975253389777682526),(1766,1711436585125773371),(1768,1387164214124453908),(1770,227057674960983),(1771,76472860116360346400178248),(1775,1333091880732368901),(1782,1720444882952626235)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753257 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x236c016845d06a1 0x8a40af828712e6 0x18341c785530aaa 0x1434263880b0b7e) (w 0x18c43d141398272 0x1f5c20884170fba 0x3dc47341398272 0xed44f287a700ca)) (q (w 0x132c401415f8656 0x9b420a825784ae 0x57e19583b502be 0xe3c2a98555069d) (w 0x57c28684c718ce 0x1f5409c85951016 0x11dc395413980be 0x1a6c22187a682bf))) (q (q (w 0x23e1da808e850f 0x180c157815f0c95 0x20045b88c4f1006 0x1e9c4a48415122a) (w 0xed41e48805011e 0x18342df85930486 0x4e414387d51016 0x1f4400408f80be)) (q (w 0xa1c3ea86f70286 0x1e9a047c06f011e 0x23c213413984de 0x57e0eb8566811f) (w 0x2392137cd210aa1 0x1aec3c9828791fe 0xb2c11482db014a 0x223c143433982ae)))) (q (q (q (w 0x23c2143c6b90d76 0x40c3ea434f8b6e 0x23c40087a71016 0x23a21afc4170207) (w 0x53c1658999065e 0xea4209843b088a 0x200c4f284cb0b9e 0x120413683b50ff6)) (q (w 0x1f5411180c8865f 0x17c400880b065e 0x326403810306be 0x70c1a882cf0729) (w 0x324c016848d0382 0x4443068593056e 0xcbe45f8c2a8207 0xe5416082db0d82))) (q (q (w 0x324c2c983510452 0x16fc47b84390c4a 0x3ec04781110c1a 0x32407d808f0206) (w 0x105c1da82568207 0x164c395425784da 0x192c402435f8c1a 0x11dc1da8b710e26)) (q (w 0x137c28682af06be 0x9b42d682570992 0x16fc04780af0206 0x324306859301f6) (w 0xed432240c98faa 0x2004064880681f7 0x14342a9838e8193 0x37543414103898e))))) (q (q (q (q (w 0x1f5403282290346 0x10444a487fb1016 0x16242d78261029e 0x11ac5ff82b71612) (w 0x2bc08882430c26 0x105402f80c9011e 0x2ffc08842578192 0x17c12b84150b7e)) (q (w 0x17e40380c9011e 0x17a047cd8b1105 0x86c34c405f80de 0x25cc28440c9844a) (w 0x17e001805e84af 0x30aa136c0c7020d 0xa7442f42af8872 0xdce19884b086bf))) (q (q (w 0x205c40684071021 0x23fc4358844871f 0x221c08343af82ae 0xa1e14382da87d3) (w 0x8d40798b2904a1 0x2cdc6c082868833 0x106e0ab82910536 0x263c20d80531abd)) (q (w 0x55c20c82291282 0x243c326441b8902 0xa2c1648d81068e 0x14c2408419050e) (w 0x85434b428780b2 0x3cc1f442159b02 0xa440e443e9877a 0x5441458d81042a)))) (q (q (q (w 0x8a40298059050e 0x8520a8c48107d2 0x1ba20e4c2910536 0xa1e6e8825502c2) (w 0x18e4153842307c1 0x2540e442a78d96 0x108c07c83e28393 0x1f0220cc639054e)) (q (w 0x207a20ec5e708e2 0x1f72211c8250822 0x10963f187d9080e 0x612213c77d11b5) (w 0x120419c4185806e 0x245428987fa8673 0x106c4c7880b00ca 0x55c11484071002))) (q (q (w 0x1fa43d387fd04e2 0x17c40387d51006 0x193466185c2885f 0x198c47f888f0e4a) (w 0xb14164865b0cb2 0x12040a88a91021a 0x10c602f89d482a3 0x8a415a874909f5)) (q (w 0x54611481508887 0xccc147829d0839 0x54440d85bf0c1a 0x10c41148443101a) (w 0x54602f8bc30a82 0x2d22199c40b0845 0x293c273841d860e 0x197c0bd814f0bba)))))) (q (q (q (q (q (w 0x131c08684fb131e 0xe3c11480650a1a 0x10bc02f81510666 0x1fc20a8c7d5100e) (w 0x102c20387eb0886 0x5443fb87ed0fa6 0x15aa0a8c42f00be 0x8a41d485410256)) (q (w 0x101c3d487af1786 0x1ed43d187ab0816 0x4ae02f842f02a2 0x41a09ec13d0961) (w 0x3dc258815190b6 0x18ac55d43338906 0x4ae6d4812a871f 0x108e352823304a1))) (q (q (w 0x1e82217c37f198d 0x15746e4443198fe 0x4ac3d344438a46 0xb5c04a82da8257) (w 0x108a22ecd81012b 0x2542211c6a90d1a 0x2a8a23ac4c70a1e 0x12545cc44998452)) (q (w 0x117c62c44b58726 0x172c66f8ab30aa6 0x132e40585bf0b2a 0x132e26584771371) (w 0x133639284811371 0x132c0c48a2d1971 0x21dc39284cd1016 0x3dc08386590cc6)))) (q (q (q (w 0x17c3fe840b0ff6 0x74410a44cb8a2a 0x158420c824f04ea 0x12b41bf886704a2) (w 0x22241f38cd10962 0x1c9426688cf07c6 0x198c47f8877111e 0x3dc083865b0cb2)) (q (w 0x132c306880b0902 0x13b440387e91002 0xe8c2b2412b8256 0x106620387fc86ff) (w 0x4ae02f812b100e 0xbfa265c2251b01 0xa1a266c4c702e2 0xa8434b4287868e))) (q (q (w 0x132c16e44df8526 0x149c1bf44cb85ae 0x28721bfccc30692 0xf8c3b083bb1962) (w 0x132c0dc83468abb 0xe7c15341b988ba 0x4aa22ec4810372 0x8cc127412b9b52)) (q (w 0x4ae09587a68b1f 0x89e14d822704a9 0x10c6147829d0861 0x201a2dbc4710555) (w 0x34940d145bd9142 0x173617d83508b87 0x21dc44780f70969 0x154187886e896b))))) (q (q (q (q (w 0x17ce36382f28b9f 0x233c0328053085d 0x173a217c10b07ce 0x101c40045cf81f2) (w 0x180e1d489d28c03 0x1c6430084810962 0x17c3fe85bd096a 0x262c36085c2896b)) (q (w 0x8a4085865f0cc2 0x18a602f87fc8b7b 0x8a415082930429 0x317c68542158996) (w 0x344307828f0aaa 0x202c40085bf123e 0x2fc25a88070f7e 0x12d440540d18256))) (q (q (w 0x18c60fd89a6896b 0x331a092c12506a1 0xcac20f4641873e 0x191606884a507ba) (w 0x19022dec0650b79 0x21dc51888730072 0x42c3b788bf0eca 0x16943b8866309da)) (q (w 0x34405980c301ee 0x34640386450256 0x170e361868d0b85 0x1c9450283df0961) (w 0x8a42de85c30dca 0x128a2dec0650752 0x16da1a6c34b069a 0x16fc3068bc30aaa)))) (q (q (q (w 0x1cac400834d0de2 0x1efc23885e70562 0x101c25a85bf0c1a 0x165409580bf07ba) (w 0x29439240d181a2 0x17c06887fc814b 0x16845c789c081a3 0x34606887e88257)) (q (w 0x34a158c8ed1855 0x1e9a069c7bd0ca2 0xf43f740d181a2 0x15e187805707ce) (w 0xc6a048c01f0121 0x1a5453c83e508fe 0x2c4431e83bd0142 0x6740d1803700d2))) (q (q (w 0x1a3463582291bbe 0x22fc3b288770ee2 0x16943b686230ede 0xea4114819a861f) (w 0xc6e20480d08337 0x25621a6c28f0dad 0x12d60ab84a39476 0x1b5c2dbc0af0ef1)) (q (w 0x21dc12e4641875e 0x41c32d865911fe 0x16de2db86d484bb 0x19161d9857514fd) (w 0x1b8a328c29d0f7d 0x14d41a846558382 0x19b605f825c8cbb 0xcea33ac5791305))))))) (q (q (q (q (q (q (w 0x19466746818ef6 0x56417484d68d17 0x1a562a08d368d1f 0xbba352c4951a31) (w 0x113425942ef86ba 0xb6a35bc3a106bb 0x137c36842138426 0x1e2421c86328dab)) (q (w 0x18ce02f8cd1095a 0x222c14785230945 0x128e2df81570bce 0x28431987890699) (w 0x2bc3228a79037a 0x33442568439075e 0x21ac3b8868d00be 0x22fc3b288770ece))) (q (q (w 0x2860ab85a10ede 0x35820dec19517a9 0x1b521a6c6ad07d2 0x3e421743e9966e) (w 0xd3400280011ab2 0x1dc43318b0b07d2 0x1d94447892710ee 0x65439440058b4a)) (q (w 0x1b4416b82c50be2 0x1d9c43587710d86 0x130c2d28765124e 0xf7c0cb8a96832b) (w 0x148c587810d15ea 0xa3c26f85eb0d5a 0x1dc43318d59032a 0x12442d28765124e)))) (q (q (q (w 0x84a002c0050916 0x150c0de41958592 0x249c3b3886b14d2 0x65e3b686230eca) (w 0x6f643585b7075d 0x1b0c16e82290fa9 0x84e14785a90ee2 0x132c2b08cc30c71)) (q (w 0x12c46688b1905ba 0x1dbc45f87710d86 0x1d94447848110ee 0xabc2f3434d8b52) (w 0x18e426f42af8b7e 0x1fe418187d1087e 0x159c42381fb0142 0x17ac2f385230b7e))) (q (q (w 0x33445cf8439073e 0x1dbc45f84ad0962 0xb6c368876d0c46 0x16a43b886c30452) (w 0xfa418187d08143 0x7ec0de86390ff2 0x35942b38847074a 0x179c29185870b7e)) (q (w 0x32da0dec2290bd6 0x7ec2b3852311aa 0xe9411483dd11e2 0x1db4311847f08f2) (w 0x7ec2b343df8b52 0xf7a1f4c74711e2 0x15f21efc2750542 0xf7c3e888d5156e))))) (q (q (q (q (w 0x6f421c84710966 0x28423b847f08f2 0x1b4416d82750582 0x1dc436187670452) (w 0x1db4311876f117e 0x18e2050c7d50b52 0x6f666882151596 0xa9c0df867f0599)) (q (w 0x260c1f1803f08ba 0x6f466d82158776 0x17dc1688b9f1496 0x10e458c85e70b5e) (w 0x65425684b119a2 0x1b0c02f85cb069a 0x1dbc45f87710d1a 0x120458588770faa))) (q (q (w 0x16a43b2888f0142 0x36a43dc40a18426 0x161c1ed80af081a 0x206c21c82f70bce) (w 0xb362418b9f095a 0xd3639e85710ca5 0x1dbc45f82af0fcd 0x31b425642af8b52)) (q (w 0x179c29184390ace 0xb0416685bf11aa 0x22fc3b886c305b6 0x1db431182290ede) (w 0x84c05082af0b52 0x336c53482148143 0x10e41cf8443037a 0x2e7c2568cd10962)))) (q (q (q (w 0x17c2e58c13032a 0x1dc434686c30452 0x1db4311876f117e 0x1d944478b0b10ee) (w 0x2843ea84810b52 0x161c58b40a18426 0x6564358641096a 0x20020dec8f91a15)) (q (w 0x330c66040a18142 0x5fe2a184c302fe 0xa3c26f86310bd1 0x85636882db0427) (w 0xa3c31c83a511c5 0x336a10ac6d1042a 0x12c41cf82af8402 0x17c2e58cd1095a))) (q (q (w 0xf7e66c845a859b 0x277a217c23312b1 0x2fe202ec05d05d2 0x2f22174c4711912) (w 0xc4c44b444380b2 0x13c4187445b8a8a 0x1a3429c81570d9a 0x1d9c43587710d52)) (q (w 0x1db431182290ace 0xa9c561430f8b4a 0xc3c0df815315ea 0xfc291856703f6) (w 0x9d41f083e30bd2 0x304c49083bb051e 0x17c2e5843919b6 0x1db4311876510ee)))))) (q (q (q (q (q (w 0x54e1d482290b4a 0x32f46a18347085d 0x84a153cd650a72 0xe7c60989210c72) (w 0x12c421c843f0452 0x1dbc45f8cd1095a 0x120c2d2876d0c46 0x2842cf86170b7e)) (q (w 0x2c0a109c7d5094a 0x3cc3678cc71602 0xf8c5e48523007e 0xeec59385e907c2) (w 0x10e41ef8153051e 0x12b42588b9f1826 0x1dc4346805f0b96 0x1dbc45f876710d6))) (q (q (w 0x8a42d2876510ee 0x16fc2f687d50426 0x1294050859f0c2e 0xc3e1cf84b082a7) (w 0x22fc1878cd102a5 0x54e24185a50ede 0x1b0c21c843f0429 0x188c3b788bf0ee2)) (q (w 0xfa210ac5a90eda 0xe7c10a84ad08f2 0xa3c150829311c6 0x16fc2e58c1305b6) (w 0x1294050859f0c2e 0x1b0c3ea81530452 0x188c3b788bf0ee2 0xba210ac5a90eda)))) (q (q (q (w 0xf7a174c0df028e 0x17c2e584ad0402 0xe7c17487b10906 0x8a4609828f11c6) (w 0x31ac3ce876510ee 0x1dbc45f876d0c46 0x8543e485bf0b52 0x2842cf86170faa)) (q (w 0x28c20a9c153094a 0x1dbc45f8153074a 0x2b8c1a141538b52 0xbdc23a850f029e) (w 0x15d40b383e6842b 0x1fea174c853061a 0xc3e2068483173e 0x1d9443b82cd0f45))) (q (q (w 0x1dbc45f8213061e 0x35cc03442cd8b52 0x6840ce801503a2 0x1ea410a87b309e2) (w 0x159c0fd8201060e 0xf8c1f08523007e 0xa3c13a83bb0bd2 0x8a460982db19b6)) (q (w 0xe7c30b85bf059a 0x10e41cc8b9f075a 0x172c25684b119a2 0x1294050859f00be) (w 0x1dc434686c302a6 0x1dbc45f876510ee 0xc3c2d4876d0c46 0x2c1a034c4830426))))) (q (q (q (q (w 0x1a7464040a1889a 0x214c17483bb0cf6 0x1fea0a9c92710ee 0xc242ae419d881a) (w 0xcd400b82f28427 0xa7438642158676 0x30c059862a859b 0x12c419883e685d3)) (q (w 0x2c1a179c6b719f6 0x33441f38377087e 0xd721a1c4b1095a 0x1ac1a18cfb074e) (w 0x279c1c2863f05e6 0x1e9a058c0130162 0x30c59c42f3861e 0x29e4587810b077a))) (q (q (w 0xc5c2d387710cc6 0x169c3b2887707ce 0x21cc1898cda8687 0x1d9443b82390402) (w 0x8e4157435d8b4e 0x8e62d3876510ee 0x21dc429889302a5 0x31ac07b834282a7)) (q (w 0x64c02f85cb02a6 0x1d943b886a900d2 0x12b4258876d0c46 0xbcc2d4876f117e) (w 0xef400341538b7e 0xf9c00980390162 0x3dc085810707c6 0x21dc3b788bf0163)))) (q (q (q (w 0x16a43b886630eca 0x54c2e5805f0326 0xd720a9c2f300d2 0x12c4668805f0b96) (w 0x16a43b788bf095a 0x22843fc42af85e6 0x54e1798153055e 0x17c2e5839f0471)) (q (w 0x22fc25684b119a2 0x1fd417985a90ede 0x120c18780d102a6 0x1d9443b80b082a7) (w 0x5400b84d88163 0x1dc433180b08473 0x172c02f81930486 0x1dbc45f806902a6))) (q (q (w 0x1a624182f30b52 0x138a058c0d10f65 0x54e1d8836706ca 0x214a157c30d0869) (w 0x21dc1c984950ae2 0x1a440042f3911e 0x13bc25187b880d3 0x118c20487b10f4a)) (q (w 0x1d9c43587710d52 0xd0e2d18765124e 0x116c148817f1035 0x14e40ab81950946) (w 0x118c1a187eb1026 0x21ac3b886a90d1a 0x1d9444789270ece 0x198c345417f8b46)))))))) (q (q (q (q (q (q (q (w 0x6ea1a1c5a30ee2 0x8a41d781950166 0x5fc1a187eb1026 0x1d9c34686a90faa) (w 0x1a423185a30ee2 0xa3c0028dd682ff 0x130c16d82dd1b22 0xd0c40987c10452)) (q (w 0x1d9436189270f4e 0x1f5420485a90ee2 0x1a4231817f0606 0x5fe20487a2800b) (w 0x1f520cac229084d 0x109c3dc41bb8d16 0x1dc436184630812 0x75c16e435d8452))) (q (q (w 0x330c1ac83658e8e 0x150c0f08a69183a 0x5fc114835d06cf 0x1dc436184c90b96) (w 0x1db43118765111e 0x1dc433181bb0b52 0x29a440d417f8b52 0xa3c5e788db0a46)) (q (w 0x1db4361862305ba 0x1f5c11485a90ee2 0x1a4231800502fe 0x14307880a800b) (w 0x13bc401417f80d2 0x16a43b2892702fe 0x1e7c0ed84f482ff 0x249c44785290a4e)))) (q (q (q (w 0x150c2d18765032e 0x1f5c409881b0986 0x1a4002860f02fe 0x15ac1ac862682ff) (w 0x60c112867b14d2 0x220c16282c919ba 0x13e4661856f007a 0x7842a18ca1148a)) (q (w 0x223c493830d0fce 0x6040108d508307 0x278452081a30746 0xc3464e8065055e) (w 0x65c20487b8832f 0x1a34264805f0452 0x275c3b288770ee2 0xd9a0cbc5a90ede))) (q (q (w 0x188c0c181970452 0x1d943b686c3111e 0x183c2e585a90ee2 0x9141b241838992) (w 0x330c5348c1d06b2 0x1b0c43b888f0c46 0x16a43b887650eda 0x1f5c40d85430452)) (q (w 0x183c0bf84c90306 0x1603485cb000a 0x21320bfc4630329 0x1dc4361817f0932) (w 0x1a400287e10b52 0x142028068800b 0x1e9c2048068800b 0x60e02d8b4682ff))))) (q (q (q (q (w 0x65607c831707cd 0x34c20cbc3bd1951 0x1e9a0ddc30d193a 0x15d40dd41db8812) (w 0xabe20287fa848b 0x32bc02a805b0489 0x198c0c980f7199e 0x1d9449388770ee2)) (q (w 0x1403482af0b52 0xf9a002c80502fe 0xc6c00242138426 0x183c08b424580d2) (w 0x317c4b9880b0b32 0x236c4054117851e 0x118c00288a1022e 0x160bf824500d2))) (q (q (w 0x1f9a034c2fb07b5 0x1f743f087db069a 0x47c5ea411787ba 0x25bc31182a6823f) (w 0x1af435f863911fe 0xb7423f84790d76 0x5fe11483a90336 0x47c291852710ae)) (q (w 0x55c40b85bf0752 0x1fdc42187e31092 0xbcc3964245800a 0x8d40c080d2854f) (w 0x1cfc4ac82551532 0x1c2c38388570d52 0x19141ed89830b0e 0xd7c3e6847101be)))) (q (q (q (w 0x1a3c5ea82df0a46 0x91442782a709ae 0x1fdc2618157061a 0x205c42187e31092) (w 0x404002805f1076 0x37e694880a81a7 0x6ea069c40f01a5 0x1c640ddc877124e)) (q (w 0x258c258805500b6 0x130c1d48483061a 0x5fa122c7df0f46 0x55c1d4811f0a4e) (w 0x47e2df87b10862 0x47c0bfc5bd0569 0x34c402830d048a 0x5fc0cc411f9002))) (q (q (w 0x16f420d4245861a 0x914420884d0f66 0x1ce40d14245822e 0xbce11482a789de) (w 0x1ebc18680650d49 0x91441c87dd107e 0x66208fc0d3023e 0x1f8a0ccc7b50c1a)) (q (w 0x5fc08b424582fe 0xc340cc82450c1a 0x45e08f80d3000a 0x183442685bd0671) (w 0x212442087e10f66 0x47c0698005022e 0x1834179883e822f 0x20ec3d7815700ca)))))) (q (q (q (q (q (w 0x45c41c88370fba 0x1fec0698005023e 0x1fac43887d2822f 0x45c3fa87a50fe2) (w 0x101c3da40d381a6 0x45e06980050812 0x213a08fc4a50849 0x21ac49384a30f3e)) (q (w 0x68c342868311fe 0x1442181570452 0x101c032830d08c6 0x47e002805f023e) (w 0x8a40ab8065054d 0x183c42187e3109e 0x1408b811f0c26 0x101c424411781a6))) (q (q (w 0x45e0698005022e 0x1408b8407102d 0x101c3fb411781a6 0x34e00280d3022e) (w 0x1e9a08bc005100d 0x11e4050411f881e 0x258c310809108fe 0x1fbc1d482b50302)) (q (w 0x19440087bf0452 0xc0c08b811f0faa 0x34e18680d30b96 0x45c30680df1001) (w 0x34e3fd880501a6 0x34e0698407022d 0xef4090843f0859 0x35944f385ef1a86)))) (q (q (q (w 0x1a4c16d805700ba 0x1b0c43b895f0c46 0x1c7c2a582a10526 0x66c39287190e3a) (w 0x12041d484b1027a 0x6f202bc229024e 0x4f439285410d86 0x4f202ec4831462)) (q (w 0x342c559854108ee 0x17206fc5990b7e 0x1f4427405d8b7e 0x141d4822900ba) (w 0x1f8c40b883b01a6 0xdd42a8407d800a 0x1a642f4874f08be 0xa84149852303f6))) (q (q (w 0xb746b28c1d051e 0x1c7c361862305b6 0x213c2df82290e4a 0x141d484ed1462) (w 0xadc0f58bf88243 0x16fc002883b0752 0x49c09087cc824f 0x143f1883b109e)) (q (w 0x29451841218ba2 0x13b41d481210fee 0x1f8c421883b01a6 0x1f603e8005102e) (w 0xea41148ad513bd 0x29631185dd1316 0x29406f86bf11f1 0x200c40583a90452))))) (q (q (q (q (w 0x8a402e40df80ca 0x1f5406f87b90752 0x17640080d30ff6 0x17602e840f00f9) (w 0xc0c06fc40f01a1 0x200c02b87be8243 0x1743ea80578ff6 0x2004069807d0242)) (q (w 0x20e494808280bb 0xb5202bc0571015 0x15c3ea41218b56 0x183406980d10242) (w 0x1f402e8801081e 0x27e202bc117080e 0x15e4484405d85ca 0x1f60ab82e5180a))) (q (q (w 0x29d2069c93f0b45 0x16c3704117888e 0x4fc083412785ce 0x5fe1d983ee827f) (w 0x288a0c0c953079d 0x113c4a141998a46 0x7ae2928566837b 0x91628189c90a01)) (q (w 0x15a2149c60f16d5 0x2d6419d42a18b76 0x1dbc33189d70216 0x8d406b42a78ee2) (w 0x21ac58140d78af2 0xbce1728b0285ab 0x3fa18bc59b191d 0x19459a40ff8012)))) (q (q (q (w 0xce61c683b08637 0xd762a983251899 0xd960858013020d 0xd9e41689710d25) (w 0xe362cd849b1b55 0x41c086803515f1 0x16fc30b4393971a 0x214a1d3c5eb0bd2)) (q (w 0xebe1da82f30e02 0x24da1d8c43d0691 0xf4c1e78035002e 0x13da1d9c107021a) (w 0x2c4c08580370072 0x1dfc5728a1a87b7 0x18a43ff43e39172 0x106e28684e687d3))) (q (q (w 0x10962da85b302f1 0xf9a213c30d145d 0x10b643b8a451582 0x13aa217c02312d9) (w 0x93c0a785730332 0x32ba0ccc29f04aa 0x196447f88771126 0x10c605f81070cb6)) (q (w 0x113602f8005103d 0x116e03e85751a95 0x85201dc35b0075 0xc5a22ec5250ac6) (w 0xbec29f43178936 0x118e05d8d9488bf 0x308a23ac3b9079d 0x204671448b917e))))))) (q (q (q (q (q (q (w 0x116e063845a8103 0x1246170852b10c5 0x13ca251c3790765 0x2d8225ac4f5170a) (w 0x28ec64644d7887a 0x5860b088ff10d6 0x422277c3cb0bb1 0x246426944f9806e)) (q (w 0x154622085d68a73 0xa2a248c4510921 0x156a2aec0b5018a 0x158e28385010412) (w 0x63a2b4c0651a09 0x14644b545138a26 0x144e2ca85128afb 0x1761d4805d0c59))) (q (q (w 0xf92255c3a90955 0x2c8408643e58ae2 0x261468445878216 0x1d22dbc3b5079a) (w 0x1d62e985710ade 0x277c09780391665 0x111421d83a9015a 0x36445c0412f85ca)) (q (w 0x22944a245bb8986 0x174615285bd8bb2 0x28521c0c87b0701 0x1a8c12985730af2) (w 0xe0647f83808bdf 0x17c602f844710a1 0x22d443588b30799 0x16c02a81ba8c27)))) (q (q (q (w 0x1b603689348377 0xe84314c44b0965 0x18c624184268c5b 0x18ce23f839b0d41) (w 0x1cd2320c573146d 0x73c368464592ee 0xa1409d465383ae 0x15d429c4137826e)) (q (w 0x21ac69e83d1051e 0x131c20d4285916a 0x14e6059828a8837 0x1a0e3928d930e35) (w 0x3ea347c6c505b5 0xc6c25840fb81ee 0x24e10780928637 0x1a763bf873105e5))) (q (q (w 0x1cc426985751a8d 0x1a8e2d889f70efe 0x1a962d6840304e1 0x19161d4864505e5) (w 0x263a356c489184d 0x17420acc159018a 0x1b7c6b245d188aa 0x29a40e58bd48d9b)) (q (w 0xdac21746cf8a52 0x10be0b884e509ce 0xdf236ac05b0679 0x15c45b3437d888e) (w 0xea42b246d790fe 0x5460a884b28dbf 0x24a371c0ab086d 0x1544f34093872e))))) (q (q (q (q (w 0xc2c05c439780b6 0x161c6b146ed8622 0x23c22c3c0651b82 0x1aac10a46f190aa) (w 0x249c4478d828def 0x12240cf46f98a86 0x7e00f8aa6833f 0x1d5a149c49b0525)) (q (w 0xe418e470185c2 0x3ea18ec335067a 0xb543a940fb888e 0x1c2e23e88f085ab) (w 0x344a0e8c1d109b1 0x17dc5b981fb1bda 0xb1c68944d98b62 0x1c3e59282db05ba))) (q (q (w 0x181462c820d12c9 0xe6c5c3420d8b7e 0x1c561cb8a1c8e27 0x1c8e435887b1435) (w 0xb562a182d50acd 0xae626385110571 0x9e013836d0601 0xb94292899d1a95)) (q (w 0x23c2393c86b116a 0x358c2b381f7073a 0x59a394c2291482 0x21dc1f383e10aea) (w 0x144044731924e 0x3c407a86668e6f 0x3c407a89e68ccf 0xb1c16186068e73)))) (q (q (q (w 0xbfe17f800e8e7b 0xbfe17f8175001d 0x25123a2c3c31365 0x33410f474793fe) (w 0x17342714207840e 0xdc41b68bbe843f 0xbd40a28bbe86db 0x14342ca80470646)) (q (w 0xd644784047898e 0xb7416b85d903de 0xe1a0a2c82d12e2 0x334a17ac5850b8e) (w 0x334425684b1087a 0x15741dc8d4a8647 0x16c33886770f7a 0x183c106437180aa))) (q (q (w 0xf422e6c46b0b8f 0x144426647499922 0x81e1548206899b 0x184a319c3090c65) (w 0xd5c66d461385ca 0x6ee03281ba8e9b 0xa1202cc05902b1 0x79c09b4159818e)) (q (w 0x7c1e741e796d2 0x5bc268401f879a 0x2a32142c4c70532 0x10842eb44d18382) (w 0x126c2e3474f8b66 0x1d5e1d08d768b8f 0x139a3acc5b113ed 0x22f23adc50f05f2)))))) (q (q (q (q (q (w 0x143e2ce84c70a1e 0x1d7e02f80051045 0x2712366c6cd15d1 0x116c03e86ff0aee) (w 0x295a03ec0c702ae 0x1bfa22dc8b510d6 0x24723b0cbc91686 0x55431547798872)) (q (w 0x9c0b5813682ab 0x131c0f38bbf09ca 0x79e1478778826f 0x98c147814f175d) (w 0x1ca23bcc52504c2 0xb9429284911b9a 0x1e04435875313ae 0x1cd44898b3d0e66))) (q (q (w 0x14c0218dc08e53 0x10e06281331792 0x10c1e787610b05 0x2cdc16d81f303f2) (w 0xed41a4863911e2 0x432021c47908fe 0x28820fcc1070886 0x110e10e82a30a62)) (q (w 0x11e41a48abb0c51 0x3282298cd6908fe 0x33245b94583822a 0x21ec4fa888f1b8e) (w 0x1d4c3a882c9058a 0xed42d881eb1266 0xb1416c8dcc8c53 0x19241e642d9852a)))) (q (q (q (w 0x1cd43948913052a 0x142c49b84c109a6 0xc1c020854103ee 0x355421a81eb02f6) (w 0x1b743a98b271482 0x19411485250d0a 0x5f60be868883ef 0x106a269caef0d1d)) (q (w 0x5ec0a78a4f083a 0x257c4b781a11a3a 0x12244cb417b80ca 0x1a7403a441d8596) (w 0x1a262d8841c8a17 0xa8c10e8b651b8d 0x6f615281bc843b 0x1a3e152844f0e41))) (q (q (w 0x1a7638d857112f1 0x150460e817b0ea9 0x1c8611483a91786 0x1ca61cd830912c5) (w 0x1cce1cd830b1101 0x1d8623c83bb1359 0x1a023bdc1bb0e31 0x18ac1cb85cf094e)) (q (w 0x151c5d544a79792 0xdc42ba8b888efb 0x1e060868d4b00b6 0x182a3c4c44f0965) (w 0x2b1a27fc3ef09fe 0x2b641a48a1d072e 0x1e661cd84b08f1f 0x2b5c3ab87130f1d))))) (q (q (q (q (w 0x1e6e10d870e8f1f 0x15ea3cec1450965 0x29dc657457b86ca 0xd642e9479f8b42) (w 0x15ea1acc44b0952 0x120c43980f7032e 0x352c183817e8af7 0x275c3b388b5015a)) (q (w 0x1140c8417f8ede 0x12c40e6837a808b 0x1ad455c8b0b19a2 0x223c45f846d033e) (w 0x1dc43b2876f0d86 0x29420c8c2cb1242 0x120c18d419f864e 0x2a1c6238266839b))) (q (q (w 0xdee2508adc8637 0xf3a1e3c3c71495 0x29c4f846b5888e 0xe4e5568392814f) (w 0xddc01c857b198d 0x2f5c43984b119a2 0x22fc3b288770906 0x198c1b2810b0ede)) (q (w 0x34c69347a38ee2 0x1d7e3af882e81a7 0x25b2226c44d1055 0xdac1f683e90682) (w 0x145420d84e507b2 0xed43a447a5898e 0x2bc16f83d90ffa 0x344e54749853e)))) (q (q (q (w 0x4b420a856301da 0x1ff42f784471002 0x131c28a8595015e 0xea4199412d8fd2) (w 0x101c3d387fb1002 0xd2c096840f0816 0x202414f874912d6 0x1ffc2638515015e)) (q (w 0x5bc3f48029029e 0x37c1f4412d8f4a 0x1ffc3d2816f025a 0x9544e7869e81bf) (w 0x694527829f060e 0x96c01481770fd2 0x2efc20d81e3029e 0x101c1ec87ff1002))) (q (q (w 0x44c3d380af07ea 0x3b40068062825b 0x10441f68029034a 0x143426388591002) (w 0x4b43fe81130f4e 0xcfc19440638fd2 0x914271818f0722 0x3b40e081e3001a)) (q (w 0x131c2ca802902ee 0x2374076400d8a1a 0x106c1f6802b067e 0x131c2ca8063001a) (w 0x3609681130a1a 0x91c45a84470b01 0xfb416f832b07a2 0xed4006825b0836))))))))) (q (q (q (q (q (q (q (q (w 0x143426380af07ba 0x27f2006c12d0ffa 0xfec1f6880104b6 0x1ff400687ff07fe) (w 0x131c08987a7025a 0x117c272400d8a1a 0xa628684c70836 0x944495848b0d4d)) (q (w 0xd442c882310156 0x1fa429a85db0bbe 0x18e12c813a8057 0x11fc29588b5003d) (w 0x2d3c2de86bb08f2 0x111c1da8229128a 0x31f405a8bb4803f 0x31cc1e68dc115c2))) (q (q (w 0x1b0445a861d117e 0x111c1da86bb0d7a 0x14c409981f881db 0x4b639087d48227) (w 0xb2c613417784d6 0x5dc48a880b0902 0xea43d3807f0a82 0x103c1fa87ff01a2)) (q (w 0x1d120bbc4c70a1a 0x29841a881c50482 0x2c004818f147e 0x261f484c704fa) (w 0x14d42ad81c10511 0x2626380090696 0x1efc20d82df1479 0x155c2838279034a)))) (q (q (q (w 0x131c03f8595064a 0x100c3d387fd0a1a 0x293a0e2cbc507d2 0x2ac500892b07d6) (w 0xd443a283c30506 0x16542f385e30a6a 0x1e5a055c2b9098e 0x17ac04c828f00c2)) (q (w 0xdb44c485350356 0x156c6248351041e 0x54c05585bf0b82 0x131c03f84a5038a) (w 0x1ff420187a70262 0x165435283a9178a 0x1fec0bb83e90a1a 0x11cc1ba83508157))) (q (q (w 0x22d43df83b308c2 0x1c6c34182e10cc6 0x10e44e089110e4a 0x1e9c09883a90156) (w 0x1ff43f483e90806 0x2442055c7fb02ee 0x54e21c85df1342 0x1644015823f10d1)) (q (w 0x53c0b8800f078a 0x4c45df841b0bb6 0x33dc15c83a90ffa 0x100c055860d0012) (w 0x131c2ca84a500fe 0x1fec0bb83e90a1a 0x6dc1088b768057 0x14d427083010046))))) (q (q (q (q (w 0x1442448b5a8357 0x2d140c48203036a 0xb7c51e87bf0356 0xea415c81530056) (w 0x16ac306880b0012 0x12942ca81310156 0x1434263807f0a82 0xfa420187a70ffa)) (q (w 0x4b2004c7fb02ee 0x100c3d384c7184a 0x243fd817707d2 0xac48b812c8057) (w 0xfa420187a70012 0x14342ca87fb02ee 0xae1ff83e88013 0xfec1f440ab8816))) (q (q (w 0x244008407025b 0x6b440540098156 0x13940ba828882a7 0xd2c4b5853f0602) (w 0x14040e0818d0652 0x5d626382450a06 0x13940a5802700c5 0x1efc291879709c6)) (q (w 0x1d544aa85671832 0x131c114817b0d7a 0x91c3ea84150f4e 0x10441fd81750a82) (w 0x16542868801080e 0x244048bc5001a 0x22d42578422804f 0xb7c0a783d10dfe)))) (q (q (q (w 0x18e1da84e309ca 0x200420a802704e1 0x2743cb4027978a 0xb7c0ef80231512) (w 0x25ac29f83010bba 0x22345b4836f0df6 0x1ff43f4813100c6 0x18e21c87a700ca)) (q (w 0x11a42718c6509c9 0x25542b387bf0a46 0x8a40bd86bd0eaa 0x9c25d84b700c6) (w 0x1e9c40484c709da 0x91c3ea87ff082a 0x10441fd81750a82 0x14340048801080e))) (q (q (w 0x18440a940278b2a 0x1e9c0048809004e 0xfec3ff83b5082a 0x9e40084070ffa) (w 0x1fa409b82070f7d 0x12e421780df050a 0x143426385ab097a 0xfec20880091012)) (q (w 0x9c40084070ffa 0x1efc0a5813680c7 0x172410387970872 0x1fa4098829f00c2) (w 0x18c5e28917001a 0x24404850d0b2a 0x101c3fe8411048e 0x9c40084150f4e)))))) (q (q (q (q (q (w 0x245c4fe8138801b 0x20242868595178a 0x2342013c00d0012 0x26ea030c44705be) (w 0xa7c0308bbf0a46 0x1fec14283a90fd2 0x344048447082e 0x2401385ab085e)) (q (w 0x1863fe850d098e 0x131c14c81050509 0x105c50540638a1a 0x20240308a0a813b) (w 0x10bc03187e9001a 0x9c28684c70b56 0x1852013c0090ffa 0x18600684a50012))) (q (q (w 0x492031c2a105b9 0x1b400783c100d2 0x18c108822b0f2e 0x26ec21c844f0f7e) (w 0x1b8c2fe4063899a 0x138c10f83d707aa 0x1fa414f80630a46 0x37c2a080091012)) (q (w 0x17ec2ff810307ea 0xea428684c700fe 0x1fec00685ab00c2 0xa2031c0270816) (w 0x5bc28484e503ca 0x37c030845900c6 0x2428684c70b56 0x3532014c02707ea)))) (q (q (q (w 0xccc31985cf0186 0x26ec21e80f70906 0x1fa414f83a9152a 0x932030c5231012) (w 0x1e3435487050cea 0x25ea031cc710f26 0xa341d4843708ee 0x18c405838705ea)) (q (w 0x293c183839106a2 0xf540a7816b034a 0x138c27283d705f6 0x245c3f4829f00c2) (w 0x1fec3ff8029178a 0x103c20583f50f4e 0x244048595004e 0x131c006807f0a82))) (q (q (w 0x26141e940278a1a 0x1e9c39087fa8053 0x3420183ff00c3 0x1d4a031c0270faa) (w 0x224467185231346 0x15043fd82290752 0x1434263800d00fe 0x2440480270faa)) (q (w 0x18c3ff87fd076a 0x198c38d811280d3 0x144c37f88b50062 0xed416f833f079a) (w 0x63c183804281bf 0x148c1a9804710fe 0xa5406f8bbf0afa 0x165400f8b6301da))))) (q (q (q (q (w 0x1f5428684c70992 0x20243fe80630ffe 0x1e9c013832b0012 0x7e0068069082e) (w 0x7c207840b00c1 0x7e01387d5001a 0x15c420b831f0f4d 0x3403187ff003e)) (q (w 0x7c6a487fa803f 0x150401387d50452 0x143400684c700fe 0x1f54390800c803f) (w 0x1fec20787a7004e 0x7c22387fd0816 0x2600680091012 0xd42006c29110e9))) (q (q (w 0x1743fe401f85fa 0x9e1ff83f50ff6 0x111c35086030ff9 0x9c3ff83890906) (w 0x200c4008809060e 0x62465c40438012 0x1ff407d87a6808f 0x200450f8b751722)) (q (w 0x1634607405d8ffe 0x14f402e885d01b2 0x1760238129143e 0x1ff43d380c118e5) (w 0x1dfc2058417119a 0x113c0de85d90ff6 0xf7402e8aa50f7e 0x202400488030a4a)))) (q (q (q (w 0x14542ca826b1002 0x1fec69687fc80bb 0x1743ff83ff07ea 0x202440080091006) (w 0x245c021861500bb 0x1d2021c5150b2a 0x4c45e9806193d6 0x14941ff84030ff6)) (q (w 0x1dc04e87fa80c7 0x1fa403187ff076a 0x102c60387fa80c7 0x2440180630ffa) (w 0x1d2c25340638fd2 0xd2419980c30166 0x1fec1d48633143a 0xfd420587a70ffe))) (q (q (w 0x10f422587fd081e 0x10c3f48063088e 0x1ffa021c8011012 0x1ff41fa806381ee) (w 0x1ffa034c7e910b2 0x100c037c7fd00de 0x9c031407f881e 0x1e9c034805d060e)) (q (w 0x2004004880300fe 0x1ffa013c0431012 0x8941fa86990a62 0x10cc58e87fd0592) (w 0x1e14361885917e2 0x1fa45118783117e 0x1fc3d340438b62 0x202c30a89170086))))))) (q (q (q (q (q (q (w 0x200428a8595004e 0x2440188090a4a 0x3a406d8256804f 0x14142c680438312) (w 0x1504108806d0a02 0xd8c2b2856d0f2e 0xdfc6ad869880bb 0x1a6294821b0abe)) (q (w 0x14142c6818b0085 0x1a409e85410a02 0x223c1ee83e900ba 0x1c7c311871903c2) (w 0x10e1d484810962 0x1a1c3b08cb10e29 0x78438d886b099e 0x12c438c8877032e))) (q (q (w 0xf9a02ec4810752 0xb8c21f83491792 0xc1c0c1833500ba 0x21dc0f0895f0086) (w 0x120425887190e3a 0xc14090880b0f7e 0x3441f4826b122e 0x200c28a859507ba)) (q (w 0x10e3d383a90012 0xaec15b885d001d 0x2d340dc405d84d6 0x1fa40ac89fb00d3) (w 0x1b0c38f84b100ba 0x111437286dd0bba 0xc9c50680ad0872 0xb9451e87bf060e)))) (q (q (q (w 0x1b61d480091006 0xd1c6c085710291 0x22d469e8dd11a96 0x1ae435d888f11fe) (w 0x24442228069169a 0xa2a04ec2e50752 0x22d40dc8d4b0772 0x1c6c02a805b0d86)) (q (w 0x27425889610e4a 0xaaa04ec2e50752 0x202c30685bf008e 0x4c44888439013a) (w 0x28f43df85150fd2 0x2440182e50f4e 0x148c09740478752 0x10e44eb87530bd2))) (q (q (w 0x3174488873510d6 0x2a1c130814f015e 0x33dc2c2858d0982 0x11c13582b700ba) (w 0xb9451e87bf00da 0x10c3ff83f50ffa 0x1fec1d4807f0f4e 0x13b440080270156)) (q (w 0x9e00488030a2a 0x9c20383fb00dd 0x1d544af8586804f 0x6f40528d650cbe) (w 0x19429280250752 0x46430080438486 0x11e1e487d51006 0x11a02ec3690671))))) (q (q (q (q (w 0x11e4e98009004e 0xfd420580570ffd 0x9c00480471012 0x9427e4047823e) (w 0x1fec03e87e900db 0x2440180270faa 0x100c3d380470ffa 0x1be3ff83ff0ffe)) (q (w 0xed44ed82210491 0x1fe02f8809088e 0x2762d9847910fd 0x2f24099805302f9) (w 0x1fc04e8abb11e2 0x1bac14a83a5073e 0x14e22188f500b2 0x111c29287a70452))) (q (q (w 0x252202cc05f1012 0x23c203fc1010dde 0xb642a4854b043a 0x149411485b10c52) (w 0x17c404844108a2 0x7dc1848434814b 0x1fec4f287270dba 0x200c2ca84510822)) (q (w 0x2b602f88090012 0x2b406cc077048d 0x20040048803076a 0x362056c05f1012) (w 0x20240048803076a 0x173c4f340d980be 0xe7425f869108ee 0x1e5c0a586cd0732)))) (q (q (q (w 0x184420887fb029a 0x36421c80a51016 0x1efc05680c5016a 0x1e9c02c88010ba2) (w 0x17c404852500fe 0x200c02387fd00de 0x11e01387d50012 0x52c50d80af03cd)) (q (w 0x21ac43d8727133e 0x14942e881f70f7e 0x200c03e87e905ca 0x20041ce83a30faa) (w 0x1661d587970752 0x200402c812d1011 0xf2400485950752 0xfa402f806c80b3))) (q (q (w 0x1494366406d8792 0x1fa402c806d1012 0x1f54004880300fa 0x1ffc223805280b3) (w 0x149420883ff1002 0x14e11480091006 0x1fec029802b1011 0x9c1e487d500b2)) (q (w 0x1dc34d402b808e 0x17c40483b5088e 0x2002023c0091006 0xac3d38047082a) (w 0x14e20187fe808f 0xae01587a7008e 0x10c3f440479216 0x20243ea88030dde)))))) (q (q (q (q (q (w 0x1e9c1fa87ff00ae 0x240138801008e 0xac3fe840b0ff6 0x2601587fd080e) (w 0x264a013c2a30d31 0xae292845500c2 0x14c2021c62b0a61 0x943f4404783f2)) (q (w 0x15e07b81cc804b 0x1494435887b1301 0x18611481ea80b3 0x1b602f8c731011) (w 0x3fa037c52b1375 0x29543ac400b8016 0x21ec08d8af680fb 0x83203fc4470a4a))) (q (q (w 0x149435140a58c1a 0x1b0c61440ad85ca 0x36e5a084ac81b3 0xe5a06fc291118d) (w 0x17ca074c10b0166 0x9ac3f440ed8c3e 0x1c8c277824e81ff 0x662081c8ff10f6)) (q (w 0x24402410585be 0x21ec32081028227 0x57417641038a4a 0xd3208cc2250a52) (w 0x14ac10a411b892a 0x15c445541258a4a 0x169407b87a2825b 0x16943b28877032e)))) (q (q (q (w 0x4c62448190825f 0x51209bc0c70765 0x120c09741398e9e 0x2aec1d68db8825f) (w 0x5261868730828b 0x1a22073c0e70fd1 0x1de43f44153888e 0x5d621e876082bb)) (q (w 0x279a0bbc3971451 0x3e40798cfb0022 0x41c0868b57127a 0x274432d871b0cd2) (w 0x4622780bf0c5e 0x15e411981ef0de1 0x89c21e8bf105ba 0x18bc43b86c1049e))) (q (q (w 0x196c32c866111fe 0x3743f440f3853e 0x3e614f85c881bb 0x196c079844b0c5d) (w 0x1be1d2806e81e7 0x252a0bdc23d0fd1 0x1c020bec5b3087a 0x156416d4183916a)) (q (w 0x1db431187710d86 0x63e05f8226831b 0xb7451181cb046d 0x27ba0c8c29b0ca6) (w 0x4d20ccc6ff0f0a 0x4d622a81990cd6 0x1fa20ccc2b30fd1 0x97c3f4416982d2))))) (q (q (q (q (w 0x6b613187e88357 0x1fa20dec2610fd1 0x9943f440e381c6 0x72e13387e8838b) (w 0x1fa2072c0e50fd1 0x5b43f440e181c2 0x73611d87e882db 0x1fa20f0c2ad0fd1)) (q (w 0x5cc3f4416f82de 0x79615b87e882e7 0x1fa20f3ca870fd1 0x24e43f441eb9516) (w 0x80e5e087e883ef 0x33d2103c3030fd1 0x2d7c3f4420d8486 0x23604687e8841f))) (q (q (w 0x1fa210ac2d30fd1 0xaec3f4421d8826 0x8c61218280843f 0x342058c2430161) (w 0x4843f440d18486 0x8de17f87e88243 0x1fa211dc31b0fd1 0x1fc3f4423d955e)) (q (w 0xf442bc872e80ff 0x208a11fc017002a 0x1d6a120c8250012 0x10a412a4243898e) (w 0x1dc43548767019e 0x9d43598d6a848b 0x34c67685671ace 0x1db4311876710f6)))) (q (q (q (w 0x1d944478b7317b2 0x9262d885a31afa 0x906120805f105d 0x166c2a98ca50b8d) (w 0x14bc478424f862e 0x149443d8d170c92 0x9560f584e684a3 0x9a12bc59b1675)) (q (w 0x112c0374027852a 0x96e14f871084b3 0x200c404807d1161 0x17c404407d9016) (w 0x23fc45a818084bf 0x21ac59186128303 0x2cbc1a7426185ca 0xe741d1888f1106))) (q (q (w 0x3044396821b044a 0x130c17282f305aa 0x111c28542638a86 0x3740de42658a4a) (w 0x4c42d2426783ca 0x9ae00287fe8263 0x1e0a138c35909b1 0x1bc0084275865e)) (q (w 0x7e46e082e88023 0x7e6100857a80df 0xf82037c06f0a61 0xc4c43b89271486) (w 0x10a13cc47f0a8a 0x10e33088bf06ca 0x112c2958a19063d 0x1c240ca804284fb)))))))) (q (q (q (q (q (q (w 0x334443e827c8087 0xe431541958906 0x5ce0b981c484fb 0x262140c4891615) (w 0x232c37940998422 0x2962c980a48507 0x163a020c04119b9 0x127c32e42858522)) (q (w 0x41469e42898942 0x41643d829f018e 0x21e04380e50275 0x412072c39d0ac9) (w 0x4163b887670d52 0x18242b786d30969 0x362a09dcb2f0bea 0x36720f6c6b303da))) (q (q (w 0x187c1cd84a90436 0x1c040b286710c0e 0x22d41c088bf0c46 0x1db42b885b30b6a) (w 0x169408b87670ede 0x3e4067829f0992 0x1d9c2b981d4851b 0xa7c2d28117051a)) (q (w 0xf4c1aa83b2822f 0xde414f813883ab 0x15941c186268273 0x1ac0a2863f0962) (w 0xe4c01a82390876 0x1dc43318b0f15fa 0x188c3b3886b116a 0x1dbc45f8c7d0eda)))) (q (q (q (w 0x2e742f441458b52 0x742146c5af0ade 0xddc5ca41d183ae 0x3043c041d7867a) (w 0x7fc10685e68183 0x36243db41ff8b7e 0x249c447808e841b 0xa7c081408f8a86)) (q (w 0xa862d985508533 0x59418a87170499 0x93633980cf08c6 0xaae19187130e15) (w 0xcf419a801304f9 0xab65ae87fc84fb 0x20d2159ca0f0ff9 0x202a02fc82900be))) (q (q (w 0x20a215bc8091362 0x1d9a15cc85110b2 0x2f842d285711422 0x22d443d88628577) (w 0xb4e00187fe8593 0x4b45b342d98ffa 0x22d430e83b2825b 0x4b403486bb0d7a)) (q (w 0x4b65d583a5073e 0x434278873b0cbd 0x8a403282b509f6 0xb8e1d58d96856b) (w 0x21ec3b886c30f39 0xbb63b788bf0ece 0x6f20dbc1b70fa9 0x5bc3ea42f38b1a))))) (q (q (q (q (w 0x23606e808c82df 0x1f520dec5890379 0x7bc37441b38366 0x1b0c35482d7031e) (w 0x2c3c3688771006a 0x2fc14e85a515fa 0xbd6227897c831f 0x5141e581d1037d)) (q (w 0x1ff44f184ad1386 0x1dbc1f9886b117e 0x2e7c2d487fb0ece 0x20041ee85cb004a) (w 0xb44038803071a 0x10043fd4145851e 0x20040a287a7173e 0x201c29a8523071a))) (q (q (w 0x159a0a2c28f005a 0x11dc30585410ed2 0xb0c1638523028a 0xb042cd82d10b7e) (w 0x1dcc147802d100e 0x23c42a0815e828b 0x12b423b847d0c16 0xe7c1d288bf0c46)) (q (w 0x16a45bf876f0eda 0x10e42df859b02bf 0x1ffc00283e8837f 0x183c40081bf03a3) (w 0x2d4446a85e9100e 0x182a0dfc28f0b7e 0x188c2b3854106f6 0x16fc0a285a90eda)))) (q (q (q (w 0x1dcc16881d10b36 0x2e1a0a2c5230582 0xa6c68888f11576 0xbf40a281be85fb) (w 0x111421d876f117e 0xb1c168815f0b52 0x20042cd85bf0586 0x1dcc16081d1071a)) (q (w 0x2aec2438974828b 0x246c112869911e2 0x111421d85a90da2 0x1ff40a282c3058e) (w 0x1dcc0e8838d1002 0x2b5c478415f8582 0xe7c1d282c3117e 0x16a45bf870d0ede))) (q (q (w 0x1e3a0dfc2250436 0x1dc43b78663117e 0xb463fe88070b42 0x23f43cb81470119) (w 0x148c6b283630faa 0x23625281e5074e 0x2f2a17fc74f02f9 0x3dc241820106ca)) (q (w 0x9063af82408607 0x97a090c121040d 0x3ec12f430586fa 0xc2623f872881f7) (w 0x13fa0f6c1f103d9 0x10f404e43138b32 0xc56295845c813b 0x8fa0e7c1cf1af1)))))) (q (q (q (q (q (w 0x130c1ed423f818a 0x8be11787d48637 0x1f520b4c1690fa9 0x147c3ea431f8a36) (w 0xc9628887d48647 0x1f52194c51d0fa9 0x8b43ea432f8a2e 0x1e603c87d4845b)) (q (w 0x1f5203dc07b0fa9 0x1c43ea407380e6 0x5b60b687d480e3 0x1f520c3c1870fa9) (w 0x62c3ea41898312 0x5ae0b587d48317 0x1f520b8c1710fa9 0x69c3ea41a5834a))) (q (q (w 0x3fe07f87d4834f 0x1f520d7c1af0fa9 0x6c43ea41b5836a 0x64e0c985208363) (w 0x2afa079c29f01e5 0x5bc2734339887a 0x4bc3898302867f 0x1d9443b87710cc6)) (q (w 0x4be2d2876f117e 0x1d9c43d874f05d9 0x1dbc45f84b306f2 0x16ec4f3836685db) (w 0x228441943038636 0x2c4c01b8d048697 0x1dc400a87e4869b 0xa742d2818f15fa)))) (q (q (q (w 0x11d4145418f817e 0x1d041e3434f8aba 0x111c60f43538f22 0x14ac29282f086ab) (w 0x5c417c802e85e3 0x3962a280e4805f 0x90217cc0f70f51 0x3461ee80d1000a)) (q (w 0x223c0e88aa11011 0x9061ee85a10eca 0x35ba1acc0051019 0xfc08443638536) (w 0x24bc1d343678072 0x31c1f9881e86d3 0x21ec6d9825086db 0x5b40e5436f8a4a))) (q (q (w 0x190c0d940e181c2 0x5541a44377836e 0x5560bc852b098a 0x200c3d389e502b1) (w 0x26c02e809682b3 0x150462d856b0422 0x11dc509809480bb 0x2b5c3898b9f0c72)) (q (w 0x8bc0f440978eae 0x25a044c16b0112 0x31ac3cb807900ba 0x1db436188bf0c46) (w 0x16a41d487710ede 0x166c40087fb0ffa 0x1762cf86190b7e 0x20043fd82b30255))))) (q (q (q (q (w 0x14dc0b584e480f3 0x77c0f181b68137 0x1e5c0ec809682d7 0x1b0c45f8623028e) (w 0x1dc43b7876d00f2 0x1fec3fe85a900ba 0x167c30c85bf1002 0x167c30c81d10b36)) (q (w 0x10e411e880280bb 0x79410e808d02de 0x1d9c3b680790c46 0x1fec3fe85a10752) (w 0x23647e859f1002 0x1762cf861900ba 0x20043fd82d10f4d 0xa2c04a40978b3e))) (q (q (w 0xc1c01d41478cce 0x17602e809683b3 0x18e456882c10129 0x2e7c3ab8ad708ee) (w 0x1dbc36188bf0e26 0x1fec3fe85a90ee2 0x1760e8880100ba 0xab413281171005)) (q (w 0x1fec3fe8809100a 0x15dc00d405d80ba 0x1a4c5d2824d0ce6 0x200208ac11511e2) (w 0x4aa02ec08d00ba 0x200402e87fb055a 0x236064834880bb 0x17404b40c98e1e)))) (q (q (q (w 0xb04328870c80bb 0x166c24d838d0b9a 0x189424e41179012 0x78e2df860f0b9a) (w 0x45e02e811705b1 0x64410d8b250229 0x1aa43618245186e 0xa843b289270ee2)) (q (w 0x21ec45a8491053e 0x45626485a90ece 0x201408a81031005 0x45c2d48767053e) (w 0x11ac0f181588207 0xe3416082cd0f7e 0x4562cd88090c1e 0xe32081c1030ff5))) (q (q (w 0x1dc436188091852 0x7542b241178b52 0x179421c81110a46 0x236c0fb83750a82) (w 0x183c2df8293062e 0x1db431186631012 0x22d408b828f0f4e 0xff42d487710ece)) (w 0x40e081805d05b2 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,8120885333),(2,139102516093015),(3,25389360799403214108672004),(4,2040039),(5,10201784453),(6,1387155418434150425),(8,309514329667063479201312251929),(13,762659319474213650280250245124),(15,1031444175261311109),(18,8412152194057900466201),(19,224858516987950),(20,1481734860644581396),(21,4612140928723895689241),(22,1148557009912176828),(23,623991905946883397698356027432),(29,1477231810236194886),(32,2619698892536864374823),(33,8701463236109806903755291890991122),(34,126455515504777),(35,871594417076403652993963204628),(36,13825794191),(38,9076870068535266394247),(39,9371648620262064889941),(41,16711360598),(43,3579060207452598640665),(44,1878069770868719652),(46,77077507511629394467561512),(47,1144053407936053374),(48,1657393389731881001),(49,14361501719),(52,11806488217659478999093),(54,1531277205459083284),(55,871594417076403652994768642073),(56,110510113611816),(57,79723788017704),(58,114852565035852490252918857),(59,4612140932572992127049),(60,1008922878186586233),(61,110510650499112),(62,9372081021901788119108),(63,1032497608812508673511202136116),(64,495449290224156720),(65,115465550426990251707187236),(66,15089778950056423038980),(67,66497856775238581174181940),(68,71335072812820728521039912),(69,9335083938325132976273),(70,405366852517576753),(71,1860056472005099558),(72,3578997139463481761797),(73,16040190086),(74,222122824155189),(75,1008922878186553465),(76,7674498634683864121393),(77,9335097462319832473640),(78,563009333559517271),(80,20605001558681801257884886238576558084),(81,1657394488773574697),(82,1148557009912316124),(83,462801134689114191975733178832622197071876),(84,495455339148984400),(85,16980582601),(86,4686036000207159337033),(88,9334737104521325355032),(91,1071983720276877513),(92,27203967239142594794635270),(96,484618588364562009499214416022656036085785),(100,11806479206610792710202),(104,9334737114967692730421),(105,572025880273846332),(106,1612345298024325127),(107,8458012418422933911043585872134150),(108,29059702844),(109,4685968444013859799102),(110,86321931657268),(111,279255616047169556),(112,6936804518167793008680),(113,117108257234996),(114,1657384043413102665),(115,117108525670452),(116,119996218102225134472577045),(117,10367534088020646502422),(118,30226466282644251840389124),(121,84931650977870220683026452),(124,563000536660877332),(125,53332153114649),(127,136901613223976),(129,631418941092492056732264734760),(130,113949818819322040797274137),(135,153937466564628),(136,85772108210197),(137,2039910),(138,69291181851875675871676704393960005685),(140,495452590638014509),(141,69825901289545),(142,911230263721344437423969009705),(143,16711852056),(144,1139547609217867828),(146,812186593374775202268605653062),(147,3394583755664736288773),(149,66526963793993),(150,2576138395792250636901207370833940),(151,4612231007314452774937),(152,8523817057),(153,1842018978516606982),(154,4612068857383009550348),(155,841883854916015369390572085273),(156,114859759342599132108431413),(157,520010942184143744762766819401204899364908),(158,495449291633590320),(159,1261060126694121492),(161,16711950360),(162,1139477231882985533),(163,792297645033179350894720892932),(164,124832438024648248009498664),(166,4612140928723895656465),(168,3579082725447514112020),(169,69827377766485),(170,51177813408817849838684585882103726086),(174,455615737116792044564228309044),(175,1139527262078214207),(176,15385071001762416197637),(179,108209708004949294739423255),(180,95118829191208),(181,8744801627218558124072),(182,90718635196456),(183,125905154768936),(184,125905155432488),(185,8449455560357066211380),(186,563003285842878534),(187,119996218102225134472544261),(188,4612176960270029504558),(189,12013690932),(190,563003286044237884),(191,62644859323837021561507459522722603028),(192,15384998935372755279892),(193,15385021453372368724041),(194,1324114368627269641),(195,96218475716648),(196,127005338427432),(197,127004801294376),(198,1697926884883038256),(199,66524010487833),(200,114859760166774358537576493),(201,1049465172316979241),(202,563003285574361113),(203,1540282755445891091),(204,103915459944500),(205,436900845800882217),(206,14295441480),(207,631419243840523382536120090759),(210,101716034101288),(211,128104313167912),(212,3579060210201847570461),(213,846777896962129972),(214,828760198978109492),(215,8560118009300832780328),(216,8560081975006121230376),(217,8560118003803140194344),(218,8560118009300832550952),(219,8560118009300698333224),(220,222122824687669),(221,124825391345890243593314313),(222,1130506872912248884),(223,4464548965584806051889),(226,846774597487591476),(228,1819524074754777141),(229,846777896022474804),(230,12550823988),(231,4021795574921199829041),(232,16980295801),(234,841883854916015371039973515284),(235,99135643833551885590626312),(236,1477290085426241609),(237,15101239320),(240,103916399468596),(242,139100905775156),(243,1022420481855488052),(245,1022418281489924148),(246,14094924830806597050415),(250,14020088496555383365692),(252,103373488217656165558485017),(255,5192928284428498097129128608366645),(256,188022595969049),(257,86321663098932),(259,1153060607123234868),(261,1148557009912299708),(262,11807051197846651215896),(263,455599717853449881056681992244),(265,881516674855433495610571014148),(266,611612505554079163135789662260),(267,217707195015209),(268,21475221521),(270,9334881253798960111668),(271,1139511871331786804),(272,436899197473169428),(273,1121522209820368993),(275,1441321209106374676),(278,97318524297256),(280,860291444220592181),(283,70126147164364874680680500),(284,1603340847749865477),(285,70126147105804338179899444),(287,102770058244427991996243973),(288,8523817047),(289,1040457421494190213),(291,16710893640),(292,572025880273862764),(295,1148557008704381143),(296,1032479775422495258170081263660),(298,70126147029240944149037108),(299,9408839394920943370390),(300,68725986926652),(301,69827377963061),(302,28412966764657727445843988),(303,8322211925),(304,126035128835753815359070244),(305,38387379733410690221285438),(306,4612149944720854523977),(307,9334881261495541506100),(308,56494725369673081465992047972109565956),(309,139102583955577),(310,1261054628464893974),(311,38085258954455229361668140),(312,520014602124716410714799112222355755745341),(314,209463475404887),(315,562997787881807897),(316,1860043277463117903),(317,123324010841229073163264048),(318,123624766480036293507194898),(319,138554371514557),(320,210015244525627),(321,4685936918816468205648),(322,169328750534676),(323,122112871430319654238846982),(324,9408979018605093707991),(325,222652312633348),(326,107603732989098573951705156),(332,1878069770868924469),(336,1711436583985127484),(339,7647077554179324191286885519400968),(341,871547570167781334698093297708),(342,138552692973661),(343,15101239368),(344,66526963794007),(345,116558702321757),(346,3800466168482948653076),(347,1711507513289834588),(348,76776087659374498952945689),(349,4612231013362102345796),(350,175926021685265),(356,15385147566806989971524),(361,14362288213),(362,4685959440113609506864),(364,14363033721),(369,202317387866129),(372,1842001386330562566),(374,13909408034863113273404),(375,11953981098307493601284),(376,11954053169645426876420),(377,1022420481855356980),(378,4612235510913610252317),(380,900803494196871191),(382,871539107428789608664866922542),(383,1711436584387829820),(385,517288687163702196822908544429786602291204),(386,436900846740611092),(388,436896997912944648),(391,959350841390407767),(393,5172633488774476053746941877870742),(394,812186593374775202268135866417),(397,13209129821303329726471),(398,812187196989031197201966637124),(399,136904835899432),(401,136904835670056),(402,128108608659496),(404,128108474212392),(407,128108608430120),(409,436896997979660308),(411,3579082725447514095624),(412,193522435891291),(415,8560320698773867495464),(417,544983388566921241),(419,222105442885678),(420,224306412503116),(421,9298122853297182154777),(422,7261795915662864304941758050148359),(423,122416283436329223074136068),(425,1927610466415919174),(426,14020088505352818696245),(428,9334953287748799856712),(430,9408884439714182652111),(431,69825498357789),(433,175926021627949),(434,153933305790469),(435,1261046930004410375),(436,76473708738658526425481373),(438,67707778903647234107318293),(439,126035128835753815694491692),(440,102769504914180970155024393),(441,12986944728737325309961),(443,70126183868674899044253736),(445,140202699579596),(450,216055242866692),(453,3726679198787932069917),(454,1148557008301646014),(455,3579073718797545291780),(457,7140250064340636100043042510282772),(458,9445881522749001294014),(459,1787969185918369801),(467,9335169523762027266236),(471,32644797613789417134792777),(472,15053106167432971141196),(473,841883854916015369390571855892),(495,37480131907821365579317276),(497,4612231013362706186300),(498,1540298698364862486),(500,16980295892),(502,70126147164364328548991125),(524,16711950420),(526,69827176439900),(530,563017580701925422),(531,3800466180030908145686),(533,7379260634969089433685),(534,8377269068686499480202566817071126),(536,31133049917337438513209366),(550,1139533865389334624),(553,1035951073020338263),(557,15385039467770273890324),(561,1787975784867209222),(563,1603338098971279396),(566,21475876924),(582,9408979025202096079020),(588,8523817001),(593,6896712540378950556703518051475476),(597,12986944727639021772873),(613,222122824687676),(616,138551150108828),(617,96724396128683970884083737),(619,1711436585126076507),(623,222105442828317),(628,15033163863),(636,10330352335408188260359),(638,16711868512),(642,1071984270166769830),(647,1040457422434017446),(664,1837662170403053655),(668,14942101404230292127748),(686,1824004580007124998),(692,84627943648308485461057558),(703,76171071383307859187179668),(705,7261357683377394186456381602086956),(731,31133234447846166000902212),(733,1612464595372122159),(737,15975119085003753037832),(743,423386198627786759),(750,3481929),(759,37782326446705681499455508),(760,9371513496330056687701),(768,16711852128),(771,213858904293420),(772,216057927548972),(781,1261048031395127301),(782,3449113),(783,213861052039244),(784,3579082725450735730696),(785,3481969),(786,9445872513899338244253),(789,224851335888900),(790,1585335794821341257),(792,463924093772177430),(793,436896997912944662),(794,1720444882952634419),(795,176478864670768),(796,222657145061452),(797,436899747228958790),(802,32644797613791066871996489),(803,309514329667063492947154116668),(805,31133418946815949248544841),(806,1387137825308483604),(807,6004316229888901275515296751599620),(810,1564845),(811,193520556802065),(816,3514649),(817,3547417),(818,3318043),(819,283750967458062340),(822,28412966764657727714304022),(823,3547423),(825,3252517),(828,3350821),(830,3252519),(832,2951807853050911178760),(835,436899746289336328),(837,1261055729318830105),(838,3547433),(839,563003285104361501),(840,1783494178157273166),(841,217707194990636),(842,108211479504872670568833097),(843,222105241501740),(844,224854020571180),(846,1589839394113216572),(852,3547445),(853,3252549),(854,572017632325795902),(855,3252551),(856,486432744382365744),(858,12544348973407935283220),(859,1585320400316342301),(865,3547457),(866,26575626284),(868,3318085),(869,3318087),(871,13578406989543475290157),(872,8120664112),(874,12101424440460393521157),(875,37782916796577930048872468),(879,1657385143260422217),(880,3394583752915957219336),(883,138548934582325),(884,762589200042650530362150666244),(885,486442092244631600),(886,31133160651856074234175506),(887,68726255165481),(889,210015244574814),(891,983023526799527498958405967942),(892,1860056472005165118),(894,15384967400829044949012),(902,8120680508),(903,11806479206610792710192),(904,8523817020),(905,193520556695625),(915,15385147562958229413908),(917,9445881522749001416890),(921,3800466178930859647044),(923,117106310848599),(924,218254736023556),(926,26105864236),(927,3481959),(931,270238519308501000),(934,37480131907821365780660252),(945,222657480679500),(949,4612122919273994035229),(954,8120680465),(955,83021248274452),(957,106691504051670805972721673),(958,3800466178930926551087),(963,563000536660877337),(964,1585335794821365789),(970,3579051196404717559828),(972,1585320401457242185),(973,11806479206610792710191),(975,4464575984433589985302),(990,213856219611140),(1015,3578997151558109806600),(1040,21475229743),(1065,12618036868861838114889),(1066,12618036870511105556559),(1068,563003285439946777),(1069,2892057),(1071,69825498415157),(1077,3416421),(1080,3800466176181677662233),(1081,1540284404713701401),(1083,3383639),(1085,3416445),(1089,1720444884832018494),(1095,3383679),(1097,1387154318519672857),(1098,1148557009912430812),(1099,1612349146651205702),(1100,84120693276744),(1101,65976335400984),(1104,69827109249049),(1108,9335097462319832735945),(1110,4686022490508124471376),(1114,3416405),(1115,1860056472005361702),(1116,3448953),(1119,3514721),(1129,29319919527918515213860884),(1131,10268344392),(1142,2891897),(1143,226505905651792),(1144,3320765255823988736044),(1148,21476401200),(1149,69825498521641),(1150,101715093651496),(1151,3416373),(1152,2793781),(1157,16711360596),(1158,9445881522749001547966),(1160,3579082728199984545812),(1161,3514709),(1162,1148557009912398008),(1168,8120680496),(1171,3383655),(1175,139103053660317),(1179,3136320334185749331972),(1181,1387176308752285716),(1186,21475328041),(1187,136901614051380),(1188,136901613223960),(1190,21475328017),(1192,8560320698775009566884),(1194,175930249445405),(1195,3137879),(1199,3449161),(1201,3579091732649990471688),(1202,9445881522749001547998),(1204,96724396308848297212452889),(1207,3449129),(1208,208915598639163),(1214,4612235510914415722556),(1215,178676679950412),(1222,9335160511064274591891),(1229,3579082721599223398408),(1231,15385071001765033975876),(1236,270242367599198228),(1237,10920927384338698674214),(1243,16711852118),(1245,4612172460519632535612),(1247,15301845101),(1248,193520556802121),(1249,1585320401457291293),(1257,16711852104),(1259,3514697),(1264,12101424440460527869977),(1266,125357748035653),(1267,218254266122244),(1273,279249566853939220),(1281,1477234008990990344),(1285,684615869347307573),(1286,3726679202636424093766),(1287,85768417288277),(1291,37783433354950489835978772),(1294,217709342736460),(1297,1711436586065690677),(1298,1711436584052219964),(1299,15385147558010427047996),(1301,176478126571600),(1304,193520556761168),(1312,10920801280799883444249),(1313,1612349146651058246),(1321,1535771458297954312),(1329,32644723813290777401393160),(1331,15237474527328594370598),(1344,1035944471051493460),(1345,1035945576267300947),(1353,1612349146651205670),(1354,563003284903239740),(1355,1612345298226036774),(1359,954848893111279751),(1361,8523817008),(1362,16912711741),(1368,1711436584052031547),(1373,224306882363473),(1374,1139540462862303411),(1378,572010485097603134),(1380,9408965508355497582782),(1381,1585336894333083677),(1387,193520556793941),(1388,153937332346899),(1397,111230621286068629181153360),(1398,193520556802125),(1400,1585335794821406800),(1401,1711437685778587708),(1406,66522131365896),(1407,66522131382280),(1411,2515249074903823188992562502352900),(1415,66522131382292),(1417,1612345298225651719),(1418,990910129817288852),(1421,14021128846212858257453),(1426,21475860539),(1432,871594416043331936725246484505),(1435,222105241526313),(1436,21762140573662811898560516),(1439,279256163923705876),(1446,1824027674583752780),(1449,1657393389127729200),(1450,1585335794821480533),(1451,1585335794821480477),(1457,8389361709),(1459,3579091739247865643028),(1471,66526963794000),(1475,193520556703823),(1476,881501563282706316697627066372),(1483,31133418946813199999639560),(1487,66526963810377),(1489,59380138213393),(1490,1612345298024783945),(1493,495449291499372592),(1494,30528956027997586645917716),(1496,37782510954696409709248534),(1507,1720444882952806479),(1508,1842020078028251140),(1513,12544240884268099248148),(1517,68727597416477),(1521,13023838211936606199833),(1525,9408884439714182586569),(1528,175930249560117),(1529,8781695141208057897161),(1533,8707908163812835532964),(1541,130307430326444),(1544,4058770140507771895876),(1545,8120664105),(1549,138554371571901),(1550,202317522141225),(1551,1711436585126035509),(1555,4685968444013859700798),(1557,193520556802135),(1563,68727597342768),(1564,68727597342761),(1565,9445746363622755115089),(1568,1441203012210237461),(1577,108209708004949294739423238),(1578,1842018980395655174),(1582,13134536697925339783204),(1585,4685909894469320687636),(1589,111234163051921928396480529),(1591,1148554809748234424),(1597,15906668685),(1598,193520556744781),(1602,1878069770868924493),(1606,11363649242107861958661),(1613,1540278906014343187),(1619,1324083581899038729),(1623,12618036865013211799574),(1630,202315508604967),(1631,911161349673182041492402323532),(1638,1022438075987951764),(1639,153937466564616),(1646,2140029502325107515398),(1651,136905774579814),(1653,954848886466486293),(1654,1697926886695206991),(1661,1783478785128718412),(1663,1540282755446358041),(1664,1540300897388216345),(1668,12101528030949210136644),(1672,224854221955118),(1675,1711436585126027349),(1684,572013784035156041),(1686,563005485268770889),(1689,193528878342217),(1691,108211478923908318638039113),(1693,572025879065829446),(1695,32644723813294625893433412),(1697,4021845121114304888878),(1709,210015244632123),(1713,12101424440460393652249),(1715,1711436585126060123),(1718,1720444885033345118),(1722,1657385142253649997),(1728,222109872152620),(1742,202316515500080),(1748,66526292156436),(1753,208915598770235),(1768,1387164214124453908),(1775,1333091880732368901)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753257 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e9202ec3fd00b9 0x16c33341178aea 0x1b4457e8b0f044a 0xe5c57f41598e1a) (w 0x8940f1c6670d26 0x1b4459280c5058e 0x1b0c56c81590e1a 0x1e9c2d487710cc6)) (q (w 0x2bfc07a855c83d3 0x198c56c839715fa 0x1a5c0fbc5a90ee2 0x1a4a117c2c70d8a) (w 0xb6c10d869703ee 0x16a43b886c3045e 0x1e9c0f482950546 0x1fec169810300ba))) (q (q (w 0x2cc06181e280bb 0x56416182c70322 0x21ec3b886a90d86 0x1ff2081c5a30ece) (w 0x566200805d80ba 0xb720f1c39f170d 0xb1c16182fd011a 0x31f40f18639012a)) (q (w 0x22fc56b87710d86 0x2ce20f4c5a90ede 0x8fc01a86670eea 0x2bf4587822715b2) (w 0x1dc435486630d86 0x7de2d48767116a 0x1ce459c82190d25 0x3411f8ad901ea)))) (q (q (q (w 0x22d410cc0c7044e 0x1dc43b386c30cc6 0x31c2d28afd161e 0xcac2d287710d52) (w 0x1ff402e81590f4e 0x14dc044415985b2 0x30ac1ab81f88113 0x21dc3b886631462)) (q (w 0x168c3b788bf0eca 0x1b440af81be845f 0xdec564415f8e1a 0x2240e382050412) (w 0xca40b781b10116 0x314a044c07b0b7e 0x200c261831b0632 0x137c13987bf0112))) (q (q (w 0x2484108821b011a 0x1abc0af828f028a 0x1e5c31c8a1d0cfe 0x31ac63e8ad703c6) (w 0xc19587a71002 0x1d9449387710cc6 0x1db4311876f117e 0x22620085bf0b42)) (q (w 0x4444e184a316fd 0x22e3d387bf0566 0x20240ac808900b9 0x7140bd800e8113) (w 0xca40b78031005e 0x314181880304d2 0xa3c03d80af016a 0xde4176879703aa))))) (q (q (q (q (w 0x2bc45aa8c7d0cae 0xcac3d38801055a 0x22d43b886630d86 0x1d94493876710f6) (w 0x172c2d0876f117e 0x56402e80890802 0x172017c2d9100a 0xff43d3405d87f2)) (q (w 0xbe02e802e8113 0xa8450e852b0bb1 0xbc16c405d8d22 0x21ec51286b4805f) (w 0x1ff205ac447116a 0x7a4400402f805e 0x141c1938092818b 0x312024c0490a06))) (q (q (w 0x41408a40898112 0xc942d487670202 0x200c14c81148127 0x24c2d487670202) (w 0xb64062802f0112 0x3c0b882428113 0xd440e383c3131a 0x131c19788a90136)) (q (w 0x24e28781890316 0x31404483f905b1 0x31650588008113 0x5a40d3819f001d) (w 0x87407082f3039a 0x79406e8267043e 0x224017807911fa 0x71c2aa804c820b)))) (q (q (q (w 0xbcc0e68169001e 0x99c10f821d01c2 0x23f42cc81e501ba 0xbc404810500f2) (w 0x24a026c0970112 0xcbc2cc84c717d6 0x1241cc809880f3 0x148c63d85650ace)) (q (w 0x2fac2a0892f074e 0xcbc2cc859f17e6 0x12603c807b03ca 0x12c456c8239071d) (w 0xfbc1d384770a46 0x3bc01a84390876 0x167c5878afd0726 0x22d43b886631002))) (q (q (w 0x1dbc45f876710d6 0x154c1b440938b52 0x69426a85050a46 0x2bc17981c5029e) (w 0x16342c584c10126 0x79403c88030092 0x31f4635808b0f2e 0x22d443588bf0c46)) (q (w 0x1d9c3b7876d0cc6 0x20043d385a90ee2 0x2242cc859f0b7e 0x1342008321065e) (w 0x200a024c809005e 0x13640087fb041e 0xfb41b58c1b0395 0xc940b784e509ce)))))) (q (q (q (q (q (w 0x172c47e804d098e 0x124044802f012e 0x148c16f82ba809b 0x131c0b784e509ce) (w 0xdbc6b3879a80f3 0xe945aa86c310f6 0x23b43b88767073e 0x26fc40185a916fe)) (q (w 0x20041568b6300f2 0x124026832f0b96 0x6aa024c089005e 0xb7c164404d839a) (w 0x74440440798a46 0x12602482d88117 0xbc024824f1011 0xb3c00583128127))) (q (q (w 0x17141e181b111fa 0x7040e181df02d6 0x14fc1808023003e 0x1394273835d06d6) (w 0x126c263832502de 0x224024824f07f2 0x75c30f400b805e 0x740b1867106e2)) (q (w 0x98445a872713ae 0xf8c3b3876f0546 0x11441fe87a70b52 0x22e43bf8d1700ea) (w 0x27943fd89bf1006 0x124044800b07f2 0x200a005c2d90126 0x1e9c3fd87bf0056)))) (q (q (q (w 0x121c225808c803b 0x2dfc36882c30842 0x7e1d4870d173e 0x8e14f81030e19) (w 0x134a005c00b0ff9 0x198c36182290c9a 0xae2d487710d52 0x1b0c609814505b5)) (q (w 0x202411485a90ee2 0x78c598402f8016 0xb1c0bc404998fa 0x18142d785d315ae) (w 0x2dfc160847706f2 0x8a42cd82db095a 0x1dbc45f87710d86 0x16a43b3887b12e2))) (q (q (w 0x2c2cf8619088e 0x25a2017c02f0b96 0xbc40040758452 0x1e9a044c3fd005f) (w 0x198c361880900ea 0x5ca03ac5a90ee2 0x79c1f640938332 0xb041c68074812f)) (q (w 0x1dc4361822905b6 0x2c01780890b52 0x2bb2005c0030ffe 0x2c3fe402f8896) (w 0x7cc030864e8017 0x19e40138ddf03f6 0x1b4429880470546 0x198c361822905b6))))) (q (q (q (q (w 0x1dbc45f87710d1a 0x11e2d4876d0c46 0x612030c195025d 0x55c4d581a303e6) (w 0x22614b8ab080eb 0x35d204cc2c30555 0x4fc3058b070a82 0x10842df85cb0582)) (q (w 0x76450e40dd88ee 0x386077873907de 0x8dc0d8804b04ad 0x138404f830709b6) (w 0x1c01d8c0b09ba 0x2bc6208b07162a 0x2b2432a80e1020e 0xe9c29185650a82))) (q (q (w 0x1c3416d828f0422 0xf242cf871301ba 0x108421c85bf0b96 0x275c3b886630d86) (w 0x1db4311876f117e 0xa9c02d805500a2 0x2c1df8b9f08ee 0x20041d485a10b36)) (q (w 0x12e592808c8077 0x41a028c3f30015 0x37407080950a72 0x1084153805500b6) (w 0x166c5cf89c10752 0x198c361800b077e 0x1db431189d70ee2 0x16a43b788bf03c6)))) (q (q (q (w 0x32659280c8813f 0x2c3c06ec0f1028d 0x1dc435486c3044e 0x43407a805b0b52) (w 0x16a43b88663161e 0x7bc316809881c3 0x30dc0c882d70ff6 0x21ec3b886a90d86)) (q (w 0x16943b788bf0ece 0x113c1764099853e 0x1dbc45f82a516ae 0xfcc04f87fa81df) (w 0x2c1fb87a70016 0xa7c00f409f9002 0xfcc40087fb1012 0x2c1f8809f0016))) (q (q (w 0x27e1fb87a6803f 0xec4e041038016 0x16a43b788bf003e 0xfcc40087fb0206) (w 0xbc064401f8016 0x2e7c21081e31012 0x22fc3b886c31382 0x20043fd85a90ede)) (q (w 0xfc400f800b07e6 0xea408e401f8016 0x1dbc45f88090b7e 0x7c2d3876d0c46) (w 0xee00583f30ff6 0x1b4416d82c7004d 0x1c4c1a48639166e 0x1dc43618339164a))))))) (q (q (q (q (q (q (w 0x169c3b788bf0c5a 0xbc0f1870e8193 0x1b0c017c3390452 0x16a43b788bf0ee2) (w 0xfc4400803b003e 0x2e7c400401f8016 0x1fec00f849b08ee 0x13c414401f80a2)) (q (w 0x1b7c1b080688077 0x1461af87c2809f 0x37a051c3a90145 0x191440140df8466) (w 0x148c23b837b0c4a 0x29430685bf100a 0x201c4058009112a 0x40e22388090872))) (q (q (w 0x22d430e823f0219 0x1aec35e873911fe 0x2874046809513e6 0x25606380df0c72) (w 0xa1c06b815b04a5 0x1aec07a873911fe 0x23c468882dd1352 0x2aec31c8a1d011a)) (q (w 0x1ab206bc0c7073e 0x201c00488050a86 0x37e08182cb0752 0x201c07ac3ff0ff5) (w 0x1aa411340df81be 0x153461341038d86 0x2432082c4850736 0x12c42a0872501b2)))) (q (q (q (w 0x183440683a90152 0x148c23b828f07fe 0x20a444a80a50416 0x37c3fe40d98b2e) (w 0x8c206fc80707ea 0x18341bd81ff0a76 0x2444a80a50416 0x14401d41158b2e)) (q (w 0x201c5078439022a 0xee40383f501be 0x1ce2028c0e9167d 0x287402880f102ee) (w 0x1b0430e88bf0e26 0x14614f8bf10d7a 0xc2c07286ab0629 0xb74112808d0d8a))) (q (q (w 0x1c7c361895f0c46 0x37e16187250e3a 0x12c2072c32509c9 0xea414f805101be) (w 0x5e431b870e81bf 0x121c16382c3011a 0x1461d480df00a2 0xec40383f50559)) (q (w 0x37e18f85ac8077 0xfc65e80b302a9 0x2904086856d1b3a 0x25bc30e86231406) (w 0x1af435f88ff12be 0x1d1c4a2819b0d76 0x19414f82290752 0x3a62e18724807f))))) (q (q (q (q (w 0x35a078c113100d 0xe7c04a82c70586 0x201c01d84fc812b 0x35e2b888828077) (w 0x45642584471045 0xd4a024c8bf0091 0x29208ec8b70082 0x472097c8950512)) (q (w 0x22fc2dc852903de 0x2a409e8c270e32 0x2a62a184b1115a 0x1bb208ec2e70da9) (w 0x318a09ec3b9076e 0x25209fc0c70596 0x51663e84b315ae 0x22d413682190219))) (q (q (w 0x1c6c36186630d52 0x12ca0a2c1450e4a 0x1b0439284ad0272 0x196c330866310f6) (w 0xb9c014811c8273 0x1ba4480834e8053 0x6e416e82250436 0xf3a08ec1810d76)) (q (w 0x196445a888f01ae 0x2e437e40d78cb6 0x59435d848f092e 0xa2c33b81b90392) (w 0x43456c805500b6 0xa0a0a3c29b018e 0x60c47841558912 0x4142b8871b0a9e)))) (q (q (q (w 0x12b406d829b0522 0x217c165841d158a 0x1d429940db8912 0x9bc33d8743068a) (w 0xa7c14d86090c0e 0xb6c4a282c3058e 0x1bac39286c30d1a 0xea447d84b31756)) (q (w 0x1a45e340758452 0x32fa082c3cf0766 0x4143d98543174a 0x188c1e78575076e) (w 0x198c45a8927111e 0x1c6c38c871f0d86 0x244425982e10e4a 0xea40aa41058752))) (q (q (w 0x2401d8823101a 0x4120aac80707ea 0x4161d480c7175a 0x2a4c6ad8cbd0d31) (w 0x249c44786230692 0x1bd437d848508f6 0x150c1d48bd311a6 0x36c3d9415785ca)) (q (w 0x5662e58009020a 0x5540ac813f0f51 0x47209fc8070076 0x35c086814700aa) (w 0x31c00488390596 0x1ebc1fd83f5103e 0x1ebc063812707f6 0x35e1fd83f5103e)))))) (q (q (q (q (q (w 0x2a4c08c85bb0081 0x249c0068543112e 0x1bfc37a86c30d52 0x31c06b82e507a6) (w 0x1ebc408881f1072 0xfd4004803b027e 0x4da06bc80707f6 0x249c17083cf022e)) (q (w 0x1c644888663116a 0x31c1d487250e36 0x20fc40d88291382 0xec06b87b9109a) (w 0x201c1fd83f50012 0x45e15482f481af 0xea414f85b112f9 0x41208cc80d104e))) (q (q (w 0x3143db41058f0e 0x2062062c009020a 0x46406287a90f0e 0x201c1fd83f50076) (w 0x1e1c41e40c581ae 0x3143d7881f0233 0x201c1fd83f50076 0xae441f40c581ae)) (q (w 0xfd406b80c50f72 0x208a062c80707f6 0x85a06bc009056a 0xc4444789e70502) (w 0x27045d586870e32 0x30c05983a900ca 0x24540882301ae 0x41406bc7ab101a)))) (q (q (q (w 0x35a082c00907ea 0x4143d983f501b6 0x8a409640db8012 0x1ea440a8543018e) (w 0xfd406b800901b6 0x36e52983d281af 0x2904326800d014d 0x1a3435488b50ad2)) (q (w 0x30743ae87530cc6 0x207c06380290452 0xfec41c854307ea 0x290c1e740298012) (w 0x196c32c88b5124e 0x29e370810d065a 0x1ebc03280c70052 0x150c1fa881f1022))) (q (q (w 0x241fd80d71072 0xf3c09e89e08053 0x196c32f88b50bba 0xad206bc06501b6) (w 0x20fc40d8829018e 0x31401487b9109a 0xfec1fa80090076 0x40c06e4029900e)) (q (w 0x1c9402a805b0d86 0xea44e08151066e 0xa3c575405b8076 0xb044b282d70a82) (w 0x1b0c31183950942 0x364392871f125e 0x17b42cb860d1382 0x73c16e40c58752))))) (q (q (q (q (w 0x25f417f856f174a 0x22414f8c1f152a 0x1c64361887b124e 0x208c4e087250e36) (w 0x209c1d480c70012 0x16c67580c7018a 0xa440383f50076 0xec0a2405b8f4e)) (q (w 0x201c1fa880d018e 0x206202dc05b0f52 0x16c27e40c590b2 0x8a4074405b900e) (w 0x19441189c1056a 0x150405380d681b3 0xa3c016837b12ca 0x165c086865b0302))) (q (q (w 0x29e06380650c1a 0x19406c80c71335 0x1b0c47c890c81af 0x12cc5d587250a82) (w 0x18341d4822901b3 0x28ac10640db8b2e 0x118c43d805c81bb 0x684188830b0d0a)) (q (w 0x176114829f0fde 0x36c1d480d701b9 0x2d9a06bc00907ea 0xe9404a847d076e) (w 0x165c306822901b2 0x1ea440680c5018e 0x46204ac3f501ae 0x204440f8839014e)))) (q (q (q (w 0xa402d80950f5e 0x2401d83f507f6 0x356c0204029900e 0xa420188068077) (w 0xa41ff88068053 0x16e1fd88068053 0x6da04ac3f91001 0x3042022c1af008a)) (q (w 0xf7c3a6836106b6 0x34044ab8d6c814f 0x972062c3b5092a 0x173c319834905d2) (w 0x131c07240d781ee 0x376079810681b7 0x23ba072c29d0cd9 0x25fa074c279073e))) (q (q (w 0x15b42b581250a8a 0x2e605c85b681e7 0xea4254869d0c95 0xd5436382f0820b) (w 0x3f443d8a270f7a 0x2ec438d80bb019e 0xa7c2238b55060a 0x34a43e040cf84be)) (q (w 0x20041af87cb0fa2 0xa43ff88070012 0x73c3be40fd9016 0x11fc2da84250a56) (w 0xcca086c1171376 0xa43ff80b1017e 0xaf411480668163 0x1ef4160827b0c7a)))))))) (q (q (q (q (q (q (q (w 0x150400b890d0c56 0x34241dd83bd1126 0x257c31188531a6e 0x1b0c3548877124e) (w 0x1c6438e871f006a 0x109c07489630e4a 0xc3414e84830962 0x1ffc2c983a90162)) (q (w 0x3f401488070c1a 0x1c6469980a480cf 0x164c213842d08ee 0x2c618685bf0c1a) (w 0x243e587a101ee 0x19c40380290ffe 0xbe4072406781fa 0x19c3d487c10906))) (q (q (w 0xfa2033c0290ffe 0x19c4038029081e 0xa43ff40679002 0x41423c810c81cb) (w 0x202437383a9089e 0x201c00480e5100a 0x1dec3c440fd80ce 0x329a086c44f0c42)) (q (w 0x3cc65e867d0452 0x299c4af8623143a 0x12c438c871d0e3e 0xea40ba80e912c6) (w 0x4142258447061a 0x1f2c3e7829f0906 0x2401480fd0f8a 0x1ea2074c067100e)))) (q (q (q (w 0xaa4014880f0022 0x1dac44c4011889e 0x20643e080110906 0x19c01480e9101e) (w 0x2ac40440119002 0x2ae008880700cf 0x2aec00c81d30109 0x4d42f783ad074a)) (q (w 0xaa406681a90442 0x4e40874019889e 0x226a042c44f017e 0x4404280190656) (w 0x1ba008c0e50156 0x1af4360861d117e 0x443df4019928a 0x18c21840119002))) (q (q (w 0x39440287fb0052 0x201a037c8070012 0x1bc00880858286 0x44208880680df) (w 0x102c403401180de 0x4600887be80df 0x6e40cb861b0515 0x1c64361866310ee)) (q (w 0x12042e784b10e4a 0x34a43fd40ab8752 0x2c205fc1131002 0x2fc089880b00c6) (w 0x1fec01488070ffe 0x2c603788091002 0x34241de80170709 0x5244af88530cf6))))) (q (q (q (q (w 0xd438c871d10ee 0xea418689630962 0x3363188483017f 0x1ffc089825f1136) (w 0xa40588801100e 0x2fe05f863081d3 0x1ffc058825f1135 0x1a5448640b18052)) (q (w 0x1d441608877124e 0x11dc291856d0d62 0x82c0528895051e 0xea440585930c1a) (w 0x11c407880b11a52 0x8a440387ff0022 0x2024014880101d2 0x97c1f488268023))) (q (q (w 0x4401480a58ffe 0xa43ff825f0832 0x2c6c1374011900e 0x142058c56d03e2) (w 0x2441783c908fa 0xa44078a95100e 0x142074c011053e 0x203c54a80e902fa)) (q (w 0xf244038009105e 0x1460148011053e 0x35c40a40e98906 0x96402888070012) (w 0x4414f80e902fa 0x198c43b81f881af 0xa7c12c87250e32 0x1b0402582dc81e3)))) (q (q (q (w 0xbe406e80b30086 0x2fc07884b1073e 0x964074817d01ae 0x4414f810100a2) (w 0x10e40088070816 0xfc2e1878505fd 0x19414f8229056a 0x244178011101e)) (q (w 0x201c2058029100e 0xfc14f8018807f 0x6640080430022 0xfe01484e90ffd) (w 0x226c00480bf0f65 0xa440087ff007e 0x64403840f0792 0x33ec4af86f6807f))) (q (q (w 0xea44a282590d7a 0x66c377829f061a 0x443ff8113053e 0xa4400803f100e) (w 0x1e9a01fc7fb0792 0xfc1958043833a 0x101c40340198032 0x205200cc019007f)) (q (w 0x4544118a830c8e 0x642e588070012 0x1ffc4008011053e 0x14b41aa404b8052) (w 0x17bc48981650f06 0x146223829f00da 0x224296856f0b05 0x21ec39f83550bae)))))) (q (q (q (q (q (w 0xb8414f87030e0e 0x192c23c83a90b6e 0x59a044c447076a 0x21ec49385d70ade) (w 0xd419d86dd0db6 0x14462a8089195e 0x33ec1a486730cfa 0xb84173847908fe)) (q (w 0xed422385b70c96 0xa7c18683a90ffa 0x2fe24180ce80a3 0x6402880cf901a) (w 0xa43ff88010022 0x9943fe40518096 0xd5206bc0110032 0x35c406844704ea))) (q (q (w 0x6402580510a4a 0xa43ff88010022 0x45403a88148097 0x201c00480190b96) (w 0x643fe40518022 0xd401e805c80eb 0x32bc05d84790172 0x22407c864b10aa)) (q (w 0xea403a83b5088e 0x14400880290ffe 0x20043ff804b019e 0x1d200cc0190052) (w 0xa440087ff017e 0x1d200cc0190656 0x46072801104ee 0xebc03b8c3b1a7d)))) (q (q (q (w 0xed429284c305ca 0x440a14029861a 0xc72008c8070032 0x1a424286cb06b6) (w 0x4ac0558b9f0372 0x275c3b886c30752 0x202c00885a50ede 0x4ac0278b9e8033)) (q (w 0x188c3b886c30a86 0x202c00885a10eda 0x1ce457f40198032 0x30c0598693072e) (w 0x3841b182910436 0x1b0c16587111546 0xd600885a10ee2 0x1eba00cc019107e))) (q (q (w 0x4400c87b90262 0xc7413e86d88033 0x8e01180108097 0x13e008801f0ffd) (w 0xcac00f859f083d 0x12aa00cc0190022 0x16744024051887a 0x661f8801880bb)) (q (w 0x382034c0351051 0x640348011018e 0x6401a88348033 0x13cc02084f48033) (w 0x660278018806b 0x6ea020c00510a1 0x904008404f8aea 0x2a034c0191016))))) (q (q (q (q (w 0x1a400c80110e6e 0x333c027879e8033 0x1dc4331876501ee 0x201406d8802809f) (w 0x66011801880d3 0x1e9a011c18f0021 0x4c400840198032 0x1ffc00f880a80eb)) (q (w 0x214400f883280ef 0x120c1b9810a8113 0x18e2055c0f710e6 0x1adc5658b4d0f32) (w 0x112c0fa83348173 0x2dc40140bb8742 0x2de3fd88050ffe 0x58431a848f1a85))) (q (q (w 0x1d9c3b886a9191a 0x442d48765111e 0x504019810a817f 0x2fc39c40338e72) (w 0x198c08380b70596 0x16a43b886a9050a 0x2fe2a485410022 0x1ce42fa80151275)) (q (w 0x198c0838afd0596 0x1d9444787710d52 0x1a4c05f80110b52 0x16a43b886a9050a) (w 0x123c09140bf8022 0x1a4c04180338066 0x11b416582910496 0x6e4332828b016e)))) (q (q (q (w 0x1dc433786630d86 0x1d94447876710d6 0x30c05980230b52 0x17e2041c011017e) (w 0x19bc33182cb0066 0x223c2a08d5b0ee2 0xa2c00885a90eca 0x356c34b86930cca)) (q (w 0x30c05980830a82 0x1d944478023017e 0x4403b80110b52 0xce10d88208047) (w 0x16a43b886c30046 0x2022011c0110032 0x8e008802301a2 0xa6c11286d10021))) (q (q (w 0x126400840238046 0x2ce03a80768107 0x2fe00880b787ba 0x17a067c08b0021) (w 0x2fc067405f8016 0xd9c1a68a96817f 0xb2c04740cf818e 0x314c2a6831881a3)) (q (w 0x337406840d7806a 0x1dc435482850002 0x600885a30eca 0xd9c06a84f909ed) (w 0x6c2bb82350516 0x1a5c30386710002 0xa143b289270cc6 0x442d187710d52))))))) (q (q (q (q (q (q (w 0x442d187710206 0x1a5c36580d68003 0x204200dc6090cf6 0xa6c09d40d186da) (w 0x11b454086f3092e 0x406883f10596 0x249c3b886c309da 0x442d18765111e)) (q (w 0xdc54b40d187ba 0x1dc433183670212 0x6c5898765124e 0x1dc435482851ba2) (w 0x168c3b283dd124e 0x135201bc4c30022 0x92c364846705de 0x30c23684c3068e))) (q (q (w 0x1dc436180d1006e 0x442d1876710d6 0xde00c8023017e 0x223c49381ed1545) (w 0x30e00885a30eca 0x33c00dcdd10035 0x31c00680010986 0x641ee80c3006e)) (q (w 0x249c3b886a90cc6 0x4401185a30eca 0x1aa4142801a801b 0x168c3b289270ee2) (w 0x207200dc4c30022 0x44226880f080a 0x6a01bc0111142 0x31c0618001019e)))) (q (q (q (w 0x249c00680370006 0x168c3b887650cc6 0x6401180bf0022 0x361ac880e8003) (w 0x20fa000c0830001 0x6e00f881b07f2 0x17c22684050019 0x42006c0110036)) (q (w 0xac00680c703ee 0x2fc000800d018e 0xd2a000c0110032 0x4441e881907f2) (w 0x3600080750032 0x4006822f0111 0x20f200dc0110046 0x6440c801b080a))) (q (q (w 0x400688510016 0x1dc00840018022 0x6e0058828801b 0xec2011c32917f5) (w 0x5e4511402b8896 0xe41f383e50926 0x86c39e863d00d6 0x4c61b819105ae)) (q (w 0x2c9408780f70402 0x21dc3548663199e 0x25343b3887b0eca 0x442d287710d86) (w 0x4e0008019053e 0x34000825b0021 0x30e4008400d8026 0x63d38001001a))))) (q (q (q (q (w 0x4006c3fd0ffd 0x102440040139002 0xb6400840198002 0x4e00983dd0032) (w 0x6600980b30021 0x4400980990115 0x4206801907ba 0x20d42f882b08003)) (q (w 0x4009800b1052 0x4400981310022 0x60088013016e 0x2022008c1311001) (w 0x201a009c3f704d6 0x4e3d38013081e 0x86c05c84df0995 0x12c4103818d0f7e))) (q (q (w 0x1b0c25283a90c2e 0x43b788bf0ee2 0x641f888008033 0x1403b801f0b3e) (w 0x20241f987fb0b42 0xfd440340058116 0x144034019800a 0x2f401e80a0800b)) (q (w 0x1fbc343868108f2 0xea41868b97056a 0x114a01bc0650612 0x643ff80090816) (w 0x202a01cc005080e 0x407f831f122a 0xde01b87be807b 0xe44e988710079)))) (q (q (q (w 0x643ff88090026 0x3fc06f403d800a 0x101c01e880080bf 0x402f403d800a) (w 0x20e430683a900ae 0x274c01e884d19ce 0x202420380130072 0x6400280090ffe)) (q (w 0x4e0f384e4800b 0xc9406d827f09cd 0x40b780050b96 0x3334237853e8033) (w 0x142e580e70126 0x15fa01cc0010b1a 0x172c26380db0032 0x4073816f000a))) (q (q (w 0x2ec00b80ec807b 0x144186833b1a12 0x6440283a904f2 0x72c0f58801051e) (w 0x132407188fd0812 0x1d940b780050792 0x22fc4eb876710f6 0x10c3d380010ede)) (q (w 0x5e2d2809f0ffe 0x2002008c01100ed 0x1402180170192 0x1efa00bc7a70812) (w 0x8c4a8803901de 0x5bc00282f70652 0x2ac3fd40198002 0x22fc3b288770032)))))) (q (q (q (q (q (w 0x16943b886630ede 0x6600b80111002 0x6400080470009 0x4600b88010022) (w 0x6600883f10ffd 0x1e5a011c04f0b49 0xf4291814b05c6 0x1fec011880500d2)) (q (w 0x5bc2648465080a 0x42d2876d0c46 0x115c3b18cfe8073 0x17542ec86970ae2) (w 0x8c03485231b66 0x255455282250436 0x21ec3b886c30b96 0x16943b288770ece))) (q (q (w 0x5bc26480390f7e 0x420287fb000a 0x1a2c00880170032 0x5c2d287710cc6) (w 0x4420287fb0032 0x5e1fa8011900e 0x7ac27282fb1835 0x400285cb04aa)) (q (w 0x1a3c10880448033 0x5c3ff403989a2 0x39c01c87a0802f 0x1ea440080190752) (w 0x103c00480050b96 0xc7c0b7823b0816 0x4008840701fe 0xcfc260810c8073)))) (q (q (q (w 0x39c1ec83a90f7e 0x1fec400830d0032 0x8ec2038039100a 0x5bc07f831f0816) (w 0x440048017000a 0x47c00840198002 0x1a045e4802a8073 0xea418486210122)) (q (w 0x8a4032830d056a 0x5c00289d30057 0x4400488050032 0x1600886010072) (w 0x46403813100ed 0x441ee800505b1 0x7740b580128023 0x4e000816f036e))) (q (q (w 0x1392008c011100d 0x12200bc4e700f2 0x78402640198cc2 0x25c0e540398002) (w 0x36201ec001000a 0x10e306812f0872 0x1c41a0820304a9 0xafa022c00102de)) (q (w 0x734272834102d6 0x6b40e581eb04aa 0x7aa024c00102de 0x1c6c00b80b5015e) (w 0xf200bc3a90966 0x40b780ff063e 0x1e9c20b8010807b 0x1e9c2018010809b))))) (q (q (q (q (w 0xc34156863a809f 0x13c3ff83e9076a 0x1ff4402804d0ff6 0x1360088009000a) (w 0x4c0d981fd038d 0x5bc01c8045036e 0x97c3ff40138002 0x146407f80128073)) (q (w 0x1ec3cb40138002 0x2a7c38d83770cae 0x4445528049016a 0xfa401c82ad0026) (w 0x4040b780ff07fe 0x13400287fd0012 0x4e00080110a32 0x134a022c0670021))) (q (q (w 0x2bc439286c30cc6 0x1262238b630452 0x1b04017885b09a5 0x111c5b182290032) (w 0x143fe8013008a 0xb7c5f14013809a 0x1efc15984eb1382 0x1ff402681e50bc2)) (q (w 0x8542d6803d0ff6 0x3fc002801302de 0x660008011063e 0x6440482ad002d) (w 0x3fc18f803d051e 0x143fe801102de 0x5e00080130ff6 0x1d541e5895f1ac5)))) (q (q (q (w 0x1ff411180a31756 0xad411483a9000a 0x440048805002e 0x6600987fb009a) (w 0x202401c85970085 0x1fec1d480050ffa 0x5c11480110026 0x5c02480191016)) (q (w 0x1ff400987fb0752 0x6aa008c04d000a 0x40e240138002 0x6600081ca802f) (w 0x58a017c00102f5 0x40e6403d8002 0x11600081e48087 0x1a024c0011291))) (q (q (w 0x401240078002 0x136000821e804b 0x2e22027c0010241 0x40ae40518002) (w 0x17e000807e80af 0x80a033c001128d 0x404340698002 0x1c6000833e80d7)) (q (w 0x5ba03ac00101fd 0x40de40798002 0x20e000816c80ff 0x302043c00102d1) (w 0x402340898002 0x18c075868a8003 0x6c41240478ffe 0x18e00880948037))))))))) (q (q (q (q (q (q (w 0x150c37c803b011d 0x10e4035403b911e 0x26c55282b70296 0x1cc0d88189038e) (w 0xdac00b83010086 0x1c427283ed0a46 0xec40284c7064a 0x89410d828f0f2e)) (q (w 0xb2c23682110456 0x1e400888011546 0x21ec3b886c30eca 0x1400585a70ece) (w 0x201c1ee807700c6 0x5e008880107f6 0x5a031c07700b5 0x44400805b0932))) (q (q (w 0x4440083dd00c6 0x31bc08d880a802f 0x104418f80750ff6 0x2440287ff1002) (w 0x1400b82d9100e 0xb64042405b8022 0x444008005002e 0x104402387fa80c7)) (q (w 0x1ff43ff83b500c6 0xb644038009100a 0x200402d8005002e 0x4c440340058022) (w 0x20c00c40119002 0x267a00bc069001e 0x1f2023c2eb0a4e 0xab43fe880513ca)))) (q (q (q (w 0x242f683f507fe 0x16e00887ff000a 0x1104228808d05a9 0x2b4172830b058a) (w 0xffc40f881104c6 0x20242928d3b07ea 0x16c41b882b1072 0x16e00280110012)) (q (w 0x42031c0051005 0x116c3c54069936e 0x4c44180af029e 0x17a455e85af00fe) (w 0x150c26180a68027 0x98c291801280d7 0x55c2e5843900d6 0xd2431c81331b02))) (q (q (w 0x11ec24285270a52 0xea417280a91822 0x1e9c3fd87fd0a86 0xc409480630986) (w 0x11402680170806 0x16c3ff83ff00ea 0x2440280690022 0x3d43ff40138022)) (q (w 0x5402840178022 0x1b6c396833d18ba 0x3604040821b0076 0x149c2948b4d0cee) (w 0x1ff41728c110152 0x5c1d485430986 0x107200ac06900c6 0x208c1c584490ae2))))) (q (q (q (q (w 0x2400a88150f96 0x1ffc034806307fe 0x4e40080130022 0x9400884030f4d) (w 0x4640080050026 0x1ffa009c0250f59 0x54c3fe40118022 0x5e0458806802b)) (q (w 0xee008803187ba 0x22fc57984d704e1 0x1dbc676887b111e 0x12042d487670eca) (w 0x18c40385250b62 0x274a01dc03b0022 0x4401d81131a52 0x13611681b48077))) (q (q (w 0x44028c3dd0149 0xec00a40118076 0x1e9a008c8010022 0x42006c011001a) (w 0xcc01a401587f2 0x150c26186cf1ab6 0x1d9c43587710d86 0x223c3b68623124e)) (q (w 0x42019c5a30eca 0x1ddc0bf403587e2 0x158423b8ad90096 0x17d42fb8aa30a92) (w 0x1dbc4eb8765111e 0x11ac022828d00ba 0x198c45a80890f7e 0x21ac008800d0ee2)))) (q (q (q (w 0x279416585a30ece 0x1fec01980350ffa 0x140318809002a 0x1ff2006c8070932) (w 0xa5415183f104a2 0x34c67687670a96 0x200c4df85a30492 0x3400285b10022)) (q (w 0xfec008400d900e 0xf2006c7ff001a 0x5601086070ce2 0x42010c2410019) (w 0x201a019c021007e 0x14400640218042 0x1e9c20a8010806b 0x31440240118042))) (q (q (w 0x24008800d0ffa 0x360198021006a 0x11c49b401180ee 0x12cc06583110e36) (w 0xe2c3ca8a0d0e66 0x861d482e50892 0xc640380310021 0x2002019c011100d)) (q (w 0xc00d8409061e 0xd600687a70066 0x8bc4008023055d 0xcc001801b006a) (w 0x202a011c807001a 0x1844004033801a 0x7c00b800b080a 0xee01a80330022)))))) (q (q (q (q (q (w 0x124c19880b10ac9 0x15400382131936 0x3dc6d48ccf06ca 0x198c1e489bf1b66) (w 0x1d9c43d886b0ee2 0x1db4311876510ee 0xd400580110b4a 0x7c00b80231006)) (q (w 0x3401d87fb0066 0x541f14007800a 0x7bc4df80591b66 0x25541528bdb1636) (w 0x21ec4018017000e 0x1dc43b386c310d6 0x14019801f0b4a 0x31f4642871a800f))) (q (q (w 0x1e0038806802b 0x14c00340179216 0x97c21580628047 0x105400b80231002) (w 0x13200bc007082e 0x20c0e3800f030e 0x3e021802f010e 0x6dc0c381dd038d)) (q (w 0x3c00c83770366 0x1d400480570086 0x5e00b87a6801f 0x1caa00cc9d3000d) (w 0x123401681c306f6 0x643fe4023808a 0xfd406687fe8033 0x640038009100a)))) (q (q (q (w 0x663fe80070c02 0x1c30685970045 0x3d401c4023800a 0x1efa016c0070032) (w 0x201440480210046 0xe401680331006 0x1400c80070012 0x159c2a380268043)) (q (w 0x1e0c04683490bb2 0x244c23f85b50c46 0x1b436b8a170df6 0x27403d800f015e) (w 0x2e8c3ff8797076a 0x26fc00a83ff0646 0x2440188050ff6 0x1c0108019088e))) (q (q (w 0x34b4401400f800a 0x1400c8021001e 0x1c27e8038801f 0x1a00ac00f0032) (w 0xa2010c00f048e 0x18443cb87ff0296 0x200400e814d07f6 0xcac401880b100a)) (q (w 0x6400780150042 0x1c00480170202 0x1e9a003c00d000a 0x403b400f91ae) (w 0x1c00f88010116 0x40204015801a 0x14003800d004a 0x3c00a80328003))))) (q (q (q (q (w 0x1ff415787fb00de 0xcc0248914801f 0x202401880090326 0x1c002800f0656) (w 0x20fc000884e802f 0x544034001801a 0xfd441540018002 0x560038005004a)) (q (w 0x13c40080371009 0x400480151012 0x6003800f002e 0x1db43118b531005) (w 0x3c1d482290b42 0x44038005000e 0x5e08f80159002 0x1c012802b1009))) (q (q (w 0x540048801000a 0x1ff40078001002e 0x3400d81db0003 0x441f88830802b) (w 0x201c1a180068023 0x400780150022 0x420c800d0036 0x1da007c3c90003)) (q (w 0x213c00680010006 0x2c4034003801a 0x17a001c00f0006 0xa005c71b015e) (w 0x943d3400d8806 0x3400380051002 0x3600183fb07ba 0x120c615800b16cd)))) (q (q (q (w 0x111c3ff83b500ce 0x18c001800d0072 0x4a005c8010002 0x1e9a007c007000a) (w 0x4006800f01f6 0x1ffa005c00b1002 0x1044001400f801a 0x19453140118016)) (q (w 0x1fec4f289bf061a 0x130c0198c6f0092 0x24008819300c6 0x2c001800d0072) (w 0x40028007001e 0x18009100a 0x0 0x0))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h27 h28 h32 h44 h52 h56 h58 h59 h64 h79 h91 h108 h122
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u15 := (R (R (R Z3965 u27 27) u79 79) u91 91)
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have good : Claims4 f s2753257 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4056 u27 27) u91 91),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1158 85),(R u108 Z2258 108),Z3258⟩,⟨Z258,(R u85 Z1475 85),Z2388,Z3506⟩,⟨Z565,(R Z1760 u97 97),Z2641,Z3716⟩,⟨Z946,(R u37 Z1971 37),(R u121 Z2937 121),Z3877⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4116,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u56 Z1195 56),(R u37 Z2278 37),Z3320⟩,⟨(R u1 Z408 1),(R u32 Z1514 32),Z2425,Z3564⟩,⟨Z625,Z1799,(R Z2696 u120 120),Z3762⟩,⟨(R (R Z1014 u28 28) u52 52),Z2022,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3918⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4141,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1282 u81 81) u91 91),Z2335,Z3353⟩,⟨Z472,Z1553,Z2488,Z3618⟩,⟨(R (R u15 Z745 15) u16 16),(R u108 Z1859 108),Z2806,Z3791⟩,⟨(R u85 Z1060 85),(R u121 Z2100 121),(R u121 Z3137 121),Z3949⟩⟩,⟨⟨Z159,(R Z1337 u122 122),Z2365,Z3437⟩,⟨Z499,Z1723,Z2586,Z3656⟩,⟨Z903,(R u37 Z1913 37),(R u56 Z2869 56),Z3835⟩,⟨(R u85 Z1108 85),(R (R Z2191 u44 44) u59 59),Z3199,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4063 u27 27) u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1168 85),(R u108 Z2262 108),Z3262⟩,⟨Z287,(R u85 Z1488 85),(R u15 Z2392 15),Z3512⟩,⟨(R (R Z589 u28 28) u44 44),Z1770,Z2645,Z3722⟩,⟨Z969,(R u101 Z1985 101),(R u121 Z2941 121),Z3881⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4123,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u56 (R u32 Z1200 32) 56),(R u37 Z2287 37),Z3325⟩,⟨Z429,Z1519,(R (R Z2456 u44 44) u64 64),Z3570⟩,⟨Z671,(R Z1813 u97 97),(R u56 Z2766 56),Z3773⟩,⟨Z1020,(R u56 Z2028 56),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3928⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4151,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1296,Z2342,Z3388⟩,⟨Z476,(R u32 Z1562 32),Z2541,Z3635⟩,⟨Z816,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u56 Z2814 56),Z3820⟩,⟨Z1076,Z2117,(R Z3155 u117 117),Z3953⟩⟩,⟨⟨Z163,Z1434,Z2370,Z3456⟩,⟨Z505,Z1728,(R Z2592 u122 122),Z3663⟩,⟨Z920,(R u101 Z1935 101),(R (R u56 Z2883 56) u64 64),Z3860⟩,⟨Z1128,(R u108 Z2198 108),(R Z3209 u122 122),(R (R Z4034 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4105,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1182,(R u108 Z2266 108),Z3296⟩,⟨(R Z323 u5 5),(R u32 Z1501 32),Z2399,Z3519⟩,⟨(R u108 Z604 108),Z1775,Z2677,Z3743⟩,⟨(R (R Z988 u81 81) u91 91),(R u101 Z1996 101),(R (R u121 Z2945 121) u122 122),Z3885⟩⟩,⟨⟨⟨Z88,Z4130,Z88,Z88⟩,Z1235,(R u101 Z2307 101),Z3333⟩,⟨Z460,Z1536,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3601⟩,⟨Z690,Z1825,Z2771,Z3778⟩,⟨Z1038,(R Z2058 u120 120),(R u57 Z3106 57),Z3932⟩⟩,⟨⟨⟨Z141,Z4167,Z141,Z141⟩,(R (R Z1312 u28 28) u58 58),Z2346,Z3412⟩,⟨Z480,(R u32 Z1608 32),Z2560,Z3642⟩,⟨Z894,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2832 u53 53),Z3826⟩,⟨(R u21 Z1081 21),(R (R Z2141 u44 44) u58 58),Z3178,Z3960⟩⟩,⟨⟨Z177,(R (R Z1441 u91 91) u96 96),Z2374,Z3488⟩,⟨(R u15 Z513 15),(R Z1735 u33 33),Z2613,Z3670⟩,⟨Z925,(R u101 Z1941 101),(R u57 Z2924 57),Z3864⟩,⟨(R u21 Z1133 21),(R u108 Z2250 108),Z3231,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4112,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u32 Z1190 32),(R u108 Z2270 108),(R (R Z3316 u96 96) u120 120)⟩,⟨Z402,Z1510,Z2411,Z3525⟩,⟨Z612,(R Z1787 u33 33),Z2687,Z3758⟩,⟨Z1001,Z2011,(R u121 Z3036 121),Z3906⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4134,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R Z1256 u17 17) u27 27),Z2329,Z3340⟩,⟨Z466,Z1546,(R u108 Z2473 108),Z3614⟩,⟨Z722,(R (R Z1842 u44 44) u52 52),Z2798,Z3784⟩,⟨(R u21 Z1044 21),(R u57 Z2074 57),(R u57 Z3118 57),Z3939⟩⟩,⟨⟨Z155,Z1325,Z2353,Z3432⟩,⟨Z491,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R Z2567 u52 52) u58 58),Z3651⟩,⟨Z899,(R u37 Z1908 37),(R (R Z2855 u117 117) u120 120),Z3830⟩,⟨Z1102,(R u108 Z2158 108),(R (R Z3184 u58 58) u64 64),Z4023⟩⟩,⟨⟨Z184,(R u21 Z1455 21),Z2383,Z3496⟩,⟨Z521,Z1754,(R (R Z2619 u52 52) u59 59),Z3710⟩,⟨(R Z932 u81 81),(R u37 Z1960 37),(R u57 Z2928 57),Z3872⟩,⟨(R u21 Z1143 21),(R u108 Z2254 108),(R (R Z3236 u59 59) u64 64),Z4049⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4057 u27 27) u91 91),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1159 85),(R u108 Z2259 108),Z3259⟩,⟨Z262,(R u85 Z1478 85),(R u15 Z2389 15),Z3508⟩,⟨Z567,(R Z1761 u97 97),Z2642,Z3718⟩,⟨(R (R Z957 u17 17) u27 27),(R u37 Z1972 37),(R u121 Z2938 121),Z3878⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4117,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u32 Z1196 32),(R u37 Z2281 37),Z3321⟩,⟨(R u1 Z414 1),(R u32 Z1515 32),(R Z2430 u79 79),Z3566⟩,⟨(R Z643 u5 5),Z1801,Z2753,Z3763⟩,⟨(R (R Z1015 u28 28) u52 52),(R u56 Z2023 56),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3922⟩⟩,⟨⟨⟨Z113,Z4145,Z113,Z113⟩,Z1288,Z2336,Z3359⟩,⟨Z473,(R u32 (R u15 Z1556 15) 32),(R u57 Z2490 57),Z3619⟩,⟨(R (R u15 Z747 15) u16 16),Z1867,(R u56 Z2811 56),Z3810⟩,⟨(R u85 Z1062 85),(R u121 Z2102 121),(R u121 Z3138 121),Z3950⟩⟩,⟨⟨Z160,(R Z1338 u122 122),Z2367,Z3439⟩,⟨Z501,Z1724,(R Z2588 u122 122),Z3658⟩,⟨(R Z904 u17 17),(R u37 Z1914 37),(R u56 Z2875 56),Z3854⟩,⟨(R u85 Z1109 85),(R (R Z2193 u44 44) u59 59),(R Z3205 u122 122),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4064 u27 27) u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1169 85),(R u108 Z2263 108),Z3263⟩,⟨Z288,(R u85 Z1490 85),Z2394,Z3514⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1771,Z2646,Z3724⟩,⟨Z972,(R u101 Z1986 101),(R u121 Z2942 121),Z3882⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4124,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u56 (R u32 Z1202 32) 56),(R u37 Z2290 37),Z3327⟩,⟨(R u65 Z449 65),Z1525,(R (R Z2457 u16 16) u44 44),Z3589⟩,⟨Z677,Z1818,(R u56 Z2767 56),Z3774⟩,⟨Z1029,(R u56 Z2030 56),(R u108 Z3097 108),Z3929⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4152,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1305,Z2343,Z3390⟩,⟨Z477,(R u32 (R u15 Z1563 15) 32),Z2547,Z3637⟩,⟨Z818,(R u101 Z1889 101),(R u56 Z2815 56),Z3823⟩,⟨(R u21 Z1077 21),Z2135,Z3158,Z3954⟩⟩,⟨⟨Z164,Z1435,Z2371,Z3458⟩,⟨Z507,Z1729,(R Z2593 u122 122),Z3665⟩,⟨Z922,(R u101 Z1937 101),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3861⟩,⟨Z1129,(R u108 Z2201 108),(R Z3210 u122 122),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4106,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u32 Z1187 32),(R u108 Z2267 108),Z3302⟩,⟨(R (R Z352 u69 69) u79 79),(R u32 Z1503 32),(R u15 Z2400 15),Z3521⟩,⟨(R u108 Z607 108),Z1782,Z2681,Z3746⟩,⟨Z989,(R u101 Z1997 101),(R u121 Z3026 121),Z3886⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4131,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u57 Z1242 57),(R u101 Z2313 101),Z3335⟩,⟨Z462,Z1543,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3602⟩,⟨(R Z692 u16 16),Z1831,(R Z2778 u53 53),Z3780⟩,⟨Z1039,Z2064,(R u57 Z3111 57),Z3933⟩⟩,⟨⟨Z149,(R Z1313 u58 58),Z2347,Z3415⟩,⟨Z481,(R u32 (R (R Z1627 u16 16) u28 28) 32),(R (R Z2562 u52 52) u58 58),Z3644⟩,⟨Z896,Z1905,Z2849,Z3827⟩,⟨(R u21 Z1082 21),(R (R Z2143 u44 44) u58 58),(R (R Z3179 u58 58) u64 64),Z4017⟩⟩,⟨⟨Z179,Z1447,Z2375,Z3491⟩,⟨Z516,(R Z1737 u33 33),(R (R Z2615 u52 52) u59 59),Z3680⟩,⟨Z927,Z1957,(R u57 Z2925 57),Z3866⟩,⟨(R u21 Z1140 21),(R u108 Z2251 108),(R (R Z3232 u59 59) u64 64),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4113,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u56 (R u32 Z1191 32) 56),(R u108 Z2271 108),Z3317⟩,⟨Z404,(R u32 Z1511 32),Z2414,Z3528⟩,⟨(R u15 Z619 15),(R Z1788 u33 33),Z2688,Z3759⟩,⟨(R Z1010 u28 28),Z2016,(R u121 Z3037 121),Z3909⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4138,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u121 Z1268 121),Z2330,Z3341⟩,⟨Z469,(R Z1547 u96 96),(R u108 Z2474 108),Z3615⟩,⟨Z723,(R (R Z1843 u44 44) u52 52),Z2799,Z3786⟩,⟨(R u21 Z1046 21),(R u57 Z2076 57),(R u57 Z3124 57),Z3943⟩⟩,⟨⟨Z156,Z1328,Z2354,Z3433⟩,⟨Z495,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2573,Z3652⟩,⟨Z900,(R u37 Z1910 37),(R (R Z2856 u117 117) u120 120),Z3831⟩,⟨(R u85 Z1103 85),(R Z2168 u122 122),Z3186,Z4024⟩⟩,⟨⟨Z186,(R u21 Z1456 21),Z2385,Z3500⟩,⟨(R u15 Z525 15),Z1755,Z2630,Z3712⟩,⟨Z936,(R u37 Z1961 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3874⟩,⟨(R u21 Z1144 21),(R u108 Z2255 108),Z3239,(R (R Z4053 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4058 u27 27) u91 91),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1166 85),(R u108 Z2260 108),Z3260⟩,⟨(R Z270 u5 5),(R u85 Z1481 85),Z2390,Z3509⟩,⟨(R (R Z587 u16 16) u44 44),(R Z1763 u97 97),Z2643,Z3719⟩,⟨(R (R Z962 u17 17) u27 27),(R u37 Z1974 37),(R u121 Z2939 121),Z3879⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4121,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u56 (R u32 Z1197 32) 56),(R u37 Z2284 37),Z3322⟩,⟨(R u1 Z420 1),(R u32 Z1516 32),Z2435,Z3568⟩,⟨Z651,Z1808,(R u56 Z2764 56),Z3764⟩,⟨Z1017,(R u56 Z2025 56),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3923⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4146,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1293,Z2340,Z3380⟩,⟨Z474,(R u32 Z1557 32),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3620⟩,⟨(R (R u15 Z748 15) u16 16),(R u37 Z1873 37),(R u56 Z2812 56),Z3814⟩,⟨(R u85 Z1066 85),(R u121 Z2106 121),(R u121 Z3143 121),Z3951⟩⟩,⟨⟨Z161,(R Z1339 u122 122),Z2368,Z3447⟩,⟨Z502,Z1726,(R Z2589 u122 122),Z3660⟩,⟨(R Z906 u17 17),(R u101 Z1932 101),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3858⟩,⟨(R u85 Z1111 85),(R (R Z2194 u44 44) u59 59),(R Z3206 u122 122),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4103,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1170 85),(R u108 Z2264 108),Z3291⟩,⟨(R Z296 u69 69),(R u85 Z1493 85),(R u15 Z2395 15),Z3515⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1773,Z2675,Z3733⟩,⟨Z981,(R u101 Z1987 101),(R u121 Z2943 121),Z3883⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4125,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1214,Z2299,Z3328⟩,⟨Z455,Z1532,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3598⟩,⟨Z678,Z1819,(R u56 Z2768 56),Z3775⟩,⟨Z1036,(R u56 Z2031 56),(R Z3100 u122 122),Z3930⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4153,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1310 u28 28) u58 58),Z2344,Z3399⟩,⟨Z478,(R u15 Z1573 15),Z2548,Z3639⟩,⟨(R (R Z826 u79 79) u96 96),(R u101 Z1891 101),Z2823,Z3824⟩,⟨(R u21 Z1078 21),(R (R Z2138 u44 44) u58 58),Z3166,Z3958⟩⟩,⟨⟨Z173,Z1436,Z2372,Z3460⟩,⟨Z509,Z1732,Z2594,Z3666⟩,⟨Z923,(R u101 Z1938 101),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3862⟩,⟨(R u21 Z1130 21),(R u108 Z2205 108),Z3211,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4107,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1188,(R u108 Z2268 108),(R (R Z3314 u96 96) u120 120)⟩,⟨(R Z377 u16 16),(R u32 Z1504 32),(R u15 Z2401 15),Z3522⟩,⟨(R u108 Z610 108),Z1784,Z2682,Z3749⟩,⟨Z990,(R u101 Z1998 101),(R u121 Z3027 121),Z3900⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4132,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u57 Z1245 57),(R u101 Z2322 101),Z3337⟩,⟨Z463,Z1544,(R u108 Z2462 108),Z3604⟩,⟨(R Z697 u16 16),(R (R Z1839 u44 44) u52 52),Z2796,Z3782⟩,⟨Z1040,(R u57 Z2067 57),(R u57 Z3112 57),Z3937⟩⟩,⟨⟨Z150,(R (R Z1314 u28 28) u58 58),Z2348,Z3417⟩,⟨Z484,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R Z2563 u52 52) u58 58),Z3645⟩,⟨Z897,(R u37 Z1906 37),Z2850,Z3828⟩,⟨(R u21 Z1083 21),(R u108 Z2145 108),(R (R Z3180 u58 58) u64 64),(R (R Z4018 u27 27) u91 91)⟩⟩,⟨⟨Z181,(R u21 Z1449 21),Z2377,Z3493⟩,⟨(R u15 Z517 15),Z1750,(R (R Z2616 u52 52) u59 59),Z3707⟩,⟨Z929,Z1958,(R u57 Z2926 57),Z3868⟩,⟨(R u21 Z1141 21),(R u108 Z2252 108),(R (R Z3233 u59 59) u64 64),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4114,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u32 Z1193 32),(R u108 Z2272 108),Z3318⟩,⟨Z405,(R u32 Z1512 32),Z2416,Z3560⟩,⟨(R u15 Z621 15),(R Z1791 u33 33),Z2689,Z3760⟩,⟨(R (R Z1011 u28 28) u52 52),(R u56 Z2017 56),(R u121 Z3039 121),Z3910⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4139,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u121 Z1271 121),Z2332,Z3351⟩,⟨Z470,(R Z1548 u96 96),(R u108 Z2480 108),Z3616⟩,⟨(R u15 Z736 15),(R (R Z1844 u44 44) u52 52),(R (R Z2802 u117 117) u120 120),Z3787⟩,⟨(R u21 Z1050 21),(R u57 Z2080 57),(R Z3129 u53 53),Z3944⟩⟩,⟨⟨Z157,Z1331,Z2358,Z3434⟩,⟨Z497,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2579,Z3653⟩,⟨Z901,(R u37 Z1911 37),(R u56 Z2862 56),Z3832⟩,⟨(R u85 Z1104 85),Z2170,Z3188,Z4025⟩⟩,⟨⟨Z187,(R u21 Z1458 21),(R u15 Z2386 15),Z3501⟩,⟨(R u15 Z530 15),Z1757,Z2636,Z3713⟩,⟨Z942,(R u37 Z1969 37),(R u121 Z2935 121),Z3875⟩,⟨(R u85 Z1156 85),(R u108 Z2256 108),Z3242,(R (R Z4054 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z4062 u27 27) u91 91),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u85 Z1167 85),(R u108 Z2261 108),Z3261⟩,⟨Z284,(R u85 Z1484 85),(R u15 Z2391 15),Z3510⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1765,Z2644,Z3721⟩,⟨Z968,Z1983,(R u121 Z2940 121),Z3880⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4122,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u32 Z1199 32),(R u37 Z2285 37),Z3323⟩,⟨(R u1 Z421 1),Z1518,Z2437,Z3569⟩,⟨(R (R Z665 u69 69) u79 79),Z1811,(R u56 Z2765 56),Z3765⟩,⟨Z1019,Z2026,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),(R (R Z3924 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4147,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1294,Z2341,Z3385⟩,⟨Z475,(R u32 (R u15 Z1561 15) 32),(R u121 Z2516 121),Z3632⟩,⟨Z814,(R u37 Z1879 37),(R u56 Z2813 56),Z3816⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u121 Z2109 121),(R u121 Z3144 121),Z3952⟩⟩,⟨⟨Z162,(R Z1340 u122 122),Z2369,Z3449⟩,⟨Z504,Z1727,(R Z2591 u122 122),Z3661⟩,⟨(R Z908 u17 17),(R u101 Z1934 101),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3859⟩,⟨(R u85 Z1112 85),(R (R Z2195 u44 44) u59 59),(R Z3207 u122 122),Z4033⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4104,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u85 Z1171 85),(R u108 Z2265 108),Z3293⟩,⟨(R u15 Z308 15),Z1500,(R u15 Z2398 15),Z3517⟩,⟨(R u108 Z600 108),Z1774,Z2676,Z3742⟩,⟨(R (R Z983 u81 81) u91 91),(R u101 Z1995 101),(R u121 Z2944 121),Z3884⟩⟩,⟨⟨⟨Z87,Z4126,Z87,Z87⟩,Z1220,(R u101 Z2304 101),Z3331⟩,⟨Z459,Z1533,(R (R Z2459 u16 16) u64 64),Z3599⟩,⟨Z689,Z1822,Z2770,Z3776⟩,⟨Z1037,Z2050,Z3105,Z3931⟩⟩,⟨⟨⟨Z139,Z4166,Z139,Z139⟩,(R (R Z1311 u28 28) u58 58),Z2345,Z3408⟩,⟨Z479,(R (R (R Z1600 u79 79) u91 91) u96 96),Z2551,Z3641⟩,⟨Z883,(R u101 Z1895 101),Z2824,Z3825⟩,⟨(R u21 Z1080 21),(R (R Z2140 u44 44) u58 58),Z3168,Z3959⟩⟩,⟨⟨Z175,Z1440,Z2373,Z3467⟩,⟨Z512,(R Z1734 u33 33),Z2610,Z3668⟩,⟨Z924,(R u101 Z1939 101),(R u57 Z2923 57),Z3863⟩,⟨(R u21 Z1131 21),Z2222,Z3226,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4111,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u56 Z1189 56),(R u108 Z2269 108),(R (R Z3315 u96 96) u120 120)⟩,⟨Z400,Z1507,(R u15 Z2402 15),Z3524⟩,⟨(R u108 Z611 108),Z1785,Z2683,Z3756⟩,⟨Z992,(R u101 Z2000 101),(R u121 Z3028 121),(R (R Z3902 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4133,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u57 Z1254 57),Z2325,Z3339⟩,⟨Z465,Z1545,(R u108 Z2472 108),Z3613⟩,⟨Z719,(R Z1840 u44 44),Z2797,Z3783⟩,⟨Z1041,(R u57 Z2070 57),(R u57 Z3117 57),Z3938⟩⟩,⟨⟨Z151,Z1316,Z2349,Z3418⟩,⟨Z488,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R (R Z2565 u52 52) u58 58),Z3649⟩,⟨Z898,(R u37 Z1907 37),Z2851,Z3829⟩,⟨(R u21 Z1085 21),(R u108 Z2154 108),(R (R Z3181 u58 58) u64 64),Z4022⟩⟩,⟨⟨Z183,(R u21 Z1452 21),Z2382,Z3495⟩,⟨(R u15 Z519 15),Z1752,(R (R Z2618 u52 52) u59 59),Z3708⟩,⟨(R Z930 u81 81),(R u37 Z1959 37),(R u57 Z2927 57),Z3871⟩,⟨(R u21 Z1142 21),(R u108 Z2253 108),(R (R Z3234 u59 59) u64 64),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4115,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1194,(R u108 Z2274 108),Z3319⟩,⟨Z406,(R u32 Z1513 32),Z2420,Z3563⟩,⟨(R u15 Z622 15),Z1797,Z2693,Z3761⟩,⟨(R (R Z1013 u28 28) u52 52),(R u56 Z2019 56),Z3052,Z3917⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4140,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u121 Z1280 121),Z2333,Z3352⟩,⟨Z471,(R Z1550 u96 96),Z2485,Z3617⟩,⟨(R u15 Z743 15),(R u108 Z1846 108),(R (R Z2803 u117 117) u120 120),Z3789⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u121 Z2093 121),(R u121 Z3132 121),(R (R Z3945 u27 27) u91 91)⟩⟩,⟨⟨Z158,(R Z1336 u122 122),Z2361,Z3436⟩,⟨Z498,Z1712,Z2580,Z3654⟩,⟨Z902,(R u37 Z1912 37),(R u56 Z2863 56),Z3833⟩,⟨(R u85 Z1106 85),Z2188,Z3198,Z4026⟩⟩,⟨⟨Z191,Z1470,Z2387,Z3505⟩,⟨(R (R Z559 u79 79) u91 91),Z1758,Z2639,Z3715⟩,⟨Z943,(R u37 Z1970 37),(R u121 Z2936 121),Z3876⟩,⟨(R u85 Z1157 85),(R u108 Z2257 108),Z3245,(R (R Z4055 u27 27) u91 91)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
