import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s2753633 : Store4 := (node (node (node (node (node (lf 57349) (lf 106114751733905) (lf 16711852185) (lf 3227925)) (node (lf 46732801122323) (lf 68723570810925) (lf 1859683) (lf 1335448)) (node (lf 6509830161) (lf 1630403) (lf 1925347) (lf 123157382692916)) (node (lf 468396903785332744) (lf 5436465223) (lf 16980549845) (lf 136354877866086))) (node (node (lf 4630683653) (lf 32988906012692) (lf 53332555767885) (lf 3178801)) (node (lf 99516339626117) (lf 139101174472861) (lf 9003074085041039229124) (lf 10940022812)) (node (lf 319523) (lf 12027736546106338197510) (lf 69826438291535) (lf 136352327729216)) (node (lf 1925293) (lf 8781650092566125265038) (lf 8523833435) (lf 1925293))) (node (node (lf 11208351879) (lf 106115288703145) (lf 139103322218653) (lf 3260747)) (node (lf 12416393365) (lf 69823350956079) (lf 9076870068535266394278) (lf 12886237248)) (node (lf 88255274414894044026257412) (lf 1044949476048404616) (lf 130857723298000) (lf 17046683715)) (node (lf 15906349229) (lf 6107619411) (lf 139104664527069) (lf 15906349229))) (node (node (lf 11342651529) (lf 8254906427) (lf 6376087639) (lf 3342701)) (node (lf 6936696433977169445004) (lf 35738289045536) (lf 136904835915945) (lf 11274838056)) (node (lf 6912598055) (lf 5436448837) (lf 2007251) (lf 136353804124246)) (node (lf 1450033) (lf 52232641372183) (lf 1148555360443678910) (lf 1450033)))) (node (node (node (lf 1106053) (lf 1466419) (lf 2039961) (lf 3195173)) (node (lf 46732801122309) (lf 95509714830349899919622172) (lf 8634112179769926238370) (lf 1245251)) (node (lf 53330676293661) (lf 55531042086981) (lf 68726792429613) (lf 136351522422836)) (node (lf 101716168335525) (lf 7449731143) (lf 16443416757) (lf 16912449643))) (node (node (lf 11074117765) (lf 6936804533563976614036) (lf 68725987057693) (lf 3178821)) (node (lf 7822122132367603810436) (lf 139100905906333) (lf 9003074083391570215076) (lf 13087506460)) (node (lf 1368227) (lf 15503777927) (lf 17114718439) (lf 14228676692)) (node (lf 1417261) (lf 1513254010252525584) (lf 16980599003) (lf 1417261))) (node (node (lf 22541129293831) (lf 136901614280873) (lf 8265136760400524181660) (lf 3293521)) (node (lf 102814874558611) (lf 8523341883) (lf 9076870067985174806694) (lf 14362001443)) (node (lf 125906229469349) (lf 12175328519692063703106) (lf 130857454665904) (lf 125358553464916)) (node (lf 4228259887) (lf 14698602707) (lf 1139548161054572732) (lf 4228259887))) (node (node (lf 26940249612297) (lf 1548349) (lf 140202833862875) (lf 3342703)) (node (lf 4228128795) (lf 7121298999747529801888) (lf 136904835899561) (lf 123156577386536)) (node (lf 127005338443943) (lf 7315497029) (lf 2023635) (lf 126458870415456)) (node (lf 35737416605737) (lf 51682885550102) (lf 9408965512754617893054) (lf 35737416605737)))) (node (node (node (lf 1335431) (lf 483379) (lf 4501428942933745877018) (lf 3211559)) (node (lf 99516071190675) (lf 103916399665309) (lf 59930430971973) (lf 15033630816)) (node (lf 123705863938201) (lf 15369609413) (lf 15906676909) (lf 13087801408)) (node (lf 8560118005452542083208) (lf 7449731087) (lf 17114783959) (lf 139654620758136))) (node (node (lf 1543577607) (lf 9002857884217955877012) (lf 105181121531399715726917660) (lf 3342661)) (node (lf 188423) (lf 1564735) (lf 57731273252903) (lf 125354795368476)) (node (lf 29140078370853) (lf 1712327) (lf 17114718383) (lf 15033983072)) (node (lf 4094009381) (lf 15101206733) (lf 16846119099) (lf 4094009381))) (node (node (lf 10268778631) (lf 136902151184537) (lf 6510338139) (lf 3162467)) (node (lf 33537319477269) (lf 8523341871) (lf 66527500754985) (lf 15436374118)) (node (lf 6641602578041397330052) (lf 1925325) (lf 1007667) (lf 136353669906516)) (node (lf 7449600047) (lf 50583239802948) (lf 2089087) (lf 7449600047))) (node (node (lf 1543675923) (lf 68723570860085) (lf 140202699579599) (lf 3342715)) (node (lf 6375858203) (lf 869299194036617376) (lf 1908905) (lf 136350717116456)) (node (lf 1035923583015338118) (lf 15906513101) (lf 2056371) (lf 138553498501216)) (node (lf 11215908654132681342992) (lf 1843415) (lf 3227907) (lf 11215908654132681342992)))) (node (node (node (lf 873787397950718084) (lf 12550824083) (lf 53332555817045) (lf 3244331)) (node (lf 99516339658901) (lf 106115557138589) (lf 486445941139456036) (lf 1925272)) (node (lf 106113677861009) (lf 1630279) (lf 139104127590605) (lf 125357211287616)) (node (lf 10994736881380318609442) (lf 16040730831) (lf 2056315) (lf 10994736881380318609442))) (node (node (lf 4765048839) (lf 4161159190) (lf 121510733455517) (lf 3342663)) (node (lf 117657945956498) (lf 4362592303) (lf 495453140528414758) (lf 138548935098396)) (node (lf 55528088969221) (lf 1908933) (lf 9372022478413690945710) (lf 1597547)) (node (lf 15906250925) (lf 1728595) (lf 68727664902204) (lf 15906250925))) (node (node (lf 11342520453) (lf 1531963) (lf 69825498701903) (lf 3211625)) (node (lf 3394471143134332141580) (lf 1581121) (lf 15638257893) (lf 16912769148)) (node (lf 3154452519) (lf 1794243) (lf 67076786634802) (lf 125358687682646)) (node (lf 12819226791) (lf 14832803989) (lf 69827176415294) (lf 12819226791))) (node (node (lf 7748434236364146507923) (lf 68723839311925) (lf 53332622934048) (lf 123154966773776)) (node (lf 2214830097) (lf 581699) (lf 876643) (lf 12080144436)) (node (lf 57727649128487) (lf 14832738445) (lf 16980582645) (lf 136354743648356)) (node (lf 12953460911) (lf 16711868569) (lf 3350935) (lf 12953460911))))) (node (node (node (node (lf 155653) (lf 12953460905) (lf 2040033) (lf 3277077)) (node (lf 29139004465157) (lf 68723570810909) (lf 6913040483) (lf 11275534376)) (node (lf 6510092321) (lf 1728707) (lf 2056427) (lf 125356405981236)) (node (lf 468400752277372936) (lf 6376005711) (lf 16980549813) (lf 138553901154406))) (node (node (lf 4630814725) (lf 29140413874196) (lf 68725987057749) (lf 3178813)) (node (lf 117108525670533) (lf 103915996946589) (lf 9003074085041039229092) (lf 92369446043676)) (node (lf 417827) (lf 15503843527) (lf 69826438291503) (lf 138551351017536)) (node (lf 1532079) (lf 1712209) (lf 8523833403) (lf 1532079))) (node (node (lf 11208417415) (lf 106115288703129) (lf 139103053717709) (lf 3293515)) (node (lf 6789122479188201341064) (lf 8523358271) (lf 8781695141208057757862) (lf 1335363)) (node (lf 99517413531813) (lf 647245) (lf 130857723297968) (lf 17047249022)) (node (lf 15906218125) (lf 5839151123) (lf 139104127525053) (lf 15906218125))) (node (node (lf 86321394720901) (lf 4501284810151336230938) (lf 69825364418639) (lf 3211631)) (node (lf 8117414157133615939732) (lf 35738154827808) (lf 15638257833) (lf 13087604776)) (node (lf 6912532487) (lf 6241787981) (lf 2007219) (lf 138552827412566)) (node (lf 35737416622121) (lf 51682885648454) (lf 1148555360443547838) (lf 35737416622121)))) (node (node (node (lf 1335429) (lf 434227) (lf 6376104027) (lf 3227941)) (node (lf 10182836931262867980292) (lf 106115557187765) (lf 1876069) (lf 1597592)) (node (lf 53330676293649) (lf 55531042021381) (lf 13429720636300764741676) (lf 138550545711156)) (node (lf 101716705222823) (lf 5302181903) (lf 17114800375) (lf 17046683755))) (node (node (lf 11074183301) (lf 9002857885867424759972) (lf 68725718556749) (lf 3227973)) (node (lf 1237015) (lf 7084401006900703232156) (lf 9003074085041038983332) (lf 116558702215196)) (node (lf 1466531) (lf 127008023109831) (lf 16040911055) (lf 14362001475)) (node (lf 3288703013) (lf 1712335) (lf 16980598971) (lf 3288703013))) (node (node (lf 22541129293829) (lf 136901614280857) (lf 1826911) (lf 3178845)) (node (lf 120409073885339) (lf 516143) (lf 1908841) (lf 14362632278)) (node (lf 125905424130181) (lf 1695949) (lf 129757943038128) (lf 126458065109076)) (node (lf 7449485359) (lf 14698569875) (lf 1139548160517701820) (lf 7449485359))) (node (node (lf 2951695242168969052172) (lf 35738222026805) (lf 140202833862871) (lf 3252619)) (node (lf 4228128791) (lf 869299194305118384) (lf 15638241449) (lf 125355600674856)) (node (lf 127004935774343) (lf 5167947789) (lf 2023603) (lf 15033262176)) (node (lf 26941055115281) (lf 9076798001593970114710) (lf 3162371) (lf 26941055115281)))) (node (node (node (lf 1597575) (lf 417811) (lf 14967087323) (lf 3309863)) (node (lf 99516339626131) (lf 139100906021045) (lf 57731139018789) (lf 15302066276)) (node (lf 106113677893777) (lf 15369674949) (lf 16980484301) (lf 116561118134336)) (node (lf 8560118009301034123400) (lf 4058707078566841466894) (lf 16577781975) (lf 139654889193596))) (node (node (lf 4764803079) (lf 9002857885867424645268) (lf 139103322218715) (lf 3211591)) (node (lf 5838659591) (lf 4362592315) (lf 61029808365639) (lf 126454307012636)) (node (lf 55528357437477) (lf 1630345) (lf 16040714415) (lf 15302418532)) (node (lf 7315234853) (lf 1843409) (lf 2072701) (lf 7315234853))) (node (node (lf 11342520455) (lf 136901614182553) (lf 53332690001999) (lf 3195235)) (node (lf 51129505521685) (lf 140200686117051) (lf 66527500738601) (lf 1335403)) (node (lf 8412490009117514285188) (lf 1695939) (lf 811091) (lf 138552693194836)) (node (lf 11879702695) (lf 50583239802900) (lf 69827243532351) (lf 11879702695))) (node (node (lf 3422724115) (lf 68723570860061) (lf 1008928926708973774) (lf 10201726992)) (node (lf 6375858199) (lf 869298094524989600) (lf 16712016041) (lf 138549740404776)) (node (lf 1384489) (lf 14832738501) (lf 1859795) (lf 139653010145376)) (node (lf 106114751783081) (lf 15101255833) (lf 3252619) (lf 106114751783081)))) (node (node (node (lf 1409359877) (lf 1482805) (lf 68725987057755) (lf 3260715)) (node (lf 117108525703317) (lf 139101174472885) (lf 468429893160960036) (lf 16644243576)) (node (lf 123708011454617) (lf 56630687948871) (lf 139104127590573) (lf 126456722931776)) (node (lf 1433773) (lf 14966972615) (lf 8523849851) (lf 1433773))) (node (node (lf 11208302727) (lf 3355754518) (lf 139103053766813) (lf 3162443)) (node (lf 117657945956486) (lf 532543) (lf 468430992672604198) (lf 139648446742556)) (node (lf 55528894341157) (lf 1613961) (lf 16040960209) (lf 16644595832)) (node (lf 12684992677) (lf 5839167571) (lf 68727664771132) (lf 12684992677))) (node (node (lf 92919001391241) (lf 4228358203) (lf 6510338127) (lf 3342697)) (node (lf 121506840682651) (lf 35738221944865) (lf 128108608659625) (lf 17046986878)) (node (lf 2751782919) (lf 1925339) (lf 2023669) (lf 126458199326806)) (node (lf 11745419407) (lf 121510330671253) (lf 69826371108926) (lf 11745419407))) (node (node (lf 1220629) (lf 68723839311917) (lf 53332622835744) (lf 138548129792016)) (node (lf 4362346525) (lf 680003) (lf 1007723) (lf 13087703092)) (node (lf 57727649128485) (lf 15906480269) (lf 16712114405) (lf 138553766936676)) (node (lf 106114751766697) (lf 1843413) (lf 3178761) (lf 106114751766697))))) (node (node (node (node (lf 155655) (lf 11879653521) (lf 1843353) (lf 3326229)) (node (lf 46731190509573) (lf 68723570745373) (lf 106993846205060452603936802) (lf 12080840756)) (node (lf 35736342732817) (lf 1859779) (lf 1941613) (lf 126455917625396)) (node (lf 468400752277356552) (lf 7449747535) (lf 16443547861) (lf 139653412798566))) (node (node (lf 10000343173) (lf 32988905898004) (lf 53332555767837) (lf 3277117)) (node (lf 117110136348821) (lf 139100905971885) (lf 8707908163813707907236) (lf 98966515908636)) (node (lf 811043) (lf 13893165191) (lf 13503516619794991923246) (lf 139650862661696)) (node (lf 1532067) (lf 53331750412305) (lf 114248139091603012690067514) (lf 1532067))) (node (node (lf 13356032135) (lf 136902151184565) (lf 139103053717661) (lf 3342667)) (node (lf 1946378259) (lf 516155) (lf 9076843046387410583718) (lf 1597603)) (node (lf 125905692598437) (lf 745549) (lf 1071986469257216176) (lf 117661971955796)) (node (lf 1433647) (lf 14698586323) (lf 1139548161054703836) (lf 1433647))) (node (node (lf 112710479126669) (lf 12819341499) (lf 6376054863) (lf 3285391)) (node (lf 8117414157133615939724) (lf 106115691421857) (lf 1908965) (lf 116559507521576)) (node (lf 88859811084653856798556166) (lf 7315529805) (lf 2056439) (lf 139652339056726)) (node (lf 26941189333009) (lf 51682885648406) (lf 1148555359906676926) (lf 26941189333009)))) (node (node (node (lf 1597573) (lf 3959857203) (lf 6376087635) (lf 3260709)) (node (lf 10182981046450943836164) (lf 106115557187741) (lf 59930162520133) (lf 14228324436)) (node (lf 88521223381137) (lf 11953868503918561476612) (lf 16980484325) (lf 139650057355316)) (node (lf 8560118009301034123428) (lf 7449862223) (lf 16712130791) (lf 17047576702))) (node (node (lf 13221666949) (lf 9002857885867424759956) (lf 51132995575837) (lf 3260741)) (node (lf 188435) (lf 9298023808194401697964) (lf 1892455) (lf 117658213859356)) (node (lf 1859747) (lf 8486466157489704943750) (lf 16040911023) (lf 14362894422)) (node (lf 4094042157) (lf 15101206735) (lf 17114816731) (lf 4094042157))) (node (node (lf 1188959098322862084) (lf 106115288604825) (lf 53332690034775) (lf 3277149)) (node (lf 1286173) (lf 8523341871) (lf 66527500755045) (lf 15033720928)) (node (lf 125906229502117) (lf 1679555) (lf 1007715) (lf 14227955796)) (node (lf 4228243495) (lf 1744981) (lf 9335178535360133824700) (lf 4228243495))) (node (node (lf 7674638256168252850312) (lf 68723839311931) (lf 140202833862863) (lf 3187075)) (node (lf 6375612439) (lf 869299194305118368) (lf 2040041) (lf 126455112319016)) (node (lf 127005338427527) (lf 7315628109) (lf 2056419) (lf 15772418144)) (node (lf 35737416605713) (lf 1761493) (lf 3187075) (lf 35737416605713)))) (node (node (node (lf 1335443) (lf 12550840499) (lf 9224371956933029675162) (lf 3162411)) (node (lf 117108525670547) (lf 139100906021021) (lf 59930162274341) (lf 15436284006)) (node (lf 123705863938193) (lf 15369543813) (lf 16980484269) (lf 117660629778496)) (node (lf 8560118009301034107016) (lf 14027448519) (lf 2039929) (lf 8560118009301034107016))) (node (node (lf 2617434119) (lf 3422871575) (lf 123709890977949) (lf 3227975)) (node (lf 712727) (lf 4362592315) (lf 56631493189671) (lf 10469859356)) (node (lf 29139809902597) (lf 1712325) (lf 140203773452495) (lf 15436636262)) (node (lf 7315365933) (lf 1712273) (lf 68727731888189) (lf 7315365933))) (node (node (lf 9731907717) (lf 1116998273120764072) (lf 69825498701911) (lf 3309923)) (node (lf 33537050976269) (lf 140200686117039) (lf 1621353597059760168) (lf 1925283)) (node (lf 8412526040113556504708) (lf 1794255) (lf 811059) (lf 139652204838996)) (node (lf 12819243183) (lf 46734747664404) (lf 69827176546398) (lf 12819243183))) (node (node (lf 3422740499) (lf 35738221977645) (lf 1843297) (lf 85771570872336)) (node (lf 6375858191) (lf 1597507) (lf 893035) (lf 139649252048936)) (node (lf 26940786663461) (lf 15906480325) (lf 1859763) (lf 126459138850916)) (node (lf 11879702697) (lf 2040023) (lf 3293443) (lf 11879702697)))) (node (node (node (lf 4630585349) (lf 33538661720085) (lf 68725718605909) (lf 3309867)) (node (lf 99516071190661) (lf 106115557073053) (lf 486445941139210276) (lf 16912679036)) (node (lf 1008894837687255184) (lf 56630687883271) (lf 9298226494919463764140) (lf 12885778496)) (node (lf 1417379) (lf 16040714439) (lf 8389615707) (lf 1417379))) (node (node (lf 13355786375) (lf 4161060886) (lf 139103322218701) (lf 3195211)) (node (lf 88520954912905) (lf 8523358271) (lf 495453140528185382) (lf 11275624488)) (node (lf 55528894275589) (lf 1908945) (lf 16040960177) (lf 16912449603)) (node (lf 11611185293) (lf 6107603027) (lf 563017030879117372) (lf 11611185293))) (node (node (lf 10268844169) (lf 4094124083) (lf 8523620447) (lf 3178861)) (node (lf 121506840682645) (lf 35738289143856) (lf 1908967) (lf 98967321215016)) (node (lf 6912548903) (lf 1053962173398220994) (lf 2056437) (lf 14362173526)) (node (lf 16040452263) (lf 9003002017000365523092) (lf 140203773386943) (lf 16040452263))) (node (node (lf 29139004465171) (lf 68723839311901) (lf 53332488618016) (lf 10470227996)) (node (lf 6509830173) (lf 811075) (lf 1941739) (lf 116560312827956)) (node (lf 216195324652584968) (lf 8707854109071898083468) (lf 16712114357) (lf 139653278580836)) (node (lf 11879686313) (lf 2040021) (lf 3326217) (lf 11879686313))))) (node (node (node (node (lf 9518817198302440767492) (lf 12953460881) (lf 16711950489) (lf 3178789)) (node (lf 46732801187861) (lf 95507501207548606221221916) (lf 15504023779) (lf 12886147136)) (node (lf 53328528777233) (lf 1613893) (lf 68726792429645) (lf 12080472116)) (node (lf 97318121824421) (lf 6375989319) (lf 16443547829) (lf 16644923512))) (node (node (lf 11074084997) (lf 103916265447589) (lf 68725987057741) (lf 3350935)) (node (lf 117110136283269) (lf 139100905971869) (lf 9003056068993060733092) (lf 105563585773596)) (node (lf 1351843) (lf 15503909063) (lf 13503584176538449985582) (lf 14227767363)) (node (lf 1053944579064430754) (lf 53331750395921) (lf 17114833147) (lf 1053944579064430754))) (node (node (lf 1122313) (lf 101716973658265) (lf 139103053652125) (lf 3178833)) (node (lf 3959660571) (lf 8523341883) (lf 9076870068535266164902) (lf 14228414548)) (node (lf 99517145063557) (lf 876623) (lf 130857723101360) (lf 123159530176596)) (node (lf 3288719399) (lf 14295916691) (lf 1139548161054703804) (lf 3288719399))) (node (node (lf 918828891648401540) (lf 12819325083) (lf 8523604055) (lf 3309935)) (node (lf 8117414157133615890572) (lf 106115691389105) (lf 15638241449) (lf 117659019165736)) (node (lf 96218610196615) (lf 6241755205) (lf 2023651) (lf 125359358771296)) (node (lf 35737416622097) (lf 47834259308566) (lf 1148553160883421374) (lf 35737416622097)))) (node (node (node (lf 1204359) (lf 3557187603) (lf 8255168603) (lf 3309861)) (node (lf 86321931657363) (lf 139101174472891) (lf 55531981545509) (lf 14362542166)) (node (lf 106113677893785) (lf 11953940561512599404548) (lf 15906676941) (lf 12885450816)) (node (lf 8560081976655523119240) (lf 6375989263) (lf 17114783975) (lf 138555109113976))) (node (node (lf 13221798021) (lf 9002839869819446395028) (lf 68725718556701) (lf 3293509)) (node (lf 5838659603) (lf 9298010295745849426076) (lf 61029942616135) (lf 123155772080156)) (node (lf 1351717) (lf 14027382981) (lf 17114718415) (lf 15033172035)) (node (lf 7315267629) (lf 1712333) (lf 17114816699) (lf 7315267629))) (node (node (lf 92919001325703) (lf 136902151184553) (lf 69825498701915) (lf 3318163)) (node (lf 51131384569883) (lf 1040447) (lf 57731273498665) (lf 15302156388)) (node (lf 125906229436549) (lf 1794253) (lf 1007699) (lf 15772319828)) (node (lf 7449468967) (lf 51132995510293) (lf 1139544861982818492) (lf 7449468967))) (node (node (lf 7674638256168252833928) (lf 33539064504349) (lf 140202699612375) (lf 3219847)) (node (lf 6375858209) (lf 869299194305052832) (lf 16712016041) (lf 11275165736)) (node (lf 783718705347707014) (lf 14832771277) (lf 2056403) (lf 136354475212896)) (node (lf 35737416572945) (lf 14430150809) (lf 3195139) (lf 35737416572945)))) (node (node (node (lf 1597587) (lf 12148170899) (lf 1810525) (lf 3195179)) (node (lf 117110136283283) (lf 106115557138605) (lf 486445941139456068) (lf 1245291)) (node (lf 123708011454621) (lf 8412670172895966150788) (lf 15906480301) (lf 123158187999296)) (node (lf 876591) (lf 14966989007) (lf 1121531563521933496) (lf 876591))) (node (node (lf 4764917767) (lf 4161159206) (lf 139103053766869) (lf 3293511)) (node (lf 5838659591) (lf 69823350956091) (lf 495453140528414790) (lf 136349911810076)) (node (lf 55528894308389) (lf 14027366537) (lf 140203773452463) (lf 876611)) (node (lf 11879686309) (lf 15101206673) (lf 68727664902236) (lf 11879686309))) (node (node (lf 92919001325701) (lf 1116994424494424216) (lf 6510338135) (lf 3342691)) (node (lf 51131384569877) (lf 105565935583406) (lf 15638257893) (lf 16644333688)) (node (lf 1368103) (lf 1925327) (lf 679987) (lf 123159664394326)) (node (lf 16040468655) (lf 50583239688212) (lf 69827176546366) (lf 16040468655))) (node (node (lf 3025491222364862709779) (lf 35738221977629) (lf 53332622934096) (lf 117657408552976)) (node (lf 1318945) (lf 565315) (lf 909419) (lf 105565196386356)) (node (lf 57727112241189) (lf 15906611405) (lf 9224480056518695862450) (lf 15301697636)) (node (lf 106114751783057) (lf 1761433) (lf 3326211) (lf 106114751783057)))) (node (node (node (lf 2483200005) (lf 32988906012708) (lf 51133398294557) (lf 3326251)) (node (lf 117110136316053) (lf 139101174472877) (lf 130307766132901) (lf 17046896766)) (node (lf 303139) (lf 12027664488512300269574) (lf 1957999) (lf 15772155968)) (node (lf 1532077) (lf 16040845519) (lf 8389615675) (lf 1532077))) (node (node (lf 10134610055) (lf 34088216215574) (lf 123709890863261) (lf 3244363)) (node (lf 10805780629) (lf 4362592303) (lf 9076870068535266394310) (lf 12080930868)) (node (lf 88255274378863047984037892) (lf 1712265) (lf 16040730801) (lf 16913031292)) (node (lf 15906218149) (lf 5704933395) (lf 68726725247036) (lf 15906218149))) (node (node (lf 11342585993) (lf 4228341787) (lf 69825364451415) (lf 3309933)) (node (lf 121508719763613) (lf 35738289143840) (lf 15638257833) (lf 105564391079976)) (node (lf 56627600613383) (lf 1679437) (lf 2007267) (lf 15772336214)) (node (lf 16040583343) (lf 1761367) (lf 1148555360443678942) (lf 16040583343))) (node (node (lf 46731190509587) (lf 33538661785629) (lf 1013431976714698912) (lf 1245219)) (node (lf 4362346513) (lf 1614019) (lf 1958123) (lf 117659824472116)) (node (lf 468400752277372964) (lf 1695823) (lf 16980549861) (lf 15435915366)) (node (lf 12953460909) (lf 1745049) (lf 3178773) (lf 12953460909))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb7a2d2c4fb0b49 0x3ee07d87958576 0x1e5e18d845307c5 0x8a611485630465) (w 0x17622b1c0a1028e 0x1e6e16787998b36 0xf423cec3bb07c9 0x69a3cfc5b70a9e)) (q (w 0x17623d0c2d305aa 0x138c1a047a38a9e 0x173c2ae85ca8f4b 0xa64121822c8b97) (w 0x1e9e22e879a8b9f 0x1296252855f0955 0x6641668159046d 0x17cc3038619027e))) (q (q (w 0x1c2f585f10bda 0x15ac2ba84c08957 0x15a42b785de8f53 0x1eb62a882388f57) (w 0x155c1f247af8bb2 0x1ece10582388f63 0x169c2e247b5816a 0xeec1e947b78b02)) (q (w 0x1eee05a83e68f73 0xeec05a846707c9 0x1efe0ec81708f7b 0x1f0639082530dbd) (w 0x1f0e385850d0e05 0x1f1612382430dbd 0x10243e3c3ff0ea1 0x1a6c1fe868c8f93)))) (q (q (q (w 0x10143b747c98f92 0x1a423e6c4090f97 0x1f3e3e6869b0806 0x1f023e8c5a70b91) (w 0x19bc31e47d384a2 0x1f4c12686f08fab 0x160c3e847c18f82 0xeec1f147d38536)) (q (w 0x91c12586f08faf 0x1f661ff87468497 0xfdc3ab47db880a 0x143425047dd880a) (w 0x1f861ff87128fbf 0x1a6a3f1c4eb0941 0x1f043418687049e 0x1f962a785d48f83))) (q (q (w 0x90434347e787c6 0x1c5a3f4c7c50d06 0x10143b947eb880a 0x1b7412987088fdb) (w 0x169c2e3424b8496 0x1fbe15e85d884a7 0x1aaa3f8c4cd0ecd 0x8b23f9c6a5013e)) (q (w 0x7ec0d347f58ad6 0x1fe620487088fef 0x1fee353824d0d45 0x1aba3fec20305e5) (w 0x82c11147ff880a 0x200e28685ca9003 0x1f1437b824d0db9 0x18743278642900b))))) (q (q (q (q (w 0x69a403c1990692 0x85c11648098a62 0x1f9a406c0971017 0xbaa1c5c38b0722) (w 0x14c42a143918406 0x1722407c50d0fcf 0x17e430f48118536 0x1e84175461f8332)) (q (w 0x126a409c29b0286 0x160c2e448158aaa 0x16ac0d34817854e 0x206e15882e09033) (w 0x1fcc04c809b0df9 0x1fce0db81a68137 0x1cee36b873b0031 0x207622385130b95))) (q (q (w 0xfdc40fc4090ec1 0x208e2d388169043 0x1a72412c58b0b2d 0x9242cb48278846) (w 0x1c0408d86f69053 0x1d1c08d87129057 0x1d5c08d8714905b 0x4440878716905f)) (q (w 0x49c09481909063 0x20d61dd83d49067 0xf5241bc5a10bb1 0x18740cc48398aae) (w 0x138c0b581928c3b 0x20f622088169077 0x6521cec39d0a71 0x152a29cc1fb0286)))) (q (q (q (w 0xf9241fc51503fa 0x6fc2a148418f46 0x64a421c4f1032a 0xbca422c4f10406) (w 0x16ea423c10f0542 0xaf411b48498852 0x213618984a69097 0x8822d8c5b10aed)) (q (w 0x115c1f1484f8aae 0x214e081847890a3 0x14941a487d50cc5 0x21562d385de8fab) (w 0x186442bc66b0be1 0xa940d34859800e 0xb0c3cc485b8526 0x1c42b863e90bb))) (q (q (w 0x8c0c048578692 0x2186105821e90bf 0x1262431c66b0c7d 0x11541f148658a9a) (w 0x21a628c84a090cf 0x8da435c2690459 0xaa40d3486d8416 0x17e42fb42a9852a)) (q (w 0xf442a984968bef 0x21be094816e8bf3 0xc1c2504871808a 0x24c405487387a2) (w 0x21d609b817e9017 0xf4a2bbc5a90aed 0x21e62128877810e 0x55c10582cf046d)))))) (q (q (q (q (q (w 0x21f62cd85ba90f7 0x21fe1e98557046d 0x150c1ca851706b9 0x15021cac3010a92) (w 0x1474440c5490372 0x62c0b748838a82 0x16bc0d3416f83a6 0x22161d1847c8317)) (q (w 0x20a2443c59b0b6d 0x14142db48298afa 0x17c400348898946 0x15ec25045f18be6) (w 0x7640e982ea8be7 0x88c2ab83d29117 0x15241b8851c911b 0x117423c488f8a86))) (q (q (w 0x224e13485ba9123 0x16da44ac61f0cd1 0x1ec1eb489786d2 0x226e0b481a69133) (w 0x88242cc8590331 0x3dc174489d8aa2 0x186630c819885d3 0x16da44fc555046d)) (q (w 0xd22450c3d30a9e 0xa2c0d3463f8c7e 0xa8c14881a69147 0x22962a785ba8547) (w 0x143425148a787a2 0x22ae28d84a29153 0x1762456c58d0b2d 0x17ac00348af8aa2)))) (q (q (q (w 0x10941e945eb8bda 0x22c621284788bdb 0x8f20c5c5030315 0x169c2f045038576) (w 0x5be094816e9167 0x74429282b71129 0x8ea44ac5d50bb2 0x155c1f348b58416)) (q (w 0x22e62a885ba916f 0xa0c45dc0870441 0x22fe15d886c917b 0xf8a460c07b07a5) (w 0xa5c45148c38a9e 0x23162ca87ce9147 0x231e2a483710a85 0xbc417681f71145))) (q (q (w 0x232621787b883ef 0xf4a465c1f905e1 0x6dc11448cd885e 0xa740d348cf85e6) (w 0x7fc179428d851a 0x8540a9822a91a3 0x148c40348d3833e 0x154c25d48d58a42)) (q (w 0x2366233879a91af 0x8a2468c29711a1 0x74c17848db8132 0x235e46b83e691bb) (w 0x9601280270451 0x1fca46fc50d0b8d 0xf426247f383aa 0x8cc10a87f2807b))))) (q (q (q (q (w 0x1782119c2f3045a 0x23862c784c90ada 0x8aa465c7a11195 0x177a471c55f0aea) (w 0x15d411748e58a52 0x164c26448e78abe 0x13941d9854891d3 0x17de2fb800691d7)) (q (w 0x12e2476c58f0981 0x120c25d48ef8906 0x23ce0c585e091e3 0x2e605d800f0171) (w 0x2ee14f828f034d 0xaba47ac0871199 0x12fa0d1c19b0346 0x14c40c542af890e))) (q (q (w 0x178a47bc5e70bc6 0x166411c88f98562 0x218c31548fb8aa2 0x12a2431c30f0692) (w 0x171a254c5c50ada 0x8b4119857109fa 0x179a119c29b05da 0x54a2f2c5e50aca)) (q (w 0x179e0938029037a 0x1222196c3010659 0xbfc18b4489860a 0x5c60948170862f) (w 0x54a27ec4fd0a39 0x49c0a84153824e 0x556093815482a3 0xe7228ec1290f7d)))) (q (q (q (w 0x49c3f9439d89fe 0x173e04c85ce8f7f 0x592285c4f50a15 0xbdc18741658242) (w 0xc7e17c831e861f 0x149a190c2f90641 0xbdc186452789ee 0x149627b8524861b)) (q (w 0x4fa242c4f90909 0x47c0a0413f823e 0x1fce029883a8283 0x213229cc2410a71) (w 0x15fc455483b8b0a 0x140e05a8502909b 0x210a254c57f0951 0x6841ca484383fa))) (q (q (w 0xe560d288d28343 0x23521c5c4630715 0x49c40948ab89ee 0x47e08f84aa9027) (w 0x1a255c5f5000d 0x18540cc40078bde 0x17d630b81988bdf 0xd220ccc61b0331)) (q (w 0x18f41a446158c76 0x186e32083488c2f 0xd2231dc6430691 0x195c24243498c8a) (w 0x190632984848c7b 0x1212321c6550909 0x19c42d244858ca2 0x17be33685ee8b4b))))))) (q (q (q (q (q (q (w 0x121230ac66d0c29 0x19bc30444858cda 0x1e33780068c13 0x185a2fac66f0be9) (w 0x19bc32046178cde 0x180633586008c83 0x18aa305c66b0c15 0x19ac31a462b8cd6)) (q (w 0x1836332860c8c6b 0x662316c6650c59 0x199430d41998cca 0x18be327862e8c37) (w 0x192231bc64f0c6d 0x193c25546458c9e 0x18ee327863a8957 0x18122fec6270bf9))) (q (q (w 0xd4c00c46058c4e 0xc0e181801886a7 0x6217fc2ff0031 0xbd400c46278e72) (w 0xc06180801885eb 0x62182c3050031 0xd6400c434d869a 0x1926371801886b3)) (q (w 0x62327c7330031 0x1c4400c46518e52 0x195639f80188ca7 0x6232bc7430031) (w 0x1cd400c46658e5a 0x19b634580188cd7 0x62337c7310031 0x1aa400c46718df6)))) (q (q (q (w 0x5e00b835c8033 0xd72345c6c506b9 0x4c1ae400d801a 0xd7636a868a8027) (w 0x189a244c12d0911 0x1b0c17a46278da6 0xc16096830485eb 0x190a31ec1250c79)) (q (w 0x4942424643824a 0x4960928640890b 0x193a320c6bd0c91 0x1b1c32846498d9e) (w 0x194636086528c9f 0x195a329c6d90ca9 0x1b2c33246558db6 0x1996368866a8caf))) (q (q (w 0x19ba335c6810cd9 0x1afc338466d8d9a 0x6635080188cdf 0x1ed2338c2411025) (w 0x4dc24e468b8576 0x4dc40a821e8d53 0x83c10688588d8b 0x4c00b873a841b)) (q (w 0x8e236ac787001a 0x1bee15d86e3816a 0x152c2d581fd0555 0x15fc28685cb0b8a) (w 0xec42a042ab89ce 0x11b400947118a1e 0xb3c3da472988d2 0x1cc610582208e5b))))) (q (q (q (q (w 0x1cce0a48217045d 0x201a39ac2c305bd 0x126c27a81af06d2 0x14a42a147398932) (w 0xb5a3a1c4df0e7f 0x169c42a85e303be 0x1194230863a85af 0x204e13e80fa8f0f)) (q (w 0x130428881690315 0x163c29487430bc2 0xbc240ac4e7090e 0xac11548d385aa) (w 0xe561ca821511ab 0x23f611485e701cd 0x23fe24c854d0b6d 0x215e1df83bd10ad))) (q (q (w 0x2062480c8390441 0x6e62e585c90372 0x178a40cc89d0b75 0x6fc0a9489d8b4e) (w 0x15c4115822d0056 0x8b2015c5cb0b92 0x20da1cac215072a 0x24c3274837889e)) (q (w 0x24160ae88ee9207 0xf5a483c45108f1 0x84c11c490986d2 0x24362c8889c9217) (w 0x1722487c419120d 0x57425d49118b56 0xb3c22e85da9227 0x4c00b8650922b)))) (q (q (q (w 0x56c11d4917801a 0x3400986549233 0x154037491b8f1a 0x105c1e9405580c6) (w 0x1be16485d880c7 0x1e22164c42308f9 0x247627a84fb0b72 0x16da143c623050d)) (q (w 0x8442ac462389f6 0x24862cf85ba923f 0xbdc1e8492384e6 0x72c2ed492585f6) (w 0x17bc31049278392 0x8424e41f183e2 0xea430a86468c43 0xc342fb86308c8f))) (q (q (w 0x2152186c2f70042 0x13e424c49298a52 0x13fc0ee885a9257 0x155425d44ff8252) (w 0x7240e3823c925b 0x24c60e48236925f 0x16fa311c4f50c45 0xc242fc4933835a)) (q (w 0x9b449045f98a0e 0x24de01b84ba926b 0x24e60e581c711dd 0x24ee2f285290f05) (w 0x215a49ec4830931 0x24941e983d70612 0xe1c1c684b6927f 0x24de01a89369283)))))) (q (q (q (q (q (w 0x18824a1c5290a91 0xdb424e46218272 0x13dc2ea494586ce 0x1f4c3c5494789f6) (w 0x125a4a4c7890e3a 0x14a42f2494b86da 0x253e19384be929b 0x24da4a8c52909ba)) (q (w 0xed41a049538906 0x24ae27a892a92ab 0xb7a4abc02f05fd 0x54a15ac26d056a) (w 0x7c0c041538a2a 0x24ce0d7893292b3 0xb824adc5290bd1 0xaec170495d857e))) (q (q (w 0x255e093895692bf 0x1d5238fc71f122d 0x13e424b491788ba 0x14bc42a449789ea) (w 0xa9428a825292c3 0xd943cf49638b06 0x197c285496586c2 0x25a60da89678c76)) (q (w 0x18fa4b5c6690a49 0x14142a5496d8c6a 0x25c6211847892df 0x25ce26e85290981) (w 0x25d60f181e90c39 0x5c00680130cad 0x15cc25f475f8ebe 0x1374193852907d6)))) (q (q (q (w 0x25e62b685e892ef 0x176a4bdc3bd07a1 0x1e8447b497d8586 0x7e43d088f292ff) (w 0x199c29248f383fe 0x24141c484ba8ccf 0x26060ae8483099e 0x260e26e8529118d)) (q (w 0x171a4c2c52911e6 0x14b426349878b56 0x262e0f085489313 0x246a4c6c01312ad) (w 0x20723c6c78d002e 0xe9c23e491b854e 0x26462148478931f 0x7fe0ff81f9034d))) (q (q (w 0x264e09581270455 0x8ba4cac9630f41 0x37405445718ae2 0x265e08982f28153) (w 0x2666055831907d5 0x6605280a70031 0x264a052c20705e5 0x624cdc6a10532)) (q (w 0x14042444019812e 0x122646a822c812f 0x220a280c59b0ba9 0x19407348838a5e) (w 0x144c22187b680cb 0x12240a9822a8f6f 0x54e2b2856b0b8e 0x224a244c4ed0b2d))))) (q (q (q (q (w 0x79c4ae48938b32 0x484091823a91ab 0xae449c82e08243 0x24e64a0847a8247) (w 0x197a4a0c039063d 0x2576285830f0c5e 0x26761e981b50042 0x267e28383090f3d)) (q (w 0x268615c8161046d 0x12da4d1c1630475 0x24e44d2c3850702 0x269e28285be9273) (w 0x26a629484dd097d 0x16e24a8c59112a1 0x42445849ab84f2 0x1e8414b88ce935b))) (q (q (w 0x8ce2c18232919f 0x15fc4d7c50d0b89 0x163c29488f29363 0xf601d803c9367) (w 0x94a4dac50f0a95 0x14c405d82eb0a7a 0x14542e5453d9166 0x23443d082ec936f)) (q (w 0x26ee05a879c9373 0xc3a473c8e7094d 0x8b24dec5eb0c52 0x53425149bf8b12) (w 0x115c23d49c18a22 0x128a4e2c1031387 0x265429e49c7890e 0x27261d185468a7b)))) (q (q (q (w 0x272e15084450fa1 0xbaa1c5c38b0725 0x24cc171439383f2 0x166c2eb49cd84f6) (w 0x102c20683d2939f 0x1ff612087fc881b 0xbcc17682670f7d 0x2496211892493a3)) (q (w 0x1eee17d82f90f75 0x17924d6c4551359 0x3f423c49d38a62 0x11fa4ebc45713ab) (w 0x163c4ad43b7876e 0x276619184be92b7 0x8a24edc58f0a6a 0x23924eec2470292))) (q (q (w 0x164c4a748e58b1e 0x14bc23685e4929f 0x237e2bf88de93bf 0x542399c5870e65) (w 0x274411449e1837e 0x524120822893a3 0x2796278818c93c7 0x15fc2d3829f0b8d)) (q (w 0x169c41e49e78a36 0x27ae105855893d3 0xb824f6c11708fd 0x27c615d89ef8206) (w 0x21724f9c2050a91 0xac44e949f588aa 0x8ce121823293ef 0x8ba4fcc29b0ff9)))))))) (q (q (q (q (q (q (q (w 0x1ec41a49fb8292 0x6340ec82f093fb 0x14344c349ff83ea 0x28060ea8546930f) (w 0xb72501c487094d 0x16044e54a05857a 0xe5c1cc85e49397 0x28261678238940f)) (q (w 0x282e2c98327098d 0x165a506c5a711bd 0x200a507c57d048a 0xa9c46f4a11854e) (w 0xeac2a44a138b4e 0x152c1cc8542942b 0x285e09784a48733 0xb7a50cc5330a85))) (q (q (w 0x115c23c4a1b8212 0x281e5038546943b 0x287e087809901c5 0x1a22510c329097d) (w 0x1a263dd872b07ee 0x1282511c10305bd 0x15842b984a713c2 0x289628884a493c3)) (q (w 0x26be2bf85a7135d 0x8ba513c5790b2d 0x1732514c09f0b12 0x161c1174a2b882e) (w 0x524048822e945b 0x11b44b04a2f8b0e 0x6f60de815092c3 0x220e1a583ad1105)))) (q (q (q (w 0x193a518c7b10475 0x1d3c009800d002e 0x24404e864e9467 0x52410a822a946b) (w 0x1fde0f987f6946f 0xaa429681f50a85 0x7d40c94a398b96 0xeec1f34a3b82d2)) (q (w 0xb41ed8316947b 0xf6e2c784be805b 0x28fe294858f098d 0x290616382cd100d) (w 0x1a9a017c02f02a1 0x2242fb4a43854e 0x108c4534a458102 0x4c00b866a948f))) (q (q (w 0x8e2524c699001a 0x9940d34a4b8f62 0x29362e485c50382 0x2122106c20d0441) (w 0x17406148498506 0x2dc48c813e949f 0x187430c84ab0c16 0x87c0d985be94a3)) (q (w 0xe41f34a538502 0xc8252ac0b70476 0x115c3ce4a578702 0x296e081897094b3) (w 0x1f941f24a5d88ae 0x297e24389508fcb 0x165a530c51304a5 0x5344264a6389de))))) (q (q (q (q (w 0x299e05a823a94cb 0x14a4534c58f1165 0x17f62fe804c94d7 0x15be2f4856f07d5) (w 0x17a62cd84550ba9 0x16e2536c4230f71 0x5a44c44a6f8a16 0x29c6294888e9313)) (q (w 0x9042c3828b146d 0x2d41fb86c894e7 0x228a090c67f0242 0x19fe4dc88d11196) (w 0x1b262c2831307b9 0x30a465c52f1429 0x9a417548d180c2 0x285622085c89373))) (q (q (w 0x207253ac5310175 0xbf43214a778542 0x18f617e863c8c87 0x492242c2fd0909) (w 0xdcc016412585fa 0xbf604f8a34805b 0x23ba478c4cd11e1 0x13344a94a35899a)) (q (w 0x261e2bf898692a7 0x28ea408c57d1021 0xa6450f4a3b89be 0x28de2c38a36943f) (w 0x2622517c247145d 0x16444bb498989be 0x29e6266893c92ef 0x23524cfc42b133d)))) (q (q (q (w 0xd5c44148d581fe 0x26162c789849107 0xaa0a9c55b02a5 0x133c482402b8b06) (w 0x28e626f8a38920b 0x130e2618567098d 0x2612263c217145d 0x10ac2fc498586a2)) (q (w 0x259621589648bf3 0x1dd229ec5830a79 0x2002517c4d109a6 0x3c0544a7b826e) (w 0x10841a440098012 0x1104508400f8832 0x263600b898c8153 0x96c038893710b1))) (q (q (w 0x5fc111821f0392 0x574105886d0476 0x6b410f48598242 0x574105885902fe) (w 0x216400d822290b3 0x133c0c086890416 0x216609b848302ba 0x88a508c90509ee)) (q (w 0x4844de413d827a 0x29f62048686937b 0x29fe2d4843b102d 0x197a513c4ef144d) (w 0xdd42e54a818c8a 0x2a0e1d9847e86eb 0x97612d825d046d 0x72444fc89f0971)))))) (q (q (q (q (q (w 0xa942e54a858396 0x134c37a42a58a2a 0x115c4dd8754950f 0x16441e483ea9513) (w 0x2bc109823a9517 0x10ac44b83d0951b 0x17ac2ff808a912f 0x6ac0a04a8f8242)) (q (w 0x117422b87649523 0x119c16788409527 0x1840c94a95816a 0x3f40808674952f) (w 0x2bc05b8a8e8ceb 0x164423583ea9533 0xec421f847e9537 0x2a7613d85ba88ff))) (q (q (w 0x16862d0845f0ba9 0x201a54fc6390641 0x2a86090845f08c6 0x2a8e2af857307b9) (w 0xd8e23d836308f1 0x22aa44ac1211129 0x48439c48ab8242 0x17ae09085ea8e73)) (q (w 0x215a003c121000d 0x4842fb48578242 0x17c609085f08bef 0x1872255c1210955) (w 0x48430f461d8242 0x186609086188c3f 0x17d22f7c1210bdd 0x4840cc45f58242)))) (q (q (q (w 0x24fe090893e8333 0x25d2403c121100d 0x4840f849758242 0xc36090830c83e3) (w 0x832520c1211481 0x484522420d8242 0x4860908a50948b 0x592528c41308e5)) (q (w 0x20ea552c4ab0c26 0x12ac30e4aa789ca 0x191c0f688069553 0x2ab61618a229557) (w 0x2abe3ac81370dcd 0x17ea558ca450691 0x12ac3074ab38bd6 0x4c3364ab5827e))) (q (q (w 0x2ade3b68017001a 0x2ae628983af0a81 0x292255dc5f70691 0x264255ec4470876) (w 0x85c3354abf8212 0xe42012c22b004a 0x2b0616c86830fd2 0x22cc209839f1491)) (q (w 0x94c3e9837712fe 0x1a044ca829b0b06 0x1a324b1c9630d32 0x12ec18e893f07b2) (w 0x4e4118807b1302 0x1a3c0ae8a79025e 0x15ac2c585910d36 0x1a54267848312c6))))) (q (q (q (q (w 0x1a644ca8a6b1582 0x1f4c20b86810d2e 0xa6c2c182530a0a 0xa6c2d388df0d26) (w 0x24fe08982ee87b3 0x258e11d85550971 0xdd253cc2b10f69 0x16a4224437386e6)) (q (w 0x88a1bac5c70b96 0x29ec3e04ac1826e 0x29d653a88b29587 0x2b162ce8507100d) (w 0x632563c0590cd5 0x226a013c193004e 0x7c55a489b8252 0x2a3a55ac21f0442))) (q (q (w 0x113431f4ac980e2 0x9dc45d4acb88a6 0x2b3e0ab84c0959b 0xc82568c4d70981) (w 0x26ea569c63f0c6a 0x57411b4ad58896 0x2b661588ad78416 0x17ca56dc15d0305)) (q (w 0xfdc5244add866a 0xd441ab835b0ebe 0xd5e2c785e086a3 0x25aa1adc5f7153d) (w 0xbc250496b8c3e 0x2bc1f24a9f8946 0x2b86021886e95bf 0x8f2571c8af046d)))) (q (q (q (w 0x82437d43e187c2 0x6c40da849895cb 0x9ac13a861e95cf 0x574496884a95d3) (w 0x24b62fb86389097 0x2acc0264aeb863e 0xc7405b88d69567 0x2bb6305861891af)) (q (w 0x2bbe2ce841d0b6d 0x1db63b684050d31 0xaf442583e115c5 0x187c33443e182ba) (w 0x2bc620b80e69097 0x16e2579c12f043d 0x4bc1124af58b36 0x2be622a847695ef))) (q (q (w 0x87a57dc3bb07a1 0x13742a14afd826e 0x254e4a984aa95ff 0x126a580c5ef0cb9) (w 0x23c209cc1390616 0x17c2581c15f063a 0x16da582c61902b6 0x201a583c59d0816)) (q (w 0xe42fb4b09835a 0x5942fa86109617 0xb0415b861c961b 0x2c461dd8896961f) (w 0x2822073c06701cd 0x13742604a098156 0x2c560d5821e9627 0x201a58bc54d0971))))))) (q (q (q (q (q (q (w 0x5745464b19870a 0x2c760ad8a8e9637 0x115c05a87b10df5 0x263e213898e963f) (w 0x1d3c52cc0b514b1 0x1a663b6869907fe 0x21b23a7c0b70be1 0x12e23b6c2dd02ea)) (q (w 0x11ea590c1cd03a2 0x3f445849c99392 0xd4634c83509647 0x128a34cc41710a5) (w 0x55c4364b258afe 0x2242f84b278562 0x65409788009653 0xcc01c81829657))) (q (q (w 0x34416e4b2d8642 0x24b452b4b2f85c2 0x60c0188a3c925b 0xf420afc15f063a) (w 0x14024a5c3091296 0x2cc623183e30712 0x186e30d864d0861 0x16ea599ca5707c5)) (q (w 0x2cde20e8b358b3a 0x241454684f71575 0xa6c5214b3982ba 0x2cee1c386149487) (w 0x2a0a59ec0390301 0x10c259fc1170882 0x16642ea464b8c96 0x2a43b94b418b9a)))) (q (q (q (w 0x167c53740a98efa 0x18544038a6f8cba 0x18543258b43883a 0x2d1615e85d68c97) (w 0x57456d8a910301 0x2d1e255835b0c1e 0x2a63c980a90d75 0x2d260c08a910305)) (q (w 0x1c725a5c01d1379 0x2d3627a84fb1356 0x66614481990c49 0x5c3374289835a) (w 0x166c58883488c4b 0x18925a7c45f08c6 0x199a312c00d0026 0x1a72333c3210c6e))) (q (q (w 0x1a4434f867d13d2 0xa6447e49e98d0a 0x152a47ec2430132 0x29225a8c50d09ca) (w 0x26bc3814b5388d2 0x192a5aac70b0e1a 0x192e20e880704da 0x2d2c0ae885f1379)) (q (w 0x2d5e14d82f290bf 0x169c4d788170d61 0x1a741ec869e96b3 0x43c47e43d98d0a) (w 0x10b455d48fd8d62 0x256220fc085083e 0x7c0c249598036 0x13e42ac4b5b8036))))) (q (q (q (q (w 0x137451f4b5d89f6 0x7960f2861896bf 0x2d5e121811b16ad 0x1ba5b0c1cf0c31) (w 0x1ac559406f8b46 0x82c098811e80d7 0x96c2ec411f826e 0x121c1ed4b638b46)) (q (w 0xc3a5b2c4d70a52 0xd9c218864d0c5a 0x18a418d84848863 0x16d42ac830f10c6) (w 0x18fa242c3670862 0x792316c42b083a 0x139425241e583d6 0x11044d741eb8a1a))) (q (q (w 0x71c55981808c9b 0x1a242f8861903ca 0x1c5c202868696cf 0x167c13985bc96d3) (w 0x1a24035818284e7 0xf541b389bc80d7 0x4d44004b6b87a6 0x72430c4b6d8112)) (q (w 0x1c043e9877096df 0x9842ac4b718ee6 0x25243834261846e 0x8dc12f80d89293) (w 0x1a40f2821104ba 0xd6c5a3815d1566 0xf3c4de834306d6 0x16da034c6890be2)))) (q (q (q (w 0x97e11b80d98aa2 0xd0e39189af0e31 0x8a25a3cb5f0d29 0x295c23b4b738486) (w 0x9a457b84a894af 0x2022254c50d1006 0x159c47b885504ca 0x7ac25081270376)) (q (w 0x237c286857f09ca 0x2cf20f5c3510b4e 0x2ce05983e70066 0x60a0dec0290379) (w 0x2bc03b4809808e 0x2db40678b6b00ef 0xf4c105822114aa 0x114c4314af78776))) (q (q (w 0x10341b38af70862 0x2d745b683d307aa 0xd6a218c3bb0416 0x11941f3823b02ba) (w 0x20410583bb016a 0x10c459ec68915ef 0x82c52a8b6d1376 0xd5a218c6890776)) (q (w 0x2cf44004b6b8a52 0x2db452a8431026e 0x10c64dd83bb0416 0x16fc59ec3690a15) (w 0x121c2948ad096eb 0x78c5a14ad18b1e 0x3bc1714b438856 0x2d0e5a18b7785ba)))))) (q (q (q (q (q (w 0x12141f380af1379 0x103411084230856 0x2db447a83d307aa 0xeec1058a5516ba) (w 0x12f60ae84bc890b 0x12125bcc4650c59 0x10c44dd868915ee 0xeec1058a5516da)) (q (w 0x21d40e4886c890b 0xa04255861d02b2 0x200410f808104e2 0x2d7452a8485026e) (w 0xeec218820b16da 0x2a0c34844318d12 0x3160628076890b 0x2d24187862f0c1d))) (q (q (w 0xe1c1f38031006a 0x600088630002 0x10cc21e89610c49 0xd44380870d16aa) (w 0x11940008aba8c1f 0x15b4250462588c2 0x107e03f841e8c5f 0x140c1f3815d15a5)) (q (w 0x2a0e1dd80b508ca 0x31631282130189 0x1e2a2e9c5d30ab1 0x2aee3bf877715a2) (w 0x55c0ad815d1506 0xf541b3840d0a06 0x2bde23383bb07a6 0x18cc001885f0641)))) (q (q (q (w 0x430d8617018a 0x11941f38af71292 0x105c20680b508ce 0xeec1e983d506ce) (w 0x163c29b88548007 0x135c25040c590b6 0x242e057890a8c2f 0x1f4436080c50e35)) (q (w 0x3161a885830fa6 0x174e10985d31215 0x604190823507cd 0x15642fb8023003a) (w 0x118c1dd86430ba6 0x8c00e81808ba7 0xa4a4ca8d0bee 0x2b4438240038d12))) (q (q (w 0xd6a5bdc7030e1a 0x2d640544b7d8042 0x2df41e88417083e 0x56c0ae8b7b1576) (w 0xaec281890b02ae 0xeec05a83e70d12 0x107e20286848153 0x46c1194b598e02)) (q (w 0x1a7c36d87730e4a 0x46c46782ec8467 0x25fa5bfc3510486 0x8a411681bf0ad6) (w 0xa6c121899304a6 0x8cc2c18b6907b2 0x11940548b5906a2 0x112c001807b08ce))))) (q (q (q (q (w 0x57456887828153 0x10143b84b8182ae 0x2a6054869d1707 0x56c5a4c0331691) (w 0x56c5a483e6970b 0x18263048007016e 0x34e06b80d305bd 0x35e4dd84310151)) (q (w 0x24a2119c2330e19 0x121c30b49298b1e 0x1e861a887a08c2f 0x19c20d3c351034d) (w 0xd44447467186a2 0xaa61a882a8911f 0x228a151c3510545 0xd4414648a386a2))) (q (q (w 0x1efe1a887be851b 0x216a05dc3510175 0xd440fb485b86a2 0x361a8800c83ef) (w 0x4a0dcc3510371 0xd4400b401386a2 0x1ca61a88728802f 0x25fa479c35111e5)) (q (w 0xd44467497f86a2 0x14f61a8853c919f 0x19fa0ffc35103fd 0xd444ca467f86a2) (w 0x26ce1a889b2932b 0x29324e8c35113a1 0xd443fb4a4d86a2 0x28e61a88a388fef)))) (q (q (q (w 0x29c24c6c3511319 0xd4444d4a7186a2 0xd461a88a749137 0x24bc0f281ab03e1) (w 0x2e1459682110c16 0x18cc5be8a550166 0x79601083bb0c12 0x982304c5b301ad)) (q (w 0x256404542618422 0x115c304492f951a 0xd8423e46099376 0x2a3c2fb81090692) (w 0x1dfa53ac0210d12 0x1e22494c78b1252 0x2b443684b498c46 0x2e1609486cf0db6))) (q (q (w 0x1da25c3cad10e35 0x228a5c4c76715a2 0x46c5bf82f103ae 0x163c34a8b8b8486) (w 0x23ee5c485e511f6 0x90c08d829905d9 0x23ec34f87730d76 0x161c43548fb970a)) (q (w 0x1c742de82430412 0x1a5c3838b5d0eee 0x1562435c4f509f6 0xac431988fb024a) (w 0x2a34485832102ae 0x794002807f00e6 0x1194233844b0d12 0x26ec054886b16d2))))))))) (q (q (q (q (q (q (q (q (w 0x2d41f3807b079e 0x23ee2188a590776 0x23ec546815716f5 0x2a41f3886b03ca) (w 0xf3c05a846708ca 0x1a2421889bb0776 0x247a0f2ca5900f6 0x56c56948fb8b3e)) (q (w 0x10ac3168601125e 0x119405483e7085e 0x29643448431016a 0xeec0f283d10816) (w 0x173c35a491f9376 0x2e261048587085e 0x2d743bb87890e3a 0xf4448f86970e0e))) (q (q (w 0x182421883bb03ca 0x57c3068a9083cb 0x22c54786030166 0x57e34484310776) (w 0x180e087811b0d5d 0x18364678b8b0bc9 0x1a403548cf8c06 0xd841b580ef01ea)) (q (w 0x2d4312823d07ce 0x256454789bb0776 0x2a3446b84310d12 0x2a3c21783d102ba) (w 0x57454688d712b2 0x79434484310776 0x1c745c4886a80d3 0x1a5c3838b5d0eee)))) (q (q (q (w 0x1ec21883bb00d2 0x10c44dd8a590152 0x55c0ae8b8680d3 0x1c9423283491292) (w 0xf4c21580010e32 0xf5438e86090e46 0x26ec2188069081a 0x174a054c3bb0d12)) (q (w 0x18ec4a4863502ba 0x118c2cd8b4f0c5a 0x103421580010152 0x1c7439183d307aa) (w 0x1a2421889bb0776 0x242a054c0690c12 0x3c6109807701e2 0xeec000885f15a5))) (q (q (w 0x3d634484311376 0x1e2c35a8099119d 0xf9c07880f50ed6 0x161c4cd80b508ca) (w 0x2a4225824311fa 0x26ec20683d514da 0x10ac20b88c902e6 0x3c603483bb07a6)) (q (w 0x1a4433e81170909 0x2a44dd844b01e2 0xf4c20b88c914da 0x19ba054c0690776) (w 0x2a45ac40f1801a 0x2a6034843114da 0x26ec05484570005 0x173a001c0690862))))) (q (q (q (q (w 0x119c00140698b0e 0x2c6c0af40039376 0x2d0c0f48b768153 0x5fc25a864281eb) (w 0x16d44ba81410ab2 0x182c07a826d04f6 0xf9c1c3862d0c76 0xeec5478ac900e6)) (q (w 0x102c00186890862 0x192a07ac42b1376 0x2d6c0f181e908ca 0x57e40980028283) (w 0xaec281890b1639 0x10c41dd83d10042 0x7960af80030d12 0xc07a815b0a05))) (q (q (w 0x10ac0a081e502be 0x1a244dd815f03ca 0x39a07aca590006 0x53c088847f076e) (w 0x9a411886b5029a 0x8242c38417085e 0x1ddc3b58623123a 0x3d434b870716ba)) (q (w 0x26ec22584310776 0x39e52c807b0c12 0x2bda07ac2b90c39 0xc4dd868901ce) (w 0x1fc0008a7481cf 0x11f41e983d106c2 0x10c41dd8109084a 0x113422987890d12)))) (q (q (q (w 0xc07380d71376 0x8443140038c12 0xc645b241118d12 0x2a6405483e70f06) (w 0xeec1e983d10042 0x1e4c3bd86890862 0x18244dd80d708aa 0x1dea054c00301ce)) (q (w 0x5363c981419702 0x24bc1ea80011291 0x10840078605029a 0x115422680030152) (w 0x39c3c480d708a6 0x10c44dd83bb0c12 0x17bc14340018d12 0x3e2308ad28007))) (q (q (w 0x1a240028a8d02ba 0x26ec1c380010bf2 0x4cc5b781828153 0x2cc0198211047a) (w 0x2a3c3008a5502b6 0x2a641f380a90116 0xeec1e983d10616 0x2a600086890862)) (q (w 0x2b4a06bc2c5100d 0x2a341f3815d070e 0x1a241dd8005015e 0x26ec20580010bf2) (w 0x5362f88b7881cf 0x26ec34483bb0166 0x418580a901ce 0x26ec344814c82bf)))))) (q (q (q (q (q (w 0x418580a901ce 0xe1c16580d6829b 0x2dc0ad83e7047a 0xeec0af8133029a) (w 0x102c00085f90d12 0x1b8a0a6c9bb0152 0x42fc868901ae 0x2a3c4ac815908ca)) (q (w 0x126c05985090aaa 0x102c3448431093a 0xf5405480e71376 0x57e00083bb029a) (w 0x22c1f38b3b0bfd 0xf540af801f1532 0x2a420580e7029a 0x1a2421889bb0776))) (q (q (w 0x5fa054c0010bf2 0x39e5b3861902b2 0x17c4246850911f6 0x17c4073414d8d12) (w 0xa142de40e78d12 0x9cc24c80e70a9a 0x18fa073c0b3029a 0x26ec2fc8495160e)) (q (w 0x21407386890be2 0x10bc1e888cd00fe 0x53600083bb0152 0x97a0afc42f0b7d) (w 0x34406a806b0392 0x5341c1838f02be 0x1a242f8861902b2 0x123c47d81331376)))) (q (q (q (w 0x1fc04280e7092a 0x10bc1dd83d1119a 0x2952035c0010152 0x39c24a806b01b2) (w 0x23341e8807f010a 0x41dd80a9085e 0x2a62aa86fa80d7 0x188c21184050ed5)) (q (w 0x1ae035869701ab 0xf9c0ae8387001d 0xeec00280af151a 0x118431f400f8d12) (w 0x39e184868908ca 0x2cb40e4846101ad 0xf9c11e8133070e 0x2dc0ad80b31606))) (q (q (w 0x3c07386350be2 0xf4418486890616 0x3e4dd80010776 0xf62073cb710e2d) (w 0x105c52c80e7080a 0x536218806b001e 0x2c0c4a581391671 0x1a241dd84831302)) (q (w 0x31439241e58002 0x10c40a686f70e46 0x79420b806b0896 0x119c4dd800f0816) (w 0x5c32940c59376 0x186c054894a829b 0x1ac00086890776 0x26ec2058a59018a))))) (q (q (q (q (w 0x5c00986648153 0x10b454141e5801a 0x119428180a902b6 0x3c20580c50d12) (w 0x2414494400f9376 0x13dc00089bb0896 0x119c035800f0f12 0x3e34180019376)) (q (w 0x228a035c56d0bbd 0xc742f840a98a62 0x18fc1f3808500fe 0x1a241dd85f907a6) (w 0x16b452440c5816a 0x14a444185df118e 0x31434a858f09be 0x80c33f81170cfa))) (q (q (w 0x3c340869d0916 0x43f486870d22 0x118423284570896 0x10d452440c58d3e) (w 0x1a44242847f0a5e 0x17e455883d284bf 0x1a14139c20b14aa 0x11841dd86890d3a)) (q (w 0x1ba2062c0c508ca 0x19fa143c6bd0c1a 0x82c52a431d8d9a 0xa1a1c7ca4506d7) (w 0xeec374811b1182 0x2a417542878002 0x14e43d0888f0153 0x1b34101806109e2)))) (q (q (q (w 0x1f14143848b0236 0x101418e42878002 0xa1e00087c5050e 0xeec37982730db9) (w 0x180a139c6890002 0x115c1dd882b11ea 0xbcc14e87a0863b 0xede366820305e2)) (q (w 0x1c041e980870d5e 0x115c18e84050776 0x112c14382731706 0x31422b846508c2) (w 0x112c1438273049a 0x11842328457018a 0x1fac22b80c50fda 0x239a062c0c508ae))) (q (q (w 0x9ce0a484e70b0e 0x8bc14b856b12fd 0xa1e0a4858713c6 0x112c12086810d26) (w 0x31434f800f00f6 0x1e8218ec3bb07a6 0x139c2f285430a22 0x45c340825f0406)) (q (w 0x1a14043867d0d22 0x115c007844b0d26 0x97e062831d0d3e 0x3c600b801301e1) (w 0xbb417981fb0f41 0xeec12f83d283f7 0xc7620286e884bf 0x103612f800108ae))))))) (q (q (q (q (q (q (w 0x19fc08d82870ecd 0x28b43674287849a 0xa1a218c12b024e 0x934225843108ae) (w 0x21c301428780f6 0x5c223fc82b0863 0x6343a185b5809e 0x51428885bd832a)) (q (w 0x1c0c35f84e70f42 0x174e16a8203049a 0x51428884e70b79 0x93414687a10d62) (w 0x6322dec2d50406 0x49c09486cf09ce 0xbc42e980870b7a 0x80c22b847f05e6))) (q (q (w 0x97c2068287049a 0x5145124287818a 0xf7c54945bd89ce 0x5244ff88a28ba7) (w 0x18043da870c8c03 0x46c17882f30562 0x80c27385d30ee6 0xa1c36d877d049a)) (q (w 0xf4c12f840d018a 0x97e34380c58776 0x31412f84570fd5 0x97e2d983d8818b) (w 0x21c3488b3f0cf9 0x115c3dc844b04be 0x8543fb425f818a 0x264c114822d0ce2)))) (q (q (q (w 0xe42143c5830536 0x160c14d8993132a 0x3400b8640881b 0xc76000831c8c03) (w 0xa3c3d087f705e1 0x1b32301c1fb053e 0xa1c23f8603080a 0xc741e9824d00f6)) (q (w 0x31412f83bb08ae 0x38c13387f6850f 0xa84220884705da 0x1ec11980870d76) (w 0x1dcc08d824d0db6 0xa1c37a85d307a6 0x31400083bb04be 0xb5a071c687018b))) (q (q (w 0x8b4119c56b042a 0x1fac071425f8b06 0x1fd2062c0c508ae 0xeec1c740e38ab6) (w 0xc7613c85be850f 0x87a139c2730ef5 0x242c045438f8aa2 0xd2415d88130c0a)) (q (w 0x17bc15c823c88ff 0x22c54785ff0072 0x12d430f863c8117 0x2a342ac82b9091a) (w 0xf9c04580731216 0x2cdc54e827d1532 0x119423f840f160e 0x242c58583e680e7))))) (q (q (q (q (w 0xd2415d80b50a06 0x314045c46508c2 0xeec1e880210d12 0x154437d440f8f72) (w 0x1ec13984619622 0xeec1e88309060e 0x9cc23086f284e7 0x1ee40628001081e)) (q (w 0x86c344807284e7 0x1ee41dd83d10042 0x31423080c5126a 0x11fe26d8a02881f) (w 0x103c37982470d39 0x532139c00104e6 0x2ad20a6c00d0026 0x9e4529821f092a))) (q (q (w 0x2041b5820b063a 0x1cc1dd83d107a6 0xf4401086890002 0x31449a83bb07a6) (w 0xb72039c0c508c2 0x103e10f8ab50356 0x1872230c4b502c9 0x1c2a246c26b04ea)) (q (w 0x31413980730d16 0x9ce1c785ba80e7 0xf4418480210115 0x1a241dd80c507a6) (w 0x139c28684a4871f 0x5241e88307096b 0x3c03983bb0d26 0x49c117400f871e)))) (q (q (q (w 0x8cc11745d38256 0x3ea302c1490b06 0x1a8c46f80fb84d2 0x1ba437585a7107a) (w 0x1812304c0010dea 0x3ec3584605848e 0x18143b3883d04be 0x3ee12382d90b4e)) (q (w 0x1df40a48ae5045d 0x112c304824701f6 0xe3c1e9807b0b06 0x1cc06283bb08ae) (w 0x21c342400f801e 0xc2404540fb8cfa 0x1a2434583bb0e06 0x3c1e983d10042))) (q (q (w 0x1f8a12fc3bb018a 0x16cc30787c30ace 0x17921c7c57f0916 0xe3c36e46058a3e) (w 0xf4418380730002 0x97c22b83bb001e 0x1ba432686a2871f 0x9a457946098002)) (q (w 0x21c30488df096a 0x115c12f838f0416 0xf4418380730b4e 0x1c32039c3bb07a6) (w 0x3c06280730d16 0x7b41368806801f 0xaec17082df03ce 0x45c08a86870ce6)))))) (q (q (q (q (q (w 0x1a44242868901ee 0x10ac23284170896 0x1a7433e800f0816 0x1cc217869c80e7) (w 0x115c4f44073801e 0xc2c1ea40c58b66 0x22c4d780850d26 0x1f4c062842d0d0e)) (q (w 0x3c20b83bb00e6 0x1872039c68908ae 0x1e1c16f88d504f6 0x208c3b840c58856) (w 0x19e437d8211018a 0x3dc418810d0576 0x91c1db4115882e 0x3fc06241178d5e))) (q (q (w 0x8142788192818b 0x844062867900b6 0xaec28186fb02ae 0x208c3b881170e2e) (w 0x1a2420b86af022a 0x16e00086e9048e 0x1840a484eb0321 0x2141ea830b0ece)) (q (w 0x39c281808b02ae 0x91c02d842f085a 0x105c00083bb0dd2 0x1cc3448457001e) (w 0x161c0a4847e80b7 0x1cc202805a8117 0x1c02039c68500b7 0x1ca02dc05b08ae)))) (q (q (q (w 0x35a02dc05b080a 0x1ed439882cb0502 0x102c039c349050e 0x3c211872f0856) (w 0x7f40d340c580b6 0x13c40c780d783ea 0x31623280c481cf 0x180a08ac4570d21)) (q (w 0x1c5c4188117849a 0x1dc436686af0df6 0x119431f41ed8416 0x8c06780770be2) (w 0x10b4400822107aa 0xdac10581ed010e 0x45434484570dd2 0x102c00083bb018a))) (q (q (w 0x4fa062c05b001e 0x119403941158c0e 0x3c21586890816 0x11842ac407380b6) (w 0xa1c00385a50c22 0xd9c1ea80890102 0x8ec1f382cb058a 0x119405a87b50c36)) (q (w 0x3c205800100e6 0xeec1b580c508ea 0x1e02d86890416 0x181c2ac848f027d) (w 0x1dc2fb85eb0b4a 0x8c13780cf04fe 0x10bc400822107aa 0x82c3448007010e))))) (q (q (q (q (w 0x41dd805b06d6 0x1a7a003c00f0816 0x1c34f400f880a 0x1e00384570fda) (w 0x26ea02dc3d90d0d 0xe7c2394007800e 0x1c7a039c89d1166 0x75c42d40778876)) (q (w 0x2ae42e3854b018b 0x33e2c18513075e 0x216c06b85310a8d 0x17142e3836f0526) (w 0x7b62c185a70a26 0x97e5af8b2714d5 0x19f404980a10cd5 0xd9e2ce84108127))) (q (q (w 0x206a1c7c0530681 0x13c42a443b783c2 0x4ec10f44118766 0x4c300442d84ea) (w 0x5960e68164885f 0x29cc27587f70329 0x139c2a144618292 0x1492232c7030f86)) (q (w 0x120c4a5447f83a2 0x123e0a48a02890b 0x87a003ca95000d 0x2c3c4e745258366) (w 0x18064c48a4c8b4b 0x139c286857f0c5d 0x6b458a46099362 0x1ddc03d89fa8c1b)))) (q (q (q (w 0x1dda307c49707aa 0x125e24b860f0b0e 0x115c3b584050d2d 0x160c247460f800e) (w 0x35418587890eee 0xc1c3bf835b09c6 0x8d41f184970972 0x2bc05b85590412)) (q (w 0xd1c27d83bb0f3a 0x91c39b84f909ee 0x1bbc383860f0d2e 0x27aa000c001000e) (w 0x1c27c84fb0776 0x138445640018002 0x35629684c0800f 0x411ac4050d35))) (q (q (w 0x123e22b8852868f 0xd1c24bca590edd 0x1f3434d43478002 0x80c05485e489c3) (w 0x7d429985468153 0x128a271c85b0b86 0x1f32307c50d09ce 0xa9c46d461b88ea)) (q (w 0x146e28d81a68c4b 0x1adc316c42513ad 0x238c42681a68c6b 0x6540e9885b146e) (w 0x162c531463d8322 0x15c02786528c83 0x8bc2b585968c87 0x13a60a484e90afa)))))))) (q (q (q (q (q (q (q (w 0x192e04c82a30451 0x18f2326c62d0ecd 0xd1a31ec1491066 0xe41ad46718812) (w 0x1cbe20183468d6b 0x223c2a4833f0a71 0x147c42e86870406 0xd1c27984550bd2)) (q (w 0x1cbc33886910d3a 0xcfc320869e867f 0xcfe33883470afa 0x24c19283ab071d) (w 0x29fc07183171492 0x158c2798a271236 0xf344d6867d054e 0x105c07b8478862f))) (q (q (w 0x283c2b285c90ffa 0x115418b86870536 0x20a218bc4f30afa 0xc5c34f838f8b16) (w 0x13cc3388691067e 0x69a18bc72f068e 0x8b411482150286 0xf4a29cc2a3067f)) (q (w 0x15942cb45638846 0x1a422f4c57d1022 0x1ec201869d0ac6 0xd1c33883bb09d2) (w 0x115445844e9862e 0x24c34381050d22 0x9433987330536 0x100c0a4869f0cd6)))) (q (q (q (w 0xe3c029805900be 0x13cc18b84e90c7a 0x41633883470afa 0x1fe218bc5091541) (w 0x41608286850002 0x1a6a1a3c5791049 0x41412481730496 0x77c526438f8002)) (q (w 0x92c34244e990aa 0xe3c0008173020a 0x92e1d684e2820b 0x183c02b804f0609) (w 0x52426384e70c7a 0x14c40fa88ea871f 0x143c18884a489c7 0x19c622588e48c83))) (q (q (w 0xa6c3fe80bf01c5 0x2fe1248a2714fa 0x474196805f12a9 0x24016844906aa) (w 0x38c46f80dd06ee 0x159414d82f30b8e 0x289c53e82030bd2 0x9242be800709de)) (q (w 0xa74298888e8013 0x14c4232432d851a 0x1afc14a82a901ae 0x2b742a543558b66) (w 0x10cc21e80f088cb 0x17a618c83e28b8f 0x2402397c51f0985 0x159c25347338046))))) (q (q (q (q (w 0x125418e47378ab6 0x108c13c8a47043e 0xe1c35a47878416 0xeec1f3879d0476) (w 0x2b2c52b87d68d6b 0x1f160e981708f73 0x10ae215841d100d 0x11da3e6cb010a15)) (q (w 0x29643e747d39666 0x152a3f1c0010faf 0xc641a047eb875e 0xa340fd47ed808e) (w 0x43c14682f283f7 0x7ee08781fa8feb 0x7ec16a81f305e1 0x49c094818c83e7))) (q (q (w 0x204647a86ae83f7 0x7ca409c4090d39 0x58c55441f3821e 0x1cbe18c872e82c7) (w 0x8841118275027d 0x208e28a81a6827f 0x183a07ac2b301e9 0x20a62bf89b10ada)) (q (w 0xa5415480d71431 0x20ae22a89ba852b 0x16a41d683b11319 0x26c441482ab0c12) (w 0x18261058acc8557 0x1a52418c1b10331 0x21c35d483d8812 0x1de2238076909b)))) (q (q (q (w 0x19f2429c1270c1d 0x41608283bb10f2 0x1e41a08053158d 0x77c06d80dd073a) (w 0xbac17985490172 0xf4418382030756 0xa842e48417157a 0x15a42b5810500f3)) (q (w 0x13cc1a385970aca 0xeec1ef84090d0e 0x16540b987c1000e 0x1a0a003c8c50af2) (w 0x4d408f40b98812 0x37641588c481b7 0x1a5429a8ad510a9 0xa843e88abd0b16))) (q (q (w 0x4162bc821b01f6 0x47e24181370931 0x1a4c4f387a100e5 0x169c50a858b0d02) (w 0x15e415087d10876 0x141408f810480e7 0x1cc2bc82a104a6 0x4161ef821b01f6)) (q (w 0x1a0a08fc4ed068d 0x9a446f4105820a 0x169c56182210d26 0x47e08f85950416) (w 0x374003869f020a 0xe7c44e40dd8812 0x29f2082c5a70bc2 0x15e424440dd81ba)))))) (q (q (q (q (q (w 0x237c0a941df848a 0x91414d81df0aca 0x37400384090d0a 0x574518400794fa) (w 0x1a544d988ca81bb 0x1cc3e884cf157a 0x1a7c08f80fb0542 0xf7c341805b0d02)) (q (w 0x1c26585790b66 0x47e28a87a080e7 0x93c128882b00e5 0x132c2bc8a0f0b2e) (w 0x1ce4628a7d000e 0x19f20efc58d1079 0xeec1ef887900f2 0x15a42b285790812))) (q (q (w 0x2e42c6858b0ad6 0x133c26585950f82 0x1e6039800703be 0x1fe2004c0090d09) (w 0x2e403c8009017e 0xf3423a81df099e 0x1cc003859507be 0xba004c5950f9e)) (q (w 0x17cc251829f0536 0x15e4349850d11be 0x5cc20485670aca 0x80c232402f8996) (w 0x10242b386930a1a 0x1c265802f0172 0x1e53e800900e6 0x26535811f04a5)))) (q (q (q (w 0x1502017c52b0a91 0x29e453540738a56 0x2e60e984c280f3 0x14a4535811f0a85) (w 0x1ef43c880bf9366 0x1e0436b87e30996 0x53c25341df800e 0x2fc34f4245862a)) (q (w 0x132c34086950f7a 0x291431c424f8fc6 0x9461dd83d30fa6 0x7fc18883991319) (w 0xd1e25184a10b52 0xe6637484d30ecd 0x1b3c1cec57f1151 0x49c09686bd09a6))) (q (q (w 0x1fdc0c9439f8996 0x15b41a344659066 0x14342bf88df130e 0x1226543877c868f) (w 0x132c1cf8347017e 0x150c286877c89db 0x2ec37a852d09a6 0x132c1cf81ff017e)) (q (w 0x14dc53444f3851e 0x13b627984ec8af3 0x2fc08d8a590ee5 0x93410181fb05e6) (w 0x18441941fb8996 0x162e29b84c089e7 0xa3c3fb889b152d 0x93427981fb053e))))) (q (q (q (q (w 0x1f9a0fdc4cb09da 0x237c14780bb03fe 0x1b442658a2f0a1a 0x29643b444ed8b4e) (w 0x1bb412686030236 0x7ec3c286d109da 0x77c3f1824f0f7a 0x7ee269869283bf)) (q (w 0x93e38184d30db9 0x11e2276c38916f9 0x934279458d88aa 0x24b22f9c6810b2f) (w 0x11dc0388085006e 0xeec1e988670f3a 0x26ea301c42508aa 0x299a3c0c3df1526))) (q (q (w 0x1de23e9c20b02ba 0x132c36b84cf068e 0x80c42386348ef3 0x1bc43e0869b0f9e) (w 0x1c0ef87e30ef2 0x1a041a386928c6b 0x1af41a386ea8ef3 0xdd41b7854a8f83)) (q (w 0xdd62bf850d1006 0x46c1ba864d0d61 0xf34101884705e6 0x1f0412680010996) (w 0x133400084cb0ef2 0x77c31a800109a2 0x22ec3fd867c86eb 0x150a31ac2690416)))) (q (q (q (w 0x1434326c46503ba 0x1ac43fb80610176 0xa8414786a30d42 0x150c28687668ef3) (w 0x18423281dd0822 0x1f0627986bc88cb 0x13441ba82a10c69 0x18d60ef87d70002)) (q (w 0x1a4c05d87f7101d 0xa3c34086830d3e 0x1bac40786f48fc7 0x11941dd88788fcf) (w 0x134426581ff0fce 0xa3c05d8001099a 0x18d43f187790f82 0x134426583750f7a))) (q (q (w 0x77c3eb8001099a 0x2ec3fb864c88cb 0x1b7440287c300c2 0x16cc23286850d7e) (w 0x132c1ba829b051e 0x1f5c00084cd09a2 0x15b443941df83be 0x143440188df082e)) (q (w 0x5cc12b43758afe 0x1e842bc44658436 0xd1a2bcc0bb053e 0x904206434789ca) (w 0x18d61d98b50881b 0x12a2326c52d0821 0x14b405d44a9882e 0x261c0ff47798a86))))))) (q (q (q (q (q (q (w 0x16a4295871e8f83 0x6dc1b988df0a86 0x128c54f84a10376 0x1c6c2bf850d090e) (w 0x5cc26984d10e32 0x1e437b43738996 0x1e60ef87bd0e4a 0xa56360829500ed)) (q (w 0x105c14a88770d4d 0x1c641a1850d11be 0xeec03c871b099a 0x1b7c37b84cb0b66) (w 0x1ef439285a706e6 0x77c00387210002 0x69c44d858a80f3 0xc4443442958b1e))) (q (q (w 0x6e401687a48687 0x5ac3f984c30a7e 0x27404886510652 0x1fa40308a3b067e) (w 0x1b7c2c186c10d0e 0xbe1d5802e805b 0x1c7c1d785130a95 0x16a42d580d7005e)) (q (w 0x122c01641b98d82 0x132c26984cd0e36 0x1c390800100f2 0x180c38b402d83be) (w 0x290c29681f50822 0x1b04387802d10b6 0x1c6c26986df00f2 0x1c3908001099a)))) (q (q (q (w 0x2b54472402d83be 0x6e4016872506e7 0x134c26686df0e36 0x77c39080010996) (w 0xeac2a0402d800e 0x16a40d3871f0a5a 0x143436088df130e 0x150c19780b88373)) (q (w 0x6e442d852d0a82 0x121c53284a10622 0x132c36084d10e36 0x39a05cc50d0b06) (w 0x150c2a584ff066e 0x237c42d829303ea 0x52425a84a30ada 0x1c6428680b90dbe))) (q (q (w 0x426586c1005a 0x160c00381df0e42 0x10ec2e4400780f2 0x14a4295878c805b) (w 0x1574065841480f3 0x14ac4ec40b98ac2 0x39e0e985428197 0x24f20dcc2bd15ad)) (q (w 0x77407341df899e 0x2a7c0db84a281cf 0x7763458006836f 0xa4e2d4843b0b99) (w 0x271a19bc1570e5d 0x12ac246441589ae 0x146e2d5851a89ff 0x146628c84470b89))))) (q (q (q (q (w 0xaa42e4851b0b95 0x4c410f451b8882 0x15862378a8a8a7f 0x183a2c5c4e50c81) (w 0x4b442946038afe 0x9162c382448c1f 0x1462065c4dd0195 0xbec42b45198afe)) (q (w 0x1b0617b89bc8c83 0x2aca397c4d115b5 0x1a2456447a58d12 0xd6e17c835a8f87) (w 0x11823ebc2f91695 0x174c29c44618482 0x7ce12681f28a73 0xcfa1c7c247071d))) (q (q (w 0x15fc28d433f9326 0xbde17b88628a37 0x2a22e9c2f915a5 0x58454240a98482) (w 0x1f9e4a388948fc7 0x202a35ac7bb0d69 0x183a3ddc583054e 0xcc3eb460f8afe)) (q (w 0xe3e2bf838e8faf 0xcb21aac2a706a9 0x205c33e432d8542 0x208a3f9c417084a) (w 0x1fde2e485cb0b56 0x14ce1d585330a91 0x105c183862f0b99 0x1f7e27287de8c5f)))) (q (q (q (w 0x19f2062c0c50a81 0x2c7c00347fb8212 0x75420985e4901f 0x139406785430892) (w 0x14c450989b10a1a 0x33e2d388df10b6 0x203c3b784090d21 0x1c32224c40303ab)) (q (w 0x186c0ea480f909a 0xcfa0eac4490d36 0x1334376433f90b6 0xf4a224ca2f0dd6) (w 0x132c1dd88350c5e 0x1da230dc1d50002 0x1a52317c6e909a2 0x208e34186eb89a2))) (q (q (w 0x1e120fdc1fb0d05 0x174a415c6f509a2 0xdc12884210832 0xdca128c3bb07ca) (w 0x75400084490b4e 0x2b8c19b85da86e7 0x122220cc45510ce 0x75400083730f7a)) (q (w 0xa4c407883486e7 0xc1c06583430f1a 0x132c54f81bb0942 0x105424381d50002) (w 0x1f9a224c57f0a1a 0x11544338b410712 0x17342cc80070776 0x32c1a18ab68913)))))) (q (q (q (q (q (w 0x1e321a1c4870afe 0x1f9e2b285a90196 0x15fc2e6841707a1 0xcbc2a245cd8a1a) (w 0x35425f816d02de 0x15942d581a70a5a 0x95453282270b9a 0x121c20a84a1060e)) (q (w 0xb6426585950776 0x754000839f000e 0x5b61b9850d0afe 0x1502113c4af12f9) (w 0x237c1d9885b0a62 0x33e28685a7019e 0x16642e684ed0c35 0x1fbc05782a70bb6))) (q (q (w 0x14342bf86b3057a 0xf944338037135a 0x89c1dd800708aa 0xeec22a8867044f) (w 0x75400386890002 0x18d4062837489db 0x20ac276862f0766 0x14340b68255019e)) (q (w 0x16541dd83cd06e6 0xe7c00382d90996 0xf6a062c1d50002 0x10620b6c44b0bd2) (w 0x1cfc22444ed857a 0x75400084cb036e 0xdcc243850d0afe 0x6ec2b285cc836f)))) (q (q (q (w 0x10541dd8a9f036e 0x15fc24384a1060e 0x426583730a1a 0x159406a41b783aa) (w 0x216c20b80e71362 0x1284183837507a2 0x6dc286857f090e 0x41cf84cb0776)) (q (w 0x1b02073c37303aa 0x11dc038803706c2 0x7ac22583e507c6 0xf4c1e88021060e) (w 0x18bc41589af082e 0x75400083bb01ce 0xd0a073c3730916 0x173424485650b52))) (q (q (w 0x105425681a90376 0x128418383d1082e 0xdcc286857f090e 0x39c1dd80010996) (w 0x132c27641eb83aa 0x75400383bb0002 0xa4c07183428893 0xaf406986af054e)) (q (w 0x1ec1e880c50892 0x39c2508307106a 0x15fc24381eb153e 0x132c00383730a1a) (w 0x3161dd81d50002 0xe2425782510e09 0x219c4be82f90002 0x18bc069c455128e))))) (q (q (q (q (w 0x1c0738001018a 0xbe411381d50776 0x314317845510ce 0x1c00083bb01ce) (w 0x10ba062c37303aa 0x10f429781e509a2 0xecc4d785410866 0x38e28684cb1056)) (q (w 0x15042e2843300f1 0xc441d980cf0fce 0x38c24381b70942 0x41cf84cb079a) (w 0xdcc286857f03aa 0x6ec54f40e3818a 0x2812073c487082a 0xdd4134863503c2))) (q (q (w 0xeec1b980c501c6 0x75400080070996 0xf8c1c08250818b 0x1d043868a93138a) (w 0x1dcc1dd83df0f16 0x35c0d0829481c7 0x14a40b688e48343 0x1c1dd80e30b4e)) (q (w 0x75425680010996 0x841bf835a82db 0xf4c1e8847300e2 0x262452684170826) (w 0xf941f18319006e 0x38c53588e50896 0x159c2b6855f025a 0x1c1dd83df02da)))) (q (q (q (w 0x171a071c4ad018a 0x4a42af8a4d10da 0x28fc1ed898902ae 0xac422583e30632) (w 0x14a4472858f12c2 0x38c00785a714d6 0x75400084cb0776 0x1334382416d818a)) (q (w 0x1fc43b441b78e06 0x5b434581b68377 0x1ef40ea80070002 0x105c4d7878082db) (w 0x38a0dbc3bb07a2 0x110451c40e38f7a 0x1ca0f2c60f0a1a 0x10cc21e898d0766))) (q (q (w 0x128407181e50556 0x42658487082a 0x3140ea800705b2 0x1ce0b6850d0afe) (w 0x152a071c26910c1 0x42417181e1110a 0xd5420b82690d4a 0x1c345aa870104a6)) (q (w 0x132c00385b303ba 0x15fc24581d50002 0x776062816d0a1a 0x75400383bb01a5) (w 0x89409784b481a7 0x186c1ea8269060e 0x14342bf80c50776 0x7ae25783e283cb)))))))))) (q (q (q (w 0x1da416184670bb6 0x1c00083bb01a6 0x1ce0ee807303aa 0x7d428d86090d75) (w 0x1cc003860f0c6a 0x26ba069c0c502da 0x1ffc07d41dd80c6 0x26bc22081dd010e)) (q (w 0x11d40b683bb01a6 0xdac20740d380e6 0xdd413482bd0416 0x34c34481e50102) (w 0x426580070776 0x122c062817303aa 0x1ce039841f02da 0x1aec51d80990a71))) (q (q (w 0x1a7c212824700c2 0x34e1dd877307a6 0xf8c20b83190c01 0x160c06283bb07a6) (w 0x112c2c78a6b00e6 0x13020b6c5a711ca 0x5b40eec129025a 0x132c06985290b1e)) (q (w 0x406280730b06 0x28ec19f40d383aa 0x1b6c34f824700c2 0x1ec06280730b06) (w 0x16d81a6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66527433515093),(1,262462633392378466706752110620),(3,139094060081216),(4,77078356151939222545596578),(6,119860593524869),(7,17047494782),(9,119860593524871),(11,119860593524883),(12,959366236432547868),(18,604171565474004522549808013446),(19,8560118009301034123397),(21,76472970796818191319736488),(22,9335178535358992711837),(23,127558852665520),(30,9076843046387410083975),(42,7674638256169058181253),(45,684616420914888756),(49,121501739794452),(50,66498484090639526938181777),(52,8449478080004806123673),(53,1148553160883462366),(55,8523595835),(57,139100301221973),(59,9335047910077265846336),(60,1076487319165960318),(69,1040457421158785193),(73,815235105438089244),(75,15436906723),(77,689132662241525788),(82,869298094524858513),(84,77077212224100530763669666),(89,3837314625581896466439),(92,9039904516195933970589),(93,1139516821281816738),(95,9408979015856448610466),(98,139099495915605),(101,135255434215631),(103,77078356097894928780533922),(105,76473081495262940715720724),(106,9076843046387410395302),(107,102266461036706),(108,68726725247027),(109,2576128482901506729126833940480006),(110,463922444504473622),(113,12684009508),(115,604186074354952544894001250472),(120,981897982156111924),(122,1819512527936544812),(125,810733705034899477),(130,1148557009710866622),(136,32040223973969267557703701),(138,14315123785353289572356),(139,77078355922221554608636057),(143,9408979018602677526690),(144,144296340689158281091032394228289358675972),(145,3837386693622905561120),(146,216060880781411),(156,3837377684775725506565),(158,454892702778163205),(159,722987208486467894123423760388),(160,9408974452874400833575),(166,1135026966690889852),(168,810742502202318980),(169,76473671809121789301661864),(170,1026919682631049348),(175,563009332753956893),(177,2150190453584585906418744278794244),(178,10847144917140509089798),(182,76776124638484917308285013),(183,101716705206406),(184,126455515504774),(197,1148555905367113890),(204,307041168638452088749129302044),(208,42373970153603864579779157329649672354),(209,1135011022027219100),(211,102266259734690),(219,9335083878943854075972),(220,572013781887393833),(221,8486529217774857560160),(222,98967322140813),(234,139096274690133),(238,1108016365787996323),(239,486445391383175204),(245,4095650118955552137298),(246,9408979001009685995682),(248,32038895664264827462058000),(249,9408708765239559299225),(251,58337681387915715420618897),(253,1026913084218744937),(255,106115355779234),(262,2150098844208105591415719610859524),(276,846777897163456660),(281,9408979010356273127603),(282,16644841592),(290,1044961022799421573),(293,626465670110148971608518500514),(295,8412526037911579992116),(297,1148557009576886460),(302,4094124070),(303,1148557008704159797),(304,53881573171238),(313,563000534983155748),(323,15089828512195668254741),(324,307041168638452088749330645020),(326,869298643609600157),(329,9335151509363181977757),(330,631419546256495266526410383522),(337,851279847053607069),(338,139102986346669),(340,1139514621251829917),(343,9076870068535266418886),(346,68723839295520),(356,563003285440167968),(363,9408979023552426016954),(372,7121298999747529801761),(378,80273342496835),(379,32040223973969267557703684),(382,815235655193903188),(383,887298196832829572),(384,896305396087570564),(385,950348591616016516),(386,124804368744580),(390,3099395315889445421062),(391,1459221259950268420),(395,172884213794315999365151217887529065201710),(398,563009333223759925),(399,1468220762757849094),(400,1468229558850871302),(406,631419546145666184945985667229),(411,1044962114592628775),(415,626471411142615977805137330324),(419,1139536612759666850),(420,15053020595190753755202),(422,923326993851793540),(424,77078356160925530878091426),(425,932334193106534532),(427,1148555359906750654),(428,986377388634980484),(430,119860593524899),(433,53332622811168),(435,4612109407376003186714),(437,47834259169287),(453,38387453479846891496267846),(455,1139536611954204825),(456,869299194305118377),(457,869299194305118383),(458,73752887558569537844977832),(460,8412724196295184293984),(462,1139538264443338916),(475,105015239254048),(492,869278299422949428),(493,9408911461862038323398),(496,4685941425714160476201),(518,1148557006153883817),(520,130856984641705),(522,1099008066954502308),(524,70126220505421030774947902),(527,15100969012),(533,2535563671855448907461402672087084),(534,454899300049502253),(535,981897982156013608),(536,58336611337101117405700117),(560,8449478080004202184840),(562,1116994422614433833),(575,1648378493358686271),(578,3837386693624248025165),(582,14905446628856040955950),(583,53332488675393),(587,1117015860943970389),(594,1062977070777794724),(596,9335083933370082041876),(597,1823994134176776196),(602,1139536612960837796),(606,495453140528185385),(609,1071984270166769830),(611,1031423831812808851),(624,16643981408),(625,1148543814161785001),(628,5172640922157994983524606187921570),(633,1044936279962443929),(638,1135037413527748780),(639,2150098845719558045365482201071620),(640,69827377872990),(641,5839003686),(645,1639370194458083372),(652,1139548160047816861),(654,126456656355462),(658,490925348289396781),(659,1648386740299874350),(665,127557241798831),(670,77078356160925530475372706),(671,270245118056177705),(688,1148538315932745878),(689,563003285440184340),(695,631423777755100336306609701014),(696,9261364504478491115668),(699,76473634987712128990462130),(700,9408979015304142626978),(709,15369609380),(710,572010485164728352),(715,1044941227764768921),(720,69826371084375),(722,122106193817082702546346028),(728,74357940935341590908985522),(730,8486285993161497190537),(734,125907236135081),(741,139104060407996),(743,9002880402216092672153),(745,32040297760945562395926534),(754,140203706269886),(755,125355601207437),(757,1751936540138848260),(758,436895898602283028),(759,1751958533056086060),(760,1787965337157812228),(761,127556302217379),(762,1769972931565568044),(763,1842008532686258180),(764,563007134804648013),(766,1841981044291584004),(769,1139536614974103716),(770,140202632265839),(772,46733606690845),(773,3252517),(774,29140413980717),(775,139103590228131),(778,14352044320389790793794),(779,1099008066954502340),(780,1783483730447679532),(782,1819512527466643500),(783,1842030525603495980),(784,3984965149810598518789),(785,8389484636),(786,9334881263145278742681),(787,80273342496875),(789,3252549),(790,53332153114653),(791,8486511172590022500448),(794,139103590686896),(795,3318087),(797,14942340130748496445506),(798,76473118411300978417803400),(799,14610298737421724516418),(800,32039670540121858879045636),(801,9297920205609078169724),(802,3318097),(803,32039854998555396720312336),(804,1026900988382969956),(805,55617266207344130883035289),(806,1040455220793303209),(807,954843394345042004),(808,864771401797632064),(809,1134987379439861884),(810,1143994578694602878),(811,963850593599782998),(818,1035908187637710950),(819,4095636594411230838790),(821,83572682702980),(822,1008886589873487968),(823,810728206269186100),(824,140204511649887),(826,85771571437601),(831,9408708773487171616928),(836,67),(837,5839003701),(844,121502545199169),(852,3984965149812410720297),(858,30830818516475327010717700),(866,3837377668281373466665),(868,1031445275242807444),(874,1117012568181407864),(881,5838979122),(885,1035911485299957801),(893,5839003698),(904,1071984270032773325),(911,981897982156210240),(916,1148541615004549255),(918,8523538485),(919,544992182982221832),(920,4026966036),(921,3136216737647807332357),(922,69823350931488),(923,1112516666678870180),(924,17282012711237326575327518455906025508),(925,1116972980930379896),(929,1148547662855143593),(935,14647106643978392584196),(943,981902380337037398),(950,2398355985748044619813),(956,626468995062089370050976153762),(960,139644487000149),(963,4612140935321771057205),(966,1144034165945630846),(970,4362567712),(971,463924093772251215),(972,69827377741886),(973,8523849822),(974,51682885672982),(975,563009333223923780),(976,1148524020670759074),(977,69825297276990),(978,81073589989720068),(979,8523849825),(980,1071984270166614182),(981,140203706269907),(982,8254898198),(983,69825297104918),(984,51682885394454),(985,4161183766),(986,5838979125),(987,140204712829133),(988,539061437393782748522743209248337298997254),(989,1139511872942481555),(990,8523538517),(991,105015844151461),(992,9335083931727190958242),(993,1918587497101152796676),(994,126455716831366),(995,136349710483540),(996,983124),(997,136349710483552),(998,32947139744644019507281964),(999,983136),(1000,1148557009576755388),(1001,56630687735849),(1002,274854729019115366590001463342),(1003,3689691127350883926025),(1004,123155570753620),(1005,10268442708),(1006,10268442710),(1007,1139544861513105604),(1008,105563384610880),(1009,57181517258799),(1010,572017632124526614),(1012,101716972797992),(1013,129757943013552),(1014,1044949475913162761),(1017,76473782277897252024066133),(1018,58337459990954185596313753),(1019,9335151500565008466082),(1020,98966315139124),(1021,702645111263600673),(1022,869298094323605664),(1024,3557064724),(1025,139103590645948),(1026,833250047998459944),(1027,262470492037476332793191841836),(1028,617050326775963686),(1029,9002857885867424587923),(1030,9002970478057333629075),(1032,67705601845572966848020533),(1033,16913473660),(1034,77077544427623443785392290),(1035,1139548159443640477),(1036,563000534983155732),(1037,105007722922016),(1038,139101979771037),(1039,117658012811350),(1040,10268639318),(1041,1035920283473485929),(1042,1148554810553598136),(1043,1134990675491397717),(1044,1139536614571450532),(1046,7822144650911939199040),(1047,7895931627206777421888),(1048,307041168638452088749129244700),(1050,47834460618772),(1051,69825498669118),(1052,46733808001044),(1053,1044961022799683748),(1055,1139538263033618601),(1056,572008835561537558),(1057,1071957877995151496),(1058,869295894495019144),(1059,9334921797191997825177),(1060,563017030140600349),(1061,1652879341253935148),(1063,45633759518740),(1064,53332153090118),(1066,1148557009711120606),(1068,477438192128532521),(1069,1139514621721690274),(1070,69827377741889),(1072,4026966052),(1074,554002134774620196),(1078,4161183782),(1079,95668787273862),(1080,109413085282471),(1082,3837377660034230853670),(1084,436895898602479645),(1085,11208220725),(1086,69827377725500),(1087,414377899123326996),(1088,130857454665901),(1089,9408974512256620175567),(1090,114905475416096),(1091,69827377856604),(1092,604184865318429912086009036892),(1093,869298094524981415),(1094,414377898519330836),(1095,9298230997419579277484),(1096,69825498677280),(1097,138001393885276),(1099,563017029335531597),(1100,81919790981188),(1101,1040433780048076967),(1103,495453140528119846),(1104,563009333223923732),(1105,869298644079460514),(1106,68725651431484),(1107,563000536661000252),(1109,314470321470415540720478142508),(1111,69825297104947),(1112,436900846605959197),(1114,3557081110),(1115,47833453846550),(1116,68725651243059),(1118,562996686222671901),(1119,4362510374),(1121,67626274054214),(1122,2039904),(1123,130857454641328),(1124,562997787881611284),(1125,140203303493808),(1126,562996688168656916),(1128,6789163015433339715732),(1129,9408708773486836179104),(1132,8523849815),(1134,7121298997547902492832),(1135,139105000005820),(1136,9408911461310067622054),(1137,1022420481855627428),(1138,140204511650014),(1140,8781690634858913120422),(1141,130857253478576),(1142,9408911461862038323366),(1143,495453140528439334),(1144,544992186539229222),(1145,9408947493955041632418),(1146,562996688168853533),(1147,9408947485158747242658),(1148,1148555360443547711),(1151,4612172464368527310884),(1153,64079746868077093224218708),(1154,60480052568105),(1155,53332488708128),(1156,490942942623146004),(1157,5838979091),(1158,1148557008100319422),(1159,53332421550112),(1160,1139544860908814523),(1161,468430992672604201),(1162,8523726945),(1163,1144030860094988372),(1164,27490542338055),(1166,16912310332),(1168,68725651243067),(1169,68725651234845),(1170,68725986992195),(1171,69825296998447),(1173,58830852235300),(1176,27491079413798),(1177,68725651152941),(1178,68725651284027),(1179,468430992672219143),(1180,3837386691975785865248),(1181,9408974506756511072358),(1183,7121298999746992775313),(1184,1468220762757849127),(1185,1148545463832150192),(1186,468429892825489444),(1187,8523702366),(1189,3837377684775725842509),(1190,140203236507838),(1191,1071984270166999255),(1192,140203236540631),(1193,1002768005627685544232784904196),(1195,108312969494662),(1196,468396903785209861),(1197,1148555359436914878),(1198,4021840609817492029444),(1199,4362469408),(1200,1148557009711014095),(1201,495453140527923222),(1202,68725181653069),(1203,269902968788186869195566759980),(1204,269902968788186869195566759997),(1205,33551602663459632861003820),(1206,12064648055249806393410),(1207,127557308907629),(1208,563003286044188704),(1209,1148553160413692070),(1210,14905446628855839596585),(1211,1148544913472413846),(1212,9408947493957323702462),(1213,50583642480708),(1214,69826371108929),(1215,9408947485158948569250),(1216,56631627472937),(1217,140203236368560),(1218,1148544912331382946),(1219,139103590383803),(1221,130857454665777),(1223,563003284902903825),(1224,563003286043754525),(1225,1098981675520925859),(1226,9408978994413287415970),(1227,7121289990348714778769),(1228,9076798001593969074199),(1230,269901155104287026273338302525),(1231,68726255427661),(1232,56629211316271),(1233,56628204453895),(1234,468430992672694351),(1235,130300517253180),(1236,1148553160413692102),(1237,563017030878896181),(1239,140204712960220),(1241,1148544911525945506),(1242,1044961021591658672),(1243,139102986404013),(1244,869299194036617277),(1247,7859159753297432559764),(1248,9003056068993060610221),(1249,53332153073696),(1250,53332153073729),(1252,8781713125361339580448),(1253,1148557007496159389),(1254,563000535318634528),(1255,69827377872958),(1256,58337607600939420448153748),(1257,140202632265903),(1258,53332622934045),(1259,53332488675357),(1261,1148545463832297679),(1262,8449455562006065258644),(1263,140202833731774),(1264,70126147096801536703266948),(1266,828759099802173604),(1267,1148557008569901229),(1269,67076786634805),(1270,8302034753246813757597),(1271,53330676531248),(1272,6510092336),(1273,1071984268623028369),(1274,572025878663061569),(1275,140202632142911),(1276,1139516820744904864),(1278,81919455436868),(1280,1071986467646464175),(1283,9408911464059450671280),(1284,10134478898),(1285,1071984270166909094),(1286,140204712960188),(1288,56631627259945),(1289,1148557008569802909),(1291,1062977070777794597),(1293,436884902144081949),(1294,53332488675360),(1295,8117436686676624883865),(1296,9076870068535266394247),(1297,53330676531260),(1300,7859141737249454194841),(1301,9335178535360133562461),(1303,1035953266741813289),(1304,51682885287958),(1305,981901280825409620),(1306,544996034964398118),(1309,1040432680737775752),(1310,47834460635158),(1311,1148545463832068262),(1312,314468809833471633322033012780),(1315,563003285440069692),(1316,119860593524888),(1317,51682885484566),(1319,6789122479188201341073),(1320,1008928926910300366),(1321,563000534513369133),(1322,47834259144711),(1324,6510272597),(1325,563003286044188737),(1326,563003285574426689),(1327,140203236565207),(1328,1148557009576632508),(1333,140204712976574),(1334,563003285574426644),(1335,117270416639039205540323372),(1336,77078319204407881946759340),(1337,1031430430090764457),(1339,139101979811997),(1340,12818505781),(1341,55528894308372),(1343,139102919237789),(1344,2990417),(1348,1144030862041161815),(1350,5838782483),(1353,139652338819167),(1354,1040471),(1356,26296571781038489540403204),(1357,9408852905719624155286),(1360,2576128491667288936085707345477676),(1361,1022438075987951764),(1362,252559716987521837668862312452),(1363,125909249728676),(1365,17614096561584327188230061121174118446),(1366,69825498456124),(1367,8412679160296561352741),(1370,2028404386586195586886435954900998),(1371,1008926177124515936),(1372,139104194724045),(1373,747666814557536356),(1374,1139532215585317016),(1375,563003286044024861),(1376,454892702778335252),(1378,20771682440423528494610438377968091180),(1381,119687567288493311217205314),(1382,382841706011574301),(1383,9076870068535266394151),(1384,140203236565158),(1386,14965989461),(1387,56629010014249),(1388,105010273099817),(1391,51682885648403),(1392,95668787273879),(1393,69825297104934),(1395,468429893160902701),(1396,15089914069593136472110),(1397,25994783133581884581265412),(1398,1319612968828518444),(1399,68726725238869),(1400,6936696433976766726237),(1402,69827377856572),(1404,572010485164728400),(1405,50583374045252),(1406,454896551270432809),(1407,130857723289776),(1410,2150098843603384418182525842767876),(1412,2150158270771006118243477641109550),(1414,262474118076930293647676858374),(1416,563017029469773901),(1417,1108016365720846502),(1419,554003234286264358),(1420,2251609936497483573855380341899308),(1423,6510272577),(1424,468430992672546863),(1425,53332622876701),(1426,9335115478367811158180),(1428,119989023840511190087385094),(1429,70124486732194069524946964),(1431,292768063861006357),(1432,572025877991931983),(1434,68725651497020),(1435,68725584339004),(1438,1639370194458026028),(1442,69827176546369),(1443,1148526767771943014),(1444,16912310364),(1446,105561505751093),(1449,9408852910117402280088),(1451,9335065917328211706009),(1453,468400752277233669),(1455,140203236311206),(1456,14610321264214611951655),(1457,69825297096763),(1458,140203236565190),(1460,12885688384),(1461,140204511649982),(1462,46732801286149),(1465,7121289988698641997972),(1466,110016861721360227189096492),(1469,6641575533349660557364),(1471,631417429234187251788138356884),(1474,89618654216292)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753633,get4 s2753633 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753633 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c34887f3091d 0x160c19f41e580e6 0x89c0308a3a844f 0x1cc06281e5048e) (w 0x163c0ee85a700f6 0x132c069816d0a52 0x1a52069c1d50002 0x6ea0b6c693099a)) (q (w 0x1c00080d3163e 0x1a42069c7bd03aa 0x12d4183838f036e 0x31406980730292) (w 0x216c48881a681a7 0x133436841b78b06 0x7d432641dd8d9e 0x14a447641b7836e))) (q (q (w 0x796094812d0db6 0x105c1528681036d 0x1cc06283bb07a6 0xc041ed422781a6) (w 0x1ca400b800d060a 0x23940f6846908da 0x79434f85a70a52 0x78459741ed8996)) (q (w 0x1104524867d005e 0x20fc0db8433087a 0x7b434082bd0766 0x31400084cb044e) (w 0x75400380d300e6 0x10140ea800102da 0x34182400781a6 0x92c0dbc013002e)))) (q (q (q (w 0x10cc21e856d11be 0x52430788290c06 0x31403980d3000e 0x15b42af85c8800f) (w 0x31631b832080e7 0x2922069c5790fa1 0x20ea0eac4370886 0x5520f6c48709b2)) (q (w 0x9e0c68027037e 0x556137827f0c39 0x22113c3370fc9 0x4140ea40098af2) (w 0x1062069ca7901a6 0x482082c4550f46 0x1a2410581370262 0xd2c1a784728243))) (q (q (w 0x92e1e083e483ab 0x1a242f585ff0119 0xa961e18ade84a3 0xaae342872d0d3d) (w 0xbe6166815910d9 0x34a19bc5950f91 0x1c34685810d02 0x1bec34340d38b1e)) (q (w 0xaac342820b01a6 0xaae05b891881a7 0xcfe03e80830955 0x5521a1c4050e01) (w 0x15fc20a4155867e 0xd2e1058afc867f 0xc321a7c0830279 0x151a107c225041e))))) (q (q (q (q (w 0x57411d430d872e 0x47c17543558416 0x80c4f2411f84a6 0xd6e0948127049a) (w 0x11ca1b9c5f30d79 0x179421b85c3140e 0xdfe26e81e486eb 0xe3e12680611089)) (q (w 0xe5e101824d05d5 0x372073c4d701cd 0x154c1f140dd816a 0xf7403d8730873f) (w 0x15242b483350787 0x1e84298835106ea 0x11d42c083df0176 0x1a0419ac29f04d2))) (q (q (w 0xf761ff820309e2 0x13c4207c8cb1491 0x1f4422184370406 0xf761ff858107ba) (w 0xdd42b483390785 0x7fc2988351066a 0xa7c14780bb0f42 0x11d42c083df04d2)) (q (w 0xbb4103811c851f 0x14543d08257023e 0x86c2c0828f04a6 0xf7434084751396) (w 0x1f84343411f87fe 0x9041754253800e 0x1e841a842578406 0x11a4472428f853e)))) (q (q (q (w 0xac405a8a4a866b 0xd461ff86908673 0x1fda1bac0070fb5 0x2a543b943c38176) (w 0x104e0f0880887bb 0xc0a20cc4050d29 0xa245ad435d86ba 0x2d4420428984a2)) (q (w 0x28d2219c455059e 0xba0bac1df02ea 0x165408f402f89ba 0x3f435d411f84a6) (w 0x10f656c876884a7 0x110633e81070ce5 0x258a221c9930d7d 0x83c362444982ba))) (q (q (w 0x1e2a107c13715fa 0x11fc2ea4489928e 0xf9401b85d288ff 0x13c40ca403787c6) (w 0x12d6057874e895f 0x16a276c2b30be9 0x17441ff85b3023e 0x10cc34f405b963e)) (q (w 0x184a02dc3ff00b6 0xc4c1a0411f8c6e 0x13ac31e443389d6 0x13ae275883a8a37) (w 0x16c348805b06e9 0x12d44d1405b87f6 0xacc07a86190956 0x946038825086eb)))))) (q (q (q (q (q (w 0xf43d481d7031d 0x85417f889b034e 0x16ea01ec56b042e 0x14ac15741d78846) (w 0x12d642783d2855f 0x98a295c1591609 0xe0c1cf40c7818e 0x9dc1124263934a)) (q (w 0x130443884be873f 0x14e60ec88dc8a5b 0x1bfa14fc29f136d 0x193a2b2c6fd000e) (w 0x1b2c2b4c05b000e 0x15e600a800b0022 0x1b9c3b084d30eb1 0x1d7c0038a328b57))) (q (q (w 0x171e2c888548b87 0x14d629a832b07b5 0x173613d826d1541 0x174e5b2804515a1) (w 0x191a29fc2810a7d 0x438a45db83ce 0x1c02d87468bd3 0x180e13c821e8c03)) (q (w 0xc9c094812d0989 0x1592262c6cb0b26 0x17d2307c6ff00b6 0x1904319826184c2) (w 0x6bc0bf4613863e 0x17d20efc13303be 0x24dc331823b0422 0x17d600086130a4e)))) (q (q (q (w 0x8dc019807515d5 0x1f8c590872f047a 0x23a2019c5f502ba 0x1b5a03ac12d0252) (w 0x186e34086138812 0x8c219fc50d067d 0x9f435f809b0b12 0x49c095826904f2)) (q (w 0x4400a800b0c9e 0x16e41b683168c67 0x21f428082b70582 0x19240f289cf0b36) (w 0x4327863303da 0x2c00a84dd098a 0x1b4c36181270022 0x79415e89ce856f))) (q (q (w 0x194436882b70996 0xade008800b002a 0x15a4160c4dd0989 0x5428f82b70db2) (w 0xade36880110016 0x1b6203ac32700e9 0x1d4365856911b2 0x1b4400580150022)) (q (w 0x19542c78b1280eb 0x4a436882b700ea 0x440058015025a 0xade1ff864e80eb) (w 0x2c00a84cb0002 0x2bc452943178022 0x20400f837501ee 0x218416e82e30d42))))) (q (q (q (q (w 0x23d4398820b1342 0x19bc156806704f2 0x63c12381e1040a 0x1af42c5806109e6) (w 0xeec00084d103ba 0x49c0ce83ff0d8e 0x1b4c36181a50252 0x15a436c8075095a)) (q (w 0x4400580150ca2 0x304279419d862e 0x30600084d10d7a 0x18cc17e87310cdd) (w 0xc5c0ce807b0182 0x19442b486d900ea 0x306008800b002a 0x1a020cec0010d8d))) (q (q (w 0x195a060c61b0182 0xfdc32b41a587e6 0x44005801503bb 0x22fa060c6810182) (w 0x20459442ad82ba 0xc5e1df83d285fb 0x49c55343758102 0x13441b944f3825a)) (q (w 0xdce06080010996 0x1a022b4c4090d01 0x54005864f07fe 0xd6c35e46338022) (w 0x11dc077847c86b7 0x195c1fb868081df 0x1cec31983730c7b 0x4400a800b0ad2)))) (q (q (q (w 0x15a645283d286e7 0x1afc14d85830885 0xc7e4b6831e8887 0x12de25c8941096d) (w 0x13640f6819d0989 0x90c514419d824e 0xbca0f6c1270256 0xf6a262c2ed0f7e)) (q (w 0x15b42d685af0342 0x686472852909be 0x26fa319c54f07cd 0x15c32b4641813e) (w 0x22e457e4647809e 0x19be21187928c9b 0xcac15746a1800e 0x1b06138852a855f))) (q (q (w 0xea2301c20b0c05 0x1b0e23e84790706 0x1b3e34f83ff0ea9 0x12a2369c39503fd) (w 0xf561ea83d3060e 0x12a645e855711e9 0x1b6e211896508f9 0x1592381c5170fd5)) (q (w 0x13222b2c70b07ea 0xff42b2406b80d6 0x29608980a48acb 0x1fd2089c2110a55) (w 0x1a12394c10f11a6 0x147c280472d8ff2 0x1304022816e8e7f 0x11541a14045897e))))))) (q (q (q (q (q (q (w 0xe24166866682df 0xf8c2808799016e 0x1c2c1dd816f0f3a 0x16b42f040b7800e) (w 0x14a443780f105aa 0x26cc2e989db1306 0x2dc3868b7b0b1e 0x134438284870d0a)) (q (w 0x426584d3049e 0x2de0b9872d0d7e 0x1a1405b83f70dfd 0x3c61d789b4816f) (w 0x2ee0fc80bb0f81 0x185a0b7c593055d 0x52c27542af8a1e 0xb361fb86848297))) (q (q (w 0x155c1df852b0475 0x1c2c166860e8687 0xf8e3cd85650e12 0x183a275c9371345) (w 0x16cc2b2870907ee 0x11744be45658d0a 0x1d0608582e08ccf 0x1d3e1e8811107a5)) (q (w 0x27ca1f1c45d07c5 0x24fa3cdc3b509e2 0x11c42e347a9840e 0x135c0b747bf8a5e) (w 0x11fe23f85d882df 0x10ca3e0c59112fd 0x1d3a192c053064a 0x1272219c3bb089a)))) (q (q (q (w 0x13a42f1449d8362 0xe0413144e98b4e 0x157c2ad897284c7 0x2d8c0e8884a8e9f) (w 0x117c2d0879908fe 0xf2c2d8445f8b36 0x1c4c13e86aa8797 0x16862c389c088ff)) (q (w 0x1b9a1e4c3c90aed 0x19e22bbc6e5000e 0x22f435645b181fe 0x1f963a286ff0ec6) (w 0x1bf438480010dfd 0x6f60de837c8fcf 0xd9e1de841d06cd 0x72c1c6840b0fa9))) (q (q (w 0x247416e85d90bae 0x166c4d5836d0b66 0x201a1bec27910fa 0xb7c2df81c906ca) (w 0x7264e6893505c6 0x47e190811f02c9 0xa562b685af0529 0xc861b9837f0da1)) (q (w 0x2c921c6c7a10ba2 0x4b4093850d09ca 0x8e40b2823a825b 0xb740d785b882cb) (w 0x74428041af84f6 0x76c43745af8f32 0x10626183a10082 0x30203ac0750c25))))) (q (q (q (q (w 0x162440641db8be6 0x3c627280f08743 0x25aa01cc039023d 0x1394067411f89ee) (w 0x162626884bc819f 0x176a0efc4cf03bd 0x4ac01e4197832e 0x4ae0cb8aaa807b)) (q (w 0x7220cbc2fb0685 0x13343bd41c98c46 0xecc4a142fb8f06 0x133e003869c8687) (w 0xc741398505142d 0x175e13c8307079e 0x14a44a1858f0089 0x8ba022c2470d3e))) (q (q (w 0x2bd22edc30713fa 0x20d403d823104d2 0x176c12380450d3a 0x1054183803d0a0a) (w 0x52404585a1048a 0x426580070b0e 0x27aa01ec4870766 0x101434e86850b36)) (q (w 0x494022c3bb000e 0x122c0b984d50cb2 0x22e000803d095a 0x1a7c0d089db16a5) (w 0x162c045840503b6 0x22e00084cb090e 0x11620280450d3d 0x1144a1818715a1)))) (q (q (q (w 0x4941d984cb0116 0x40b984d50cb2 0xf601e84ad0916 0x11628781bd0b15) (w 0xf441e986230221 0x44623380368117 0xaba092c5050c2d 0x122401b41a18622)) (q (w 0x2bbc4ce897a837b 0xeec1a2841d166e 0x341808b64848b 0xabe3c680170026) (w 0xabc1918ad50081 0xecc00084cb00f2 0x1063de837f007a 0x151426081d30a59))) (q (q (w 0x1c3447a86ba80f3 0x10fc03c85290f26 0x6842ad8587008a 0x1c02083110a1e) (w 0xecc00084cb0776 0xf63de803d090e 0x3c020c5ad0669 0x3a01ec7bd007a)) (q (w 0x10d44f6400f952a 0x69c5398684808b 0x80c2a5851111ea 0x19f4268868309c6) (w 0x101402286810d2a 0x11623483b30996 0x2d428184b11479 0x1145b484190002)))))) (q (q (q (q (q (w 0x41dd803d001e 0x101434e400f88ea 0x29ba007c007001e 0x13dc30a88ab0b9a) (w 0x11631d85a50a46 0x133a0f5c1eb0a01 0x180c34342af880a 0x52409782030d0a)) (q (w 0x103c34f43358b16 0x426580f1068b 0x3fc170437f801e 0x11b42f2840f8562) (w 0x292434386730a5e 0x80c10283350d3e 0xabc007837f03c2 0x1cfc208400f8d06))) (q (q (w 0x11219ac20308ce 0x1a1c42e82bd035e 0x1a5c34a8683066a 0x166c1228b111662) (w 0xf424583bb001e 0x43758689055e 0x25ea007c405007a 0x107457782450922)) (q (w 0x10140b6403d8002 0xd5a022c001001e 0xa5434380ff1036 0x22040f089b30ce6) (w 0xecc29489430f36 0x12b408840ff83b6 0x1a4c4cf803d0d2e 0x3fc34f8b31001e)))) (q (q (q (w 0xeec003869d008a 0x11600084cb080a 0x3fe3bd84d30de5 0x4022840503f5) (w 0x26cc4a1400f801e 0x62c0e984c0808b 0x2182088c58f0ada 0x6be1408af50366)) (q (w 0x76e2ce840b0b75 0x1c520fdc0070e91 0x9163908713001e 0x47a14ac93102fd) (w 0x11dc45581d1070a 0x129a08fc7990a02 0x1e2157c4d9062a 0x164c25f8149065e))) (q (q (w 0x135c30b8415090e 0x12c435a40798b0e 0x1c02d874a865f 0xe141c18500866b) (w 0x1bcc02d86e486ff 0x100c007878e8817 0x80c12682f08823 0x106654a8792882b)) (q (w 0x2643218b2b0e15 0x1ae220ec07b011e 0xeec20e84358bda 0x426584110ee2) (w 0x107603d869d0f1e 0xae409f827515d9 0x1d04249802305c6 0x96440088350216))))) (q (q (q (q (w 0x81406b87230cf6 0x1b643c4820b0406 0x1e3c00084110ee2 0x10d206bc1e102e6) (w 0x107406b870b0132 0x1a7420887710776 0x2b2c15240d780f6 0x181c30584210bd6)) (q (w 0x124c011813f07a6 0x200441a820b06d6 0x93412387230e16 0x1cf43c4807b01ae) (w 0x420887710776 0x35e0b9869d0f1e 0x1c8c2088b1f0ee1 0x4fe34e824d0217))) (q (q (w 0x242c51e84b10071 0xe600080af151a 0x5c439481a31115 0xe3c23082030086) (w 0x10e36c82fb00c2 0x1d0c40a85110719 0x42c02186d90406 0x434e8419027e)) (q (w 0x210c53841a38f1e 0x68c101852900c2 0x1e3c00084cb0086 0x42c09f84190d3a) (w 0x43c31686b88087 0x4fc085804311a2 0x1a74208877101ae 0x2d9418c88508087)))) (q (q (q (w 0x1bcc07f84d10f06 0x1e3c00084190086 0x204c20887710776 0x32606480e08087) (w 0x35e43081551001 0x1d8c02183ff0ea5 0x15742b840ff87ee 0x4fe16787ae8217)) (q (w 0xbca0d1c2430cfd 0x1b6c219425983fe 0x1f9c269847908a6 0x1bfc37e87070e12) (w 0x70c1bd84fc84eb 0xbee22a85ae8387 0x8e21bdc5950e59 0x116c4034411916e))) (q (q (w 0x107608188908833 0x2bba210c42315f5 0x10ce33083490a16 0x71c0e58b170b6d) (w 0xafc09182e10a16 0x197c15a89cd100e 0x72423e41cb8c76 0x11dc1b285b68393)) (q (w 0x2dc37e42bf884e 0x42454c40b78dba 0x2d9418c8275147a 0xf44382870d0042) (w 0x93c21189f507a6 0x1f9c02183bb09a2 0x1bf437c86ff0c1e 0x93e1bd86dd0e12)))))))) (q (q (q (q (q (q (q (w 0x154c11d89990975 0x93a13ac5570772 0x17ba127c6f7059a 0x2dc12743b98572) (w 0x8c0c240b78e02 0x55c5af424f803a 0x37451883190e0a 0x1bfc05a845707d2)) (q (w 0x1b7438080b707da 0x1c2c38087a70e1a 0xf8c38040b78aca 0xf8e58f86f687a7) (w 0x1c3405b86bf03e6 0x10a4352868507a6 0xf7c307870b0e02 0x1a921bdc37b0e12))) (q (q (w 0x2dc35f81f313ae 0xdec34283d30e1a 0x2de38083e30e02 0x2de05b82cd0dfd) (w 0x7ce10184df1285 0x6340ca803b02e1 0xb360fe84e7028a 0x290205bc41f016d)) (q (w 0x1e8c2ea827f070a 0x153c1de83610e62 0x11dc043887907ae 0x2c8c3564361884a) (w 0x2ec369437b8eae 0xa6c5ab89f9077b 0xf4e08d82430b06 0x80c14d85830779)))) (q (q (q (w 0xae401802a877b 0x2a4c1ff88b10e89 0xbcc356899501ee 0xef43ab884705d6) (w 0x90c365829b07a6 0x1d94549879887c7 0x2dcc05e84ae883f 0x1b2c20f87a10286)) (q (w 0x20bc15882030486 0x1ff41f180ff05b2 0x112c1bd40bd872e 0x1d1444887650152) (w 0x20bc17283ff0852 0x1ab416c80f70236 0x3fc05e86cb0532 0x14e41c740a987c6))) (q (q (w 0x1b2c05e88a30152 0x6b458c40a98486 0x20dc037836308f6 0xb8439a8667124e) (w 0xa5205ec2c30206 0x68c05b411b82b2 0x121c26b852c852b 0x2da161c58f0a52)) (q (w 0x101434742e59146 0x107e535875a86c7 0x23942e0830d14a1 0x169c00485291366) (w 0xecc26e8044861b 0x10d614d80b6808b 0x10fe24384d70b41 0x7ea233c4250ea5))))) (q (q (q (q (w 0x1db443041fb80b6 0x44e109811288d3 0xde22a8b31006d 0x84e3b180430ea5) (w 0xa6e14d83bd05e5 0xbce0038a6d0085 0x1a3a1decb3d07ad 0x1f2420483f514b2)) (q (w 0x2902236c8c50b2a 0x166c0d78799057e 0x124e13889208913 0x1254257c36912b9) (w 0xf4452982730b7e 0x75c40c854f0112 0x2572258c20b0846 0x22841eb8023092a))) (q (q (w 0x7340b144cf9002 0x58e10587b30476 0x13f20e6c06108c1 0x3c347437786ee) (w 0x3c3aa44618d1a 0x3c36544d98eca 0x3c35544e38d8e 0x3c51945018d5a)) (q (w 0x3c3a545238ebe 0x3a41b345398eb6 0x2d8c23c82bf023e 0x6d42cd845d0f32) (w 0x142a08fc423110e 0xd961b283a91502 0x1aaa1d4c0ff0d39 0x19ca285c4230852)))) (q (q (q (w 0x3dc08082ef040e 0x15c619a875a8acb 0x1d622d0c6010ead 0xf2c00b41fb83f6) (w 0x1aac00386ac8797 0x1ce20b80728b4b 0x28635580a11205 0x92a0e0c1c109f9)) (q (w 0x9e4398424b889a 0x16be58f8686889b 0x8f22e0c1030f29 0x44e34482390226) (w 0x1b022e6c0ad0a55 0x87c2eac6890502 0x17b622e89d48bb7 0x17ce04080890ba9))) (q (q (w 0xd72300c8651355 0x9f4356435d801a 0x1c38a46078e2a 0x112c035460b8e26) (w 0x4c1ae406b8632 0x9ae1358b0c86bb 0x8ea10cc2190795 0x265a1e5c20b0bb6)) (q (w 0x14942dc45db8402 0x92405b42818502 0xee615983b88493 0x149600388c90085) (w 0x10ba14cc299016d 0x2a54373460f88de 0x2ad4283863e8c27 0x1f40418a550be2)))))) (q (q (q (q (q (w 0x1cc42df854f0b3a 0x82c1418a530b76 0x167621489d68107 0x20c2dd83811185) (w 0x167402143818506 0x18561e686e70aee 0x1854316c3f70d05 0x18542ce840a8c2b)) (q (w 0xfb423686f10dce 0x10ba30ac6150dca 0x15dc223843b0f7e 0x183c4bf442f9396) (w 0x172c3df85150a26 0x164415086bd085e 0x1eca217c9cb0aee 0x3b43d944478156))) (q (q (w 0xa0440340ed81de 0x68c37680b70636 0xafc341810f16be 0xc640ab82c50596) (w 0xfa451882390a9e 0x2d43d883e50496 0x1af437786e108ae 0x22a0d1c42f0de6)) (q (w 0xeec58885b70922 0x1544197823a8497 0xe451e80210496 0x108c000842105e6) (w 0x18b40d186e68073 0x68e37a86150d46 0x1b9400783f10dcd 0x92e23686f107f6)))) (q (q (q (w 0x184c0d1c1a30dd2 0x21f2140c68307ee 0x201a08fc423023e 0xb44074837f06ce) (w 0x11e423b82bf036a 0x166c44387990b76 0x3a622e806f0846 0x2da15fc4dd1415)) (q (w 0x117405e42d18fd2 0xcbe26e8342817b 0x17821a1c3fd0de1 0x1b7a1b3c5311402) (w 0x26405b442f891e 0x145613c88188133 0x1d3210bc217016d 0x2da2bbc78900b6))) (q (q (w 0x50c05b42438486 0x172e2e780b68287 0x2da115c22b016d 0x8b405b422f845e) (w 0xa2e14580b6845b 0x2da14bc297016d 0x8c405b409f813e 0x8a611480b68463)) (q (w 0x2da048c091016d 0x29c05b409d813a 0x15f62be80b6814f 0x2da2c1c583016d) (w 0x90405b45878b0e 0x91e12380b68483 0x2da0a3c147016d 0xa4405b4215842a))))) (q (q (q (q (w 0x5260a480b68523 0x9520a7c14f016d 0x86c0a842558436 0xa9e15380b682a3) (w 0x2da2e7c817016d 0x216c05b42a38546 0x7de0fb80b68c1f 0x2da309c8e3016d)) (q (w 0x6405b4395872a 0x14f629e80b68033 0x2da0a9c153016d 0x265405b46158cfe) (w 0x18fe4ee80b68c77 0x2da321c7fd016d 0x284c05b465993a2 0x198650f80b68cbf))) (q (q (w 0x2da333c21b13c1 0x29fc05b44c7898e 0x9601280b68cf7 0x2da33fcb7f016d) (w 0x1a405b42338466 0x3ee10d80fa80d3 0x2da049c093016d 0x192c05b440d881a)) (q (w 0x189631280b68c97 0x2da342c80b016d 0x33c05b46a38f76 0x39e10d80e6819f) (w 0x9a12bc257016d 0x146c05b40278436 0x7b60f680b68a37 0x2da069c21b01a5)))) (q (q (q (w 0x190405b46a596e6 0xe861d080b68c83 0x2da10dc21b0fc9 0x42c05b407980f2) (w 0xa6e14d80b68217 0x2da1e9c3d3016d 0x2a405b43e387c6 0x28605080b68153)) (q (w 0x2da015c02b016d 0x10fc05b41cd839a 0xc2c41c813c816f 0x1ad62368750887f) (w 0xaba35ec2c30eb5 0x17cc0c042af890e 0x104c06146bf9002 0xb2c30e441385e2))) (q (q (w 0x892360c4ab058a 0x36a112c0890e66 0x10a404142c7858e 0x114c1c084768107) (w 0x10a42dd84fb0106 0x1d6a041c2830d12 0x8c21c0c6b5000e 0xfa2148c2150522)) (q (w 0x244a113ca31044e 0x2b8a35ac2370aaa 0x20b41c7845d02ae 0x1d54158868d05b2) (w 0x10d420682570c86 0x105c48b847884af 0xac3a380f70a7a 0x90c1e9829b02a6))))))) (q (q (q (q (q (q (w 0x1b1c1a382570d1a 0x46414a402b886a 0x95e1fb868c82a7 0x16442d6846f0bbd) (w 0xf4e21a83468537 0x8ba021c0070085 0x133a206c55b0ad6 0x1b02267c8a11212)) (q (w 0x155c1df823709d6 0x15ae0ae86b4877f 0x15ac15886050979 0x140628086b6897b) (w 0x177e0ad80b10475 0x16d60ca85b50319 0xc4428784e50941 0x181623687608623))) (q (q (w 0x288c43083b90229 0x175c52341158112 0x175e211851504f2 0x190e15380990459) (w 0x96235ac2150989 0x2aba12cc2d30d96 0x86c400811713ce 0x82c3658745010e)) (q (w 0x1af42d541178d5a 0x86e373859509a2 0xb9414e83ff022d 0x1b2c1c682d504b2) (w 0x73c0e8886c822f 0x1d9408b841483a3 0x22d4055841284b3 0x1d6c398815d00f6)))) (q (q (q (w 0x7e44d982690436 0x45c36582f105da 0x9643b2881f0dce 0x45e3b286cb0c2a) (w 0x1d5a12cca0d0eb1 0x18d43b2829d817a 0x1cac365875d019e 0x1b401f865685a7)) (q (w 0x43434280550186 0xb4c3b186070132 0x7bc33b83b500ba 0xb641ff858703c2) (w 0x85c116403f84d2 0x17608187dc80ab 0x181c3b1406d92be 0x131c323851b0132))) (q (q (w 0x1b2169c2690c7e 0xb6416986e7007e 0xaec02e82de807f 0x224408b403f807e) (w 0x264356842501fa 0xd8c3ab8745149e 0xfc38a811907fe 0x45c22e813e80bb)) (q (w 0x1d5c08c805d0156 0x17601f871506c6 0x195c0288a090185 0x82410b86a5029e) (w 0x161c04c85cb0532 0x14601f8715022e 0x166c44389690b75 0x11f41d383e30ec6))))) (q (q (q (q (w 0x10940838459089e 0x1cac3ae86ad06f6 0x122c028806d8eae 0x19dc1ff83630e8a) (w 0xfc38a811700ba 0x1d14245806c80a3 0x17433b83ff06c6 0xfc38a8051021e)) (q (w 0x16dc142896680db 0x1d8c045854f0b76 0x243c22d83a7019e 0x1b43b2837b08fa) (w 0x3dc08786ad084a 0x1d5c02e867700a2 0x1d1401f871506c6 0x1cac365875d07fe))) (q (q (w 0x4c4360403f8916 0x82c398821f12b2 0x14fc02586c080a3 0x81c3b1872f0cee) (w 0x9a41778a0d03c2 0x2844056875900a2 0x134456b88b50bbe 0x82c395875d02ba)) (q (w 0x2abc28280e68097 0x1664134821f0b72 0xd5c17787630aba 0x1d6c4d9852914d6) (w 0x1b9c10586cb0096 0x18842828afe8097 0xa7c1b1830c80a3 0x1b2c3ae85d50ec6)))) (q (q (q (w 0x1d641a58ac100a2 0x1d6c05685290586 0x86c56b8239046e 0xac41c682e705aa) (w 0x82c12686e70096 0x17443658295022e 0x2abc06b404b903e 0xb5411b82c302b2)) (q (w 0x1b9c395875d0562 0x166442440518416 0x14453583570ec6 0x14a4373820b0bbe) (w 0x66c309852c80a3 0x150c44781c1037e 0xf8c01f898509ba 0x163c29480510486))) (q (q (w 0x1ab441786cb1366 0x14638a804b021e 0x36428288850a8d 0x1d8c17582b1046e) (w 0xe5202ec24307c6 0x1740ff88f30ab6 0x176121803f0d96 0x16ec2df81c51589)) (q (w 0x147c02e826905ca 0x77c49188ef1302 0xfc3b187590852 0x1b2c3ae824307c6) (w 0x176373815d0e56 0x35c09881350d81 0x22d42ef82cb015a 0x57402e820b15ae)))))) (q (q (q (q (q (w 0x1cac3ae80510eb6 0x43c356882f01ee 0x14637387150096 0xd5c46385ad0ebd) (w 0xb540fc85310646 0x16ac10d875b16ca 0x1b9c02884cb09a2 0x14640f85950e2a)) (q (w 0x1d8c14184290b7d 0x137c28280bf00bb 0x2a410186cb0e86 0x22d405686c080db) (w 0x12640ab813b10da 0x13c42a18505004e 0x1334241834f09d6 0x934395875d0eb2))) (q (q (w 0x207c054820b0406 0x43c356806d0eb6 0x172013c715105e 0x139c2a185050a1a) (w 0x43c356882f004e 0x9e38a80a90406 0xe3409780e3072d 0x93427382cd0b6a)) (q (w 0x1ab403680a90406 0xe3a02ec04b021e 0x1743ac8a3502ae 0x1d6c013851f0a62) (w 0x43c356805100da 0x1c5440f804b105e 0xeac19240278d1e 0xf1c1ae86670606)))) (q (q (q (w 0x12e272831309e6 0xed41ff81010ce5 0x1444e1868e80a3 0x1461ff83ed0746) (w 0xd4202ec38d0721 0x140a028c3fb00a2 0x254364406d82ae 0xfec1a8408b8872)) (q (w 0x2a61ff868e812b 0x39e54a80c387da 0x5740c087ed0975 0xc4c34186951046) (w 0x41e1ff805109ca 0x109c20d825d1611 0x46c2db85b902fe 0x208c34e815d0f2e))) (q (q (w 0x128428286830d2a 0x15342a984f90902 0xc4c2c281070aaa 0xffc344809509ca) (w 0x262c0c1410780b6 0xc6428f8341008e 0x208c0ae89130972 0x20ec24086830d2a)) (q (w 0xffc1898107025e 0x250a023c05109ca 0x1b3c1618ad103a6 0x14427283cd008e) (w 0x159c4bc404781ce 0xffc023868e820f 0x180c0a4404787da 0x159c2f04117825e))))) (q (q (q (q (w 0x16ba0a7c52f0ada 0x11c2de838d07fe 0x53c04a80c30626 0x60e1c685ae829f) (w 0x28c1a0805306b1 0x22c1f48aa30632 0x1a742ce867d0872 0x13941ff831309e6)) (q (w 0x15cc02d804700a2 0x2d404a80c308ae 0x30c2c5814f036e 0x1a1c2b2847880a3) (w 0x87c1348b1f08ae 0x200403d8aa3082e 0x14409781490416 0x16f404a83ff0306))) (q (q (w 0x1a7c06180470626 0x12a028c0e707fe 0x10e41a2404b878a 0x19f403d82030d92) (w 0x45c04188010d0e 0x4bc0a4804b0d3a 0x14441d83110296 0x11c0b980c300b6)) (q (w 0x13941ff858501ce 0x269c2524047812a 0xf3402387c88097 0x22e3d085e080a3) (w 0x68a04ac0430815 0x1ba404a86df0f4e 0xfec3748b1f07f6 0x28e22e806e812b)))) (q (q (q (w 0x1a0c04a83ef0dcd 0x10ac59a40958686 0x155c1ea40c3900e 0x72a073c087159a) (w 0x9dc39841178206 0x21b401a87b28297 0x82c5298114806b 0x4920a7c2790a2a)) (q (w 0x116c08b4125860e 0x2264118411788a2 0x20741b382a88307 0x12da0cdc3af0a26) (w 0x22421f41a38a4e 0x6fe0da849c836f 0x2a643ce84530071 0x10ba01cc04305e6))) (q (q (w 0x92c37484230502 0x1b9431686e70086 0x1c1b14095812a 0x716202868c8383) (w 0x7061f881c107f6 0x1a320e5c24d0129 0xae427640fb81f6 0x1c40b287b30c22)) (q (w 0x1ed2002c20b000a 0x118c1c54071858a 0x5b20b2c37f0a42 0x2282023c4ad008e) (w 0xaf41be41d38846 0x142c23386b8840f 0x1d5400387648437 0x93601387648497))))))))) (q (q (q (q (q (q (q (q (w 0x1d1213bc689023d 0xb64126827707fe 0x9341f18762849b 0xa061b18756849b) (w 0x65404a424d849a 0x160c21a822c832b 0x42e08585e08507 0xaa62af85750459)) (q (w 0x252126c3f70499 0x52404a42038406 0xb0e08782948293 0x1a92166c3730da1) (w 0x8ba169c0990532 0x17b210bc091042e 0x1ad4034422f884a 0x1a6121810f05a6))) (q (q (w 0x5f202ac09100a9 0x10840214091803e 0x193c269800085a7 0x49c16142e78c92) (w 0x50c02e42c38d4a 0xa5407b8a1c80bb 0xa5610d824d024e 0x1d1c000805d0731)) (q (w 0xb0c1268243052a 0x190435281270cfe 0x90c11685870506 0x1dbc52c87c680bb) (w 0x1a94093867f049a 0x824371422d88da 0x8540ff82eb0562 0x49c116805d0486)))) (q (q (q (w 0x11e202ec24d0d4a 0x16cc3a3821b0cea 0x8b622b87468413 0x179c1bc85db00cd) (w 0x67c33080e10052 0x90c03484c50cb2 0x932014c10f0d4a 0xf741264067952a)) (q (w 0x19c52c86ce80d3 0x101402e824d00d2 0x102424b824c80bb 0x18bc28585be81c3) (w 0x73428285ad06ae 0x274c447854308e6 0xa6413482e50a62 0x9341ef843501fe))) (q (q (w 0xa5c1c684cb1196 0x384000832103fe 0x174145824d079a 0x822070c5d1080a) (w 0x274c447844b00a2 0xb943d081530a62 0x10d407f82970532 0x43e070840500ba)) (q (w 0x54e1b981e50da1 0xa2c0a981ff021d 0x42a087c5d100ba 0x151c27e849f081a) (w 0x14c44e981d5067a 0x9341ef82e50f42 0x101402e8435052e 0x1b1a085c243021e))))) (q (q (q (q (w 0x7fc085410f83da 0x384087805d0516 0x1abc07c867881c3 0x94c4c840f98cea) (w 0xac454987990d76 0x90c08781f700d2 0x3fc14c824d07be 0x384202805d086a)) (q (w 0x108c4eb410b8232 0xa6446c87730d76 0x101402e843501fe 0x42e126810b01c2) (w 0x2a4c03389910d75 0x3fc14c824d07be 0x3e40708069086a 0x17414c84050216))) (q (q (w 0x19e268800080bb 0x1d1c015859d01fd 0xbcc46686ae8057 0x10c02e809900f6) (w 0x1a6126800f0776 0x1ada027c04f0129 0x26403d80690a4a 0xaa034c24d00ba)) (q (w 0x934034809b080a 0xae236805d013e 0x25202ec4ef0129 0x211404a40698322) (w 0x14d42b688e48137 0xdc455b809f88e2 0x26cc3a181f309be 0x386294829b0d9a)))) (q (q (q (w 0x15b41f58ae10991 0x253447287ab05aa 0x163c29484710656 0x3e44c28ab681f3) (w 0x1b3429480e10536 0x112c19c875681c3 0x2adc2d688e501c2 0x1b344c289b3005e)) (q (w 0x3fe05a8a3081f3 0xe6c470810b82ae 0x14a407c894d0896 0x253423980e10eae) (w 0x163c07c85e10b5a 0x231a07cc0e10a52 0x1802087c5e1076e 0x7c1284119826e))) (q (q (w 0x67e3d980350323 0x1a420e6c1030d21 0x40c2d841d58ff6 0x23e04780c883e7) (w 0x138a064c57f0fbd 0x1b5a0fbc2ff07f6 0x7de17f81f70806 0x7da0ffc4f305fd)) (q (w 0xb0416641f787e2 0xc1c169420985fe 0x82432781f70cda 0x9361f686568487) (w 0x30434084df0b2d 0x2cc422f4251859a 0x141c2a98321006e 0x1b14354849b036a)))))) (q (q (q (q (q (w 0x134c09b805b0ca6 0x7b420480950e76 0x1a041b980c104a2 0x19b417f83070c4e) (w 0x824121864903ee 0x22220ffc1ff03db 0x193c211859b0af6 0xe7432981f70cda)) (q (w 0x826182895703da 0x134436882d30581 0x90c12880948487 0x7fc32782090e76) (w 0x7dc33682ff060e 0xbfc26581530996 0xfd4169865682a7 0x19b418381ff0c9e))) (q (q (w 0x67416641f783ee 0x7b40fb873b02a6 0xfb42bc415385fe 0x67632986c70c36) (w 0x6760ce80430c79 0xd6402d83fd0da9 0x194c0ce834d06a6 0xfdc2e141ed849a)) (q (w 0xd4c1a6835903da 0x2520f6c653033a 0x10c2bb41f789e2 0x67600a819c83ff) (w 0x282104c02b07b1 0x15c41c040198032 0x90e218802a8143 0x190a096c12d068d)))) (q (q (q (w 0xb541c9424d8b06 0x94e221853c84a3 0x10a141c9710085 0x144067428b9622) (w 0xa5627a87cc819f 0x4f201ec03d0085 0xc6c0b2413d8112 0x48609a812082cb)) (q (w 0x252160c6890d81 0x50c04a41fd83fa 0x80610080948287 0x252161c4e70129) (w 0x137c04a42ed89b6 0x906120809485ff 0x252102c2050129 0x7d404a4187830e))) (q (q (w 0x17e02f809483eb 0x252030c0610129 0x14c04a405780ae 0x51e0a3809480a7) (w 0x2520b3c1670129 0x5ac04a416982d2 0x5160a2809482d7 0x25202cc0590129)) (q (w 0x91c04a41898312 0x9261248094848f 0x2520c6c18d0129 0x63c04a41938326) (w 0x63e0b9886e812b 0x9520a8c17302a1 0x7b4335417382e6 0x95620d890683db))))) (q (q (q (q (w 0xc0e2c38149094d 0x19aa186c1cb0e51 0xbfc0c6431387ee 0xdcc03a82cd0396) (w 0x194203ac1270252 0x147423e826905d2 0x7b421184b10c06 0x64c1d1866d025e)) (q (w 0x1841a08405032a 0x132c26686490606 0x1d4180830502a6 0x26a203ac64f095a) (w 0x432b41278b1e 0x192426681298626 0x72c1018074859b 0x426885d70ca2))) (q (q (w 0xb3418984e50cae 0x1d61ff864f03da 0xc4c0a480670cad 0x77600081dc80cf) (w 0x1d40338649099a 0x49c33283ff0c9e 0x1922033c3050602 0x132c26684d10606)) (q (w 0x49c332815303ba 0x22a03ac3050602 0x19442ae85110a76 0x129c25287370682) (w 0x134432480610bae 0x54c0f684cb099a 0xc1418081270cca 0x195a033c07500ce)))) (q (q (q (w 0x19c09440758626 0x80c1864067856e 0x7440b084b88117 0x7461ad80c082c3) (w 0x19520c7c1d9031d 0x3043288067083a 0x148a0ecc66d0056 0xffc0ec81dd8626)) (q (w 0x3041a98359069a 0x77433641d98056 0x193c0ec842303bb 0xd641a681ed07fe) (w 0x30601580c106a6 0x69624582e70349 0x3a432a8b8500cd 0x193c31382f509a2))) (q (q (w 0x193c09481ed07fe 0x3c03a412987fe 0xffc32781290cda 0x4a61ff81a500eb) (w 0x21b40d2c0310581 0x6d435f85f30796 0x22404088ff04e6 0x4a43368423111a)) (q (w 0x189c03a84d3026e 0x3041ff864f03da 0x19541d18af880eb 0x54c03080670682) (w 0x132c0f684230602 0x74418986570002 0x7741ff864f00ea 0x7441a6835906a6))))))) (q (q (q (q (q (q (w 0x1cea033c3ff00ea 0x19e33580670812 0x14a40f28301097d 0x1d617f8655060a) (w 0x87c10785570165 0x1d62c780748167 0x11f41c181db0391 0x1952094c4790183)) (q (w 0xc5c255407580ea 0x16a4150802c82a7 0x72612082ea805b 0x69a0e8c1fd0329) (w 0xc720ecc1fd03ea 0x16c34641db8846 0x5ac261405b8d3a 0x8140f941dd8652))) (q (q (w 0x7b605684fe83cb 0x27604e81470451 0x1a60ca87c500d1 0x83e54a80f90ee5) (w 0xf92139c0010fb1 0x9ca15bc3e7070e 0x1dbc107876909a2 0xeec408420f8812)) (q (w 0xffc10187470e52 0x1dbc2d087710d9a 0x2a543b983df0812 0x83e10781cb0056) (w 0x252166c0610325 0x91c301812f00c2 0x1dbc1ef85a10ee2 0x7dc10787170812)))) (q (q (q (w 0x2540fb82cc812b 0x256107871700da 0x83c38b81f312bd 0x25604a820503c2) (w 0x1d9c3b4806d15a1 0x2a543b984d309a2 0x1dbc1078717012a 0x10243b782730812)) (q (w 0x17602e882480db 0x256284813b0931 0x1dcc38b80e10ed1 0x32624380c881c3) (w 0x83e10181cb108d 0x21d40c0804903e1 0x9bc06b807d0a56 0x4dc560811b04fe))) (q (q (w 0x126105834f0696 0xb0203ec591051d 0x72c29f8ad70bbe 0xa340fc82d505e2) (w 0x21c12180810d5e 0x87c00f83ef0e8e 0x1b343b5820b0e62 0xac13480f90ed2)) (q (w 0x7e61f687468303 0x6063b881810d21 0xb0409a89591001 0x82c0ae8ad70a7e) (w 0x1dac04580ad0162 0x1a4407c87690d9a 0x12a41f787468117 0x22e348808b0d5e))))) (q (q (q (q (w 0xac410181cb05d5 0x1a4404587b306aa 0x1a42045c0f90ed2 0x1dc40c0808b0056) (w 0x183c1b783668117 0x169c2898a610b8a 0x261c04b41358b06 0xb5c1e4890d04ca)) (q (w 0x2adc23788e50466 0x169c3668583026a 0x1dc42d085910f7e 0x2434472843c8303) (w 0x90e2d385a108de 0xe7c09b80e70ecd 0x2adc3db8747010e 0x39e2d087bf0486))) (q (q (w 0x1464134834b0ecd 0x2adc07386af103a 0x169c38b81810486 0x39e3b885a10f7e) (w 0x10ec16b80b909d1 0x2ada05cc59108de 0x1b3435780b90336 0x16842c887bf0b4e)) (q (w 0x18240fc41818ee2 0x1c5c3b881810b42 0x1c7c298829a8303 0x1efc2c881350c1e) (w 0x21c25a41f980fa 0x105c21b82438e26 0x26bc03b86a704d2 0x28340fc807d0f7e)))) (q (q (q (w 0x1c7c3db824284e7 0x1a9c134841704e6 0x1f43df89af00ee 0x67203bca0d03f2) (w 0x1a1a03ec00b0022 0x1094446419d87ee 0x15820fcc137010e 0x2b5c3ba42438662)) (q (w 0x17c40b0861884e7 0x4ec25a831704de 0x120c1058801027a 0x50c1c6413d810e) (w 0x7dc29481dc84ff 0x69c0a1819483bb 0x3fa01dc1670076 0x15b44a840ff88ae))) (q (q (w 0x84c294816786ae 0x3c40a6428d879a 0x23cc14d85e508e2 0x532160c59100fa) (w 0xbfc14d88c71196 0x53610982030a52 0x135c28687790259 0x5a406a40bb8176)) (q (w 0x57444f40d585fe 0x27402a8650859b 0x7f42a54055900a 0x1c420fec2c30a22) (w 0x220408842d589ae 0xb5e29489430223 0x147c05587ab1535 0x12f4166823d0632)))))) (q (q (q (q (q (w 0x632173c46b02ba 0x34033403b8076 0xeb4006c0170026 0xbfc1018943118e) (w 0x151a009c5290082 0x4403340178a2e 0x1c4a005c0150016 0x1b43ab40118bd2)) (q (w 0xb141658198802b 0x1e1c211814e85d3 0x3b6076847c829f 0x1a72178c1350019) (w 0xd9406c414f829e 0xb840f381c7046e 0xe0c219861f0572 0x11e436d89cd08fa))) (q (q (w 0x108c3118935124a 0x65402b806683cf 0x192c14881f50076 0x161c10b82c30132) (w 0x4a201dc149048e 0xa46393850b08fe 0x11da15ccb1f0e89 0x254c0b140ed81da)) (q (w 0xfe123803e82c7 0xbd635c80770d61 0x1efc05c819b0019 0x133a05cc5910b4e) (w 0x53a0cdc20b14a6 0x2c34b867d0172 0xfdc34886870c12 0x45205cc25707e2)))) (q (q (q (w 0x20434480f502c6 0x68a08aca230566 0x123457486370cd2 0x40c24181231272) (w 0x9e41098a0d0eb2 0x1d6c2e885c104d2 0x53e00087570eba 0x10c14184230181)) (q (w 0x6ac3ae811482c7 0xb8c0b1873110c2 0x45608182250d12 0x9e402182590425) (w 0x1a4208ac11504d2 0x133408a41a3802a 0x1e1c2eb8774822b 0x68c08a80a10f06))) (q (q (w 0x45605c81f7029e 0x4540a7c00f06c5 0x115c23b41158172 0x1e5c01082f712ca) (w 0x1c7401e82d305e6 0x133410984230776 0x4430587150e2e 0x165408a871b048a)) (q (w 0x42414841158172 0x1d120d5c7130d56 0x45438982258d16 0x8cc1e440b98172) (w 0x25c006846f022b 0x160c3df80cf026a 0x50c0e842338b22 0x1f411983a883a3))))) (q (q (q (q (w 0x1b6c08b847880fb 0x16cc2118b490d12 0x45e1fb8695039a 0x1f212cc3f70399) (w 0xfdc348407d822e 0x67405c807d022f 0x55c12e873880fb 0xb7c0ca8193025e)) (q (w 0x27c415d890f03c2 0x48c49c80010e56 0x1d6424182470eae 0x43ad8001007e) (w 0x1d5c05c80610206 0x403e81f70022 0x1f6000807d0d1e 0x128c18385750305))) (q (q (w 0x1414091c587094a 0x60e1f8807c825f 0x1654280860702bd 0x1f40c1836282bf) (w 0x7340f3407d8002 0x1a4434a84cd0307 0x8cc1d4807d07ee 0x67405c85d10642)) (q (w 0x108c45285628467 0x8ce1f8823284bb 0x12e45383070095 0x197c141c4cd0eb1) (w 0x1a42148c0070ae2 0x2c245803b0306 0xbcc01080388307 0x1d6a159c03d05a6)))) (q (q (q (w 0x1a240dd82b30506 0x60e06681830603 0x84a181c1f50329 0x1f405c82910306) (w 0x33c14141838466 0x1e00580070ae2 0x85411582690095 0x91c0ca821b03b2)) (q (w 0x84c0058061002a 0x1a42067c5870292 0x122c06781d503ce 0x4a2067c2130996) (w 0xc0410d827d0212 0x84c34480cf0376 0x1f405c8183000e 0x1c3c15940078466))) (q (q (w 0x275c35340cf819a 0x1c5c3918423019e 0x2e4003860b0e2a 0xfc23040078466) (w 0x3c29c84cd0eb2 0x2e403e8233000e 0x1d4a01fc257000f 0xae4389407d8356)) (q (w 0x101401f80070e8e 0x32003c0070d1a 0x13ac09e403f88de 0x1a5c34984250906) (w 0x65205cc20b0cfa 0x4ba02fc20100be 0x11bc4bf40cf84d2 0x65419d84a48253)))))))) (q (q (q (q (q (q (q (w 0x11bc3e081450a22 0x80c46580f1001a 0xccc2b0412f83ee 0x55c055800d0326) (w 0xe3443687b30e06 0x232c19682eb0562 0x2c09781f70406 0x1a540b680b8827b)) (q (w 0x4bc09e83f70d22 0x90a097c6890016 0x178c0fe82b1088e 0x3423785ad0f82) (w 0x7dc10188cb01e2 0x4a209ec5910016 0x29dc55e800d053e 0x25bc24c41298b22))) (q (q (w 0x66c076821d0746 0x4a434e84230962 0x5b434980b90906 0x72c3488695027a) (w 0x7dc10188cb025e 0x2e6344800b000e 0x12c2076ca590029 0x3b43488a791372)) (q (w 0x3b616c80270086 0x3b40e58a590d21 0x80c16c80b9004e 0x14c0b840b9800e) (w 0x7dc1288195031a 0xfc40a740ed8406 0x4be12b80b98172 0x72c0c9822d0215)))) (q (q (q (w 0x4bc3a2868d00c2 0x2e4003820303ee 0x3b205cc0b9038a 0x90410181c904fe) (w 0x23ac1da811c81db 0xb94298888f0a92 0xa6421a802b0c2a 0x904076810b852e)) (q (w 0x1c05c81f70406 0x6b413540078016 0x27c40e382df006a 0x2e645f81030576) (w 0x43a076c157117d 0xa6c00688c703ca 0xafa08ec5a70f7e 0x1a1c003852901da))) (q (q (w 0x9a451140ed87ee 0x1d3c006843b0fa2 0x18240ab83230b4a 0x2ae4158886d04be) (w 0x10c109875714d6 0x4be00382ff0a52 0x4bc13c84b10345 0xc243dc412f81da)) (q (w 0xbf431c865b09aa 0xdac1e8819b050e 0x1c5439183bb0846 0x1c7438b80110c16) (w 0x12b4076812f0e1e 0xec400640ed800e 0x23942b682d70a6a 0x19da097c04108d6))))) (q (q (q (q (w 0x78410285e1081e 0x163c1d9832f05ae 0x3b4097800f0a52 0x914005800705fe) (w 0x165417f80ed025e 0x11e2076c0070016 0x32075c0eb01e6 0x27e294829b013e)) (q (w 0x16dc23b85990ce1 0x141404f82130846 0x150c46380bf0746 0x14a417f80f91286) (w 0x3b4003800b0406 0x3b600380ed0026 0x1d40d385371441 0x27415482150286))) (q (q (w 0x26412686a30c4a 0x91c2c785d1054e 0x1414183879e81e7 0x5242c384a3094e) (w 0xa6c006413d890e 0x4f20a1c7bf026a 0x50c1d4413d85da 0x163c0a7c529028b)) (q (w 0x116c095847c82e3 0x73452d890f13e2 0x1a4c4cf84230d12 0x4f45a4893507ee) (w 0x108c2c785290286 0x3b4005819d02e2 0xa8c1544171800e 0x14a451f83db02d2)))) (q (q (q (w 0x5a40c9418385fe 0x45a0c6c2ff03ea 0x9f40b1417182e2 0xd120b1c2b30212) (w 0xdec0f080f30cf6 0xac4225810305c2 0x169c535813511ca 0x174402182130e2a)) (q (w 0x5c4076858f0016 0x1d2079c00705fe 0x3544ed81a70432 0x5242c381a1055e) (w 0x163c2e88487016e 0x4aa05bc1dd05fe 0x256c15882e1121e 0x11e423e844b0706))) (q (q (w 0x1a243ac8103133e 0x108c49a85b31692 0x58e344816281ab 0x7440c6818b01a9) (w 0x58c347824700c2 0x5c4076800b027a 0x3cc211800705fe 0x23c0e1854481ab)) (q (w 0x3dc06886a70662 0x1d3c093818708f2 0x15411482a900ea 0x1ec2df8269013a) (w 0x174416982f30922 0x77421185b305fe 0x14a422b82470e32 0x1840e8818d034e)))))) (q (q (q (q (q (w 0x1a1c05b82ff048e 0x3cc06a87150022 0x5c407680070016 0x27a02ac1710346) (w 0x80c29482ff118e 0x5341d182c880eb 0x1854129894301ee 0x90410182ff01f2)) (q (w 0x1c2c7800b00aa 0x2584178405581da 0x27600580b6811f 0x43c07b80e502bd) (w 0x14140078595048a 0x99c13283b10a82 0x7641bb8b6b0386 0x231c44082d70a82))) (q (q (w 0x274441800d0762 0x104097808f0426 0x163c005852905fe 0x4c02a80ed000e) (w 0x17fa02ac00700aa 0x7c046819f0772 0xaec0cf4005800a 0x3343a9844d0c06)) (q (w 0xbfc294811d00fa 0x15438987470b1e 0x1d1200fc00700ea 0x154105801f0df6) (w 0x1d4c04186aa80fb 0x1c4c10180bf061a 0xbfc3a3800b00fa 0x15400f8745000e)))) (q (q (q (w 0x89200fc0550d1a 0x4c38982ff025e 0x1540058007003e 0xa8c0c482308027) (w 0x5a42af85750306 0xafc19389510032 0x1d1c0d580cd03ba 0x1d40a18753025e)) (q (w 0x163c00982ff0a52 0x6602a800b000e 0x7e02a87470572 0x8e416b86710f61) (w 0x148c05a82bb0762 0x10404e808f1106 0x1d1417f858f003e 0x2c00380130032))) (q (q (w 0xac346401980aa 0x15400980190e26 0x6608680648027 0x75a00fc2fd0419) (w 0x186202ac2710b3e 0x1a241ba85f10926 0x1ecc0f6846880cb 0x177c45f82bb02b2)) (q (w 0x1f0c2b140758416 0xb14165861880fb 0x46c06b408d8226 0x29ac3b4408f8416) (w 0x107c109409d8ee2 0x28bc535877a816f 0x1e0a05fc01309a6 0x134405f8a5f00ee))))) (q (q (q (q (w 0x76a068c0130016 0x3206aca53095e 0x224c17740d78622 0x14aa072c9b316d6) (w 0x4d401f40ed8102 0xfe2c8890d0f7e 0x3ce2118b75148d 0x23c40ef81390be9)) (q (w 0x57448289810906 0x177c00f8618821b 0x82c34482cb058a 0x1e2403b8776803f) (w 0x2db400f410f8016 0x10c013810f0026 0x21c2128152803f 0xb2c2ef82e90c3a))) (q (q (w 0x96c1058b6d0d12 0x9c009810f003e 0x24ac076401f8086 0x4dc53d887504b6) (w 0x344344801f0696 0xac415d8043004e 0x502076c01316da 0x4c00582f5103a)) (q (w 0x11e408087a4821f 0x3408781bf079e 0x204043826902b6 0x614225847108de) (w 0x23dc400886102fe 0x2db407681a90262 0x3442c880130016 0xac415d8043004e)))) (q (q (q (w 0x34601f83a8810f 0x2c0218027010e 0x692043c2bb0562 0x82c29f837516da) (w 0x12c410e819a81db 0x14ac45a80ed02fa 0x82c02a83750a7e 0x108c5a4868916da)) (q (w 0x2d6c25740ed8b66 0x108c2b48a470b7e 0x18a418783d0821f 0x3bc2f7819712ca) (w 0x108c5a482cb01d6 0x74a08ec25b0b66 0x43a093c423077a 0x2d6c1eb410f823a))) (q (q (w 0xe94026411d849e 0x30c0ad80ef0bf6 0x46c0bf81850bde 0x16fc2a8859f092a) (w 0x2d2434485bb148e 0x17e4211811d0b66 0x95420c88b0809b 0x1a24165800301fa)) (q (w 0x43c2fc804d04b6 0x47407685b31692 0xe942fe404d8846 0x3bc18782f70c62) (w 0x30e2d984231692 0x6cc0bf818502b6 0x291c59b85bf06d2 0x30a087c423023a))))))) (q (q (q (q (w 0x56c21180ef12ca 0x5fc0c28aef0f3e 0x47408781b1036a 0x142447f40c38846) (w 0x108c02680c30266 0x16fc01084ae809b 0x30e211825d148e 0x3f41e886db061d)) (q (w 0x23400181970c56 0x108c5a482cb01d6 0x30c076825b0b66 0x49a046c04d09a6) (w 0x17bc001865d010a 0x8c00e817c8007 0xf5c00d8090803b 0x2340018159003a))) (q (q (w 0x108c5a480c304b6 0x13426980ed0b66 0x1acc14c80288007 0xafa00dc71b0d2a) (w 0x55c03f801b0a52 0x3ac2ef823b0bd6 0x1ec1b4830f0c52 0x97452385bf0aa2)) (q (w 0x134421186890b76 0xafa00ec01309a6 0x6c11d852902ae 0x4c268842301d6) (w 0x6d40e980d900f6 0x6e211801d050a 0x7612e8021148d 0x6d40e980210f3d)))) (q (q (w 0x134001801b003a 0x108c15d801301da 0x29640134003810e 0xe15d80030037) (w 0x6043b3828f1419 0x1d5c01f88590b22 0x2c0218771013a 0x68a00ec76b0026)) (q (w 0x134c3b4876714be 0x1c5a011c01309a2 0x1d5c04580298576 0x742d980230002) (w 0x442001c2b10006 0x14a45b5832f09ba 0xfc4013404d8766 0xe001800f0576)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,9408794307239032119344),(2,17614339957923281386424362265020170261),(3,1148544363044741160),(4,9408979022453518377122),(5,163),(6,14631420108),(7,123703179010133),(8,7896161332229927927872),(9,140201960611880),(10,123159664861280),(11,1071971074282225837),(12,66498484090637877402304657),(13,1148535559233904704),(14,631417127703717598792229060693),(15,347123241316563935572312786620671699886124),(17,9408848400464755892320),(18,604171565473927954758066290740),(19,140202094542912),(20,123158187999295),(21,12953264180),(22,1139544860841746589),(23,15503843504),(25,51839470470605192897086062602573089942289376640546958022766018564),(26,4161183751),(27,2576175536713881281387383289954380),(28,20106541052833911133890031032524308484),(29,8449338455220539523112),(30,66526561099861),(31,9408979006507848056884),(32,140203236532443),(33,8322211925),(34,1148544913673560226),(35,959350291634659431),(36,262474724126350174289821769757),(37,70126146885093315647807548),(38,1148544913673535650),(39,84121834545192),(40,1876181),(41,9195020328),(42,563003285439995957),(43,84121834528808),(44,9195003944),(45,684615321202122836),(46,1148554810553204776),(47,8560158546095391252520),(48,10268778536),(49,121501739794452),(50,2535563671553217339956758638018564),(51,9798992004),(52,70126183868674899044253736),(53,77078097870500591034949703),(54,123155570753623),(55,8523595835),(56,5838954549),(57,139103456165981),(58,3911007016939516403716),(59,9408979014206107172928),(60,8781713155606768705588),(62,2535541386516779333808270499430404),(65,4612122915423555747869),(69,77078319168370286485373024),(71,262474722835019529689472671750),(73,684629065969598492),(74,4612154448320548741165),(75,15436906723),(76,86321931657268),(77,869295894293446696),(79,1148545463832207564),(80,1139537163924963430),(81,8523620411),(82,869298094524833937),(83,117107988668468),(84,14363041878),(89,2109620688964945342835172097466404),(91,77076917161763740505129046),(92,3911169164119093190696),(93,1139537714687254690),(94,572015433302425665),(95,77077433670597804372729961),(96,309514329777766464941046857760),(98,1824013929413140486),(99,4501284810151336230941),(100,139103724937412),(101,135255434215631),(103,574473395282612384192801513524),(104,9408807855976233271348),(105,1139537709519003701),(106,20771215915287851732636566486054748164),(107,1099004218328170702),(108,68726725247027),(109,2576128482901506729126833940480006),(110,56631157776425),(112,8265109688217842221120),(113,12684009508),(114,631419242622925670485660246108),(115,77077286006536938063659049),(116,4686036002956273950786),(117,53332488478743),(119,53332488618047),(120,15369609392),(121,110016861721362977041907756),(122,1819512527936544812),(124,1148544913606451296),(125,954848893110493205),(127,6510272550),(130,8560329651540653170750),(131,1148548762098712766),(133,631419544854376082639028502580),(134,20937795367649191050651046934854615081),(137,3910988990995329368068),(138,42374274424414169463757937175984341044),(139,15034146912),(140,37782916828106973918961705),(142,3837337145229770563589),(143,572025878663045186),(144,262469584605138265085242023954),(145,584377824689692690899568074804),(146,1099005318040232005),(148,631425892526662364825944039576),(149,2150158271677774314969489882955825),(150,139103590424764),(151,9408884439714115543202),(154,9408979023551284920372),(156,3837377684775725506565),(159,8523595798),(161,77078356160950271567216692),(162,77078097870491794673729588),(163,90718635196456),(164,125905154768936),(165,35737684910100),(167,77078097838966597282136116),(168,774709854475821097),(170,262463237855265752723526688774),(176,468430992672464943),(178,572025879065714767),(179,1148548762367090878),(181,127004801294376),(182,1035953268822319209),(183,127008962699471),(185,1116998273119723561),(186,36574064813484140019458089),(199,105014568730665),(200,3099219652964123844614),(201,8560118009300832550952),(202,8560118009300698333224),(204,307041168638452088749129302044),(206,14429978688),(208,134155922612429),(209,15034138720),(215,69827377405997),(219,55531041890309),(220,572013781887393833),(222,628904371033766610350828535884),(224,2072801),(228,7121298999746991915048),(229,106115288473640),(230,123155503390753),(232,8560118007649551155240),(235,563017030140862524),(245,38388006931717495716503634),(248,32038895664264827462058000),(249,123154966519841),(251,1908776),(252,3726679198785985650717),(253,1139536064412590180),(255,68177841971287),(257,12953460776),(259,4686036000755170156597),(260,106111328813108),(263,1139516819134160936),(265,138552828133500),(267,9002839860471919697972),(269,1135023664799686749),(275,8560329651540451844118),(276,846777896022474804),(279,69825498619933),(282,16644841592),(288,106115287646248),(291,101715093651496),(292,136901613223976),(293,1144053407936053374),(298,68725987041312),(299,14430142548),(300,123159731249185),(304,118780872928278789386240038),(305,468430991934496847),(313,8486529149601176789033),(314,74357129228999522687541286),(315,69827377766485),(320,14362083414),(324,11327819770381442570396462113670363487287195615238),(325,67076048461901),(326,9408974511704313397333),(329,9335151509363181977757),(330,4021840609816753848364),(332,106115556941876),(333,140203706245335),(334,67707741676898214035865665),(338,6308945939),(339,139100905775156),(340,1022420481855356980),(341,47832111587335),(342,56629211340841),(346,68723839295520),(347,47834259382294),(348,963886875000078401),(351,130857387614374),(352,631425591143861283447427809404),(353,15638241320),(355,2576128482901691196567571035996166),(358,495453140528119849),(360,101709120962600),(362,1071983720276959437),(371,77077323003596880587767849),(372,37480611406062145702821916),(377,53332153114644),(380,69822545518633),(381,572025878663061551),(382,14647097636781151133702),(383,15638257704),(385,8560118008750942519336),(399,262470492332633250670230126598),(406,631419546145666184945985667229),(410,1139537157682937943),(411,2039892),(415,139103724937380),(418,8560271147081997156478),(420,15053020595190753755202),(421,55529364168745),(426,56628405936150),(427,1148555359906750654),(432,314468810091798112895806906397),(433,15101247574),(437,47834259169287),(442,50583239565331),(445,8265105201110352314453),(454,140200686117036),(462,1139538264443338916),(464,959370087072161844),(468,2064508),(479,17614380569794185001388756693380546564),(481,9335151500565344010402),(489,1139536612759453748),(496,4685941425714160476201),(520,47833453936662),(533,2535563671855448907461402672087084),(534,454899300049502253),(537,8275532635339926829490472726577196),(544,702645114417979425),(548,495453140527947798),(550,68723839246356),(560,1013427578130858105),(562,1116994422614433833),(564,292768064666509353),(566,249),(578,3837386693624248025165),(580,2576175536713696800435846708215861),(583,53332488675393),(602,414377898989232148),(620,9371959417022582866041),(624,16643981408),(639,2150098845719558045365482201071620),(641,5839003686),(650,563000535318700052),(659,1648386740299874350),(661,262463237744544753136515039236),(665,127557241798831),(668,8486515701484524347494),(671,562979093835259945),(688,1148538315932745878),(693,468430990793490473),(695,631423777755100336306609701014),(696,1139537163924217958),(702,16712114228),(705,16980549684),(707,16443547700),(708,544996034964144169),(710,572010485164728352),(722,1139528367697264668),(739,1148557009174118615),(742,262463237744544753136515080196),(743,1139548159443443764),(745,140203236565127),(751,3355779079),(759,1751958533056086060),(761,309517049491786097645614063637),(763,1842008532686258180),(769,68723839246372),(770,14362280022),(772,46733606690845),(773,1139528367697559616),(774,29140413980717),(775,1139514621251829812),(777,1022420481855488052),(779,1099008066954502340),(782,1819512527466643500),(783,1842030525603495980),(793,67625804152854),(797,9408978994413287260212),(802,3318097),(806,4612140932571314167849),(815,1148557008569606196),(823,9372080965826292457557),(829,139102919041076),(836,67),(844,121502545199169),(848,9371513496330056687701),(849,1139511871331786804),(865,12396648917279309037584),(871,17046683732),(877,563003285440143392),(893,5839003698),(919,544992182982221832),(920,4026966036),(960,139644487000149),(963,4612140935321771057205),(974,51682885672982),(977,69825297276990),(979,8523849825),(980,869299194304897169),(982,8254898198),(984,51682885394454),(985,4161183766),(991,140204712845519),(993,1918587497101152796676),(997,136349710483552),(999,983136),(1001,56630687735849),(1003,3689691127350883926025),(1005,10268442708),(1006,10268442710),(1008,105563384610880),(1009,57181517258799),(1021,702645111263600673),(1024,3557064724),(1027,262470492037476332793191841836),(1040,10268639318),(1043,1134990675491397717),(1048,307041168638452088749129244700),(1051,69825498669118),(1068,477438192128532521),(1072,4026966052),(1078,4161183782),(1085,11208220725),(1087,414377899123326996),(1091,69827377856604),(1099,563017029335531597),(1107,563000536661000252),(1111,69825297104947),(1114,3557081110),(1125,140203303493808),(1126,562996688168656916),(1132,8523849815),(1138,140204511650014),(1144,544992186539229222),(1145,9408947493955041632418),(1148,1148555360443547711),(1154,60480052568105),(1158,1148557008100319422),(1162,8523726945),(1177,68725651152941),(1178,68725651284027),(1181,9408974506756511072358),(1186,468429892825489444),(1189,3837377684775725842509),(1190,140203236507838),(1191,1071984270166999255),(1192,140203236540631),(1210,14905446628855839596585),(1211,1148544913472413846),(1216,56631627472937),(1218,1148544912331382946),(1223,563003284902903825),(1231,68726255427661),(1239,140204712960220),(1241,1148544911525945506),(1250,53332153073729),(1252,8781713125361339580448),(1263,140202833731774),(1271,53330676531248),(1272,6510092336),(1274,572025878663061569),(1275,140202632142911),(1286,140204712960188),(1293,436884902144081949),(1301,9335178535360133562461),(1303,1035953266741813289),(1311,1148545463832068262),(1316,119860593524888),(1319,6789122479188201341073),(1322,47834259144711),(1324,6510272597),(1326,563003285574426689),(1327,140203236565207),(1333,140204712976574),(1339,139101979811997),(1340,12818505781),(1348,1144030862041161815),(1354,1040471),(1356,26296571781038489540403204),(1362,252559716987521837668862312452),(1366,69825498456124),(1373,747666814557536356),(1375,563003286044024861),(1383,9076870068535266394151),(1384,140203236565158),(1387,56629010014249),(1393,69825297104934),(1395,468429893160902701),(1423,6510272577),(1425,53332622876701),(1432,572025877991931983),(1442,69827176546369),(1443,1148526767771943014),(1444,16912310364),(1446,105561505751093),(1456,14610321264214611951655),(1458,140203236565190),(1461,140204511649982),(1462,46732801286149)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753633 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x15742b685ad01ad 0x11ac09785e3145e 0x277c009800b0b22 0x13429c40858996) (w 0x4c00584d1010a 0x2164f8801c809b 0x574018827500f9 0xc6211811d0e5e)) (q (w 0x147c18c80ab0add 0x574166856b047a 0x41c4a8407d8b22 0x27c403e87690a52) (w 0x21fa043c0030026 0x2c405687c30a56 0x6420b811d0226 0x27c43b586af0132))) (q (q (w 0x11bc0e681f3001a 0x9f4136808708e2 0xb74134808504f2 0x1a24009800305c2) (w 0x243403e893a8033 0x29dc59186b2810b 0xa32043c7830e36 0x4c56b808714d6)) (q (w 0x11bc238800d0896 0x2c00e808501a2 0xdd429540858026 0x2d24344886d00aa) (w 0x1a52046c5b30846 0x26638d80918056 0x108c08e808d129a 0x4c2e8807d01c2)))) (q (q (q (w 0x1f60018019010a 0x2db456b808d01c1 0xe142598032813b 0x40ae82cd0ad6) (w 0x3940ce40338d12 0x11dc07b80330132 0x108c5a4811d08f2 0x4c001800b0ba2)) (q (w 0x341af844b0b66 0x1c5a019c46f08e2 0x1f404e80330116 0x174400c80850b66) (w 0x63a00cc0030026 0xb82019cad10ba6 0x4a203ec00304b2 0x9cc02486b307ee))) (q (q (w 0x1c6c3bf87bf00ee 0x2b5c344800b0f06 0x1ecc05589770026 0x171c28f82cc8093) (w 0x174410483a90e36 0x2c024814f0026 0xafc04340498b22 0x4c56b886d02ae)) (q (w 0x11bc2ee800d028a 0x2c024844b08e2 0x12543eb40498b22 0x154406c889707a2) (w 0x5fc13a88cd00fe 0x5742b58031046e 0x262018c4230e5e 0x1242c8803112ee))))) (q (q (q (q (w 0xc605580130006 0xe3447983a3002d 0x17740ce8477001a 0xc4225847108de) (w 0x2745a4811d0226 0x174402485b30846 0x642c880030016 0x18ea00bc07d0026)) (q (w 0x384045807f95ae 0x6403e80170e2e 0xc009800b0ba2 0x9c4f78756802f) (w 0x5e0008003002e 0xb7413d810301cd 0xc00982d905c2 0x1240424019802e))) (q (q (w 0x14fa024c001004e 0x6d42db407d8416 0x2dac04c40858b76 0x2642ee82be810f) (w 0x55c0ae80870062 0x15442cc87ad046e 0x124211807d010a 0x6401380170006)) (q (w 0xfa018c0130002 0x384045838d15ae 0x6401380310e2e 0x2c2e880170352) (w 0x5e00080030026 0x41b1401987e2 0x2fa00bc0170032 0x225c14a401994be)))) (q (q (q (w 0x27c4011403181b2 0x4b43c1407d802e 0x218440082690be6 0x1dfc517886d02ee) (w 0x1c6c048808589a2 0x4c00b84d10006 0x24109408780fa 0x1c64193855f0be6)) (q (w 0x28fc26088611002 0x55c0bb8ad11576 0xc00585d110da 0x5c26984d10996) (w 0x14a42c7807d0026 0x143c04f4003810e 0x1a4a004c52900f2 0x2403cc7190056))) (q (q (w 0x2600984d30996 0x21c00180918036 0xe00b802300fa 0x4c26883f10a71) (w 0x1d6203ec003002e 0x1f409780338066 0x134c001800f009a 0x4c00580170996)) (q (w 0xb6c36d86c28007 0x17bc322865d01e6 0x5e21189350c3a 0x50c00685dd0229) (w 0x1efc01f8583026a 0x40c361403f8752 0x1f61568012809b 0x2db403e877f00e9)))))) (q (q (q (q (q (w 0x183a03ec0130d12 0x164450681430a62 0x2c03e83a9010f 0x2db4344807480fb) (w 0x1dfa04ec01300eb 0x13d427b877702ea 0x4c001809d017f 0x164403e8097007e)) (q (w 0x293a01fc2d90016 0x2ac03d868f01be 0x5cc1aa87310d5a 0xb6400085950c12) (w 0x112c4fb407b84d2 0x183c356837b1436 0x26bc134807b0cbe 0x7bc33b800b141a))) (q (q (w 0x1ee00080030026 0x4e433183bf04c1 0x260448284830a4e 0x84c0ae807b0eb2) (w 0x39c01f875b0eba 0x174416c81e303d2 0x400986890006 0xc306801e807f)) (q (w 0x1584078800c803f 0x162422483190156 0x1c8c160851f0a5e 0x78400580770f06) (w 0x401380130006 0x1de01f80490562 0xd2c0fc81ad05d1 0x4c001820b003e)))) (q (q (q (w 0xac403b80bf01a2 0x4c001800b0092 0x7e000803f004e 0x743b882b100fd) (w 0x2c00f876901ce 0x3ac45a401d8026 0xdd4046852b003f 0x2d243448b6d00aa)) (q (w 0xfe21189330b66 0x5c322899f0099 0x7bc0f1893512ea 0x108c49985b31692) (w 0x1560098003009b 0x187c1d383a50865 0x1a2416280ef03e2 0x108c49985b31692))) (q (q (w 0x155c108803080ef 0x1dc11b40318aa2 0x24cc0ae87e30062 0x267c08640778846) (w 0x2643f1807700f7 0x108c5a4803f00aa 0x16cc00980030ba2 0x8442158030807f)) (q (w 0xb342b582370712 0x5743b586890052 0x1ec38b81e90fc6 0x1da43ab808b0fc6) (w 0x742d9803f0ed6 0x4c00185d10002 0x28340718086803b 0xa602187830eb6))))) (q (q (q (q (w 0x24cc0f781e3002d 0x23e404240178846 0x16b42c8809908de 0x1c6c46580f1001a) (w 0x5ec5178029002e 0x1344269877f0016 0x4c265800303c2 0x1dfc01480170036)) (q (w 0x134c0bd8a2f0046 0x4c005801d09a2 0xb6c4e4401b8006 0x112c00684690a26) (w 0x50c2e3829b0562 0x163c0f087bf14d6 0x2c1d4801d8a52 0xa6009801b0006))) (q (q (w 0x112c1bd86990b9d 0x84c2d388e500ea 0x400d80290eba 0xac40b340298026) (w 0x14a40148049004e 0x39a014c0010036 0x6c009802901f2 0x261426e809e8053)) (q (w 0x2c0268027033a 0x400d80030026 0x45c3ab40278052 0x1dea013c0270002) (w 0x760058a5f003a 0xa62568033016d 0x74158886d0011 0x6c02180290032)))) (q (q (q (w 0xc013817909a6 0x7c43640098026 0x108c5a480170122 0x134c00d80090b66) (w 0x4c001802702f2 0xfc4001c0270046 0x11d400787dc8013 0x24007868f0006)) (q (w 0x2612b80038006 0xc00bc7470572 0x6e09b80b28033 0xaec28182e70e89) (w 0x4c00c800302ba 0x1ec40358410803b 0x140c37d80b502ae 0xaec34683f30e8a))) (q (q (w 0x1d2c294858f0032 0x3200cc003003a 0x5c294804105aa 0x1d2c3a48b650646) (w 0x4c00c84d109a6 0x1f4c01540178006 0x4c00180170e26 0x1d2c00487450d1a)) (q (w 0x32c23940138006 0x25341ab856d0b5a 0x5c389802b14f2 0x1d1400985290b1e) (w 0xc34680030012 0x2402280128013 0xc00b87130016 0x2afc21480c08007))))))) (q (q (q (q (q (q (w 0xa004c10904fa 0x14226401387da 0x1634386030012 0x5e40088310e61) (w 0x6627d84f71689 0xb3c28f8acf15c5 0x13fa00ec45d122a 0xbe415e8469006a)) (q (w 0x8e410869a803f 0x32013c3f507be 0xa628681a10526 0xc638b84230e45) (w 0x209c34640338e26 0x1063378754807f 0x2612022c00b0c1d 0x2c4d940498016))) (q (q (w 0x156005832c809b 0xf4a035c00b0785 0x2c01d40758016 0x1de005810a8077) (w 0x19f2005c00b0175 0x1d4203dc0fb0296 0x1a6c22b83ff0f3a 0x1d8405a80270ec2)) (q (w 0x48410f4027804e 0x1f610580af00de 0x9e4453878701a9 0x1fe21185150112) (w 0x1382042ca5d0085 0x5541114027804e 0x10243464087843e 0x16402980668113)))) (q (q (q (w 0x22e028869280b3 0x1e0a013c46d004d 0x7043b1408d8ae2 0x1c9400987148123) (w 0x1d5c0098772812f 0x27646c869c8133 0xa2048c0910ead 0x2f2014c57f02de)) (q (w 0x7fc3ae409f8d12 0x2be001824a8157 0x11ea059c0030ea9 0x6a05bc45304c6) (w 0x134c08c864d06da 0x6a05dc279004e 0x134c09b864d128a 0x3a4346401b804e))) (q (q (w 0x2fc1f6868e817f 0x1a5c34483f10d22 0x9c34780130d3e 0x3ec21284b4817f) (w 0x2ab434f40c18d1a 0xfc434880270026 0xfb434640c38d1e 0x117433e8b230197)) (q (w 0x34601380130d3e 0xb403585330019 0x3653b8581088a 0x245417e813b16c1) (w 0xd439888610146 0x1a4c006868d15c6 0xb3c06882a1025a 0x30c343820308ba))))) (q (q (q (q (w 0x4c34f86970d12 0x1a4434e81f7004e 0xb634780bf07e2 0x1a3c1f880d10d21) (w 0x1a7c34b809e80d7 0xfc434880270026 0x148424283488187 0x73c55285f7099a)) (q (w 0x24543d18837015a 0x2b8c01a87b3036e 0x34349868d059e 0x30c3438203025a) (w 0xb4134806b08ba 0x2fc34e83f10d22 0x1a7c34b868903ee 0x36013868f0026))) (q (q (w 0x272016c0c10cf9 0x1201ac00d01a6 0x1a5c3448687085a 0x16b41a240058416) (w 0x80c53c804916d6 0x22c1fd8691000a 0xd434f8003079a 0x9c25680d30d3a)) (q (w 0x1182002c1f7001a 0x9c348803587f6 0x7aa024c00d07be 0x1ae02180010776) (w 0x122410583c10ab1 0x22c2cd81650906 0x1154035868d00b6 0x1434a86970d12)))) (q (q (q (w 0x1ae013800d0092 0xb8c15a84270255 0x123c4e280b704aa 0x1a2434382790206) (w 0x1a5402380490d2e 0xc1e6805b000a 0x34013806b0d3e 0x263c05b8806813b)) (q (w 0x19cc07b807104aa 0x29e402a87a905de 0x58433e809d0406 0x16c24180950106) (w 0xf340458051008e 0x124035869f0006 0x1a240fb80050d2a 0x16013800d0d2e))) (q (q (w 0x1a42006c04300b5 0x9c01a804787e2 0x1cc23c40358d22 0x19cc22e801d0202) (w 0x137400f8687014a 0x1a5404082690b26 0x119442c880110c2 0x1a340fc81b70cfa)) (q (w 0x4dc05f869d07da 0x1a5c34485950d26 0x4c34f8035000a 0xa200ec0270d1e) (w 0x6e4234869504d2 0x14028807b057a 0x7e01380130d3e 0x4b413482a10059)))))) (q (q (q (q (q (w 0x2fc34e801f0d0e 0xd4347801d00a2 0x29e402682ea803b 0x216434a88d90d3e) (w 0x2ec134868708ca 0x165426980010036 0x1400e800d0d2e 0x225c0de401b804e)) (q (w 0x11542cd84d11662 0x1a7c01e80010776 0x6c04580030d1a 0x9c002801d001a) (w 0x101400a4005806a 0x7600283f70037 0x1200fc4050009 0x2e400e402987ee))) (q (q (w 0x87c0c88220805b 0x1261ff8004806b 0xc3aa807f0e49 0xda026c0270416) (w 0x1c541dd803d0516 0x1342cd82070e26 0xde0138b4d0d12 0x84c055802d0c15)) (q (w 0x124256801d006e 0x1d92016c029004e 0xc01bc75514b2 0x76024801d004e) (w 0x72c101887b0325 0x18417f801d000a 0x141fb802d000a 0xb63ae809e803b)))) (q (q (q (w 0x1d5426c87810029 0x9c00e8049000e 0x52026ca95000a 0x14344836301d2) (w 0x1343b2875d0e8a 0x9c00e8049000e 0x134016876480ab 0x9c00e8049000e)) (q (w 0x1692016c0050036 0x1a2422e8361041e 0x1d140038765000a 0x84c305801d0eba) (w 0x13401680550122 0x1e01480270092 0x6634480190179 0x36c2d1826f018d))) (q (q (w 0x177c11c808f015a 0x1c344820b059e 0x2b41448034803b 0x1e9c05180170f66) (w 0x82c00e82cf0bbe 0x1a2405e800705f2 0x7ec5738860802f 0x153400580db0a56)) (q (w 0x1ecc2ec80a1015a 0x2db43058ad710da 0x2f416780a308ba 0x1c34485df002e) (w 0x2ac00280150416 0xc01482130496 0xda005c0270092 0x9c00180290f4e))))) (q (q (q (q (w 0x12400280150016 0x1732005c01f0052 0x54443687b30352 0x2db416780a3062a) (w 0x1a243a280c9067e 0x2c268808d0156 0xa40248213015e 0x66200bc027000e)) (q (w 0x54403e80870352 0x89c15e82c7062a 0x32419f82a500de 0x5c22a81050556) (w 0x2ac265868905f2 0x1c00584d1011a 0xa40248213015e 0x1400d820b004e))) (q (q (w 0x3a43b240178052 0xc344875d0e8a 0x6e01480270092 0x6c54487a7002d) (w 0x5c01380490006 0x136446c83628037 0x1400b801b002a 0x9c02480030052)) (q (w 0xbec2118064802f 0x84c0d7836b002a 0x1df41dd800f16da 0x1d243bb81fb0eb2) (w 0x2c2698005002e 0x9c0248003000e 0x28ac09140058052 0xb7a003c0050b0e)))) (q (q (q (w 0x1c13482a70ff6 0x14286839d0ada 0x2e0678886800f 0x1c1d4803f0096) (w 0x1a34001869f057a 0x52402882470d36 0x1a2003c0050586 0x12a00ac06700ae)) (q (w 0x1d9200bc6bb04fa 0x1d843ae8003017a 0x6e344805107ee 0x1a5c00180bd0d3d) (w 0x1a24028801b0d36 0xcc00581d68037 0x166c23a80510e26 0xac34f400b800a))) (q (q (w 0x3a200ec005012e 0xea41fb868d0d2e 0x760288003003a 0x741fb80750d0d) (w 0x1c5200ec689000a 0x7e002868f0056 0x1c8200ec01b003a 0x74013c69b0056)) (q (w 0x11200dc0050036 0x54309804f0606 0x85c161833f073a 0x5600281490b0e) (w 0x86c4fa80170ea9 0x1c01d80150752 0x14400181490586 0xcd2003c0050036)))))))) (q (q (q (q (q (q (w 0xaf41f08015820a 0x5c2688014802f 0x27d410982bd09ca 0x3d200ac05107be) (w 0x29543d682b7018a 0x36454c863304f6 0x141401085b70b7e 0xc1c3c2861705e6)) (q (w 0x400483d109a2 0x1e2c35083a90776 0x1c00a80af0eaa 0xc1ef86890b0e) (w 0x1e002801b00a2 0x1c34f89f50019 0x1e00d80510006 0x6c02880850ea1))) (q (q (w 0x5240054007800e 0xf7c00884cb0c16 0x1c4c02180030e4a 0x2e00280510056) (w 0xf4444381250e35 0x442c3800b09a2 0x10c1dd80030e4a 0x182c23a87130062)) (q (w 0x1402883df0056 0xa64220858c8017 0x17c0ca8053004a 0x161c0a482d10406) (w 0x14434684230d0e 0x49434a4011800a 0x4426883d1110e 0x3421183bb0b0e)))) (q (q (q (w 0xc34f80010996 0x2c00280510d1a 0x1c01380070036 0x1f6c003c46d000a) (w 0x8a2005c0510d1a 0x14053400d800a 0x56002857c8023 0xa9a00bc0050b05)) (q (w 0x1433d401b800a 0x8600287c2803b 0x1a8a012c0050125 0x141d04027800a) (w 0xb600282988053 0xaa018c0050491 0x14120402b800a 0xd600280388067))) (q (q (w 0x51a01bc0050551 0x140e44039800a 0xfe00280768077 0x1e2022c00503a1) (w 0xfdc0d14005800a 0x11c024c405000e 0x3c3e74047800e 0x12434880470d1e)) (q (w 0x18a003c00b000e 0x153c3d685c90042 0x2e00d80cd0b32 0x1dba00dc0b30ea1) (w 0xc3b240218132 0x3c3b940478ec2 0x1b4010400f8006 0xc34f40218d22))))) (q (q (q (q (w 0x6408b40498d36 0x1d7414e4019833a 0x6600c87150e56 0x32025c0330135) (w 0xac065400d8072 0x19c008800c8073 0x4601c8018801b 0x23c2006c0290019)) (q (w 0xda014c521063e 0x5ac17f894f004a 0x8fc05880290d2a 0x15344a5804b02ae) (w 0x176445787a30a3e 0x1a240198915106e 0x117434b82d9000a 0xac33e802d059e))) (q (q (w 0x745244025800e 0x5b41018a77005e 0xcc0138059004a 0x76003802b0cfa) (w 0x1a2400e811f0751 0x64008845d1646 0x960158690803b 0xea200ec019003a)) (q (w 0x4e4005402784ee 0x4fc2ec80b10a9a 0x14269845d059e 0x9c003801705b2) (w 0x14117867c800b 0x7400c80250056 0x6416c801f0022 0x11b400c802b0d36)))) (q (q (q (w 0xa041f88005952a 0x1654a800508ea 0x2e390802b0d35 0x1434780130d3d) (w 0x2c7c1fd80208023 0x441fb8764802f 0xffc00d4019800a 0xd200ec0050d3e)) (q (w 0x2401e83d10616 0x10c1dd800f0d42 0x1c002877d079a 0x263448019003a) (w 0x2400980a90005 0x1400b8002801f 0x8c004c009001e 0x2434d87cb163e))) (q (q (w 0x92c020848e8013 0x1dcc1fc86050802 0x1a7c0048595080e 0xc400a805d000a) (w 0x1436740098012 0x1c94015869e801f 0x1f82009c0050012 0x5600486870012)) (q (w 0xec02980450719 0xcc0fb803f001a 0x6c00980150406 0xc005400d800a) (w 0x4c004800d079a 0x22400d400988da 0x4e1ff800d800a 0x4c3438b1f0d1d)))))) (q (q (q (w 0x14010800d07da 0x55c18c8b468027 0x115c07f83e901ba 0x2c0048011016a) (w 0x3c00982d90056 0xfec19b80050042 0x361e6800b801a 0x11c00283f70d3d)) (q (w 0x1e443be84d30002 0x24002800d0016 0xc0114001800e 0x1c84042800d0002) (w 0x2c00080030ede 0xc11a4007801a 0x11b40008007001a 0x11b402440018056))) (w 0x28001001a 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h27 h28 h44 h58 h59 h64 h91 h100 h108 h120 h128 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753633 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1225,(R u108 Z2265 108),Z3415⟩,⟨Z469,Z1518,Z2488,(R Z3921 u12 12)⟩,⟨(R u15 Z786 15),(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2745 85) 101),Z4041⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z1959 37),(R u121 Z2978 121),Z4151⟩⟩,⟨⟨(R u1 Z44 1),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2340,Z3545⟩,⟨Z502,Z1542,Z2588,Z3942⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1788 u36 36),Z2823,Z4076⟩,⟨(R u85 Z1064 85),Z2009,(R u57 Z3117 57),(R u85 Z1064 85)⟩⟩,⟨⟨(R u65 Z126 65),Z1431,Z2371,Z3666⟩,⟨(R u108 Z607 108),Z1562,Z2642,Z3988⟩,⟨Z908,(R u100 Z1867 100),(R (R u120 Z2906 120) u128 128),Z4101⟩,⟨(R u85 Z1111 85),(R u57 Z2076 57),Z3201,(R u85 Z1111 85)⟩⟩,⟨⟨(R u100 Z187 100),(R u21 Z1462 21),(R u15 Z2395 15),Z3817⟩,⟨Z718,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2682,Z4020⟩,⟨(R u27 Z954 27),(R u37 Z1906 37),(R u121 Z2933 121),Z4130⟩,⟨Z1182,Z2188,(R Z3259 u128 128),Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1235,(R u108 (R u100 Z2269 100) 108),Z3489⟩,⟨Z479,Z1524,Z2537,(R Z3926 u12 12)⟩,⟨Z793,Z1729,Z2771,Z4047⟩,⟨Z1017,(R u37 Z1970 37),(R u121 Z2982 121),Z4158⟩⟩,⟨⟨(R u65 Z67 65),Z1335,Z2345,Z3632⟩,⟨Z507,Z1546,Z2592,Z3948⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z1801 100),(R u120 Z2837 120),Z4082⟩,⟨Z1076,(R (R Z2034 u36 36) u56 56),(R u121 Z3137 121),Z1076⟩⟩,⟨⟨Z147,Z1435,Z2377,Z3694⟩,⟨Z650,(R u15 Z1569 15),Z2646,Z3997⟩,⟨Z924,(R u37 (R Z1888 u5 5) 37),(R (R u120 Z2910 120) u128 128),Z4116⟩,⟨(R u21 Z1131 21),(R u121 Z2102 121),(R Z3207 u128 128),(R u21 Z1131 21)⟩⟩,⟨⟨Z370,Z1500,Z2411,Z3825⟩,⟨(R u15 Z727 15),Z1653,Z2688,Z4025⟩,⟨Z969,(R u37 Z1911 37),(R u121 Z2937 121),Z4134⟩,⟨Z1193,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3263,Z1193⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u57 (R u27 Z1248 27) 57),(R Z2299 u173 173),Z3500⟩,⟨Z488,Z1532,Z2553,(R Z3931 u12 12)⟩,⟨Z816,(R u100 Z1750 100),(R u120 Z2792 120),Z4066⟩,⟨Z1039,(R u37 Z1974 37),(R u121 Z3037 121),Z4166⟩⟩,⟨⟨(R u1 Z90 1),Z1339,Z2353,Z3641⟩,⟨(R u27 (R u15 Z529 15) 27),Z1553,Z2604,Z3953⟩,⟨Z894,(R u108 (R u100 Z1849 100) 108),(R u120 Z2841 120),Z4086⟩,⟨(R u21 Z1081 21),(R u120 Z2051 120),(R u121 Z3150 121),(R u21 Z1081 21)⟩⟩,⟨⟨(R u100 Z176 100),Z1439,(R u15 Z2386 15),Z3765⟩,⟨Z683,(R u15 Z1573 15),Z2656,Z4004⟩,⟨Z930,(R u101 Z1892 101),(R u57 Z2925 57),Z4121⟩,⟨(R u21 Z1144 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3211,(R u21 Z1144 21)⟩⟩,⟨⟨(R u1 Z408 1),Z1507,Z2425,Z3872⟩,⟨(R u15 Z740 15),(R Z1657 u128 128),(R u120 (R u100 Z2692 100) 120),Z4031⟩,⟨(R Z988 u91 91),(R u101 Z1934 101),(R u121 Z2941 121),Z4139⟩,⟨(R Z1206 u56 56),(R u108 (R u100 Z2254 100) 108),Z3321,(R Z1206 u56 56)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z1280 121),Z2330,Z3521⟩,⟨Z497,Z1538,(R (R Z2563 u58 58) u178 178),(R Z3935 u12 12)⟩,⟨Z820,Z1765,Z2796,Z4071⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1987 101),Z3105,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2362,Z3651⟩,⟨(R (R Z561 u79 79) u91 91),(R u27 Z1558 27),(R (R Z2616 u59 59) u179 179),Z3959⟩,⟨Z899,(R u108 (R u100 Z1858 100) 108),Z2858,Z4093⟩,⟨(R u85 Z1106 85),Z2064,(R (R (R Z3180 u58 58) u64 64) u190 190),(R u85 Z1106 85)⟩⟩,⟨⟨(R u100 Z183 100),Z1447,Z2390,Z3794⟩,⟨(R Z695 u142 142),Z1606,(R u100 Z2676 100),Z4014⟩,⟨(R u27 Z941 27),(R u101 Z1898 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4125⟩,⟨(R u85 Z1166 85),(R u108 Z2156 108),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u85 Z1166 85)⟩⟩,⟨⟨Z455,Z1513,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3909⟩,⟨(R u15 Z779 15),(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2719 21) 37),Z4036⟩,⟨Z996,(R u101 Z1940 101),(R u121 Z2973 121),Z4145⟩,⟨(R u120 Z1217 120),(R u108 Z2259 108),Z3328,(R u120 Z1217 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u120 Z1226 120),(R u108 (R u100 Z2266 100) 108),Z3417⟩,⟨Z476,Z1519,(R u57 Z2490 57),(R Z3922 u12 12)⟩,⟨(R u15 Z787 15),(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2746 85) 101),Z4042⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1960 37),(R u121 Z2979 121),Z4152⟩⟩,⟨⟨(R u1 Z45 1),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2341,Z3598⟩,⟨Z503,Z1543,Z2589,Z3943⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1797 100),Z2824,Z4077⟩,⟨(R u85 Z1066 85),Z2011,(R u57 Z3118 57),(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1432,Z2372,Z3668⟩,⟨Z612,(R u15 Z1563 15),Z2643,Z3991⟩,⟨Z920,(R u37 Z1873 37),(R (R u120 Z2907 120) u128 128),Z4102⟩,⟨(R u85 Z1112 85),(R u57 Z2080 57),Z3204,(R u85 Z1112 85)⟩⟩,⟨⟨Z284,(R Z1470 u157 157),Z2399,Z3820⟩,⟨Z720,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u100 Z2683 100),Z4021⟩,⟨(R u27 Z956 27),(R u37 Z1907 37),(R u121 Z2934 121),Z4131⟩,⟨Z1187,(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3260 u128 128),Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u57 (R u27 Z1239 27) 57),(R u37 Z2278 37),Z3491⟩,⟨(R Z480 u12 12),Z1527,Z2541,(R Z3927 u12 12)⟩,⟨Z797,Z1732,(R Z2776 u56 56),Z4048⟩,⟨Z1020,(R u37 Z1971 37),(R u121 Z3026 121),Z4160⟩⟩,⟨⟨(R u65 Z69 65),Z1336,Z2346,Z3635⟩,⟨Z512,Z1547,Z2593,Z3950⟩,⟨(R u85 (R u65 Z873 65) 85),Z1808,(R u120 Z2838 120),Z4083⟩,⟨(R u21 Z1077 21),(R u120 (R u100 Z2043 100) 120),(R u121 Z3138 121),(R u21 Z1077 21)⟩⟩,⟨⟨Z153,Z1436,Z2382,Z3742⟩,⟨Z654,(R u27 (R u15 Z1570 15) 27),Z2647,Z3998⟩,⟨Z925,(R u101 Z1889 101),(R (R u120 Z2911 120) u128 128),Z4117⟩,⟨(R u21 Z1133 21),(R u121 Z2109 121),(R Z3208 u128 128),(R u21 Z1133 21)⟩⟩,⟨⟨(R Z377 u136 136),Z1501,Z2414,Z3854⟩,⟨(R u15 Z730 15),(R Z1654 u128 128),(R u100 Z2689 100),Z4026⟩,⟨Z972,(R u37 Z1912 37),(R u121 Z2938 121),Z4135⟩,⟨Z1194,Z2222,Z3317,Z1194⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u57 (R u27 Z1251 27) 57),(R u101 Z2304 101),Z3505⟩,⟨Z491,Z1533,Z2557,(R Z3932 u12 12)⟩,⟨Z817,(R u100 Z1752 100),(R u120 Z2793 120),Z4068⟩,⟨Z1040,(R Z1983 u167 167),(R u121 Z3039 121),Z4167⟩⟩,⟨⟨(R u1 Z92 1),Z1340,Z2358,Z3644⟩,⟨(R u15 Z530 15),(R u27 Z1554 27),Z2606,Z3954⟩,⟨Z896,(R u108 (R u100 Z1853 100) 108),(R u120 Z2842 120),Z4088⟩,⟨(R u21 Z1083 21),(R u120 (R u100 Z2054 100) 120),Z3158,(R u21 Z1083 21)⟩⟩,⟨⟨(R u100 Z177 100),Z1440,Z2387,Z3767⟩,⟨Z684,Z1583,Z2662,Z4007⟩,⟨Z932,(R u101 Z1894 101),(R u57 Z2926 57),Z4122⟩,⟨(R u85 Z1156 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3227,(R u85 Z1156 85)⟩⟩,⟨⟨(R u1 Z414 1),Z1510,(R Z2430 u79 79),(R Z3895 u12 12)⟩,⟨(R u15 Z743 15),(R Z1658 u128 128),(R u100 Z2693 100),Z4032⟩,⟨Z989,(R u101 Z1936 101),(R u121 Z2942 121),Z4140⟩,⟨Z1213,(R u108 Z2256 108),Z3322,Z1213⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1288,Z2332,Z3522⟩,⟨Z498,Z1539,(R (R Z2565 u58 58) u178 178),(R Z3937 u12 12)⟩,⟨Z822,Z1782,Z2797,Z4072⟩,⟨(R u85 Z1060 85),(R u101 Z1995 101),(R u57 Z3106 57),(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2365,Z3661⟩,⟨(R (R Z563 u79 79) u91 91),(R u27 (R u15 Z1559 15) 27),(R (R Z2618 u59 59) u179 179),Z3960⟩,⟨Z901,(R u108 (R u100 Z1859 100) 108),(R u120 Z2888 120),Z4098⟩,⟨(R u85 Z1107 85),(R u57 Z2067 57),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u85 Z1107 85)⟩⟩,⟨⟨Z184,(R u21 Z1449 21),(R u15 Z2391 15),Z3800⟩,⟨Z701,Z1620,Z2677,Z4016⟩,⟨(R u27 Z944 27),(R u101 Z1901 101),(R u121 Z2930 121),Z4126⟩,⟨(R u85 Z1167 85),Z2161,(R (R (R Z3236 u59 59) u64 64) u191 191),(R u85 Z1167 85)⟩⟩,⟨⟨Z459,Z1515,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3916⟩,⟨(R u15 Z780 15),(R u37 (R u1 Z1677 1) 37),(R u37 (R u21 Z2720 21) 37),Z4037⟩,⟨Z1002,(R u101 Z1941 101),(R u121 Z2974 121),Z4146⟩,⟨Z1219,(R u108 (R u100 Z2260 100) 108),Z3351,Z1219⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u120 Z1227 120),(R u108 (R u100 Z2267 100) 108),Z3420⟩,⟨Z477,Z1520,Z2511,(R Z3923 u12 12)⟩,⟨Z791,(R u101 (R u65 Z1704 65) 101),Z2753,Z4043⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1961 37),(R u121 Z2980 121),Z4153⟩⟩,⟨⟨(R u65 Z63 65),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2342,Z3602⟩,⟨Z504,Z1544,Z2590,Z3944⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1798 100),(R Z2829 u56 56),Z4078⟩,⟨(R u85 Z1069 85),Z2020,Z3129,(R u85 Z1069 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1433,Z2374,Z3670⟩,⟨(R u15 Z619 15),(R u27 (R u15 Z1565 15) 27),Z2644,Z3992⟩,⟨Z922,(R u37 Z1875 37),(R u120 Z2908 120),Z4114⟩,⟨Z1129,(R u121 Z2096 121),(R Z3205 u128 128),Z1129⟩⟩,⟨⟨Z288,(R u85 Z1475 85),(R u15 Z2400 15),Z3823⟩,⟨Z721,Z1635,(R u120 (R u100 Z2685 100) 120),Z4023⟩,⟨Z959,(R u37 Z1908 37),(R u121 Z2935 121),Z4132⟩,⟨Z1188,(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z3261 u128 128),Z1188⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u57 Z1242 57),(R u37 Z2287 37),Z3493⟩,⟨(R Z481 u12 12),Z1529,Z2547,(R Z3929 u12 12)⟩,⟨Z814,(R Z1734 u36 36),(R u120 Z2790 120),Z4049⟩,⟨Z1037,(R u37 Z1972 37),(R u121 Z3027 121),Z4161⟩⟩,⟨⟨(R u65 Z70 65),Z1337,Z2347,Z3637⟩,⟨(R u27 (R u15 Z524 15) 27),Z1548,Z2594,Z3951⟩,⟨(R u85 (R u65 Z875 65) 85),Z1817,(R u120 Z2839 120),Z4084⟩,⟨(R u21 Z1078 21),(R u120 Z2045 120),(R u121 Z3143 121),(R u21 Z1078 21)⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),Z1437,Z2383,Z3746⟩,⟨Z671,(R u27 Z1571 27),Z2649,Z4000⟩,⟨Z927,(R u101 Z1890 101),(R u57 Z2923 57),Z4118⟩,⟨(R u21 Z1140 21),Z2117,Z3209,(R u21 Z1140 21)⟩⟩,⟨⟨Z404,Z1504,Z2416,Z3866⟩,⟨(R u15 Z731 15),(R Z1655 u128 128),(R u120 (R u100 Z2690 100) 120),Z4027⟩,⟨Z981,(R u37 Z1913 37),(R u121 Z2939 121),Z4136⟩,⟨Z1196,(R u108 (R u100 Z2251 100) 108),Z3318,Z1196⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u121 Z1268 121),Z2325,Z3517⟩,⟨Z492,Z1536,Z2560,(R Z3933 u12 12)⟩,⟨Z818,(R u100 Z1754 100),(R u120 Z2794 120),Z4069⟩,⟨Z1041,(R u101 Z1985 101),Z3052,Z1041⟩⟩,⟨⟨(R u1 Z102 1),(R u27 Z1355 27),Z2359,Z3645⟩,⟨(R u27 (R u15 Z531 15) 27),(R u15 Z1556 15),Z2610,Z3955⟩,⟨Z897,(R u108 (R u100 Z1855 100) 108),Z2849,Z4090⟩,⟨(R u21 Z1085 21),(R u120 (R u100 Z2056 100) 120),Z3168,(R u21 Z1085 21)⟩⟩,⟨⟨(R u100 Z180 100),(R Z1442 u91 91),Z2388,Z3773⟩,⟨Z688,Z1588,(R (R Z2670 u36 36) u56 56),Z4008⟩,⟨Z934,(R u101 Z1895 101),(R u57 Z2927 57),Z4123⟩,⟨(R u85 Z1157 85),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u85 Z1157 85)⟩⟩,⟨⟨(R u1 Z420 1),Z1511,Z2435,Z3896⟩,⟨(R u15 Z744 15),Z1659,(R u37 (R u21 Z2710 21) 37),Z4033⟩,⟨Z990,(R u101 Z1937 101),(R u121 Z2943 121),Z4141⟩,⟨(R u120 Z1215 120),(R u108 (R u100 Z2257 100) 108),Z3325,(R u120 Z1215 120)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1305,Z2335,Z3524⟩,⟨Z499,Z1540,(R (R Z2567 u58 58) u178 178),(R Z3938 u12 12)⟩,⟨(R Z825 u79 79),Z1785,Z2804,Z4073⟩,⟨(R u85 Z1061 85),(R u101 Z1996 101),(R u57 Z3111 57),(R u85 Z1061 85)⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2369,Z3663⟩,⟨Z602,(R u27 Z1560 27),(R (R Z2619 u59 59) u179 179),Z3982⟩,⟨Z903,(R u108 (R u100 Z1861 100) 108),(R u120 Z2889 120),Z4099⟩,⟨(R u85 Z1108 85),(R u57 Z2070 57),(R (R Z3183 u58 58) u190 190),(R u85 Z1108 85)⟩⟩,⟨⟨(R u100 Z185 100),(R u21 Z1452 21),(R u15 Z2392 15),Z3810⟩,⟨Z710,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u120 (R u100 Z2679 100) 120),Z4017⟩,⟨(R u27 Z945 27),(R u101 (R Z1904 u69 69) 101),(R u121 Z2931 121),Z4127⟩,⟨(R u85 Z1168 85),Z2168,Z3257,(R u85 Z1168 85)⟩⟩,⟨⟨Z465,Z1516,(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z3918 u12 12)⟩,⟨(R u15 Z781 15),(R u37 (R u1 Z1678 1) 37),(R u101 (R u85 Z2736 85) 101),Z4039⟩,⟨(R (R Z1010 u28 28) u148 148),Z1957,(R u121 Z2976 121),Z4147⟩,⟨(R u120 Z1221 120),(R u108 (R u100 Z2263 100) 108),Z3359,(R u120 Z1221 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u120 Z1228 120),(R u108 Z2268 108),Z3488⟩,⟨Z478,Z1521,(R u121 Z2516 121),(R Z3925 u12 12)⟩,⟨Z792,Z1712,Z2770,Z4044⟩,⟨Z1016,(R u37 Z1969 37),(R u121 Z2981 121),Z4157⟩⟩,⟨⟨(R u65 Z64 65),Z1325,Z2343,Z3613⟩,⟨Z505,Z1545,Z2591,Z3946⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1799 100),(R Z2830 u56 56),Z4081⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2026,(R u121 Z3132 121),(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z141,Z1434,Z2375,Z3689⟩,⟨(R u15 Z621 15),(R u27 Z1566 27),Z2645,Z3996⟩,⟨Z923,(R u37 Z1880 37),(R (R u120 Z2909 120) u128 128),Z4115⟩,⟨(R u21 Z1130 21),(R u121 Z2100 121),(R Z3206 u128 128),(R u21 Z1130 21)⟩⟩,⟨⟨(R Z296 u69 69),(R u85 Z1487 85),(R u15 Z2401 15),Z3824⟩,⟨Z723,Z1637,(R u120 Z2686 120),Z4024⟩,⟨Z968,(R u37 Z1910 37),(R u121 Z2936 121),Z4133⟩,⟨Z1190,(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3262 u128 128),Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u57 Z1245 57),(R u37 Z2290 37),Z3495⟩,⟨Z486,Z1530,Z2551,(R Z3930 u12 12)⟩,⟨Z815,(R Z1735 u36 36),(R u120 Z2791 120),Z4065⟩,⟨Z1038,(R u37 Z1973 37),(R u121 Z3036 121),Z4165⟩⟩,⟨⟨(R u65 Z71 65),Z1338,Z2348,Z3639⟩,⟨(R u27 Z528 27),Z1551,Z2600,Z3952⟩,⟨Z883,(R u100 Z1845 100),(R u120 Z2840 120),Z4085⟩,⟨(R u21 Z1080 21),(R u120 (R u100 Z2049 100) 120),(R u121 Z3144 121),(R u21 Z1080 21)⟩⟩,⟨⟨Z175,Z1438,Z2385,Z3756⟩,⟨Z681,(R u27 (R u15 Z1572 15) 27),Z2651,Z4002⟩,⟨Z929,(R u101 Z1891 101),(R u57 Z2924 57),Z4119⟩,⟨(R u21 Z1142 21),Z2135,(R Z3210 u128 128),(R u21 Z1142 21)⟩⟩,⟨⟨Z405,Z1506,Z2420,Z3868⟩,⟨(R u15 Z734 15),(R Z1656 u128 128),(R u120 Z2691 120),Z4028⟩,⟨(R Z983 u91 91),(R u101 Z1933 101),(R u121 Z2940 121),Z4138⟩,⟨Z1199,(R u108 Z2253 108),Z3319,Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 Z1271 121),Z2329,Z3519⟩,⟨Z495,Z1537,(R (R Z2562 u58 58) u178 178),(R Z3934 u12 12)⟩,⟨Z819,Z1763,(R u120 Z2795 120),Z4070⟩,⟨(R u21 Z1052 21),(R u101 Z1986 101),(R Z3100 u128 128),(R u21 Z1052 21)⟩⟩,⟨⟨(R u1 Z103 1),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2361,Z3649⟩,⟨(R u27 Z532 27),Z1557,(R (R Z2615 u59 59) u179 179),Z3958⟩,⟨Z898,(R u100 Z1857 100),Z2850,Z4091⟩,⟨(R u85 Z1103 85),(R u120 Z2057 120),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u85 Z1103 85)⟩⟩,⟨⟨Z181,(R Z1444 u91 91),(R u15 Z2389 15),Z3774⟩,⟨Z690,(R (R Z1600 u79 79) u91 91),(R u120 Z2674 120),Z4012⟩,⟨Z936,(R u101 Z1896 101),(R u57 Z2928 57),Z4124⟩,⟨(R u85 Z1159 85),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u85 Z1159 85)⟩⟩,⟨⟨(R Z429 u137 137),Z1512,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3908⟩,⟨Z777,(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2716 21) 37),Z4035⟩,⟨Z993,(R u101 Z1939 101),(R u121 Z2945 121),Z4142⟩,⟨Z1216,(R u108 (R u100 Z2258 100) 108),Z3327,Z1216⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2336,Z3525⟩,⟨Z501,Z1541,Z2580,(R Z3939 u12 12)⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1787 u36 36),Z2806,Z4074⟩,⟨(R u85 Z1062 85),(R u101 Z1998 101),(R u57 Z3112 57),(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z125 65),(R (R (R u27 Z1367 27) u59 59) u155 155),Z2370,Z3665⟩,⟨(R u108 Z604 108),(R u15 Z1561 15),Z2641,Z3984⟩,⟨Z906,(R u108 (R u100 Z1862 100) 108),(R u120 Z2895 120),Z4100⟩,⟨(R u85 Z1109 85),(R u57 Z2074 57),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u85 Z1109 85)⟩⟩,⟨⟨(R u100 Z186 100),(R u21 Z1461 21),Z2394,Z3816⟩,⟨Z713,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u120 Z2680 120),Z4019⟩,⟨Z946,Z1905,(R u121 Z2932 121),Z4128⟩,⟨(R u85 Z1170 85),Z2170,(R Z3258 u128 128),(R u85 Z1170 85)⟩⟩,⟨⟨Z466,Z1517,(R Z2485 u128 128),(R Z3920 u12 12)⟩,⟨(R u15 Z785 15),(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2742 85) 101),Z4040⟩,⟨(R (R Z1011 u28 28) u148 148),Z1958,(R u121 Z2977 121),Z4148⟩,⟨(R u120 Z1223 120),(R u108 (R u100 Z2264 100) 108),Z3412,(R u120 Z1223 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
