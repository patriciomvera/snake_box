import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2735175 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326251) (lf 57349) (lf 57349)) (node (lf 85837127663781805736280076) (lf 117661166649416) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 16845873339) (lf 52232909938719)) (node (node (lf 40133852274697) (lf 3490145) (lf 40133852274697) (lf 40133852274697)) (lf 303139) (lf 17248526521) (lf 127008761233574)) (node (node (lf 10134659219) (lf 100065759117336) (lf 10134659219) (lf 10134659219)) (lf 385059) (lf 936859236700815496) (lf 1666398938913718322)) (node (node (lf 118209782145171) (lf 1925283) (lf 118209782145171) (lf 118209782145171)) (lf 3691405331) (lf 123709085524113) (lf 17249050849))) (node (node (node (lf 1089541) (lf 3277117) (lf 1089541) (lf 1089541)) (node (lf 52228882915351) (lf 139652339056726) (lf 52228882915351) (lf 52228882915351)) (lf 16980091067) (lf 140202699612375)) (node (node (lf 92919001391241) (lf 3506547) (lf 92919001391241) (lf 92919001391241)) (lf 99517413531813) (lf 680003) (lf 8121000009)) (node (node (lf 29138736029701) (lf 100066027552796) (lf 29138736029701) (lf 29138736029701)) (lf 3020201997) (lf 7315628109) (lf 8523849851)) (node (node (lf 10330320810210796666888) (lf 11275165736) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 846777897163571364) (lf 1720468) (lf 3547567))) (node (node (node (lf 13221601413) (lf 3424585) (lf 13221601413) (lf 13221601413)) (node (lf 8191210140627843072142) (lf 138553901154406) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 69823216705567) (lf 53332689952801)) (node (node (lf 1171471) (lf 3506557) (lf 1171471) (lf 1171471)) (lf 56628540153895) (lf 15369543813) (lf 1941613)) (node (node (lf 10537312389) (lf 10603749406) (lf 10537312389) (lf 10537312389)) (lf 7449485359) (lf 7449862223) (lf 1711436586065690684)) (node (node (lf 828750302635262088) (lf 138550545711156) (lf 828750302635262088) (lf 828750302635262088)) (lf 855785096552431766) (lf 6376104027) (lf 3408153))) (node (node (node (lf 13355786375) (lf 3424599) (lf 13355786375) (lf 13355786375)) (lf 10805829785) (lf 105015911309471) (lf 1876069)) (node (node (lf 927837191354310790) (lf 9664225296) (lf 927837191354310790) (lf 927837191354310790)) (lf 22542605918217) (lf 127007083520135) (lf 8523735087)) (node (node (lf 47830836371463) (lf 12215148598) (lf 47830836371463) (lf 47830836371463)) (lf 1450033) (lf 5436465225) (lf 141304358985967)) (node (node (lf 837756402579759250) (lf 14362001475) (lf 837756402579759250) (lf 837756402579759250)) (lf 136901614280873) (lf 53332555702301) (lf 3277089)))) (node (node (node (node (lf 286739) (lf 3424565) (lf 286739) (lf 286739)) (node (lf 103914386186381) (lf 13422649416) (lf 103914386186381) (lf 103914386186381)) (lf 9224227824150620029082) (lf 69825364418591)) (node (node (lf 84122371432583) (lf 3228003) (lf 84122371432583) (lf 84122371432583)) (lf 1351843) (lf 17248493745) (lf 8121016421)) (node (node (lf 10403111059) (lf 123155503644696) (lf 10403111059) (lf 10403111059)) (lf 1433773) (lf 647245) (lf 1859795)) (node (node (lf 118209782145159) (lf 16912769148) (lf 118209782145159) (lf 118209782145159)) (lf 12550856883) (lf 1728595) (lf 3187075))) (node (node (node (lf 4630585349) (lf 3244351) (lf 4630585349) (lf 4630585349)) (node (lf 86441664369572614550798358) (lf 15772418144) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 12685058221) (lf 122609976598687)) (node (node (lf 6198790635083801870468) (lf 3408249) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 125906229469349) (lf 1728707) (lf 991273)) (node (node (lf 86321931657363) (lf 123155772080156) (lf 86321931657363) (lf 86321931657363)) (lf 12685025453) (lf 15906513101) (lf 8523833403)) (node (node (lf 1261025489527668744) (lf 139649252048936) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 846777897163456660) (lf 1761367) (lf 3326221))) (node (node (node (lf 7231862348606289805445) (lf 3244363) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 53328528793629) (lf 16912449643) (lf 53328528793629) (lf 53328528793629)) (lf 69823216607263) (lf 12986944728738600452128)) (node (node (lf 87420906365063) (lf 3408255) (lf 87420906365063) (lf 87420906365063)) (lf 100617059377319) (lf 56630687899719) (lf 68726792429645)) (node (node (lf 1237015) (lf 123155906297886) (lf 1237015) (lf 1237015)) (lf 4228243471) (lf 14966989007) (lf 141304224653501)) (node (node (lf 10404224882845128286226) (lf 109963377180726) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 101717107974297) (lf 6376087579) (lf 3522841))) (node (node (node (lf 11208417415) (lf 3391835) (lf 11208417415) (lf 11208417415)) (lf 15100813471) (lf 140200551833775) (lf 129757741859012)) (node (node (lf 82209907429036952849072136) (lf 123154966773776) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 92919941079177) (lf 127008023044231) (lf 140203773255855)) (node (node (lf 84023517546408279781031942) (lf 13422362659) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 11879702697) (lf 6510223437) (lf 1153061709118554302)) (node (node (lf 1286173) (lf 15301640259) (lf 1286173) (lf 1286173)) (lf 16711622809) (lf 12839492372788972978204) (lf 3309861)))) (node (node (node (node (lf 1335429) (lf 3408183) (lf 1335429) (lf 1335429)) (node (lf 846764701413228684) (lf 139651399532616) (lf 846764701413228684) (lf 846764701413228684)) (lf 33538661785629) (lf 140202833862875)) (node (node (lf 110511187370119) (lf 3285391) (lf 110511187370119) (lf 110511187370119)) (lf 1351717) (lf 1153025970829459632) (lf 843849)) (node (node (lf 14161240211) (lf 136349643374616) (lf 14161240211) (lf 14161240211)) (lf 1433763) (lf 1679555) (lf 2039929)) (node (node (lf 7896026202252887867526) (lf 100066832859176) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1482805) (lf 1761491) (lf 3260675))) (node (node (node (lf 4630814725) (lf 3547567) (lf 4630814725) (lf 4630814725)) (node (lf 122606352326807) (lf 126459138850916) (lf 122606352326807) (lf 122606352326807)) (lf 16980091053) (lf 8265145767599913156766)) (node (node (lf 42333143965709) (lf 3539321) (lf 42333143965709) (lf 42333143965709)) (lf 125906229436549) (lf 11953940561512599404548) (lf 893035)) (node (node (lf 10537312403) (lf 136349911810076) (lf 10537312403) (lf 10537312403)) (lf 15906218149) (lf 15906480269) (lf 17114816731)) (node (node (lf 88520954929289) (lf 109963242962996) (lf 88520954929289) (lf 88520954929289)) (lf 1396146124410372118) (lf 1540282755446259734) (lf 3358995))) (node (node (node (lf 4764803079) (lf 3440973) (lf 4764803079) (lf 4764803079)) (node (lf 18143888220177) (lf 139654620758136) (lf 18143888220177) (lf 18143888220177)) (lf 12819325087) (lf 123709957996704)) (node (node (lf 113810124972175) (lf 83572547584016) (lf 113810124972175) (lf 113810124972175)) (lf 127005875314855) (lf 56630687883271) (lf 139104127393965)) (node (node (lf 17044108140551) (lf 136350046027806) (lf 17044108140551) (lf 17044108140551)) (lf 16040468655) (lf 16040714439) (lf 139105000063164)) (node (node (lf 10404369013426501148690) (lf 126456051843126) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 16711622839) (lf 14967070875) (lf 3293467))) (node (node (node (lf 1122313) (lf 3293533) (lf 1122313) (lf 1122313)) (lf 10805813393) (lf 12819341489) (lf 129757741613220)) (node (node (lf 7674566190327676371080) (lf 138548129792016) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 6789194545579406164104) (lf 1646665) (lf 909421)) (node (node (lf 87421443301511) (lf 15033172003) (lf 87421443301511) (lf 87421443301511)) (lf 97318390276241) (lf 5436416017) (lf 141304359002361)) (node (node (lf 51131384569883) (lf 1925187) (lf 51131384569883) (lf 51131384569883)) (lf 4228358203) (lf 53332690034719) (lf 3309863)))) (node (node (node (node (lf 1597575) (lf 3522871) (lf 1597575) (lf 1597575)) (node (lf 34636831121435) (lf 14362173526) (lf 34636831121435) (lf 34636831121435)) (lf 11658617006051033448476) (lf 123710025162911)) (node (node (lf 110510650499205) (lf 3482023) (lf 110510650499205) (lf 110510650499205)) (lf 29140078338053) (lf 1153024871049330848) (lf 6912811049)) (node (node (lf 29138736029715) (lf 10469269532) (lf 29138736029715) (lf 29138736029715)) (lf 1417261) (lf 1053962173398220994) (lf 17181909176)) (node (node (lf 18143619768341) (lf 117659019165736) (lf 18143619768341) (lf 18143619768341)) (lf 11363464594523139899412) (lf 14430134419) (lf 3375365))) (node (node (node (lf 11074084997) (lf 3227975) (lf 11074084997) (lf 11074084997)) (node (lf 122608365592727) (lf 138553766936676) (lf 122608365592727) (lf 122608365592727)) (lf 139100905971869) (lf 9371950412022486253726)) (node (node (lf 112710479126669) (lf 3391869) (lf 112710479126669) (lf 112710479126669)) (lf 8412526040113556504708) (lf 13490495621) (lf 1941739)) (node (node (lf 10537345173) (lf 10940039198) (lf 10537345173) (lf 10537345173)) (lf 8707709976289488437388) (lf 7449747535) (lf 2072701)) (node (node (lf 720660063086346376) (lf 126455917625396) (lf 720660063086346376) (lf 720660063086346376)) (lf 101717107859607) (lf 118211594469526) (lf 3277077))) (node (node (node (lf 4765048839) (lf 3227987) (lf 4765048839) (lf 4765048839)) (lf 10625756950164884652048) (lf 17114325175) (lf 140752589553824)) (node (node (lf 113811198828687) (lf 10939924496) (lf 113811198828687) (lf 113811198828687)) (lf 127005875298439) (lf 127007486189767) (lf 1135037413930401964)) (node (node (lf 47830433718279) (lf 11275624488) (lf 47830433718279) (lf 47830433718279)) (lf 12819226767) (lf 16040714383) (lf 1720444884832075870)) (node (node (lf 102814874558611) (lf 138550679928886) (lf 102814874558611) (lf 102814874558611)) (lf 12416622761) (lf 68725987057755) (lf 3490077))) (node (node (node (lf 13745036271621) (lf 3375457) (lf 13745036271621) (lf 13745036271621)) (lf 15100813465) (lf 17248542897) (lf 131407143526599)) (node (node (lf 7674638256168252833928) (lf 10200834072) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 828759099802173576) (lf 110514274869385) (lf 1007699)) (node (node (lf 118207768879239) (lf 15435874339) (lf 118207768879239) (lf 118207768879239)) (lf 1466419) (lf 123709085573265) (lf 17249067257)) (node (node (lf 51131384569877) (lf 16912449603) (lf 51131384569877) (lf 51131384569877)) (lf 8254873627) (lf 69825498701903) (lf 3195179))))) (node (node (node (node (node (lf 155653) (lf 3244337) (lf 155653) (lf 155653)) (node (lf 85837127663781805736230924) (lf 123158724870216) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 12819325083) (lf 69825364451359)) (node (node (lf 40134926016521) (lf 3514795) (lf 40134926016521) (lf 40134926016521)) (lf 319523) (lf 12685025441) (lf 130857387475110)) (node (node (lf 10403094675) (lf 10201096216) (lf 10403094675) (lf 10403094675)) (lf 876591) (lf 110514207752328) (lf 2056419)) (node (node (lf 100615985488007) (lf 16643981347) (lf 100615985488007) (lf 100615985488007)) (lf 12282405043) (lf 1008921229322191048) (lf 17249018081))) (node (node (node (lf 872488965) (lf 3309885) (lf 872488965) (lf 872488965)) (node (lf 52231030431771) (lf 125359358771296) (lf 52231030431771) (lf 52231030431771)) (lf 103916399665309) (lf 122610245099679)) (node (node (lf 110511187435657) (lf 3539315) (lf 110511187435657) (lf 110511187435657)) (lf 95119098552453) (lf 811075) (lf 8120999977)) (node (node (lf 29139004465157) (lf 10469531676) (lf 29139004465157) (lf 29139004465157)) (lf 7315234853) (lf 7315496973) (lf 8389615707)) (node (node (lf 1261025489527685140) (lf 15771959336) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 846777897163571348) (lf 14094467220) (lf 3383707))) (node (node (node (lf 11074183301) (lf 3457353) (lf 11074183301) (lf 11074183301)) (node (lf 8191210140077751713934) (lf 139653412798566) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 34638307647519) (lf 53332555735073)) (node (node (lf 17043571204103) (lf 3539325) (lf 17043571204103) (lf 17043571204103)) (lf 30239724199943) (lf 8412634141899923931268) (lf 8389501029)) (node (node (lf 12147990677) (lf 13087522846) (lf 12147990677) (lf 12147990677)) (lf 4228243495) (lf 7449731087) (lf 1711436586065559612)) (node (node (lf 1269787) (lf 139650057355316) (lf 1269787) (lf 1269787)) (lf 855784546461073558) (lf 6241869907) (lf 3424537))) (node (node (node (lf 10134610055) (lf 3490135) (lf 10134610055) (lf 10134610055)) (lf 123705863954585) (lf 140200551866551) (lf 7315693605)) (node (node (lf 82209907356971112272592904) (lf 13087408144) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 2751782921) (lf 127008023109831) (lf 140203773452495)) (node (node (lf 47832447049751) (lf 1597475) (lf 47832447049751) (lf 47832447049751)) (lf 3288719377) (lf 6510223439) (lf 141304358887647)) (node (node (lf 981871590655615122) (lf 14362894422) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614280857) (lf 68725987057693) (lf 3293473)))) (node (node (node (node (lf 9518817198302440767492) (lf 3506485) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6936696433977169445004) (lf 15772221512) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1548349) (lf 69825364353055)) (node (node (lf 92918464454791) (lf 3342691) (lf 92918464454791) (lf 92918464454791)) (lf 1368227) (lf 17248493729) (lf 6913040457)) (node (node (lf 12013723795) (lf 125354526933016) (lf 12013723795) (lf 12013723795)) (lf 1417379) (lf 745551) (lf 1859763)) (node (node (lf 6715326495144419672198) (lf 17046683683) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12282388627) (lf 6107619411) (lf 3195139))) (node (node (node (lf 1409392645) (lf 3277119) (lf 1409392645) (lf 1409392645)) (node (lf 86441664369572614550765582) (lf 136354475212896) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 12685058205) (lf 140202699579551)) (node (node (lf 7379382255801213173892) (lf 3424633) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 125905424130181) (lf 1859779) (lf 598057)) (node (node (lf 99516071190675) (lf 125354795368476) (lf 99516071190675) (lf 99516071190675)) (lf 15906250925) (lf 14027432077) (lf 17114833147)) (node (node (lf 88520954929301) (lf 100067638165556) (lf 88520954929301) (lf 88520954929301)) (lf 1499191) (lf 1540282755446358086) (lf 3293455))) (node (node (node (lf 1105927) (lf 3260747) (lf 1105927) (lf 1105927)) (node (lf 18144022437905) (lf 17046683755) (lf 18144022437905) (lf 18144022437905)) (lf 11732412989545260630046) (lf 1585320401457250336)) (node (node (lf 96216999387271) (lf 3441023) (lf 96216999387271) (lf 96216999387271)) (lf 96218610196615) (lf 47833655336967) (lf 139104127590605)) (node (node (lf 17044108140563) (lf 125354929586206) (lf 17044108140563) (lf 17044108140563)) (lf 7449600047) (lf 16040730831) (lf 140754468946156)) (node (node (lf 10404368998033204142098) (lf 117659958689846) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136901614297269) (lf 8255135771) (lf 3195163))) (node (node (node (lf 13355901063) (lf 3440987) (lf 13355901063) (lf 13355901063)) (lf 88521223381137) (lf 140200551833759) (lf 129757741858980)) (node (node (lf 82209907429036952849055752) (lf 125353990062096) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 101716168335497) (lf 7896134315035445444742) (lf 1144045712696983758)) (node (node (lf 87421443301523) (lf 13423108168) (lf 87421443301523) (lf 87421443301523)) (lf 97318524493969) (lf 5436448785) (lf 1153061709118423230)) (node (node (lf 18143888236565) (lf 15302418532) (lf 18143888236565) (lf 18143888236565)) (lf 136901614182553) (lf 1826911) (lf 3211559)))) (node (node (node (node (lf 1597573) (lf 3424567) (lf 1597573) (lf 1597573)) (node (lf 846763051944411276) (lf 123159664394326) (lf 846763051944411276) (lf 846763051944411276)) (lf 68723570810925) (lf 123710025195679)) (node (node (lf 110512261111943) (lf 3375473) (lf 110512261111943) (lf 110512261111943)) (lf 29140078370853) (lf 1153025970829459616) (lf 843817)) (node (node (lf 7748434236364146507923) (lf 138548666662936) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1532079) (lf 1794253) (lf 3080313)) (node (node (lf 7896026205551489900678) (lf 11274838056) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1387141674136125476) (lf 1794259) (lf 3293443))) (node (node (node (lf 78582687194285503361908741) (lf 3178821) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 87421577519247) (lf 15301697636) (lf 87421577519247) (lf 87421577519247)) (lf 16980091037) (lf 9371954918371161194654)) (node (node (lf 9887797121271134789636) (lf 3187075) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 6641602578041397330052) (lf 13758963909) (lf 909419)) (node (node (lf 12147925139) (lf 138548935098396) (lf 12147925139) (lf 12147925139)) (lf 12684992653) (lf 1062963875027648652) (lf 17114816699)) (node (node (lf 101715631349909) (lf 117659824472116) (lf 101715631349909) (lf 101715631349909)) (lf 1396149973036613654) (lf 12617996332616565440534) (lf 3490067))) (node (node (node (lf 4764852231) (lf 3457357) (lf 4764852231) (lf 4764852231)) (node (lf 53328528777241) (lf 139654889193596) (lf 53328528777241) (lf 53328528777241)) (lf 17114325179) (lf 140752589668512)) (node (node (lf 113811198713999) (lf 85771570872336) (lf 113811198713999) (lf 113811198713999)) (lf 127004935774343) (lf 98531217785703672605851654) (lf 1135037413930598604)) (node (node (lf 30238650343447) (lf 138549069316126) (lf 30238650343447) (lf 30238650343447)) (lf 12819226791) (lf 13893165199) (lf 140754468831420)) (node (node (lf 87421711769747) (lf 12214689846) (lf 87421711769747) (lf 87421711769747)) (lf 101717107875993) (lf 14698569883) (lf 3326235))) (node (node (node (lf 13745036271623) (lf 3342685) (lf 13745036271623) (lf 13745036271623)) (lf 123705863938193) (lf 12819341473) (lf 1892455)) (node (node (lf 7674638247921714299016) (lf 139647641436176) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 828759099802173604) (lf 44535120453641) (lf 7449976913)) (node (node (lf 100615985504407) (lf 15033720928) (lf 100615985504407) (lf 100615985504407)) (lf 11879686289) (lf 6510223377) (lf 141304359002337)) (node (node (lf 33537319477269) (lf 1597547) (lf 33537319477269) (lf 33537319477269)) (lf 4094124083) (lf 53332690001999) (lf 3424553)))) (node (node (node (node (lf 1335443) (lf 3522875) (lf 1335443) (lf 1335443)) (node (lf 34636831121431) (lf 15772336214) (lf 34636831121431) (lf 34636831121431)) (lf 11658900734477227884572) (lf 140202833862863)) (node (node (lf 92919001325701) (lf 3539313) (lf 92919001325701) (lf 92919001325701)) (lf 55528894341157) (lf 1597507) (lf 991333)) (node (node (lf 29139004465171) (lf 10940022812) (lf 29139004465171) (lf 29139004465171)) (lf 4094042157) (lf 1679437) (lf 2039992)) (node (node (lf 13745439023113) (lf 123156577386536) (lf 13745439023113) (lf 13745439023113)) (lf 1387141674136010772) (lf 14698569875) (lf 3416479))) (node (node (node (lf 13221568645) (lf 3293511) (lf 13221568645) (lf 13221568645)) (node (lf 7010483411371519295630) (lf 139653278580836) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 139100905906333) (lf 1843297)) (node (node (lf 112710479093893) (lf 3416479) (lf 112710479093893) (lf 112710479093893)) (lf 1368103) (lf 125907571875973) (lf 1958123)) (node (node (lf 99516071190661) (lf 92369580261406) (lf 99516071190661) (lf 99516071190661)) (lf 1433647) (lf 6375989319) (lf 68727731888189)) (node (node (lf 828750302635278484) (lf 12080472116) (lf 828750302635278484) (lf 828750302635278484)) (lf 855785096552530086) (lf 122060220711062) (lf 3211543))) (node (node (node (lf 9597689991) (lf 3277139) (lf 9597689991) (lf 9597689991)) (lf 88521357631633) (lf 12819226783) (lf 106993846205060452603936802)) (node (node (lf 927828394321764486) (lf 92368640737296) (lf 927828394321764486) (lf 927828394321764486)) (lf 6715398561535624495238) (lf 113812943986823) (lf 1957999)) (node (node (lf 47832447000599) (lf 12080021539) (lf 47832447000599) (lf 47832447000599)) (lf 16040583343) (lf 8781650092566125265038) (lf 1720444884832075838)) (node (node (lf 120407060603027) (lf 139650191573046) (lf 120407060603027) (lf 120407060603027)) (lf 12416622745) (lf 53332555816989) (lf 3522845))) (node (node (node (lf 22541666164741) (lf 3408225) (lf 22541666164741) (lf 22541666164741)) (lf 15100813457) (lf 17248542881) (lf 127008828350631)) (node (node (lf 1204243) (lf 10939990040) (lf 1204243) (lf 1204243)) (lf 828759099802157192) (lf 114912455598217) (lf 1007667)) (node (node (lf 118209782161559) (lf 15436374118) (lf 118209782161559) (lf 118209782161559)) (lf 3691421747) (lf 123709085556937) (lf 17249067233)) (node (node (lf 85835946946058649289785356) (lf 16913031292) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 94905178124558541550665754) (lf 53332689936415) (lf 3244331))))) (node (node (node (node (node (lf 286725) (lf 3375413) (lf 286725) (lf 286725)) (node (lf 88521223397525) (lf 125357748158536) (lf 88521223397525) (lf 88521223397525)) (lf 12550824091) (lf 69825364418639)) (node (node (lf 40134926082057) (lf 3539297) (lf 40134926082057) (lf 40134926082057)) (lf 417827) (lf 17248526513) (lf 1071983720075411622)) (node (node (lf 12013707411) (lf 109961363914776) (lf 12013707411) (lf 12013707411)) (lf 483363) (lf 114362699792520) (lf 2056403)) (node (node (lf 118208171532423) (lf 16644333688) (lf 118208171532423) (lf 118208171532423)) (lf 12550840499) (lf 941365585509941392) (lf 1157564759124410592))) (node (node (node (lf 1409359877) (lf 3162431) (lf 1409359877) (lf 1409359877)) (node (lf 86440483642843358226989070) (lf 126458870415456) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 139100906021045) (lf 140202699612319)) (node (node (lf 110512261177481) (lf 3252619) (lf 110512261177481) (lf 110512261177481)) (lf 125905692598437) (lf 1614019) (lf 6778593321)) (node (node (lf 10182728842672787832836) (lf 109961632350236) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 7315365933) (lf 100344827939109294114897932) (lf 8389615675)) (node (node (lf 1261021641035644936) (lf 136350717116456) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 828761849185206420) (lf 14094467220) (lf 3178761))) (node (node (node (lf 13221666949) (lf 3162443) (lf 13221666949) (lf 13221666949)) (node (lf 1318945) (lf 16643981419) (lf 1318945) (lf 1318945)) (lf 69823216672815) (lf 1585320401457348688)) (node (node (lf 25840603766799) (lf 3359103) (lf 25840603766799) (lf 25840603766799)) (lf 56628540137479) (lf 1630279) (lf 8389501005)) (node (node (lf 12147925125) (lf 109961766567966) (lf 12147925125) (lf 12147925125)) (lf 3154436111) (lf 100949364644900102929432590) (lf 1711436585126035516)) (node (node (lf 17044376608787) (lf 12214362166) (lf 17044376608787) (lf 17044376608787)) (lf 12416639157) (lf 6241869851) (lf 3473689))) (node (node (node (lf 11208351879) (lf 3539287) (lf 11208351879) (lf 11208351879)) (lf 10805829777) (lf 140200551866527) (lf 13134568224772871192612)) (node (node (lf 82209907429028706310520840) (lf 109960827043856) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 10920688686960707141640) (lf 118211393151111) (lf 140203773452463)) (node (node (lf 47832446984199) (lf 1335363) (lf 47832446984199) (lf 47832446984199)) (lf 3288670225) (lf 53331750395977) (lf 140204578824383)) (node (node (lf 981886983818403986) (lf 15033172035) (lf 981886983818403986) (lf 981886983818403986)) (lf 12416524441) (lf 68725718491165) (lf 3178789)))) (node (node (node (node (lf 1106053) (lf 3522869) (lf 1106053) (lf 1106053)) (node (lf 720662262378037388) (lf 136352864600136) (lf 720662262378037388) (lf 720662262378037388)) (lf 33539064504349) (lf 105784551419033653416149022)) (node (node (lf 110510650499207) (lf 3391845) (lf 110510650499207) (lf 110510650499207)) (lf 1466531) (lf 17248428193) (lf 6913040425)) (node (node (lf 14161207443) (lf 126454038577176) (lf 14161207443) (lf 14161207443)) (lf 1532077) (lf 12175328519692063703106) (lf 1728691)) (node (node (lf 7895918115861830975622) (lf 17046986878) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12550824083) (lf 5839151123) (lf 3227907))) (node (node (node (lf 2483134469) (lf 3309887) (lf 2483134469) (lf 2483134469)) (node (lf 88521357615255) (lf 138553498501216) (lf 88521357615255) (lf 88521357615255)) (lf 16980091061) (lf 140202699514015)) (node (node (lf 7379454313395251101828) (lf 3449251) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 125906229502117) (lf 1613893) (lf 8120770601)) (node (node (lf 10268876947) (lf 126454307012636) (lf 10268876947) (lf 10268876947)) (lf 12684992677) (lf 15906480325) (lf 16980599003)) (node (node (lf 84122774184073) (lf 12080144436) (lf 84122774184073) (lf 84122774184073)) (lf 1396149973036711974) (lf 1540282755446358038) (lf 3457297))) (node (node (node (lf 1543577607) (lf 3293515) (lf 1543577607) (lf 1543577607)) (node (lf 53328528793625) (lf 17047576702) (lf 53328528793625) (lf 53328528793625)) (lf 11732696719070832476190) (lf 1585320401323032608)) (node (node (lf 113809185431687) (lf 3506559) (lf 113809185431687) (lf 113809185431687)) (lf 127005338443943) (lf 56630687948871) (lf 139104127590573)) (node (node (lf 30238247673875) (lf 126454441230366) (lf 30238247673875) (lf 30238247673875)) (lf 11879702695) (lf 14027448463) (lf 1153060609606910140)) (node (node (lf 10404369013426501156891) (lf 123157516910646) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 12416639145) (lf 104576584825608357357961242) (lf 3244315))) (node (node (node (lf 13356032135) (lf 3178845) (lf 13356032135) (lf 13356032135)) (lf 10805813401) (lf 140200551768223) (lf 125909249589412)) (node (node (lf 97316511015053) (lf 126453501706256) (lf 97316511015053) (lf 97316511015053)) (lf 97318121808009) (lf 8486430125394151096454) (lf 1076488969238724782)) (node (node (lf 100615582834835) (lf 14362001443) (lf 100615582834835) (lf 100615582834835)) (lf 11879702673) (lf 6510223433) (lf 1153061708313116862)) (node (node (lf 33537319477275) (lf 15435874371) (lf 33537319477275) (lf 33537319477275)) (lf 9150418326558640242840) (lf 53332690034775) (lf 3227943)))) (node (node (node (node (lf 1204359) (lf 3473719) (lf 1204359) (lf 1204359)) (node (lf 846764701413179532) (lf 125358687682646) (lf 846764701413179532) (lf 846764701413179532)) (lf 68723570810909) (lf 123710025162959)) (node (node (lf 84122371432581) (lf 3408241) (lf 84122371432581) (lf 84122371432581)) (lf 29139809902597) (lf 1153025970829394080) (lf 8121016393)) (node (node (lf 1220629) (lf 139648178307096) (lf 1220629) (lf 1220629)) (lf 1532067) (lf 1794255) (lf 2097401)) (node (node (lf 7896026205551422750854) (lf 13087604776) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1387141674136125460) (lf 1728659) (lf 3326211))) (node (node (node (lf 9463472261) (lf 3227973) (lf 9463472261) (lf 9463472261)) (node (lf 105014032031895) (lf 15772450916) (lf 105014032031895) (lf 105014032031895)) (lf 103915996946589) (lf 9371954918371161129118)) (node (node (lf 86321394720901) (lf 3219847) (lf 86321394720901) (lf 86321394720901)) (lf 8412490009117514285188) (lf 125907840344261) (lf 876643)) (node (node (lf 86321931657349) (lf 139648446742556) (lf 86321931657349) (lf 86321931657349)) (lf 15906349229) (lf 1695823) (lf 16846119099)) (node (node (lf 101715094446217) (lf 123157382692916) (lf 101715094446217) (lf 101715094446217)) (lf 11437260579116744491030) (lf 122060220809414) (lf 3178773))) (node (node (node (lf 2617434119) (lf 3359055) (lf 2617434119) (lf 2617434119)) (lf 53328528777233) (lf 12819292335) (lf 1153045214564843680)) (node (node (lf 96217938911367) (lf 86871082516496) (lf 96217938911367) (lf 96217938911367)) (lf 127005875364007) (lf 98531217821735768159698950) (lf 1135037413930598572)) (node (node (lf 47830836387863) (lf 139648580960286) (lf 47830836387863) (lf 47830836387863)) (lf 11745419407) (lf 16040845519) (lf 2089087)) (node (node (lf 102815008792731) (lf 15772074038) (lf 102815008792731) (lf 102815008792731)) (lf 136901614297257) (lf 16846119067) (lf 3391773))) (node (node (node (lf 22541666164743) (lf 3211615) (lf 22541666164743) (lf 22541666164743)) (lf 15100813469) (lf 17248542905) (lf 6912794663)) (node (node (lf 7674638256168252850316) (lf 85772107743256) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 792726454291169416) (lf 4899528713) (lf 7449976881)) (node (node (lf 118208171548823) (lf 15301640227) (lf 118208171548823) (lf 118208171548823)) (lf 11879653521) (lf 123709085573321) (lf 17249067261)) (node (node (lf 51129505521685) (lf 16643981379) (lf 51129505521685) (lf 51129505521685)) (lf 4228341787) (lf 69825498701911) (lf 3457321)))) (node (node (node (node (lf 1597587) (lf 3178813) (lf 1597587) (lf 1597587)) (node (lf 52231030448159) (lf 136353804124246) (lf 52231030448159) (lf 52231030448159)) (lf 12685107381) (lf 123710025097375)) (node (node (lf 110511187370117) (lf 3359091) (lf 110511187370117) (lf 110511187370117)) (lf 55528894275589) (lf 565315) (lf 827465)) (node (node (lf 15944596496389) (lf 92369446043676) (lf 15944596496389) (lf 15944596496389)) (lf 3288702989) (lf 6241787981) (lf 17181909176)) (node (node (lf 18143619751945) (lf 125355600674856) (lf 18143619751945) (lf 18143619751945)) (lf 101716973740181) (lf 14161584277) (lf 3449251))) (node (node (node (lf 10000375941) (lf 3342663) (lf 10000375941) (lf 10000375941)) (node (lf 8191210140627843104918) (lf 15435915366) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1564735) (lf 53332690051153)) (node (node (lf 918828891648401540) (lf 3441021) (lf 918828891648401540) (lf 918828891648401540)) (lf 30239724216359) (lf 15369609413) (lf 1925347)) (node (node (lf 10268876933) (lf 98966650126366) (lf 10268876933) (lf 10268876933)) (lf 3288719399) (lf 7449731143) (lf 68726792364093)) (node (node (lf 828746454143238280) (lf 15772057652) (lf 828746454143238280) (lf 828746454143238280)) (lf 855785096552530070) (lf 999917328870719638) (lf 3277079))) (node (node (node (lf 10134560903) (lf 3359063) (lf 10134560903) (lf 10134560903)) (lf 10805829789) (lf 17114325167) (lf 15504023779)) (node (node (lf 927837190414786694) (lf 98965710602256) (lf 927837190414786694) (lf 927837190414786694)) (lf 8486285992611741450374) (lf 127008023060679) (lf 8523735143)) (node (node (lf 47830836371475) (lf 12080930868) (lf 47830836371475) (lf 47830836371475)) (lf 16040452239) (lf 1712209) (lf 1720444884831944766)) (node (node (lf 102815008776339) (lf 13422362691) (lf 102815008776339) (lf 102815008776339)) (lf 16711622837) (lf 68725718605853) (lf 3490079))) (node (node (node (lf 40133852209157) (lf 3440993) (lf 40133852209157) (lf 40133852209157)) (lf 8264866511433774596240) (lf 12685090993) (lf 130857387704518)) (node (node (lf 1543675923) (lf 92369177608216) (lf 1543675923) (lf 1543675923)) (lf 385069) (lf 114362699792580) (lf 811059)) (node (node (lf 100615985488019) (lf 1925155) (lf 100615985488019) (lf 100615985488019)) (lf 3959857203) (lf 114912724066449) (lf 141304224751841)) (node (node (lf 85837127537679366701088780) (lf 17046683715) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 12819341499) (lf 69825498701855) (lf 3260715))))) (node (node (node (node (node (lf 155655) (lf 3391797) (lf 155655) (lf 155655)) (node (lf 103914386186389) (lf 126457259802696) (lf 103914386186389) (lf 103914386186389)) (lf 16845856923) (lf 52232641437727)) (node (node (lf 79791760605864921497911300) (lf 3162467) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 811043) (lf 17248526497) (lf 843877)) (node (node (lf 14161191059) (lf 117657945423896) (lf 14161191059) (lf 14161191059)) (lf 10994736881380318609442) (lf 114362699776136) (lf 2056371)) (node (node (lf 118209782210711) (lf 16912449571) (lf 118209782210711) (lf 118209782210711)) (lf 12148170899) (lf 1008921229322190992) (lf 3162371))) (node (node (node (lf 2483101701) (lf 3211583) (lf 2483101701) (lf 2483101701)) (node (lf 86441664234464075638292494) (lf 15033262176) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 139100906021021) (lf 140202699579599)) (node (node (lf 110512261243017) (lf 3375481) (lf 110512261243017) (lf 110512261243017)) (lf 99517145063557) (lf 1630403) (lf 991305)) (node (node (lf 10182836931262867980292) (lf 117658213859356) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 11879686309) (lf 14027432133) (lf 8523833435)) (node (node (lf 1261025489527685128) (lf 138549740404776) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 846776247694688404) (lf 1605780) (lf 3326217))) (node (node (node (lf 13221798021) (lf 3195211) (lf 13221798021) (lf 13221798021)) (node (lf 18144022470681) (lf 16644923512) (lf 18144022470681) (lf 18144022470681)) (lf 69823216672799) (lf 1585320401457348640)) (node (node (lf 9961593105864873598982) (lf 3383707) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 88859811084653856798556166) (lf 47834058006599) (lf 8389500973)) (node (node (lf 6641530511650192507012) (lf 117658348077086) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 7449468967) (lf 14027448519) (lf 139105067180221)) (node (node (lf 50029859676187) (lf 13087719478) (lf 50029859676187) (lf 50029859676187)) (lf 101717107974313) (lf 6376087635) (lf 3490073))) (node (node (node (lf 13355835527) (lf 3359067) (lf 13355835527) (lf 13355835527)) (lf 123705863954577) (lf 105015642808479) (lf 130307497435301)) (node (node (lf 82209907429036952849072140) (lf 117657408552976) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 97318121824421) (lf 127007486173319) (lf 131407143362735)) (node (node (lf 84022336846697872777953286) (lf 1597603) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 11215841098488869093392) (lf 5436448841) (lf 1153061709118554334)) (node (node (lf 981886983952621714) (lf 15033983072) (lf 981886983952621714) (lf 981886983952621714)) (lf 16711622825) (lf 12839366271999406604316) (lf 3227941)))) (node (node (node (node (lf 1204357) (lf 3359031) (lf 1204357) (lf 1204357)) (node (lf 846764701413228692) (lf 138551887888456) (lf 846764701413228692) (lf 846764701413228692)) (lf 68723570860085) (lf 123710025195735)) (node (node (lf 92919001325703) (lf 3228009) (lf 92919001325703) (lf 92919001325703)) (lf 1859747) (lf 855787295642878112) (lf 991335)) (node (node (lf 12013756563) (lf 15771828248) (lf 12013756563) (lf 12013756563)) (lf 1925293) (lf 1695949) (lf 137454121795762)) (node (node (lf 7896026205551489900690) (lf 98967321215016) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 6863008549520194945170) (lf 12470404365078690807826) (lf 3252619))) (node (node (node (lf 2483200005) (lf 3350935) (lf 2483200005) (lf 2483200005)) (node (lf 122606352326811) (lf 139653010145376) (lf 122606352326811) (lf 122606352326811)) (lf 12684992669) (lf 9371954918371161194702)) (node (node (lf 1155085) (lf 3506553) (lf 1155085) (lf 1155085)) (lf 125905692565637) (lf 11953940559313576148996) (lf 13282196221107966115880)) (node (node (lf 99516339626131) (lf 10469859356) (lf 99516339626131) (lf 99516339626131)) (lf 11611185293) (lf 13758931085) (lf 16980598971)) (node (node (lf 101715094462613) (lf 13087703092) (lf 101715094462613) (lf 101715094462613)) (lf 1396149973036711958) (lf 1540278906820018198) (lf 3522833))) (node (node (node (lf 2617319431) (lf 3342667) (lf 2617319431) (lf 2617319431)) (node (lf 53328528793617) (lf 138555109113976) (lf 53328528793617) (lf 53328528793617)) (lf 12819325111) (lf 140752589668560)) (node (node (lf 96217938927759) (lf 3539327) (lf 96217938927759) (lf 96217938927759)) (lf 100616656707719) (lf 47834057990151) (lf 130307497500845)) (node (node (lf 47830433718291) (lf 10604077086) (lf 47830433718291) (lf 47830433718291)) (lf 12819243183) (lf 14966972615) (lf 140754468946108)) (node (node (lf 10404369013426366930962) (lf 125356540198966) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 12416639129) (lf 16846151899) (lf 3277083))) (node (node (node (lf 7305658333200028598407) (lf 3277149) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 123705863938201) (lf 9371806279240076607646) (lf 1062975421309026468)) (node (node (lf 6493974569610265067656) (lf 136349106503696) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 101716168319113) (lf 8486466157489704943750) (lf 1144045712696787118)) (node (node (lf 118207768879251) (lf 14362632278) (lf 118207768879251) (lf 118207768879251)) (lf 11879686313) (lf 53331750363153) (lf 1148555359906676926)) (node (node (lf 51129237069837) (lf 15436636262) (lf 51129237069837) (lf 51129237069837)) (lf 1531963) (lf 69825498701915) (lf 3260711)))) (node (node (node (node (lf 1335431) (lf 3506487) (lf 1335431) (lf 1335431)) (node (lf 1302559) (lf 126458199326806) (lf 1302559) (lf 1302559)) (lf 68723570745373) (lf 140202833862871)) (node (node (lf 92918464454789) (lf 3457393) (lf 92918464454789) (lf 92918464454789)) (lf 55528894308389) (lf 1153025970560958624) (lf 8121016361)) (node (node (lf 15944596496403) (lf 86871887822876) (lf 15944596496403) (lf 15944596496403)) (lf 1053944579064430754) (lf 1794243) (lf 17181909176)) (node (node (lf 1253401) (lf 109962437656616) (lf 1253401) (lf 1253401)) (lf 1387137825643986964) (lf 14698602707) (lf 3350935))) (node (node (node (lf 10000343173) (lf 3342661) (lf 10000343173) (lf 10000343173)) (node (lf 122606218076311) (lf 136354743648356) (lf 122606218076311) (lf 122606218076311)) (lf 139100905971885) (lf 9371954918370892693662)) (node (node (lf 95118293082253) (lf 3375485) (lf 95118293082253) (lf 95118293082253)) (lf 8412526037914533249156) (lf 15369576645) (lf 1007723)) (node (node (lf 99516339658901) (lf 10603487262) (lf 99516339658901) (lf 99516339658901)) (lf 15906218125) (lf 5436465223) (lf 9372081034554964132026)) (node (node (lf 6789122479188201341064) (lf 125356405981236) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101717107957927) (lf 122060220809366) (lf 3227925))) (node (node (node (lf 4764917767) (lf 3162451) (lf 4764917767) (lf 4764917767)) (lf 53328528744465) (lf 12819292319) (lf 1153045214564843680)) (node (node (lf 113810124955783) (lf 9663963152) (lf 113810124955783) (lf 113810124955783)) (lf 127005338427527) (lf 118211393167559) (lf 1067481769849749676)) (node (node (lf 30238247673863) (lf 11274616867) (lf 30238247673863) (lf 30238247673863)) (lf 16040452263) (lf 14966972559) (lf 69827243532351)) (node (node (lf 120407194837147) (lf 136351656640566) (lf 120407194837147) (lf 120407194837147)) (lf 136901614297241) (lf 1126021967331868826) (lf 3440925))) (node (node (node (lf 40133852209159) (lf 3318163) (lf 40133852209159) (lf 40133852209159)) (lf 10805780625) (lf 12819243169) (lf 61029808136231)) (node (node (lf 7674638256168252850312) (lf 86871619387416) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 828755251310133384) (lf 12101424440460528091144) (lf 1657385143260282928)) (node (node (lf 100615582834823) (lf 15302156388) (lf 100615582834823) (lf 100615582834823)) (lf 797232803100295312) (lf 114912858284177) (lf 141304358969569)) (node (node (lf 51131384602653) (lf 16644595832) (lf 51131384602653) (lf 51131384602653)) (lf 8254906427) (lf 53332690001951) (lf 3162411)))) (node (node (node (node (lf 873787397950718084) (lf 3244349) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 34636696870935) (lf 138552827412566) (lf 34636696870935) (lf 34636696870935)) (lf 12685107357) (lf 140202833862815)) (node (node (lf 110512261111941) (lf 3391859) (lf 110512261111941) (lf 110512261111941)) (lf 88255274378863047984037892) (lf 581699) (lf 827433)) (node (node (lf 29139004497941) (lf 98966515908636) (lf 29139004497941) (lf 29139004497941)) (lf 4094009381) (lf 7315529805) (lf 2056315)) (node (node (lf 10330320810210796666888) (lf 126455112319016) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 101716973625493) (lf 1720516) (lf 3514795))) (node (node (node (lf 11074117765) (lf 3375433) (lf 11074117765) (lf 11074117765)) (node (lf 8191210140627843104910) (lf 136354877866086) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 69823216705591) (lf 53332690051105)) (node (node (lf 918828892453707908) (lf 3473789) (lf 918828892453707908) (lf 918828892453707908)) (lf 30239321546759) (lf 13758931077) (lf 2056427)) (node (node (lf 12147957909) (lf 100066161770526) (lf 12147957909) (lf 12147957909)) (lf 4228259887) (lf 5302181903) (lf 1711436586065690716)) (node (node (lf 828750302635278472) (lf 136351522422836) (lf 828750302635278472) (lf 828750302635278472)) (lf 828762948696850582) (lf 1794139) (lf 3375385))) (node (node (node (lf 11208302727) (lf 3408215) (lf 11208302727) (lf 11208302727)) (lf 88521357598865) (lf 17114325151) (lf 8634112179769926238370)) (node (node (lf 927837191354318991) (lf 100065222246416) (lf 927837191354318991) (lf 927837191354318991)) (lf 1384489) (lf 118210990497927) (lf 8523735119)) (node (node (lf 47832446984211) (lf 12214255651) (lf 47832446984211) (lf 47832446984211)) (lf 8781505959783715618958) (lf 53331750412361) (lf 1720444884026638398)) (node (node (lf 120407194820755) (lf 13423370312) (lf 120407194820755) (lf 120407194820755)) (lf 101716973658265) (lf 68725987057741) (lf 3522847))) (node (node (node (lf 22541666230281) (lf 3473761) (lf 22541666230281) (lf 22541666230281)) (lf 1335331) (lf 12685090977) (lf 130857387704486)) (node (node (lf 82814444134824463330082835) (lf 98966247473176) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 368675) (lf 936859236700815496) (lf 679987)) (node (node (lf 118208171532435) (lf 1335403) (lf 118208171532435) (lf 118208171532435)) (lf 3557187603) (lf 123709085556881) (lf 17249050873)) (node (node (lf 85837127663781805736280084) (lf 17047249022) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12685107355) (lf 69825364451415) (lf 3309867))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x16aa52ac4c90b55 0x274252bc4cd0be6 0x22b443e4a598d1e 0xe0c1de47c38f86) (w 0x2976390875c94b7 0xcbc1054a5f888e 0x117418b4a61865a 0x1be43ae445388a6)) (q (w 0x29963bd865894c7 0x16c2446c8bb1119 0x299e3df87a310ba 0x29ae2fb8a69834e) (w 0x16c2536c52f0179 0xf6c1d14a6f8bee 0x16d2539c42b14e3 0x231c42e4a758c4e))) (q (q (w 0x29e6463880e94ef 0xdec0d183af0f7e 0x29f62fe8a5e94f7 0x21ec53fc8bb1171) (w 0x2a0e323873f1503 0xeb2542c6c90bbe 0xa7c1838445057a 0x1e243c787e50ff6)) (q (w 0x2a1e00587870f1a 0x19fa544c35d01b9 0x1b743ad4a8b8e16 0x2fc06680f2951b) (w 0x40c0f040f38a32 0x29dc3df4205840a 0x69c548c5ad151f 0x1bec1d74a938102)))) (q (q (q (w 0x232c40b8a958eba 0x2184431879d0f3e 0x2a6637f85ac952f 0x16840228131003d) (w 0x1c142d04a9b8b3e 0xeba54fc74b153b 0x2a8e0b18aa186f6 0x2312552c72b0e95)) (q (w 0x2aa645b8aa7918e 0x16ea555c1630b5d 0x168a556c61509ae 0x2ac60a28aaf8972) (w 0x792559c11f0729 0x29ba55ac38b0712 0x22443f74ab782aa 0x1dfc3c18a2c8fdf))) (q (q (w 0x28b413489529573 0x114422d83169577 0x2afe13081be957b 0x1f5643d88bb0fa9) (w 0x1c4c46288c7114d 0x1cac3ba874e9583 0x2b1609f85a09587 0x2b1e515826912a1)) (q (w 0x1f5e40488ad0fad 0x2b263bc877f14a5 0x211a565c3e70e39 0xf944d24acd916a) (w 0x9844a44acf87d2 0xf940df8ad184f2 0x2b5622f823a95a7 0x2b0a56bc72b0e9d))))) (q (q (q (q (w 0x231c43c4ad9885a 0x192c56ec8c515b7 0x1e8c44e870095bf 0x2b863bd8652913b) (w 0x20223b8c7710e29 0x2b4c4cd4809915a 0x2942569c1bf04f2 0x2b8e5648a4f0eea)) (q (w 0x275a572ca791009 0x11ac1de4ae78e3a 0x2bae25b850295d3 0x2bb61e783e51321) (w 0x2bb448083cd11f9 0x2bc656d885c95df 0xb443404af38b56 0x1a0257bc4dd15eb))) (q (q (w 0x220c4404af989ba 0x172c1fc81d095f7 0x1e6c403839687f3 0x2bf626e85b88b97) (w 0x2b3c47e83e71221 0x2c0637c875895ff 0x98456a4b038b56 0xf6c1ec88fc95ab)) (q (w 0x2c1e259859e960b 0x16ea584c72b0e99 0x2c3630b8b0b89be 0x1f2a587c77315ad) (w 0x9b448b47cb916a 0x2c4e0df8abf1623 0x247a0b3c7bb02cd 0xdbc18b47bb827e)))) (q (q (q (w 0xd241a283ac962b 0x2c6625985a6962f 0x263a58dc37b072d 0x1e7c3ec4b1d827e) (w 0xf6c1f2898e8fb3 0x2c8609f89c2963f 0x2204389879f115d 0x220643c864a8f3f)) (q (w 0x14343ff88771099 0xb3c1df4b23860e 0x2c9e1c383a2964b 0x4cc00f4b298266) (w 0x14fc2a18b029657 0x150e26f801e8a7f 0x125a581c42d0e9d 0x2002596c26108be))) (q (q (w 0x22a2400c3070f2e 0x1c4c597c8071176 0x1682599cb1b1663 0xb3c1e04b358b22) (w 0xef259cc457166f 0x1cbc18b4b3b8716 0x192456e8a5e967b 0x1eee09c87ba967f)) (q (w 0x2d0628185270a09 0x201a5a1c327062d 0x27dc00f4b459176 0x220c40549f7930a) (w 0x2d2626f85b8968f 0x12cc5a5c1310b4d 0x2d3e34d890a969b 0xf025a8c38b003d)))))) (q (q (q (q (q (w 0x118c18b4b538592 0x2d5638685a488c7 0x150a5abc2791369 0x9e45094543894e) (w 0xa2414582f696b3 0x2d7645688aa96b7 0xefa5afc60f1615 0x1ffc1834b618e1a)) (q (w 0x2d8e16982f88fff 0xb442708b51077d 0x166c0ed85d696a3 0x2d9653185ac83b7) (w 0x23163d1885d118a 0x250e49c8943003d 0x25825b3c5e30405 0x2da6145828d077e))) (q (q (w 0x276c0bb816d003d 0xc4c1c74b6b93fe 0xa2c1f383dd05b6 0x1e8c40783b096db) (w 0x7c022859e96df 0x2dc62db85a10202 0x22f25b9c5910516 0x1d0c1ca88099012)) (q (w 0x2dd608f85e3082a 0x2dd439087791421 0x22b445e4b7786f6 0x2dee404874296f3) (w 0x1c3c14b871f0736 0x27241ea83b7132e 0x2caa5bbc41516ee 0x178c5bb4b2b828a)))) (q (q (q (w 0x2ddc3bf8a0e96ef 0x173c28c84bd140a 0x4cc08289b10e1e 0x167c08a8045003e) (w 0x2dcc54d89250b42 0x13ac2c8871b0e2a 0x1b414584a71416 0x178c3a14b738cf6)) (q (w 0x2df602185a696ef 0x16842c98b190a31 0x5042d34b7f9656 0x165428c801f0966) (w 0x19225c0ca9b0b26 0x1c42834b8384aa 0x2e1e05181be970b 0x1d025c4c5910b6d))) (q (q (w 0xd342474b8b9552 0x4542d04b8d86a6 0x2e4609a81c0971f 0x8ec2a785d10c5d) (w 0x12dc3364b938482 0xa4414b890b172b 0x1cd639a870e972f 0x10542f18b7b0725)) (q (w 0x1de439089149733 0x23fc1bd8b971732 0x244a5cbc71115fe 0x24025cbcb970efe) (w 0x1c5438d8b9707a2 0x2dfe1458b7e972f 0x16825cdc5950b3d 0x2dfc5cb4b9d8b26))))) (q (q (q (q (w 0x129c26c8b8111ea 0x243c33d806d0516 0x2dfe3bf8714921f 0x2dc62c885cf16e1) (w 0xedc5b681050b41 0xc4c39b43b78b22 0x2db614582db0ef2 0x2a6a5cbc6ab11f9)) (q (w 0xa2c25384eb0b22 0x1aac4824b9f80da 0x1c6c3888aff121e 0x21864568860921f) (w 0x2e8e2d58ba19196 0x1d9a420c8ad1081 0x22b44094ba58e56 0x1d741d688139196))) (q (q (w 0x2e9e0b188f6915b 0x1e32041c08311a1 0x2c3fd88d1914a 0x19b419886d89753) (w 0xcc417d4bab8cd2 0xc5a5d6c6d90656 0x2122212c425086e 0x2346286800b11a2)) (q (w 0x21f43ce87f305c9 0x1fce383876e8f3b 0x21f63cd88b90e85 0x19345d7ca810e85) (w 0x2ece1bd83929763 0x16aa5dac3830749 0x75c2eb4bb78bea 0x2eee36586689773)))) (q (q (q (w 0xc5a5dec37b0759 0x1d72213c4270876 0x1e5c3ca4bbf95ba 0x1e5e1c381128f2b) (w 0x19125e0c3890e1d 0x29f42fe88cd15f6 0x218e44188629787 0x4240c84bc5902e)) (q (w 0x4be0978b26978f 0x2c9e21e871f0eb9 0x22b25e4c389062d 0x2f2e39085fd088e) (w 0x19325e6c291072d 0x2bcc3234bcf9502 0x2f4636189ce95e7 0x191a5e9c56d0c99))) (q (q (w 0x2bc43234bd5975e 0x2f66399831697af 0x16c45e2cbc50761 0x28425edc15b06f6) (w 0x1aac4c74bdd8d56 0x2f862fa8bda97bf 0x1f02535c15514d5 0x1e843e44be394fe)) (q (w 0x2af25f2c1a90f93 0x97424c8497085e 0x2fa62b9864a97cf 0x1e363c7878d0015) (w 0x1e3e1a9834d0921 0x8f25f5c6ab1339 0x1fc0d34bed83aa 0xb545e483bc97df))))))) (q (q (q (q (q (q (w 0xe0c1d04bf18516 0x20663d0881897e7 0x8425fac2cd062d 0x1e844064bf783aa) (w 0x20365d483068f43 0x1cfa3fdc7fb060d 0xb444e44ba98df2 0x21242864bf9932e)) (q (w 0x2fee20e83169093 0x108e21a8423062d 0x2ee221ac899112d 0x1f0244bc7310c4a) (w 0x28125fec8071176 0x30064cb8bff8d3e 0x210a601c32d0745 0x43c1c748439132))) (q (q (w 0x15b42b988e4980b 0x302605a8214980f 0x296a605c6ab1321 0x1b343354c0d8796) (w 0x30460a983b2981f 0x2a609c6fb0eb9 0x8f23c3c7890f0e 0x111c608478983a6)) (q (w 0x305622b848e9823 0x191a3fac8990fe9 0x2f142d74c1784a6 0x306e0ad837b1833) (w 0x2f6260ec1490b61 0x9942474bd98d7e 0x29ae1268a6a983f 0x30860a481150345)))) (q (q (q (w 0x24fa611c72b0ed1 0x2ff41cb4c2582aa 0x30a603e81a8984f 0x30ae4cc86ab1401) (w 0x68a616c37b0761 0x1a745f54c2f971e 0x30c634f8a3497d7 0x1c6a619c4b30a0d)) (q (w 0xf8438d43cb8796 0x16bc37f83b0986b 0x30e61ee871a986f 0x283a61dc4c10cd9) (w 0x217461b4c3d8d56 0x4840d4480f901e 0x2a6c355891c987f 0x1b414584a707ce))) (q (q (w 0xf9c35589a69883 0x31061bd8c4116ea 0xedc3878b7116d9 0x31044ea8b6d87ce) (w 0x1644036828b094e 0x1c7c1db870e96e3 0x16445b9871b16e2 0x19ec03684dd09c6)) (q (w 0x27621dbcb7f121e 0x13aa5b8ca1f17c2 0x1b414584a71702 0x83a621ca1b1883) (w 0xf9c38d4c4583a6 0x1364615cc2b188f 0x2f845ba89271886 0xedc5b8872106f6))))) (q (q (q (q (w 0x131415d890f16fe 0x237c1ba80f697c3 0x1c404082451322 0x15b427b864b0d56) (w 0x13645d589c9095a 0x131428785530a8e 0x310e43c883f13aa 0x248436084150e81)) (q (w 0x13ac25b8b810cd2 0xa2c25388b71886 0x2dfc487867b00da 0x2a6c4904b8193aa) (w 0x2edc2c486ff16ea 0x1c8426284a710ba 0x1a744e4485d9396 0x10544908c4109b2))) (q (q (w 0x2e044e78bd10e82 0xa2c42e87a3116e 0x2dfc5b8872100da 0x275426282bb121e) (w 0xedc5f089cb0bea 0x217605b80f4876f 0xe544eac6fb0e85 0x1e6c40388b91537)) (q (w 0x310426e8b9e9173 0xedc3bc89da96e3 0x1f1c5a383949703 0x1dc2ef88d0968f) (w 0x68c0d3864d0242 0x19342b68a1091a3 0x1e6c510887b09ba 0xe5437c88071836)))) (q (q (q (w 0x131408f841516ea 0x2b6c326479b86f6 0x28440ad856d101e 0x2dc427184d91442) (w 0xaec262879b126a 0x23423cdca4d121e 0x203c3d187bf10f2 0x306c0ad856d0b1a)) (q (w 0x138c26c8a211422 0x176449a8b710a6a 0xaec262879b0bc6 0x27f44c58a4b121e) (w 0x6741cb479b949a 0x19ac256829109ee 0x1b043618a3b1756 0x201441f88b70e7e))) (q (q (w 0x1be431f880f0f46 0x306c5ed815b0ada 0x138c26c8a211422 0x94c49a8b710a1e) (w 0x1de45648a4d0f36 0x13141db8b8106f6 0x2dfc487867b0576 0x16c4578864a833b)) (q (w 0x1e6e35589a8876f 0x1c6a3d1c5f5076d 0x20fe0ce880787a2 0x3002468c4c10b4d) (w 0x17d44d44adb97d6 0xe2c3874b819332 0x74c0894b9f8b2a 0x2f7c4d84bd18262)))))) (q (q (q (q (q (w 0x2f8626c8c39107e 0x24f411f8bc70481 0x2a5c122824d087a 0x17d42b685b10f46) (w 0x26ac0ad87791386 0xb440ce89b11366 0x243c03684c517c2 0x138c2a9854f1872)) (q (w 0x22123d1c71509b2 0x1684323811517ca 0x263c2db80850bd6 0x13ac2c883d50772) (w 0x178c5b6806d094e 0x26f45b8891f04a6 0x1c6c5b9883f1382 0x129c14584eb0b22))) (q (q (w 0x30e45bf890f0cf6 0x19ee03687a30e2a 0x191c2fa87791385 0x231c12985e310f2) (w 0x56c5b8880f123e 0x26ac4d989c1137a 0x243c26282bb033a 0x1e8c38a8c3916fe)) (q (w 0x1c6c1e8867b09ba 0x23044058a9a833b 0x1e8e1f4871a8cf7 0x5240db419d833a) (w 0x20fe1eb871a901f 0x3dc077852b0b05 0x26f61f5871a921f 0x284254dc6ab1391)))) (q (q (q (w 0x75c1074b6d8f36 0x10541248bd496e3 0x2f1e361873e96e7 0x2f8620384050e1d) (w 0x2f9636384130e81 0x21d2600caf10c89 0x37243ac50d159a 0x29c0e040dd86aa)) (q (w 0x306e37c85aa959b 0xe525fdc42917f5 0x1e0c5174c4195ca 0x19aa621c715033a) (w 0x312e3368c498a5a 0x141a626c5470ca1 0x1a7c5114c4f8072 0x1c543bc8c4298a3))) (q (q (w 0x314e2c885a29887 0x63262ac35501c1 0x2fea62bc01b002e 0x316624b849306da) (w 0x124c24c837308a5 0x1c1c19383a098b7 0x237a62ec32b0e9a 0x36411f4c5f8496)) (q (w 0x318e06780f698c3 0x1c5a632c6dd0eb1 0x19743404c678f06 0xd44194837698d3) (w 0x16d2635c4970926 0x183c2da4c6d8c2a 0x16642dc4c6f8b2e 0x16e2639c18118e3))))) (q (q (q (q (w 0x6044fb4c758b22 0x116430b876a98ef 0x21403f88e498f3 0x107c217831698f7) (w 0x31fe30f876a98fb 0xe82640c7c90341 0x320e1868385056a 0x3216035806d077d)) (q (w 0x2caa643c5510ddd 0x197433f4b2b894e 0x32141a982dc9913 0x5ec2dc83bf077a) (w 0x70401c83a486a7 0x182452f4c858276 0x126422a8c7c9917 0x4fc1d24c8d892e))) (q (q (w 0x32462bd8658991f 0x2da2649c22303fd 0xd4e1a98c9582f6 0x1d0264bc60f0ca5) (w 0x13143424c998d86 0x254a64ec6db1937 0x327e50f8a530c12 0x6ea650c149077d)) (q (w 0x168a651c1bf006e 0xec2d34ca58076 0x32a609f83a2994f 0x2af4655c34d092d) (w 0x2af2656c42917f6 0x32be249849906e6 0xdb4658c0cf06bd 0x10a45fd8cad157a)))) (q (q (q (w 0x1c1c1d14cad995e 0xaec26286809967 0x32de16a83ba996b 0x22ae3a18b791155) (w 0x16b45bcca77114d 0x32ee22783169973 0xeea65ec1d50811 0x1dec63c4cbf88b2)) (q (w 0x3306054850498f3 0x2d0a661c1d5041d 0x1843404b43869e 0xea41c28b42998b) (w 0x168a663c4990746 0xec3364cc9827e 0x3336237848e9997 0xe82667c48518c5))) (q (q (w 0x1c2c1d24cd18e16 0x3356294865899a7 0x16ea3cac7950015 0x32ac1dd4cd78c1e) (w 0x32407b4cab88aa 0x118e234846299b3 0xeea66dc2b10749 0x13842824cdd86ae)) (q (w 0x300e60183a499bf 0x3386007800d0329 0x119c1e083550481 0xd361a683c099c7) (w 0x852672c46314b5 0x116452d4ce7807e 0x156e068855a99d3 0xe942d184b70569)))))))) (q (q (q (q (q (q (q (w 0x64c00a818e99d7 0x9a455e8496831f 0x32561d58c948327 0x33b6144828d191d) (w 0xc5a677c35117b1 0x28fa678c4310842 0xd446114cf38d26 0x1c1c3b44cf599e2)) (q (w 0x11541a6849699ef 0x33e622b83c0869b 0x1f7a67dc32b0cd5 0x2e2c52e47df9062) (w 0x33f6390875a9717 0x1c7c1d7843d0ed5 0x5cc5744cff8df6 0x1c0c3374d018706))) (q (q (w 0x1ae43a6466f8e96 0x124c1d18cc70e0e 0xe1c0ca4cc7885a 0x182452e4d038706) (w 0xfc19782b49a0b 0x2a262ac8a88807f 0x3152536c04114d9 0x19406e4c5580ca)) (q (w 0xfe144803e81bb 0x1cda1c7c28d071d 0x1aec37546bf8d7e 0x13be25384ee8dd7) (w 0x13b2376c6bb0dd9 0x12ac32f44ed894e 0x13ae25384ea8cbf 0xb6a261c4a50985)))) (q (q (q (w 0xa2c16e42db8516 0x1bbe35d86ee85bb 0x1b5a369c6b90da5 0x1ae436c46d78d72) (w 0x1b5635c86d48db3 0xaca15ac2890569 0xa2415b42b38512 0xae614482b8856f)) (q (w 0x33a2202c4051809 0xf246804737878a 0x2d0e1448b42980b 0x29ca35dc6bb190d) (w 0xa0c1634a73826e 0x12be24e84ae858f 0x12c22c7c4a10b1d 0x127c26a449d893a))) (q (q (w 0x134e24f84d28963 0xa7a26ac6b50cb5 0x60c59c429f8502 0x2ce60498b628cb7) (w 0x1c6a5b1c98d16d5 0x10dc62e4b6b87aa 0x2eb635c8bac98bb 0x32ba18ac3151905)) (q (w 0x129c5a84c8384ca 0x14fe302853e96a3 0x33d25b9c5e316e5 0x9946564c87890a) (w 0xd4e1d58352995b 0x2a1a079c01901e5 0x1e4c0054a878502 0x1e2e3c5800a8f27))))) (q (q (q (q (w 0xca005c7910015 0x1ec407f40338f32 0x3fe3d980fe8f23 0xc1a3ccc7f7060d) (w 0x1ff418347b18ff2 0xfee40d83fa860f 0x14323d9c8450a19 0x212c28647f7908e)) (q (w 0x1ff6426850c8ff3 0x1492286c84f0a19 0x2144292481b90a6 0x151642a85448a4b) (w 0x163a422c8590b1d 0x215c2c7484790b6 0x212e43385cc8b1f 0x1732426c8690b99))) (q (q (w 0x222426a45cd90d6 0x214644584d4909f 0x1c0226ac88709a9 0x228c3804853913e) (w 0x1c06450870090ab 0x15123c8c8c70f21 0x231c4254545918e 0x213645d884c9097)) (q (w 0x1eb2429c8bb10a5 0x226440d47ad9132 0x1f1e44187c69037 0x3fa3eec8830fb9) (w 0x20c43ed40ff9106 0x1ebe41887ae8fb7 0x20921fdc83107f5 0x22cc3cc48259166)))) (q (q (q (w 0x1ece45987b28f33 0x13522c7c8b30b1d 0x22d43c544d59166 0x1ec645a87b08f17) (w 0x1eda3fbc8b50fed 0x22943f347b7914a 0x1fb645287ec8fcf 0x20e2418c8a51069)) (q (w 0x22944474835914a 0x211645288449073 0x2a427c8a5109d 0x2244183400b9122) (w 0x1fe644887f8860f 0x1f423d5c8770f55 0x21dc3f147d190ee 0x20ee43b883a8fc7))) (q (q (w 0x1e4a42bc87710e1 0x21dc3fe479390ee 0x1f4e41787d28ffb 0x1ea23d3c82f0f4d) (w 0x12a400f47a9905e 0x1296252801e8953 0x7a417c963003d 0x126c00f485993e6)) (q (w 0x129e253801e8937 0x7a255c4ab003d 0x145c00f45118a22 0x216e4ca801e8a2f) (w 0x7a433c9eb003d 0x27ec00f486993be 0x21c64ff801e90d7 0x7a43bc9e3003d)))))) (q (q (q (q (q (w 0x27bc00f4883938e 0x22264f3801e910f 0x7a445c9af003d 0x7428c401f91c6) (w 0x223e4b38518803b 0x1462009c0130a31 0x260444740198032 0x197e147865e8a33)) (q (w 0x20ba202c28d0809 0x25fc42c482f84fe 0x126e4b2849a90b3 0x196a255c28f0955) (w 0xa1c428465b879a 0x135614384d490a3 0x216a427c287109d 0x25dc433485b92b2))) (q (q (w 0x21a64b5886890cf 0x21c2435c98910d5 0x25bc43b4871931a 0x220e4b0888290ef) (w 0x2222443c97b110d 0x2574445488992e6 0x7e46c801e9117 0x321a447cbf10781)) (q (w 0x34079447188e2 0x165425c84a881e7 0x2032448c5a10b4e 0xa54406c37f06fa) (w 0x141a44cc39b072a 0xe415a489f896e 0x27da450c3a51806 0x291c0098019003a)))) (q (q (q (w 0x5dc0b684a49147 0x5dc0b689f6914b 0x233c40c83ae9167 0xdec2238c8b116b) (w 0x186c00c48bb82c6 0xcd43a748c78c22 0x1c14471c6d711b3 0x2a7c2d085a70a5a)) (q (w 0xbdc19382b892c7 0x25fe1698b3912cf 0xe924c0c4471545 0xef24cac2a9070e) (w 0x4f442d49af88c6 0x132c3c649c7825a 0x277e2d685b10b1a 0x5dc45284a70a05))) (q (q (w 0xa9c1d249e382da 0x27ae34d89b693cf 0x273a4f7c69b1475 0x1a9c50249f38d36) (w 0x1a6c51c49fb8d36 0x238e471874a93ff 0x2b1454fc5950949 0x14b44714bf18b4e)) (q (w 0x1a844db4c878b3e 0x31045514caf9362 0x5b442d4ce986f6 0x5b44454cf582ee) (w 0xb4433f4d0182ee 0x33be1948cee9a0f 0x11c4684c45d092d 0xdcc65d447199e2))))) (q (q (q (q (w 0x32ee24c849306da 0xdb4685c455092d 0x124a686ccbb19e2 0xd64077447188e2) (w 0x10c1d04d0f869e 0xc5c18a83851a23 0x12642498c5d069e 0xfc10a4315998e)) (q (w 0xcac59e403f8752 0x1daa59ec7530e9e 0x10b418a4c5d8e56 0x10c19882b4862b) (w 0x1d3c38383a10746 0xdb418b4d138ea6 0x5343c64d1586e6 0x158c2b4850c9a2f))) (q (q (w 0x346e2f886469a33 0x2ee268ec3851979 0x347e39686230b2e 0x23ba690c08d13ed) (w 0x348e4c28a471a2a 0x5a60b4800b0f79 0x191a3dec0c91105 0xe041d74d2595ba)) (q (w 0x34a634f8a369a4f 0x17bc3234d2b8d52 0x276c22f893e9a5b 0x115c22c89549a5f) (w 0x117c4a84d2f9a5e 0x34ce31088a29a63 0x1d3a69ac6ff075d 0x3241204d378e5e)))) (q (q (q (w 0x18ac22f8c5c9a73 0x2c3dc4d3b8eea 0x34b62ed8d2c8f73 0x168269ec52f017d) (w 0x35062c88d3f8286 0x350e22385fd0ebd 0x351609981450935 0x16826a3c4d714e9)) (q (w 0x188c4514d49828a 0x45c3c94d4b8c52 0x353e15f83b09a9b 0x2934009801910e1) (w 0x2d404c80f89aa3 0x35563ba8c5c9aa7 0x125266cc08d19b1 0x15dc07c4d5788be))) (q (q (w 0x356605a80990026 0x3246adc0b701dd 0x357e1e283bc9abb 0x1d726b0c5690c99) (w 0x55c68b4d638882 0x9c412e88d49a2f 0x359e0a983ae9acb 0x1efa585c1851615)) (q (w 0x8a26b4c75d154e 0x2a526b5c8cf0fbe 0x221443c8819154e 0x1adc3a08a48952b) (w 0x1c8464c4d6d8d62 0x1ecc40e84189adf 0x1134183882a8833 0x1adc39f4d7187e2))))))) (q (q (q (q (q (q (w 0x35d60c28b489ae7 0x27da6bbc7250e85 0x27da6bccd5319b2 0x31da6bdc17f030a) (w 0xd043af4c778312 0x9746ab4341867e 0x35f627280189aaf 0xe8a6bfc4dd0b69)) (q (w 0x32c26c0c383078a 0x61c5c44cb188ce 0xcfc19e83b29b07 0xcfe3588d72867b) (w 0x3602093c7b9024d 0x1f2445847b9885a 0x36162af88489ae7 0x361e1e2842d17e5))) (q (q (w 0x1d626c4c4590921 0x19f26c5c6b70d66 0x14e43ac4d8d89ba 0x357a29cc5f90c96) (w 0x11c2524d5f8706 0x7400c88669b1f 0x164457e4d918026 0x365617083b09b27)) (q (w 0x363a6cbc43d0eb9 0x1ca43ad4d8f8512 0x366e0a983b09b33 0x21da6cec01d094d) (w 0x286c00e80130032 0x367e3518a149437 0x35e26d0caa70eb9 0x1c0c3b74d7984b6)))) (q (q (q (w 0x31de63b85b69b47 0xe1c0998c0319d5 0x6242dc4ceb9562 0x16442de4da589be) (w 0x36a639787509b4f 0x36ae6bd8d4b0b75 0x1db26d6c7050b3d 0x50c6c04daf88be)) (q (w 0x146c4514db18856 0x35fe2c88d7e9b67 0x14126dac6db0eb1 0x204c53e4db789ba) (w 0x1682608cc111b73 0x349452e4dbb8266 0x36f63908bd49a4b 0x19f26dfc0130985))) (q (q (w 0x17bc3fe4dc18e06 0x17bc4244dc38bf2 0x746a84dc58bf2 0x45459a4a4d949a) (w 0x284431589449aa3 0x372636d875e9b8f 0x2ffa6e5c7c7033d 0xd6c5fd4bff8d56)) (q (w 0x9946418cad18b2 0xa3414483a0995b 0x373e3e1864a9b9b 0x137c6ce4dd18352) (w 0x1a7c5184d9d89ae 0x375634f8a3a9ba7 0x16d2558c5911561 0x14126ebc4d70c52))))) (q (q (q (q (w 0x2642824dd9811a 0x19f41ab82da9bb7 0x1af432f4ddd8d02 0x141401d84fc8cbf) (w 0x378609985a29bbf 0x13fa688cd110745 0x16642544de380ba 0x191c56e87589bcb)) (q (w 0x37a661c8d2a9bcf 0x8526f5c7210eb1 0x3240774ded8172 0x37c60a989469bdf) (w 0x130a6f9c54b0ddd 0xb141d84df58a5a 0x1ffc3fd87931a2e 0x37e63cf86469bef))) (q (q (w 0x37ee07b803501e9 0xeea6fec5fb0c95 0x18842da4dff8592 0x19f4621867e9c03) (w 0x4240f34c438eaa 0xad625b82b49c07 0x381612985e31505 0x95c703c56f0c95)) (q (w 0x3dc01a80be9c13 0x4f40e0403581ea 0x38362ba86569c17 0x1df438c4e0f8c3a) (w 0x384e3bb87189c23 0x13ba70ac12d0375 0x24442d4e178a9e 0x27409d81c09c33)))) (q (q (q (w 0x331e3c08cc69c37 0x38760b5817110b5 0x11c270fc5eb0b55 0x1c34664447188b2) (w 0x3886642803b1993 0x216a662c05f1989 0x1de438c4e238076 0x389e54086489c4b)) (q (w 0x16b2714c6f90b59 0x2672578c64715e2 0x1c845b94e2b8d36 0x21f44644b738bfa) (w 0x178c20a8a5d0e42 0x38be37c8bd49c5b 0x308a718c77508e1 0x2540e04c238eea))) (q (q (w 0x8ea71ac1351c67 0x1dfc38c4e37819e 0x38ee04884a89c73 0x16e42db854f09d9) (w 0x38fe0b881be9c7b 0x1d7a720c08904be 0x1740e04e438dba 0x1be45784e458376)) (q (w 0x12e415a4e4797aa 0x3926669866c856b 0x1d425e7cbcf0e89 0x67433f4e4b8d9a) (w 0x1974335419d8cfa 0x393e32e86689c9b 0x216a66ec35b19b9 0x169a728c17d0306)))))) (q (q (q (q (q (w 0x4cc42d4e53856a 0x13242d84e55828a 0x1b9467b8cbe9caf 0x10cc5614cf785aa) (w 0x404034885a9cb3 0x191a72dc3bd0776 0x19740ce4bbf977e 0x397e36f87589cbb)) (q (w 0x277c0a781590f29 0x1242730c8490a1a 0x14fc2a24e638656 0x2a9c53b86df098e) (w 0x15162c8859e8a7f 0x39961328d15091d 0x167a733c7790ed5 0x9ec6864e69896e))) (q (q (w 0x8c411b820c9a1b 0x39b62c58af09cd7 0x1d6a737c5d90bda 0xeb2738c7211582) (w 0x16ba739c283050a 0x2de43894e7582b6 0x127c73cce751cef 0x1a6c4f44e7b8942)) (q (w 0x27f439089f89cfb 0x194c73fc77b0f02 0x1c4c53c88a69d03 0x1c3a742c3af1d07) (w 0x1142d04e878cba 0x26c5c84e898b3e 0x3a2e129864c9723 0x20417c837511c1)))) (q (q (q (w 0xe1c6c74e8d80e2 0x68a6c7c3a90746 0x3a461298e8f823e 0xf840d380851325) (w 0x3a56081849a9d27 0x3a5e2e98e890b42 0x3a5274cc6db1cb9 0x93c5f44e95827a)) (q (w 0x17dc1248af09d37 0x3a7e45387129d3b 0x12847408ea1913a 0x39ec4f04ea38946) (w 0x50425c85a69d4b 0x117c0a989409d4f 0x1c844fe876b19fe 0x3aae25b89dc9d53))) (q (q (w 0x1a844f44ead93d2 0x3ac65ae87129d5f 0x2aaa759c6a713b9 0x16ba555c4a1093e) (w 0x128424f81491cee 0x1b8c26c867c9d6b 0x3ae673b85aa9d6f 0x3aee1c2838703c9)) (q (w 0x128424f8e77176d 0x3af635689dc9cef 0x18546264ebf9326 0x18542ba8650989b) (w 0x128424f85ae9d83 0x3b1635689929d87 0x1db2763c1110b41 0x4c24d4ec98c36))))) (q (q (q (q (w 0x12dc7594ecb803a 0x10ac0f24ecd8b46 0x1a8c4c94ecf87fe 0x3b4e45787129da3) (w 0x2aaa76ac2610375 0x78a5bcc71316f2 0x3af276bc26d04c2 0x3b5c0dc8ed9813a)) (q (w 0x19746ee4ed78936 0x27744f689e909ba 0x264c35686970d46 0x3b7619882b29db7) (w 0x3aaa76fc6a91325 0x444755c5a30d5a 0x16bc4f481491dae 0x127c4538a770d46))) (q (q (w 0x1d4a76bce950942 0xf9476a4ee18866 0x264c4a081491dab 0x127c76b8aab0b5e) (w 0x3a544538a770942 0x3b5c59a89e09daf 0x1b8c3424ed79d2a 0x3a0630b8e809dc7)) (q (w 0x2712772c4330e9d 0x3b2a76bce971dae 0x194c2d385270a92 0x3b9e4f882790cb2) (w 0xea276bced70e25 0x3b42774c2a907b2 0x12dc2d14eeb87b2 0x277415a85a29ddb)))) (q (q (q (w 0x126c08889930d5a 0x39f415882ad0552 0x3b3c77583a89ddf 0x1a244f44eeb93d2) (w 0x3bc457e89ec9de3 0x42475789dd1d4a 0xe9a775ceeb0222 0x3bc638685991d9e)) (q (w 0x3bac7678ee91db5 0x240c4e28e971dde 0x3aac4c94ecf9dae 0x3b3c08783a507b2) (w 0x3a5c7778eeb1de2 0x3a9476b8903138a 0x35144e28ed71206 0x42411b818a821f))) (q (q (w 0x27744f68d7f15fa 0x164476b86a10d12 0x3b5c4818e7b13c2 0x1d32350c9e9138a) (w 0x3aae366872b0862 0x1682767c3ff0e9d 0x1d3c1ff81e50206 0x3b6e73d89e10b22)) (q (w 0x3a82775c8a90e25 0x3bbe25184a10e3e 0x3b6a778c7e7053d 0x27b276dc37b1dde) (w 0x277457e8eef8d1e 0x1f240d186a70292 0x279412987131162 0x248c08f8edb0f02))))))))) (q (q (q (q (q (q (q (q (w 0x3b6e73d89e10b22 0x40c779c1410935 0x164476d85a11deb 0x3da76dce7b13c2) (w 0x16447664ef784e2 0x3b3673d89e11dea 0x47c20a8b310729 0x3b6c4fc8ecd1246)) (q (w 0x43c4d6837b0d42 0x271476b89031d2e 0x1a862608c52821f 0xaa4766c65d1729) (w 0x3b6e25b86709daf 0x3a2277cc7a10729 0x2a3c0d14efb8b22 0x27d2547c15b1cea))) (q (q (w 0x16e277ec10f16fe 0x7fa77fc5b70a9e 0xe523ebc3950fae 0xf741d14f01900a) (w 0x3c161bd8d669e07 0xdec20a811f0fad 0x21474689928faf 0x264a746c1a71d26)) (q (w 0x12e402482a705c6 0x27742d081110952 0x1c44b282bb1d1a 0x2bc0ad87c9034e) (w 0x39d443287db0402 0x2cd44f0849f0942 0x70c3eb89ad1a8a 0x279412989f90bc6)))) (q (q (q (w 0x275460c42019246 0x217c53f815b0402 0x278424f84a11cea 0x1f5c4d68d45166a) (w 0x248c4f285e304a6 0x3c0a100c1c313f2 0x3514100840b1d76 0x178c0e187d7135a)) (q (w 0x248c4f2825313f2 0x6f411681c08403 0x27a23ebc3eb0136 0x1f5c4c9869f11a2) (w 0x168408884a903c6 0x259410089031d2a 0x1c6c1f389928223 0x12e44ee89e90d4a))) (q (q (w 0x126c77a85a70982 0x43c4fa8efd0222 0x3bd476389c51d2e 0x27d474b89c50222) (w 0x1252088cefd021e 0x100c3b542019a2a 0x56c2d94407880e 0x3c123ebc4a1093e)) (q (w 0x18644a089d5888e 0x218c40c87d713c2 0x12841bd870110aa 0x1f5e2f587210946) (w 0x195242ac3dd0e39 0xdec3804d4584ea 0x1c0639084a30942 0x1c52746c4b70b4d))))) (q (q (q (q (w 0x3a564fa8e938f06 0x1c52087c111021e 0x16442da41118eee 0x16d403585b68eef) (w 0x3aee29686d69d2f 0x205a763c5911d2d 0x1a4c4c947dd8fba 0x1bba77ac71b07ce)) (q (w 0x1a0433e82d70aaa 0x3c1e2a480189dfb 0x277404985051682 0x27a434f869d1326) (w 0x27c42e88efd0cba 0x1c2474b4f0989d2 0x3c243b187149e17 0x13a434086831e16))) (q (q (w 0x16ec3b18df29e13 0x1974282867d0e2a 0x1a7c35589e913ba 0xb5c02f82d31326) (w 0x1d8e2748f0900d2 0x16ec2a485970031 0x1a42828b410b72 0x6142de4f0980be)) (q (w 0x3bd43b189ec9e17 0x1a42dc4763821e 0x3c3636782b29deb 0x264a787c7790e29) (w 0x26b2788c3e70d56 0x1dfc1ee89f90e02 0x127c5db871b10c6 0x1a7c4f447018942)))) (q (q (q (w 0x3c566f985049e27 0x27f4380878313c9 0x1c064e28f0f0e2a 0x69a3b1c76313c2) (w 0x12dc3344f178102 0x3c6e3bf89f89e33 0xbe278ec37b0729 0x7fa78fc08f07ca)) (q (w 0x248c2f1841504aa 0x45409c89ad11c2 0x9040dc83db0192 0x17ac22f8261157e) (w 0x3b0c2d589410292 0x229c3ed8a771556 0x128424f87131162 0x27e473d89030122))) (q (q (w 0x70c73b89fd0eea 0x1d8c4fa810f1d66 0x18a400c4e77938a 0x3c8e2c88b069e43) (w 0x62792c25717d1 0x27c42e886291e46 0x16447344f279616 0x27d4795ce7d1e53)) (q (w 0x3cbe25984fc9e5b 0x3cb64fa8f2d1d65 0x2782742c6fb1d09 0x39de3b18e771e5a) (w 0x792272c4e50b79 0x1682796c72f0baa 0x3cce2c88f318272 0x16ec2e88f2103c5)))))) (q (q (q (q (q (w 0x3acc00a84df1e46 0x3c860bc89f11e66 0x128c250837b1d41 0x2b162c88ac49d43) (w 0x1d3a79acabd091d 0x3c840874f378e0a 0x3afa790c76313ea 0x27e275fc091011e)) (q (w 0x1c7c20584150e9e 0x248c1bd8ea1072a 0x45409f8139135a 0x1e8413081710372) (w 0x3afe3898ebf1162 0x250279cc5d30b41 0x3c844f08ebf16f2 0x27143b189f5021e))) (q (q (w 0x2ce47774b799cee 0x2fa259cc3d906ea 0x2ce447082570f3e 0x2782470c6a713ba) (w 0x2ce625b8e7b0a8a 0x277447089931bd2 0x39a44f448e18d4e 0x1ab435189dd1d7f)) (q (w 0x15743224f218b22 0x1d3c4fc85050e76 0x4540a38395040e 0x1e84750871f06f6) (w 0x1c4c4578afb1162 0x137c0498b35135a 0x39ec4f08f211326 0x54006890311c2)))) (q (q (q (w 0x117c0f042079d66 0x101e72c8c5d080e 0x17f44a08f271d65 0x3aa44fc840713fa) (w 0x1c4c38f88b11032 0x101e2f580151d42 0x137c59a8c210b75 0x248c12986a713ba)) (q (w 0x1c4c45887c91a82 0x3a942f58407135a 0x2de40878903040e 0x27143b189f51cee) (w 0x219408f8ef8840f 0x5240b88ec31206 0x3542e882690482 0xdec0f281e108b6))) (q (q (w 0x26b420583ff19e2 0x25943c08b030e9e 0x81c4f289c513e2 0x43c00a8f2d1246) (w 0x29dc70f865283cb 0x101e250849f114e 0x1964329852d1e0d 0x1c143c0873b8e96)) (q (w 0x4e479c85a10b4e 0x79408789f104de 0x240a0f2c20713ca 0x128424f81e51cf2) (w 0x7964e2876313ea 0x19542de85291af9 0x17540f38619030a 0x1d3c00a87050e5e))))) (q (q (q (q (w 0x27c413a84330ea6 0x18640f141e78f02 0x9a432948e18ba2 0x3b3c0f04b798f02) (w 0x2384796878116f2 0x3a5a0f3c1e7002a 0x79c0874b798e0a 0x7944f0820713ca)) (q (w 0x8a43ee83ae83cb 0x8a666a875283cf 0x1f763c082790ca5 0x3b12610c6191615) (w 0x10544914cd5811e 0x26b41bd83950272 0x5e476189e09afb 0x4fc6be4e1f8292))) (q (q (w 0x387c08a88650f42 0x264c1f281bf0382 0x335613c8cd50d5a 0x78421e83ff0925) (w 0x6fc0a48171075e 0xf9476f41e1802a 0x1c844fe877b03c2 0xe544028a79113a)) (q (w 0x26b4491837b082a 0x128408a813f0272 0x277404882790946 0x15ec46341e199aa) (w 0x35f63bd8a650ca6 0x25044d688bb13fa 0x5e40b883db13c2 0x27c40f081b90382)))) (q (q (q (w 0x33544ee809104f2 0x335634d8ebe83c3 0x27940f08f2b031d 0x27d40f289f9040e) (w 0x387e4e2810f0ec6 0x387c11b8b0b1d49 0x81c4f281e11206 0x1d8c4fa81e513f2)) (q (w 0x3a9211bc9c5021e 0x23845854b5f96be 0x2d7c0f18e7b13c2 0x7844818015046e) (w 0x81c4f281e513f2 0x2714087876313ea 0x8de6108ea483c7 0x27f43eb8d411359))) (q (q (w 0x278426f8b0d0b76 0x23860f089031cf6 0x27f43eb857b0ca1 0x3b046be89ad0032) (w 0x27e413a89f11a82 0x1f5c2e98cd48faf 0x23840f08903031e 0x27940f289f903c6)) (q (w 0x27143b189f5040e 0x7844818237021e 0x81c4f281e513f2 0x2714087876313ea) (w 0x7863e38ed2821f 0x43c75941e3834e 0x3a32087c76313ea 0x98c4a041e5827e))))))) (q (q (q (q (q (q (w 0x127c73a8aab1206 0x16542d042078942 0x174e13c8902846f 0x1d8e4f880191d95) (w 0x3bb23ebc3370db1 0x197433648e18b2a 0x79459c8902961b 0x18743284b5f938a)) (q (w 0x2d7e5af8e7c99ab 0x3aca6bec7811605 0x3ccc4814b5f96be 0x25044fe84471e0a) (w 0x16ac4f086190c2e 0x22c4453881914ee 0x127c75185eb0e26 0x26b44e2837b0942))) (q (q (w 0x175a70fc27516be 0x1db273bc6110e62 0x1d8a73cc5490a96 0xe5473c8115173a) (w 0xcd4294840b08a6 0x27c44b28aa5161e 0x101c74089e08ec7 0xe5408f890304f2)) (q (w 0xdec3b189f9082a 0x3b9a203c8b10f42 0x240c2c982790e76 0x45408f85a70b42) (w 0x27e43a7840b072a 0x27c420389fd0e42 0x22c43d0871f06f6 0x174a203c7131d42)))) (q (q (q (w 0x27f44a084471e0a 0x81c4f086170c32 0x206420386590c9e 0x1c4c4538a771162) (w 0x3a8470f89231cfe 0x81e4e28b5f135a 0x1d2a203ce97094d 0x14a42e9c59f0e0a)) (q (w 0x98c31c473b8a4e 0x2d7e13c86588ec7 0x1b62103c2071d29 0x165c74b4e1f866a) (w 0x3a063be87149cff 0x1c6a38cc3e30e31 0x3bca74ac9dd1e22 0x35d47898eed0262))) (q (q (w 0x23242c88a7d1282 0xdec5ba88531246 0x240c4c989ad0e42 0xfa41f383dd13fa) (w 0x271425184a10ef2 0x278438a820713ca 0x1c0674a871b0e02 0x1a0274ac59915f9)) (q (w 0x3a8626e8ddd1e12 0x3c6a751cadf0ebd 0x3a82380c7150e02 0x2e407c4ea18cba) (w 0x3aa61bd8ab29d4b 0x277240fc7b7103d 0x27d44e286a71672 0x1c044fa8e7d0e02))))) (q (q (q (q (w 0x3ace34d89f49673 0x1d9a75fc4b709f9 0x126a3b3c54f0aa2 0x6e2760c17902de) (w 0x26c24d4ecb8122 0x17dc3234ecf811e 0x3b7e27685b49da7 0x27d2773c2d305ed)) (q (w 0x126a779c7010d4e 0x4f40968ec11692 0x277459c8903166a 0x83a5a4c5911de6) (w 0x98411e4ec18272 0x25040a485eb08be 0x2aac76185ab13fa 0x1c4c4538a77176e))) (q (q (w 0x271408784a1093e 0x81c4f28b391206 0x2782087c70113ea 0xd4a087c10f1692) (w 0x5ec57e80a7036a 0x140c26e8eee840f 0x1c06087883f13ea 0xe2c2cc82071dd9)) (q (w 0x43c38080910936 0x1c062cb85b6840f 0x27b41e986971325 0x43c04e850309ba) (w 0x2aae09e81bc938b 0x5ec103809d138a 0x81e087883f13ea 0xefc1e083891685)))) (q (q (q (w 0xb441e982f705f2 0x1a5435689ed1326 0x5ec4e2c10f13e2 0x2774087883f13ea) (w 0xe424d49f1840e 0x1c2c1c5805f0cda 0x2ce608783bd0782 0x2d2608783d31d89)) (q (w 0xb44767838b077d 0x1a5435689ed1326 0x43c0bd8b491d87 0x3b0e761810e9693) (w 0x81c4ee8b4913e1 0x81e087883f13ea 0x1c243368edd0cd1 0x2d261e7810e93e3))) (q (q (w 0x2f32762c13d0b4d 0x1c2c0de866d022a 0x11ac5748b3906f2 0x5242fb89fd1282) (w 0x29dc2d785ab176e 0x1c4c45888a70f42 0x2d2408784a1093e 0x2502574c20713c2)) (q (w 0x17d42fb89fd180a 0x2ba44d68eb9021e 0x81c4f084a1093e 0x264c0488ebc95d3) (w 0x279259ccecf0936 0x9e40df49e595d2 0x81c4f08b491d6a 0x4b459c420793ca)))))) (q (q (q (q (q (w 0x2d2413c81bb1946 0x264a4f2c20713ca 0x5b4767849b1db2 0x43c10389e500ba) (w 0x126e16882f6840f 0x6fa4f2c12d11c1 0x27d2574c1770122 0x2d241038b398e36)) (q (w 0x271676189c4840f 0x3aca5e6c7790d75 0x3ace10389e90e36 0xf5c1e98ed113e9) (w 0x81c4f4810f1d66 0x3ace22c83c0840f 0x1a8c4f682d11325 0x141a75ac10f0d12))) (q (q (w 0x1dcc5524eb9814e 0x3b0e16883be9d7b 0x2c22767c3790729 0x2d443404b099cc6) (w 0xefc4f689930e16 0x27a475a86890d46 0x27144ee84b70972 0x43c4b2871b13ea)) (q (w 0x1ab475649c5840e 0xf4c4fa89930d46 0x81c08789c507ae 0x27742608eae938b) (w 0x43c4e288a50972 0x2d2459c820712ca 0xaa409583a4840f 0x25960ee8408914b)))) (q (q (q (w 0xec24e2c09f05ed 0x119468e49e99532 0x16dc2748de49673 0xd443774b498b76) (w 0xaa41c283a096a3 0x2c561b48b149a3b 0x379621f84451645 0x2bd2731c0470565)) (q (w 0x15dc2ad4ead8cba 0xc5c2138da88ab7 0x15d42bd80189b53 0x56c54c83ae9d5f) (w 0xc5a75aca7714f2 0x1d3c3a5833507fa 0x4141ce838e9da3 0x3b661238e8e873b))) (q (q (w 0xf04031817301b5 0xe5206dc0dd079e 0x165c70040dd901a 0x1c8420a8b76901b) (w 0x15bc127864a96ef 0x125465e8b148adf 0x3806385870304ba 0x1f9c0b28d4f053d)) (q (w 0x3b763ff87fb0f26 0x1bb2777c3230e89 0xe4a376c35d0ab2 0x29fc5a284131dde) (w 0x32ae3838caa9ddf 0x29dc1d880590b5d 0x59445888a71032 0x3be629b84d29de7))))) (q (q (q (q (w 0x255a783c5f516c9 0x20ba784c3e10d3e 0x3c460dd8ca30252 0x3c440b58e35105d) (w 0x2f2c4af4e359c82 0x5d40bd89371e23 0x2fa2789c2850506 0x255c12783650f3a)) (q (w 0x20bc04a809b11ae 0xa0c5e5895f02da 0x1740388281050a 0x1e76789896d0bea) (w 0x255c3fa836505c9 0xec404d881505cb 0x5ac46b895f105e 0x1e7449b8e3502e6))) (q (q (w 0x7040a4807100ba 0xa14141826d0376 0xb9446b479d8502 0xec404a809b102a) (w 0x7044af882f00e2 0x9840b9816b02e2 0x52414082850506 0x20bc2438c8485cb)) (q (w 0x5dc0b68d810706 0xb9449b8bcb12be 0x24645cc895b0506 0xa0414287210f3a) (w 0x24dc6068f1085cb 0xb940dd826108f6 0x1e7448c8b9912b6 0x262c4b889870e42)))) (q (q (q (w 0x1de43c1877f07d2 0xb9614082850506 0x279a3cec5fd0c8d 0x5b441747f5828a) (w 0x35cc0d4481582ee 0x279e1a782f291af 0x6325ccc5890b41 0x32225e5c2cf0212)) (q (w 0x13140374c8585aa 0x360626e8c689913 0x16b271ac6a912ad 0x1fc0d44b019602) (w 0x3c4e009882e9e23 0x260a78dc70d0749 0x17ac6bf4f219c6a 0x25e476b89749e4f))) (q (q (w 0x1a9c347869b12d2 0x3b5e4c186a912ae 0xec2795c6ad12ad 0xab46074f2d82b6) (w 0x3cee2c88eec9e67 0xec279ec7091729 0x1c4c4c14f3f9d06 0x3d0e34d89749e83)) (q (w 0x16f27a2c6a91305 0x363233cc70f0cf2 0xa841794f478cba 0x3d2e61a89569e93) (w 0x3d3614282831e59 0x1d646328e9912f1 0x1c842fa87589e9f 0x3d4e3bc88549ea3)))))))) (q (q (q (q (q (q (q (w 0x2e547aac39f0b4d 0x1a4c25b89790cba 0xf84784895712ea 0x1aac7a54f098e36) (w 0x3d2c78489689e97 0x33ae2ca8cea9e13 0x347279ac2611e69 0x3b5a68ec3d9083a)) (q (w 0x105448c4ed79e12 0xa1408a81390732 0x3c2676b895b0502 0x3d2e35187a31305) (w 0x3d2c4ab83e51599 0x256c20a891904da 0x25a45a28f091dae 0x25a477689750726))) (q (q (w 0x3b5c4ad8281050a 0x13aa7a5cb451e12 0x3d6633f8f578aa2 0x3d6e0bb808f036d) (w 0xefc04d838b105d 0x3d6e1688f5b036e 0x1c727aec09b0381 0xa0c79f42e585ca)) (q (w 0x5240dd4f3f850a 0x9b417289831e7e 0xf9479589829e7f 0x3caa79fcf3f07d2) (w 0x3d744ab4f2b9eb6 0x25e479588150d5a 0x20561e7826d0d2a 0xf3c40a82e51305)))) (q (q (q (w 0x105448c8f3f12be 0xa047848f4b0726 0x256c4298589168a 0xb9614282871dae) (w 0x25a440aceed1e85 0x45414388530b12 0x2d1438d8983072e 0x3b5c4ad8281050a)) (q (w 0x3cae7ac8af49e13 0x1c6c4c186a71e11 0x25a477689749e13 0x260c08a86ad0d46) (w 0xf341e8839712ae 0x214c2c482811e12 0xa141438ed712b6 0x17d47a74f09968a))) (q (q (w 0x1c5c4ba87791316 0x25c279fc3e70d3a 0x3d041f38f3f18ce 0x319c355895698cf) (w 0x3bb434f897498cf 0x255c6238f409e7f 0x233c63389691e7e 0x45453c8819114e)) (q (w 0x257c0ad83970762 0x162417288f91e12 0xa04142828310a6 0x2d1476b895b050e) (w 0x319e1268ed285cb 0x20bc16984e10d01 0x25e44ba8b950556 0x1c242ca868f0d36))))) (q (q (q (q (w 0x205408a83969da7 0x256c14082851da6 0x311c4c148159dae 0x3c3c7a24815902a) (w 0x1c844c5881512ae 0x1a9c7878982902b 0x1c844c5881512d2 0x3d02172cb4505ca)) (q (w 0x205617288a907a2 0xa0c40a8f2d12bd 0x20561728811050a 0x23e41f283e91e41) (w 0xb947754815902a 0x3b4e294866885cb 0xb944c188150e35 0x20561c483ba85cb))) (q (q (w 0xe5a775c37505f1 0x1b5a784c713165e 0x3c22790c531066e 0x3b5c4ad8281050a) (w 0xf5e1eb8e109e13 0x3cb61728b7f130d 0xe4a79fc7050b49 0x7740894f459662)) (q (w 0x2c54417838d0b2a 0x6dc247809b011e 0x9844be827f07ca 0x1e841c9840b1c6a) (w 0x1c4c78488b1022a 0x3cb44c18281050a 0x24dc47c8ed712b6 0x318e1b58c6283bb)))) (q (q (q (w 0x10f40a4816303b9 0xa141418e730762 0xa0e7968f4083bb 0x77271acf370b41) (w 0x77679689831d06 0x1420d881f0249 0x1618282ff0012 0x262c49b826108e1)) (q (w 0x7cc32385f50bee 0x9fc1e7800503f2 0xb944c388f912fa 0x1e8457d8393072e) (w 0xa1414188b1115e 0x257c76b895b0502 0x152432c400983ba 0x6413c87dd03bb))) (q (q (w 0x1cb4417859f0a5a 0x1d3c09e812d0e0a 0x25f42058e350ea6 0xa1400489711e8a) (w 0x260c17289870502 0x23e476b895b1e5a 0xb943c089868013 0x17d432342838012)) (q (w 0x1dd40fc81f31316 0x161728987000a 0xa142c5872710a5 0x14742f441f3850e) (w 0x2bec002839283f3 0x1c4c45888af0f42 0x2414189711e12 0x3cb44c18281050a)))))) (q (q (q (q (q (w 0x29b2002ced712b6 0xcdc22b85a50402 0x1d4c0ea895f0e0a 0x8541078f4d0e9e) (w 0x22c448c88190866 0x3c243898115023e 0x3b5c4ad897d04fe 0x1e047968983000a)) (q (w 0x2613482e5130e 0x25e2100c609126e 0x1b6c36e87030cfa 0x16c4580874f098a) (w 0x246453b8aa70866 0x3c24389811f114e 0x3cb44c18ed712b6 0x80417289870f02))) (q (q (w 0x14004893702aa 0x20942258a628013 0x9340cc881d0b5a 0x3d341c986470836) (w 0x1e8453b8aa715f6 0x22c445388af1032 0x17d47848713023e 0xa04142800912e2)) (q (w 0xb94182830105fe 0x260c0028ed712b6 0x112c5b242019e5a 0x7e4325824d0332) (w 0x2074411882510ae 0xc1418082ff0836 0x256c08f85f505ca 0x1be45db427f9dae)))) (q (q (q (w 0xe4a141c5390a6e 0x2a9c57d8f4d04fe 0x20643d081f314ee 0x22c445488a7115e) (w 0xa041428f090e26 0x260c0028ed712b6 0x25c20f9c2011e5a 0x260a004c1f30012)) (q (w 0x3c4a0f9cf2d1662 0x164c2ca84e109b2 0x25a44bc8eed1d5a 0x8064be86a70d1e) (w 0x192a13fc3891979 0xbfe2f582878aba 0x257c7a186cb0401 0x20643548f4d12ae))) (q (q (w 0x102c3a887131162 0x7cc1cb8393022a 0x14004898b0e56 0xb944c38281050a) (w 0x3b5c4ad8f2d1306 0x16c464e8b00800b 0xf041dd81490e16 0xee463440098bea)) (q (w 0x25e46c984dd1d42 0x1a4c38d897512d2 0x25f416f869f0d56 0x255a0f9c00512da) (w 0x38e20f9c1f3188e 0xf947ae420187d2 0xa1632e8af68503 0x260a172c16f1d29))))) (q (q (q (q (w 0x130a0f9c1f31e12 0x1afc38743018a5e 0xc165f0840503ae 0x4540028b3512d9) (w 0x81c481400583e6 0x81e251884e83e7 0x1352238c4a310a1 0x14c43eb44a38946)) (q (w 0x14e63ba8eaa89ab 0x22923ebce7b03e5 0x6c675481d87be 0x208e006897e903f) (w 0x3432412c13f17e1 0x181429f482f8f02 0x213e1478e008a7f 0x18ce31985150c6d))) (q (q (w 0x36ea31bc3871039 0x24c411481d8b2a 0x11a62348cf69047 0x213a29fc5610a7d) (w 0x29447745618d7a 0x24c4fb484f934a 0x4046384851934a 0x23e614b8b32914b)) (q (w 0x3532481c2a11b0d 0x241248cc005023a 0x852041cc7b0106 0x255e3a989379e42) (w 0xe5a4adc4711139 0x1dcc5d2429d853a 0x25a61ea871692bf 0x27a24b6c52d0ea5)))) (q (q (q (w 0x19624b8ca7914ee 0x1b0c5e749758b02 0x23c25449798ada 0xa2438680391142) (w 0x25f60ad81a49143 0x36424bfc3511be5 0x53c2d64983946a 0x23c16782f6930f)) (q (w 0x2bde35189a89317 0xec25f8cb2b0b41 0x38ca638c15f0702 0x9e40e04c7b8276) (w 0x1fd43868e88993b 0x12942d247f587b6 0x17f42fb8a2099d7 0x251c2fa895499ef))) (q (q (w 0x1a9c5074cf799ee 0x4fc4508cea9a1b 0x1b9434148a18512 0x1d863b0870e9a9b) (w 0x364646985e311e1 0x24c26ddc6e50edd 0x111c5b24e018bc6 0x2282739c1630c12)) (q (w 0x1fd41ed82f91e3e 0xbb40e048a18552 0x207445042ed8906 0xbb609f83db05da) (w 0xe94450c70d0b41 0x33aa73dc3db027e 0xa243fa881d0952 0x39ec17481bd00d2))))))) (q (q (q (q (q (q (w 0xe8a3fac3db027e 0x4fc1ed8ceb9142 0xbb673d87f505da 0xf020eec1dd0ca5) (w 0x19123fac457079a 0x397a73dc5c30b8e 0x117c63f4e5f8df2 0x2b7e56f8c6498ff)) (q (w 0x1c4a2e3c5c7108d 0x11b463048479156 0x17403085ba9157 0x31be26e8c6e98c3) (w 0x3a0e39385ff0eb1 0x3a560aa86091601 0x3aae0aa86010b59 0x134a76bce850eb5))) (q (q (w 0x1814591483d907a 0x4a784c0050bfe 0x1d2a789c57f0af2 0x1692796c8e30d9a) (w 0x14743234f378e12 0x1444c4f418c96 0x1e1e00287869133 0x1e2a005c0050015)) (q (w 0x143ca478b800a 0x1e36002878c8f2b 0x1ffa3c9c0050f25 0x1440047ff800a) (w 0x1fee00287fa9003 0x1ec23ccc0050f31 0x1418347b1800a 0x277e00289de860f)))) (q (q (q (w 0x2c8a0b4c00502d1 0x140934b23800a 0x35c60028d70824f 0x37da68bc0051a2d) (w 0x147304df7800a 0x37960028de49cc3 0x3b7206ec00501b9 0x4d44fb4005800a)) (q (w 0x22cc1df41298252 0x1e4c3f882c69dbb 0x21be3fc886e9e87 0x3b3450b41f983f2) (w 0x341a7a2ca01142a 0x29c17d4d078cba 0x21c3c387a49e97 0xa7c3c987e88f4b))) (q (q (w 0x3d3e2fa875e9e9b 0x22227adc08f037d 0x28a400e80130032 0x3d763ca850c9453) (w 0x16662cc81810b6d 0x84e109822f0429 0xbca117c297072d 0x8527afc2f90072)) (q (w 0x2fd27b0c337066a 0x31840dc4bf58516 0x21b42f34f6382f2 0x13b42dd4f658f66) (w 0xbc7a644ed9692 0x19c27a6c393072a 0xf6c70d42af855e 0x59e3c581669ecf))))) (q (q (q (q (w 0x1a025f9c3c717e5 0x17b44244f6989d2 0xb245e44f6b8be6 0x336a5e4c3c1135e) (w 0x3b127b6c13b0792 0x56c1d74ec58972 0x5542d64f6f86f6 0xaec33f4f718c12)) (q (w 0x1af435c8f189ee7 0x3dde03084ea9eeb 0x1a0a7bcc1151635 0x363c6644f7b898a) (w 0x363e09f8e450746 0x3df633f806d0cf9 0x3dfe424883509a5 0x702785c4e91e15))) (q (q (w 0x2a327c0c1bf0202 0x92c0d34a8d8e42 0x282e7ba8a0a9f07 0x32727bac6c71645) (w 0x1f1c76c4f85827a 0x282e5058a349f0f 0x16c251ac15b12e1 0x1e5441e4f8982b6)) (q (w 0x3e2e390873e907b 0x30727c6c40b1add 0x1a1460ec3c3098a 0x3e46148866a9f1f) (w 0x3e4e1d886ff1ce9 0x398e3358e630cd1 0xc3e35e86b9061e 0x6da35cc20710a5)))) (q (q (q (w 0x57c2d646bd826a 0x5bc09681bc9f2b 0x11408184a69f2f 0xe0c1e48c8e808b) (w 0x2a9c60983ac991f 0xeb645888a71032 0x20640ad8d351ce9 0x34d64538a771162)) (q (w 0x2c8a7ccc3830775 0xf41074f9b8696 0xa9c17b403d8422 0x1b477a4f9d8136) (w 0x268c1878c309deb 0x1d02187c3dd07ce 0xc3c38d49a38e42 0x15b42fa8644861f))) (q (q (w 0x3e7e09c81ba9863 0x2a5c45aca991169 0x2e8e5d18c649f43 0xe527d1c8131519) (w 0x17d47c44fa58816 0x3e9e1be83929f13 0x16541c5817d17a1 0x3ea62c0865097a3)) (q (w 0xafe3fd82bf0f19 0x191c32585d91a31 0x53c0ac87949f57 0x1c9420787409f5b) (w 0x3ec62b18b229f5f 0x282a7d9c72118c9 0x305a505c69b0d4e 0xf3424b4c178bc6)))))) (q (q (q (q (q (w 0x1440278f929f6b 0x1ec43f54f9382b6 0x115c7da4fb7858e 0xc3c5058a469f6b) (w 0x282e01d81c0861f 0x2342523c7811dc1 0x13e433848d18282 0x3b8615d83b289f3)) (q (w 0x1e327dcc0410429 0x1ed40924fbb82ca 0x15b432247878f0e 0x3e7e1368f9e8f6b) (w 0x3ef603a81590349 0x37aa7dfc31f0ffd 0x3f0630285ab0a7a 0x3dc2a980c909dd))) (q (q (w 0x209c2264fc38a02 0x10b43c08d129f8b 0x3f1e22f8d549a27 0x1d627e4c2bb0d01) (w 0x1d027e5c7510e3e 0x9d44a44fcd8e4a 0x75411d4fcf84ba 0x106c18388209fa3)) (q (w 0x20861a5844a8837 0xf6c09b842b007d 0x4de6e48682807f 0x12626e4c3cf1d65) (w 0xfa759c42d0f02 0x11641de403f84da 0xb643404fd3879e 0x1d3c59384929fab)))) (q (q (q (w 0x11541458316964f 0xc3c1de83bf089e 0x1adc35a889c9faf 0x358e3948d628d6b) (w 0xa5c1bd8293150d 0x3f6e064806e9fb3 0x3f7639483f10eb9 0x6ea7efc4331241)) (q (w 0x3f8e13c8fe1879e 0x31a7d3c40f1f4d 0xf6c1d440c78692 0x9042ac876e8693) (w 0x355622c8d549fcb 0xeea7f3c781145d 0x3f9a7f4c28d0516 0x10441cd4fe78eea))) (q (q (w 0x57c07f4feb8526 0xb043ab895a9fdb 0x1daa3abc3b1075e 0xf3c65f495b88b2) (w 0x349e0af8d269fdf 0x114a7f8c6cd0565 0xc3c18b4453861e 0x3ce18780f2862f)) (q (w 0x223a55ec30f1579 0xc3c5f3488f861e 0x109e187842697cf 0x2eaa211c30f0845) (w 0xc3c5fd4bab861e 0x31f61878c7c97f7 0x2d0a646c30f1919 0xc3c2314b43861e))))) (q (q (q (q (w 0x320e1878c8288c7 0x33c20c9c30f0325 0xc3c2124cf1861e 0x33961878ce4884b) (w 0x26ba62cc30f18b1 0xc3c00949af861e 0xc5618783148027 0x316a65dc30f1975)) (q (w 0xc3c59e4c5b861e 0x34561878d14967b 0x7200cc30f0031 0xc3c463401d861e) (w 0x35661878d58918f 0x32b26dfc30f1b7d 0xc3c7184cad861e 0x36761878d9c9c63))) (q (q (w 0x20ba732c30f1cc9 0xc3c768482f861e 0x2c561878b149da3 0x3aba750c30f1d41) (w 0xc3c6d44eaf861e 0x3c4e1878f129b53 0x2fd279ac30f1e69 0xc3c5e44bf5861e)) (q (w 0x24f47e389c2861f 0x3f1e19f8a489793 0x59e0f980fd02cd 0xef27f9c0131115) (w 0xe0c0b98ff588ae 0x3fe60c183c09fef 0x1b5a7f7cfef1105 0x8543a885311ec2)))) (q (q (q (w 0x4c00e88829ff7 0x3ffe00e886a9ffb 0x4006132825d11a5 0x114a801c37b1de5) (w 0xaa472450058852 0x24a413489169c93 0x647f94fcf9f9e 0xdbc2294ff3803a)) (q (w 0x3fba803c4930932 0xa3400880170516 0x2c542474fef8036 0x108458a5009957a) (w 0x4c00e885aa017 0x114c58a8496a01b 0x401c2188421201f 0x98458850118eea))) (q (q (w 0x3cd415282fa9623 0xda459e4f3587ca 0x3ace2168eb32027 0x1264249844f1629) (w 0x33c458a8d0aa02b 0x2f2a685d0150842 0xe2420483bb045a 0xe4a116c30f062e)) (q (w 0x647ff44098df6 0x10243a14bcb8026 0x2dc05c86d69fff 0x140280bc2150ea2) (w 0x36ea80cc57709b2 0x315c1df4dbb88da 0x10bc8074c578516 0x107e3bd9007083e)))))))))) (q (q (q (q (q (q (q (w 0x69a807c0cf01dd 0x5dc59b501b80e6 0x40760aa8ed8966f 0xc5a7f7cfef1c61) (w 0x83c05b901f83aa 0x24fa810c427042a 0xaa45f9502384d2 0x119c230831697e7)) (q (w 0x3ed68058fb488c3 0x12441b4836f0459 0x1d9c277422d88b2 0xc3e231830e8ecf) (w 0x38c074831d0165 0x3a60aa89168167 0x213218ec5290a01 0xe2c761484d8e46))) (q (q (w 0x403600c900ca017 0x647fe50259922 0x409e22783169ffb 0xc5a814c3831d85) (w 0x2bd2661c4271986 0xb1a815cec30e16 0x31c4693902d8686 0x40c6031823ca05f)) (q (w 0x402610781d52011 0x2732819c48f06de 0x1e047595023a046 0xa246c389889d67) (w 0x3ed67da9014a06b 0x32ce2168cb31605 0x3ed63c082691f69 0xaa468e8b1505f5)))) (q (q (q (w 0x40e61b78abca06f 0x10c42108b150325 0x409e22a90268327 0x2222759cdcd1d65) (w 0x1d6a81dc17d0306 0x1aec683503d8dc2 0x18747f9503f9d5a 0xc8c1c950418c26)) (q (w 0x3d7c15c82f2a087 0x411e3f68848a08b 0x4054646836918f9 0x60c0be89f6a02b) (w 0x3d667ac8680a093 0x122825c6bb0cfd 0xd6c35d404989aa 0x40ac7618a8b0782))) (q (q (w 0x22cc672502b85a2 0x4136124895099cb 0x413e1c18c031fad 0xbe2828d02716a5) (w 0x3a644dc4f779eee 0x303a74ccc650eb2 0x5c44fb5053854a 0x15fc451505582d6)) (q (w 0x2f6459c50578af2 0x56c0d14b39862e 0x416e30e88a2a0b3 0x23ba82ec25711dd) (w 0x213c506505f81ee 0x35760458d5ca0c3 0x123a831cbd31419 0x3314773506584e2))))) (q (q (q (q (w 0x41a60b58882a0cf 0x252a835c08f10e1 0x1b62836c86702d6 0x41c6335906f8a5a) (w 0x14a432c87630c9d 0x238c3a5850f0a26 0x1d6c36d867e8ec7 0x41be19a906ea0e7)) (q (w 0xea41c282a1062d 0xdc46ae50758746 0x158c26683b69abb 0x93457850778be6) (w 0x3dd63628f74a0f3 0x41e283dc45f1ccd 0x10cc48f50798bee 0xd1e1a3875aa0fb))) (q (q (w 0x3d0a83fc6e90edd 0x9d480a5081809e 0x257e371895ea107 0x4216308861b1145) (w 0x1a0a843c4c50b55 0x1bb43f950898db6 0x422e37184ea8fe7 0x423612086ed0edd)) (q (w 0x423e15584bb0ce1 0xbd23f9c7f30481 0x228a67dc2a519f6 0x423a848c5750af6) (w 0x12615584bb0092 0x1b62849c7091755 0x5c483450959ec2 0x5c40b58870a0d3)))) (q (q (q (w 0x42665fe81a2a12f 0x426e0be818310d5 0x8d68198235041d 0xec4819c3431ae1) (w 0x27da84fcf6f213b 0x300452a50a18716 0x15cc3264a558ada 0x11e440a4c0184ae)) (q (w 0x11945f650a3962a 0x119e23383c288cb 0x420a5f6c24b11dd 0x18444515083879a) (w 0x429e0eb820ca14b 0x107a854c4132065 0x31f424c441f84ea 0x3d7c15c50ab84da))) (q (q (w 0x42be7e78492a15b 0x3d7626884cd1eb9 0xc5a844c4c52111 0x28aa858c37106d6) (w 0x1ce457187810bea 0x25441ba8c14a167 0x91412b824d11de 0x134460c4c15879a)) (q (w 0x13ac3424c19858a 0x28ac6488a0ca16b 0x42e62058214a16f 0x294285dc0791f59) (w 0x42f62f586091aaa 0xfc420dc31f0835 0x342c395822ca17f 0x5c4438422d879a)))))) (q (q (q (q (q (w 0x430e3df81a2a183 0x2f9c81cd0390925 0x36d40ce50c584ba 0x40e681c8498a18f) (w 0x40e20c9c2690326 0xa547ec503984d2 0x2f165e285ac9fb3 0x2cf260cc1651831)) (q (w 0x106c1cb50c9869e 0x19c275441b872a 0x433629c8452a197 0x324436b50cf8ed6) (w 0x1da42aa8c5ca1a3 0x3d5c6ee4c5d8e56 0x434e1ab8c689eaf 0x2cf25f7c25717dd))) (q (q (w 0x3c4286ac49506da 0x2fa43e18f1184ae 0x408c32950d784ae 0x436e205839aa1b3) (w 0x32ec24b84211a29 0x24fa86ec45704ca 0x3ff286fd0231c1e 0x24fc86f90d90c26)) (q (w 0x3fac44c50d99922 0xf741e889aa9133 0x437e5fe81a49fd7 0x2c8a35ec09d0d79) (w 0x3fc433650e18dc2 0x1a7451b4ff18cd2 0x12ec158866ca1c7 0x439e0348680a1cb)))) (q (q (q (w 0x265a874c6a91c55 0x1aa448e50eb8d52 0x2d6c58a82f8a1db 0x2bde57b8a3aa1df) (w 0x308a878c6a91351 0x1a6c5114c238dca 0x25ac0538b5aa1e7 0x43de372867ea1eb)) (q (w 0x263a87cc6a911f9 0x2fd417950fb8d52 0x34741549053162a 0xf9487a50fd8cba) (w 0x1aa44cf50f591f6 0x44065fa90eea1ff 0x440e13081730699 0x1a02882c3511909))) (q (q (w 0x1364341504ba096 0x44260aa8950a20f 0x240c885d0270775 0x44361ec838305a2) (w 0x90411d86131569 0x10c42298c22956b 0x15dc6bc4c2399e2 0x75c0e980b91146)) (q (w 0x3ed2887c20f042a 0x240c8134fb5879a 0x404e80984949207 0x408e0ad81552045) (w 0x439479990271cb5 0x19741e287b90706 0x265c4ce90ff1322 0x3fa622b8fe89cb7))))) (q (q (q (q (w 0x41161e682c92089 0x396a888cfb51279 0x28c272dc9590d1e 0xcec44c51138d1e) (w 0xc5c5fa90f69133 0x2eee25a8bbaa1ef 0x19aa13fc27f062d 0x1d4288ace63064e)) (q (w 0xaec84451178e5a 0x82e19b820aa233 0x431e381871f218d 0x1d44366846104fd) (w 0x446e365874a84ff 0x59a88ec6252019 0x1d40d3416780ae 0x194c6489040a23f))) (q (q (w 0x1d2c29488e2a243 0x119e16a8466a247 0x3212892c5c90399 0x2e429951278dca) (w 0x44a636584b50afa 0xe4a852d0a50ca5 0x4d4604512b8526 0x83c0b881289813)) (q (w 0x3541ae90b4a25b 0x10469e40d581b2 0x3db61c18f6c9a7b 0x40a259bc3d3166d) (w 0x5cc8345029878e 0x262e1e9898aa0d3 0x31fa455c62d1155 0xf7c7ce4c7f8ef6)))) (q (q (q (w 0x406605290189f3b 0x20f2755c58b1d55 0xe047f6483d893e 0x315e1468c568703) (w 0x2ce27f6c3d9206d 0xf6475944238846 0x3ace1d58fee9673 0x1227f7c3cd2029)) (q (w 0xf346854049813e 0x40562fe8e9a9a17 0x3dfa81bcdcd20e9 0xf3c7fb4f7f893e) (w 0x41d624490a29fef 0x3d727bac6b11ee9 0xd5406a4f5d893e 0xd56003902e81ab))) (q (q (w 0x4022116c7750459 0x97411a500984ba 0x40be12d910e846b 0x33ae21c814319d5) (w 0x2ce21c0c58d0701 0xf3c7594b39885a 0x357612d8d5c9d67 0x43f20c9c7810325)) (q (w 0x55483c50a387b2 0x9fe213827ea0f3 0x4092213c08512f9 0x1cb43b14e0f9c1e) (w 0x383e1318e0ea04b 0xf0a85ac3d11c21 0x184c82d50fd8e0e 0x3efe3c98fbea0b7))))))) (q (q (w 0x156e31686e30ab5 0x1efa887c4e11fb5 0x75c11e4b6f96de 0x44c614a8396a25f) (w 0x1dcc85b81dd2149 0x11b483f50a59456 0x300c672507f8c5a 0x26141e483831eda)) (q (w 0x19743718c428793 0x33962bc88a29807 0x8527b6c07311dd 0x1a8c4a550b794da) (w 0x44d6354899aa267 0x44de4d486971485 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,28317776298909169624835092882556359134184931999748),(4,63477573954799910717945228102432727127),(5,1805979735667294212),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(25,124521868339641412000743429),(26,515044718053547161499015979150),(30,846764701413228677),(31,1026920232118362265),(34,7342691439533838475398),(36,9298190447976543060101),(65,900803498021822473),(89,45199187740554295383354310704821764100),(99,9961593115210722435078),(106,69823804974946434722029711),(109,7600914342913118437519),(110,51177427936563469212387987540404125700),(116,5829873736664723169303),(121,4422080338314117699579800034803847),(127,129660319644891343849947155),(135,1491011),(136,17114800353),(147,19949194611137382822494212),(148,9150292209824074612856),(151,846777897163399315),(155,115460939060763134205345854),(179,21460425681640812986933252),(180,212945636025492529259076435972),(199,963870386419859607),(201,9335065912379603959967),(206,1121527164602957921),(237,1126021967331434643),(238,140752589545632),(240,2302073),(241,544953148775776264),(242,125907571744921),(243,232751467765222564116929134614),(249,548888),(252,2515281262251981717995589676318748),(256,16980582553),(258,837758051981418645),(259,218259904036963),(261,71635791567149200395419796),(265,8228094621026117386380),(276,9445872500153832145056),(278,631425892489687806388143931544),(279,11363649242107862130708),(282,465521071594734423779281395860),(283,1212563),(319,626473226191561373581543989405),(320,761196308224704645),(321,7748752081750438496603893685411872),(322,8523427204579471057065),(323,1585381974309847072),(334,11363649242107861958661),(335,10773348923201055662084),(343,1062975419295572101),(345,810742502202318980),(346,905331838540906661),(347,1026919682362613892),(348,1026919682631049348),(351,17613609726801645310645872814238875652),(355,10847144907794660253702),(365,819750800968704134),(366,1035923583082487942),(370,1040449724912705683),(374,12148088985),(383,1585389678407458848),(384,1026930679424852100),(386,5152356029419381379832756267360411),(387,1806001728584532012),(391,77075810226505036154028182),(394,633901773084749385503721406624),(395,102266259734690),(398,8744680039376146169992),(414,1396146124343336982),(415,208915598762076),(416,1720444882952527919),(419,14093884496541143916583),(420,846776246755074196),(422,9445561728687785902230),(425,569517405582540486678446145689),(426,93702598165064096694992915),(448,15827698258648691277843),(455,837769598330101906),(462,837771247731761301),(470,13909417040410885677094),(475,29319919505397767626555414),(484,631424381885793091214239760504),(485,16711606453),(491,1139547610023387289),(508,1270082716897075218),(509,130870721258093759498174490),(514,100067639189659),(515,67103316034428948330987652),(516,1387176309222187044),(524,17614096554156082120650568836170743836),(525,6247289199093131545702422945169428),(527,9408852888674442166429),(529,77075699505508196780597405),(530,1139514621721690274),(531,84628017435285879810891796),(538,3481969),(553,140200551743650),(560,860288145685758111),(561,1148522920622260386),(562,77077212197062438848536726),(563,8523220018653901873302),(564,9445881510650212442287),(568,224307217989731),(589,8523224525001905701000),(590,1459221259950268420),(593,213861857525859),(594,887298196832829572),(595,896305396087570564),(596,950348591616016516),(597,124804368744580),(599,1459221259681832964),(600,12027736550504854511622),(609,1026932878649892996),(617,12027736546106405347334),(618,16913375373),(626,8191322758109539254407),(629,963883583378350214),(630,549710364806472495737670254724),(631,1035945575865442438),(636,8707894637619850805385),(646,15053020595190753755202),(648,923326993851793540),(651,986377388634980484),(652,119860593524899),(658,126941195970631135958433804),(668,140204712960173),(671,1860056470931497033),(673,7933005284632488460420),(674,1761476),(685,77077544328550300773507217),(688,77379628132933025953734813),(695,12986944728737324982289),(711,1751949738842415122),(716,122060220588179),(739,1801492083522560018),(741,1878030185027371028),(742,126941712488478997090025498),(745,140754468831428),(793,1144037465621446814),(795,1031423831812808851),(813,100616656642183),(815,15436906723),(823,9445872506202756776100),(828,619042261483807790925434208406),(829,15790975927630359339028),(848,125908510998661),(858,227056332455986),(860,126045163959114853190877234),(861,139654017376430),(862,60755311558116503454924933),(863,1144052860663316666),(873,138554371768524),(874,138554371768492),(875,130307430383788),(876,138554371571884),(885,139654017630414),(886,16040902799),(887,139654017433774),(896,122060489285782),(908,140754199945369),(922,1017933926403367090),(923,140200014946454),(925,140754468610253),(939,562214267069036816479660004715971211501590),(944,9482775003198496850098),(945,633902076238838756264248000665),(947,77380661420840224095264902),(952,17114833145),(955,14899929286),(963,19948309149407446254534660),(964,67102393472023290916814995),(965,1769950938648330244),(966,1787965337157812228),(967,1153024871049322663),(968,124824616366432827151122451),(969,1823994134176776196),(970,1842008532686258180),(971,7748447747163028619411),(972,1751958533056086060),(973,139649252048969),(974,12987079838376688615455),(975,2891897),(976,3547445),(977,2039961),(978,178283314408939000453610389508),(979,3350793),(980,3350797),(981,3318031),(982,3481873),(983,3547409),(984,1769972931565568044),(985,14352044320389790793794),(986,1585320401457348681),(987,3252501),(988,139100503318676),(989,84122639171612),(990,55011991514686336873300022),(993,2892057),(995,3514649),(996,3547417),(997,3219739),(1000,3318043),(1001,3350811),(1002,2892061),(1003,66526292500535),(1004,3514653),(1005,3547421),(1006,139103322226841),(1007,3547423),(1009,3318049),(1011,3252517),(1014,3252519),(1015,3285287),(1017,631418941461381932449369677974),(1018,824251651682721942),(1019,14499618272979467206722),(1020,14794766178158820032578),(1021,1783483730447679532),(1022,14942340130748496445506),(1023,1819512527466643500),(1024,1842030525603495980),(1027,2039991),(1028,3121461),(1030,140202431144134),(1031,6789122479188067024919),(1033,3137847),(1034,855786745887121574),(1036,3547447),(1037,128452353245149422426816524),(1038,1482899),(1039,905324692319305875),(1040,11732629165076421984286),(1041,69823878703367138647023751),(1042,815240603264663684),(1047,9335065912380543484049),(1048,3252549),(1050,3252551),(1052,3252585),(1053,3318087),(1054,30830486416546749686530052),(1055,16711606425),(1056,3449161),(1057,3481929),(1058,1787978535861379090),(1059,563017031751532604),(1060,14610298737421724516418),(1061,124826092304153396034289690),(1062,126035128804232467466305562),(1063,9150490359409638965264),(1064,74960817064825511073480744),(1065,1878068121400131634),(1066,17181909173),(1067,3318109),(1068,80273342496875),(1069,756685010740740136),(1070,62870636653085369849487502),(1072,3449175),(1073,3514711),(1075,1026900988382969956),(1076,900800198816596040),(1077,1134987379439861884),(1079,12876304794493026664514),(1080,1143994578694602878),(1082,12950091770787864870978),(1083,963850593599782998),(1086,1878069772278267964),(1088,1855536379099480096),(1089,819735405523927094),(1091,1035908187637710950),(1092,1008886589873487968),(1093,810728206269186100),(1094,3416421),(1095,8523251547150365327510),(1096,110511791440006),(1099,1148538315596882077),(1100,51178827521863137967493024417096826886),(1102,1860053722890649650),(1103,125908041670792),(1104,1466516),(1105,1117012568181407864),(1106,118210788761747),(1109,9408771818932743168154),(1110,38387896201690914952200230),(1113,9150409303414520447096),(1114,115767265224433358701256726),(1116,15385147558008749203476),(1117,4686035992508094652447),(1122,15237582613719651172374),(1123,1148541615004549255),(1128,15369216133),(1131,1697874653382606856),(1132,1153060609606918317),(1136,125907571474579),(1137,1153060609606844620),(1148,4464566959640202780692),(1153,9334912789443322912930),(1159,554659404659050867546205044872),(1164,14942159953224739758086),(1179,8744783615018199654548),(1185,711649014467035166),(1195,77380587534761644086501524),(1197,1153061709118423223),(1199,9408979015306290381007),(1201,140754468765844),(1202,75564874335441879278280851),(1203,564556275143460774885394022532),(1204,140754199961769),(1206,1153060606586691772),(1208,15237433991081509568534),(1210,1153045213155164305),(1212,37782658542159797328248864),(1214,10330568524683177787400),(1215,139654017458353),(1216,11437553330685045284895),(1217,1026940575633997924),(1219,12617996332616565071891),(1221,824251651548455047),(1226,8449437547607555735699),(1233,1711437685778645052),(1239,77075810226508334890238102),(1246,16711491737),(1250,7416419872882549883013),(1251,756688860038086696),(1258,11437553313092724842521),(1263,983027757818548728225922727940),(1265,60755274673633356132974724),(1266,125907571515539),(1267,7047484994707095077028),(1268,103374594981762691779313686),(1269,125356406153268),(1271,139653278580857),(1272,8449559153044570308740),(1273,125356540370998),(1275,1116972980930379896),(1277,15302459513),(1279,138553766936697),(1285,7268845915344198598789),(1293,981902380337037398),(1300,1008926177124515936),(1306,15237433991081509568537),(1315,139104060448925),(1318,1144034165945630846),(1322,31133418946815949248544841),(1323,12618036870511105556559),(1324,126456051998774),(1325,855785096552554646),(1326,1720444885033271358),(1327,14093884498192558907423),(1328,6383316631413488566420),(1329,1720444882952806462),(1330,140202833739936),(1331,1265563178176659478),(1332,28412966809682178847457288),(1333,3579060201952221798408),(1334,108313439240333),(1335,12618009843414641926166),(1336,846776247694598292),(1337,99517748977817),(1338,1148536116574019782),(1339,3383639),(1340,3383607),(1341,18740379584583234373206036),(1342,14093884498192760234015),(1343,3416445),(1344,3121505),(1345,37783433354953239219109920),(1346,37783433323428041827393568),(1347,28318010464902690997973752619012672195767316824068),(1348,131401304367238),(1349,130857387319462),(1350,1720444885033345086),(1351,26297162157928485549711380),(1352,1265563178176757782),(1353,232759024547822918320613670929),(1354,13023973324872827199510),(1355,12655038443398636167190),(1356,1540282755446104086),(1357,109963377033257),(1358,2056340),(1359,950367834143244420),(1360,1396149973036736534),(1361,11437373172956055117855),(1362,140754603188460),(1363,3383679),(1364,3137917),(1365,828746454143139973),(1366,1013428127551529110),(1367,115462211010693),(1368,118210990350469),(1369,11363464594523139842073),(1370,4564012633351515192303627992744078),(1371,12618009843414641926169),(1372,141303955292256),(1373,1134995625105686558),(1374,105014904504479),(1375,828749752879464584),(1376,3137657),(1377,17114833084),(1378,14429888665),(1379,1116981226327769118),(1380,141303955308668),(1381,17181909161),(1382,7416419872882147139732),(1383,101715094208552),(1384,88520954478622),(1385,55616233081574214498320414),(1386,9408555634605287456910),(1387,140754603188412),(1388,17114833077),(1389,15302459560),(1390,3137889),(1391,38387896242242555669512224),(1392,140202833854624),(1393,141295700902008),(1394,2548021),(1395,1153022671891398710),(1396,7416419880578728534151),(1397,125907571884168),(1398,101715093667880),(1399,101708449775640),(1400,29319919527919614859411478),(1401,29319919527919614859722784),(1402,1040455772025577641),(1403,1144039660952993913),(1404,1040455773166575782),(1405,3514721),(1406,1040449725517078678),(1407,101712878960664),(1408,115465033918161135642271766),(1409,140754468946101),(1410,101716972601368),(1411,14094541001),(1412,77380661434329030999867565),(1413,999917328266420359),(1414,127008962543780),(1415,140204712927420),(1416,88520953937948),(1417,6789090952340601815068),(1418,102266461036706),(1419,1396146124410445839),(1420,13758963860),(1421,1387138925356941332),(1422,756688860037414952),(1423,101715093651496),(1424,1143998427991883828),(1425,262470492037476332793191841836),(1426,6789226075724801294471),(1427,945863570601385145482899087454),(1428,103366442524819),(1429,896315842521899142),(1430,9445881484811152122009),(1431,3088693),(1432,2531449),(1433,544965795038658580),(1434,1761428),(1435,855784545856987271),(1436,1139534412930949280),(1437,855785096552300691),(1438,9445872479810987868322),(1439,2576175533993503016825790451154975),(1440,112713432350856),(1441,105015844151461),(1442,3416373),(1443,1265544484197122068),(1444,8523395679379461947524),(1445,13154623635),(1446,112713432014995),(1447,125354527105048),(1448,139654017433777),(1449,7010591510958125162646),(1450,13154803860),(1451,810736453881167924),(1452,963858841211764822),(1453,101166412488840),(1454,3449209),(1455,140752589553817),(1456,950360688727212182),(1457,9371635123209427206198),(1458,115465033918152339079282710),(1459,703187724824897537175839735820),(1460,101166009729078),(1461,16711606441),(1462,139651399876734),(1463,1265541735216627734),(1464,8080520668986331078804),(1465,4686035998005518393373),(1466,37783433305389451108917273),(1467,14020097521897922011165),(1468,138003609215111),(1469,1391681012522254396),(1470,13154689157),(1471,2072825),(1472,9371909852130196578344),(1473,106389051217826614903808017),(1474,114362699776009),(1475,7416419867933875028113),(1476,14899929238),(1477,38388007008281438160666684),(1478,846777896760828064),(1479,1720341),(1480,6789163015433608175749),(1481,5152286701149998147341654684778638),(1482,125909249630372),(1483,92369177878552),(1484,1212499),(1485,1605779),(1486,1794196),(1487,137454121574547),(1488,3137879),(1489,38387896242240905932324934),(1490,1153061709319880926),(1491,5829855722268025618455),(1492,1711436585126035539),(1493,1135033015347019972),(1494,9298226478423836270728),(1495,1589839396126556220),(1496,37783433305410893599178784),(1497,1387141674270367780),(1498,828762948898160788),(1499,12618144956902162448454),(1500,9224371956382669463709),(1501,1139536614974398665),(1502,1396149973036736550),(1503,38387896215219308503482400),(1504,1126024165750956215),(1505,38388006895682650443800607),(1506,28412966863738020437475350),(1507,1711436586065633372),(1508,9335052399378812010526),(1509,1135026966690889852),(1510,1157562009472524462),(1511,37782916796576829731733536),(1512,100615985537171),(1513,1585320401322975264),(1514,37783433305411993916112928),(1515,1544788004811014176),(1516,1148555905367113890),(1517,28412966809694825110355993),(1518,139651399532585),(1519,98967321387060),(1520,124258908332187),(1521,3121433),(1522,1711436586065240109),(1523,9445561724838622781597),(1524,1585320401456857105),(1525,15302197321),(1526,9150233644879191466009),(1527,10330613552982870114321),(1528,945865335302799494),(1529,1031427681043259561),(1530,1040433780048076967),(1531,6936818032816711508108),(1532,8523296573793340145704),(1533,103915996954786),(1534,2531609),(1535,15302459433),(1536,1585320401322582033),(1537,1148554809681158351),(1538,1148518522441425049),(1539,109960827248721),(1540,6936696433977102311557),(1541,100066833014838),(1542,1121500773102297238),(1543,1139536614974136484),(1544,38388006895662306659917849),(1545,1720444882952634419),(1546,614075085751340009213105807385),(1547,12987070831177568067609),(1548,3800421137435417001991),(1549,1540298698834763846),(1550,846811137941312940441556729943),(1551,7010609525906457485457),(1552,1013428127148531847),(1553,1148557008704086178),(1554,6715326459403781218327),(1555,1265540635704983572),(1556,10330505461644010881029),(1557,136903560593494),(1558,1396146124611698710),(1559,1261123346532343830),(1560,12987079838376689066057),(1561,114362968252552),(1562,16711590057),(1563,103374594950228148538884118),(1564,2039989),(1565,125909249327237),(1566,138551887888425),(1567,10330415389651463372805),(1568,1400652473018236948),(1569,1148554810150936802),(1570,6936696435076882399379),(1571,2039977),(1572,1031448573240713380),(1573,125909249663140),(1574,1013428127551512736),(1575,936859236566343813),(1576,125359358738473),(1577,14430011540),(1578,113260906135695),(1579,7896035226495378243736),(1580,77378263046846124922241169),(1581,77380661141591754940874897),(1582,1153061709319626942),(1583,6715263390865646936089),(1584,122060220211335),(1585,62870599741582824055120008),(1586,1720444884832018526),(1587,12986944727638752878617),(1588,127008962560166),(1589,77380070854788595892617360),(1590,1013428127752904902),(1591,1040455223679312073),(1592,1396163716931960851),(1593,118210789040275),(1594,14430027926),(1595,74961592138865116760277112),(1596,1148555359034204343),(1597,6789217058628868120709),(1598,103915527094429),(1599,140204511600799),(1600,15975024496765919461384),(1601,9445579743635178774673),(1602,1071983720276615343),(1603,9445872513899875303634),(1604,6124994650490130194503),(1605,14093884498192089145375),(1606,77378041681410892001181853),(1607,100617461989529),(1608,1153045213423935648),(1609,5760439563852157033776580529463316),(1610,968375087236669593),(1611,1153045214363574432),(1612,1711436586065633340),(1613,1071983720075149383),(1614,1013411081496985736),(1615,9372081014208897974367),(1616,828762948696850455),(1617,828750302635278469),(1618,115458654150789),(1619,9933234309),(1620,846777897163571353),(1621,9445863470413112533152),(1622,9445561727587401851025),(1623,1026930678283837492),(1624,71937838568131166416920721),(1625,1153060605177274516),(1626,127008760193063),(1627,8523251547150365376687),(1628,1697908742404325398),(1629,77378189259870929595662481),(1630,75564874335441879278280861),(1631,1148519072331612326),(1632,515043812170821170972993831044),(1633,626450254497965287935378170004),(1634,127008760733831),(1635,76472859954220312709824660),(1636,107764287692953),(1637,1031448570488758405),(1638,5152197561004135424317246519115934),(1639,636364051308962899783836639368),(1640,1022420481855627428),(1641,1022418282630906004),(1642,1013424279260496031),(1643,1013430327111630998),(1644,62871559003799854343397511),(1645,8449437547608159715461),(1646,1076461478293684399),(1647,1040445876621869191),(1648,963870386419851397),(1649,67102172214685994126139542),(1650,74961702832839809553277048),(1651,6936718953624775065733),(1652,26296424243129542303277076),(1653,139100570427549),(1654,101167217795225),(1655,9408970012502665863330),(1656,139100905914530),(1657,136354877866025),(1658,6752265019837868179496),(1659,1144031963700273247),(1660,828762947891486870),(1661,8449626694393858932872),(1662,1720444885033402430),(1663,93701196901639459355156502),(1664,6752319063033396625460),(1665,7896021713497137275014),(1666,14093884498192089202719),(1667,1071983720276615337),(1668,9445881484811152253088),(1669,9445872477061671829664),(1670,138551887888505),(1671,7047444454062500708488),(1672,846777897163571333),(1673,9335079445719481229480),(1674,102266460979345),(1675,14647012062339038109700),(1676,15053020599039849799746),(1677,12986944727639021322271),(1678,125906632220841),(1679,1139531116677685405),(1680,74960817064829909455634552),(1681,1116994974048518160),(1682,38388006895683750760792096),(1683,1396163717401862163),(1684,136354743648297),(1685,16644866089),(1686,12987079838376621506589),(1687,105011816611870),(1688,1148554257240096798),(1689,77078171589914098054824056),(1690,13909236883231651323929),(1691,140754468438203),(1692,67102393472023290447011975),(1693,140204712845471),(1694,108313439338637),(1695,14094344349),(1696,14429888669),(1697,14093884489946423025695),(1698,1153045214564843677),(1699,1148536116574019785),(1700,14094344325),(1701,9150589481488032718968),(1702,1148544911861473446),(1703,11437229051169969717255),(1704,1761301),(1705,62871559003799854209179781),(1706,140204712902839),(1707,9445881487010175377565),(1708,539803519761609985081052635269),(1709,53199119357155448965939336),(1710,6383334645262242160775),(1711,104465887043734),(1712,1585320401323008032),(1713,1720444882952609823),(1714,88521222373392),(1715,11437260579116744433689),(1716,1265581322467524670),(1717,115758115495227372037423126),(1718,208924121587772),(1719,1711437685778587708),(1720,38085074311364760144543774),(1721,3088665),(1722,968389382095757447),(1723,1711436584052031547),(1724,5030552625516973389041000359534712),(1725,9150553421901131186296),(1726,139104999973045),(1727,127008492937417),(1728,1040457422434017446),(1729,122060220588191),(1730,980480551227314684194674253890),(1731,139100503318692),(1732,9445881487010712445104),(1733,210015244607582),(1734,1071983720075550921),(1735,846777897163423897),(1736,9297861653862831333392),(1737,127008023060630),(1738,93693780387184392930508809),(1739,1720480069539807326),(1740,1720444884026376251),(1741,11437229051169768464409),(1742,65894390187793823386845316),(1743,1026938370905522217),(1744,1860056473280430142),(1745,1148548762098712766),(1746,968389382095954055),(1747,122060220711062),(1748,9335115446478148223133),(1749,74961333834901890245099640),(1750,2056388),(1751,1153061708313116831),(1752,12282405021),(1753,1117012568180719693),(1754,1720506457818873950),(1755,1040449725382860936),(1756,11474446839726003904543),(1757,9408965504507206557855),(1758,38388006895683750760775712),(1759,8412697195593711812805),(1760,138004683088070),(1761,122408425186410819356295234),(1762,119688342092277903713206338),(1763,8228216240753963761694),(1764,1148518521434742934),(1765,15827450544176243048456),(1766,103366442524835),(1767,1265564827913945120),(1768,29319919473846178935898120),(1769,126459138850857),(1770,139653278580777),(1771,968389382498754719),(1772,936859236700397703),(1773,936859236700397701),(1774,8523413684433464918150),(1775,114362699792517),(1776,115461875736723),(1777,7674750867053080666247),(1778,2576128490155799620174094440783916),(1779,38387896273767753061204000),(1780,15302303785),(1781,1720444885033402462),(1782,7564011834922329342097),(1783,53198639737299335484866695),(1784,7895918079571503816727),(1785,139654017458350),(1786,1067478469435760772),(1787,3456759802610970293228846808983953707041439748),(1788,544988887534764064),(1789,7674638256168252850309),(1790,12986944721041146249247),(1791,7010591510958326538409),(1792,9150287690829337993309),(1793,981886983952621719),(1794,37783433354953239218593817),(1795,12986944728737324990481),(1796,12986944728737324933137),(1797,828750302635163781),(1798,9445746397715132653728),(1799,633893310235153755671543095336),(1800,139104932864184),(1801,140204444491960),(1802,828750302635278483),(1803,1035950524204638342),(1804,60754721230774898969837608),(1805,7416419879479216906373),(1806,6198822165229935296552),(1807,138554371571901),(1808,6789217058628868055173),(1809,7268773850052505419816),(1810,17114800312),(1811,14056855885013754445856),(1812,1540298698834763798),(1813,125355600846888),(1814,38388006895683748747452445),(1815,37782510954696409440813088),(1816,9408978989464948064416),(1817,6789122479188067098757),(1818,140754468438164),(1819,57430433512784046031290513),(1820,16980582584),(1821,63778253305456582278062212),(1822,8486470663288422318214),(1823,6789122482486937452679),(1824,828749752879423623),(1825,1720444883556876350),(1826,828750302635262087),(1827,309514329740872988338164072470),(1828,8449491592453157101716),(1829,1139548160047677613),(1830,129757876101284),(1831,129757876101316),(1832,6752265023136403062824),(1833,905318094377099412),(1834,815243901531111464),(1835,12618036868861838041110),(1836,17114833053),(1837,626452369970390980370847154216),(1838,1121527164602982497),(1839,1720444882952806479),(1840,465523892125557326400555437718122614956036),(1841,8707894651362471149736),(1842,57430913245237297223557265),(1843,1148555360644874430),(1844,15369650377),(1845,8227964015537009361036),(1846,29319919527921814218211350),(1847,4612122917624860639254),(1848,572025880273862718),(1849,14094852773211485429791),(1850,12617964804669589348377),(1851,1148541614736162970),(1852,1153061706366836926),(1853,1585320401255948368),(1854,15301812291),(1855,122060489285767),(1856,16980582625),(1857,1720444884026613847),(1858,554009278781251606),(1859,1126026915805282482),(1860,1720453),(1861,12986944727638283100185),(1862,15369576596),(1863,10330415389651731947542),(1864,10330613559580208341014),(1865,2040033),(1866,115465033918161135172050969),(1867,122060220809351),(1868,7748497031952146794153034841309236),(1869,1585320401456848913),(1870,29319845718422569682706454),(1871,3375225),(1872,8523427204579471048872),(1873,38387453493361538668937248),(1874,62871706577752443885592712),(1875,13490167941),(1876,11363464595622852796441),(1877,1540281106178498585),(1878,1040457421293019305),(1879,1013429776953188487),(1880,3448953),(1881,1148557005482623129),(1882,15237433991081979469849),(1883,1148544913740783817),(1884,936859236566376601),(1885,130307430326444),(1886,140204713017569),(1887,125908041670854),(1888,846764701413228697),(1889,8523224525002509721750),(1890,13490135173),(1891,14899929223),(1892,9445881514501254799550),(1893,7416311777694326096007),(1894,127008962584740),(1895,1387207095547764756),(1896,9445872513896787853474),(1897,1031448573509214404),(1898,761195758468907156),(1899,115457101791187840623108118),(1900,10330415389101976133654),(1901,129757741654180),(1902,614073876825560952273103782008),(1903,69521425950599287018160262),(1904,1396207697866973206),(1905,9408879933364501004454),(1906,140754468946077),(1907,8523224517304988532871),(1908,1031427680908943508),(1909,828755251309977736),(1910,125908175888532),(1911,15385147558008279416877),(1912,14647165178680061501444),(1913,13909236889828251287559),(1914,118211594215559),(1915,7674638254518985408648),(1916,12027736547755672788998),(1917,1761413),(1918,9371986445218155643015),(1919,118211594543254),(1920,1855516035382657044),(1921,1121499673456427156),(1922,11437260579116945760281),(1923,115465033918153988346724374),(1924,2576128491667288936085707345477676),(1925,8523395679382683246727),(1926,71637304344289428509073540),(1927,2089209),(1928,10330613552982870097937),(1929,1013429776952729733),(1930,9372022460269601341576),(1931,10330505461644010897425),(1932,129757741859017),(1933,950360688592978068),(1934,1387141674270367764),(1935,792726454291079303),(1936,15906668685),(1937,14430085321),(1938,1585320401456799761),(1939,127008023060575),(1940,15369691337),(1941,571996610354761197641585180806),(1942,1153060609606647981),(1943,114362968252614),(1944,14094147737),(1945,1139536614974202029),(1946,567033364000241164828911280264),(1947,15235317908),(1948,14698111124),(1949,125908511432852),(1950,125908242997412),(1951,16845930644),(1952,1585320401457225760),(1953,252559716987521837668862312452),(1954,7895945109968381460552),(1955,1071983720276877513),(1956,6789217067426303516838),(1957,7416419876731041906841),(1958,51177306242105847302383458256748167174),(1959,14093884489946423287870),(1960,14093884498193632993367),(1961,17114800309),(1962,107764556144805),(1963,591805162583386717836973244550),(1964,8523413693230765883526),(1965,6789163015433339715719),(1966,262474421489161483201370275844),(1967,828759099802173573),(1968,1067448230181314708),(1969,8191322730618124664967),(1970,262472305979671133941301526556),(1971,905323041642455173),(1972,1040455773166289031),(1973,119687567288493311217205314),(1974,9150233644878654414855),(1975,11437373172956055117849),(1976,12618144951404268347417),(1977,130857387704359),(1978,37782953658532082238308398),(1979,529900603873446858035872211110),(1980,1387190602537803812),(1981,130857387212871),(1982,130857387704455),(1983,262474119257666047147497807878),(1984,828750302635253896),(1985,10330316306611169271816),(1986,1013411081496887429),(1987,15827545123067422515222),(1988,103367843486942513972305945),(1989,1711437685778645084),(1990,1711471770773463141),(1991,56829324605287432133439569433671221335),(1992,129757741858853),(1993,103374594950219900188172295),(1994,12617996332616565317651),(1995,968375085223272584),(1996,855785096552554662),(1997,2251609936497372893390938420232236),(1998,815244452427931781),(1999,101165607100566),(2000,115759333124481663594061846),(2001,1400689311490039870),(2002,1387212592636117012),(2003,1387177408666705956),(2004,1013431975439237265),(2005,1010265462141159845005571407904),(2006,15089828501747556081668),(2007,1711436585125765173),(2008,2150175605558518084890695901233196),(2009,1720444885033345118),(2010,9335065911829848146079),(2011,262474118076930293647676858374),(2012,7268863929742976516229),(2013,119989097627488584571437060),(2014,10330568516986596392967),(2015,2150098844510521513756265575137284),(2016,115465033918169381509677135),(2017,38219645829515324900525405569062936712),(2018,14462814841979846115358),(2019,208924121587804),(2020,127008761233447),(2021,115461750888651257893732446),(2022,1711436585125773371),(2023,88517128732700),(2024,57430876234641815261855886),(2025,1148518522240049302),(2026,1040455772025577607),(2027,828762948696899734),(2028,421971238626495623837783361260723659489286),(2029,59847953106111429574983815),(2030,1720444882952626235),(2031,1139514621787815964),(2032,824246703007907988),(2033,1013410531741188244),(2034,631424986090556572836222460054),(2035,141304223744096),(2036,101167352012959),(2037,136901613240372),(2038,1031423831812882568),(2039,9445557217390704722077),(2040,76473007717332334281031812),(2041,981897982156111924),(2042,828762948696793238),(2043,100617461948569),(2044,7010591510957521100935),(2045,76473782489586229948162196),(2046,981897982156128310),(2047,114859316620739711664037924),(2048,88521356574736),(2049,13909236889828251312135),(2050,1148522921024987298),(2051,77380661141591755410653344),(2052,465521071705446415068332007572),(2053,8523224525001905586323),(2054,981897982156013608),(2055,53199193144132843315757192),(2056,9408978989464008540320),(2057,77380587363624858850443424),(2058,1585336894332592145),(2059,626473226154690395735344709777),(2060,8523328117690751852689),(2061,10330320810210796642311),(2062,10330568523584068886553),(2063,6420241645857945133211),(2064,626450254129021398712042291345),(2065,6715339975152680247319),(2066,633902076238739675422775754905),(2067,105015642783906),(2068,1040432131384615062),(2069,9371986422125726867606),(2070,10847144917140509089798),(2071,5030535290427414479969607088218232),(2072,67102393472023290715431047),(2073,38085074311364760010285086),(2074,100617461981308),(2075,6936804533563708219540),(2076,77379554336947332837556383),(2077,8264965591174996852832),(2078,1720444884831682607),(2079,9371986446864738533545),(2080,8302039248048468779060),(2081,11363685274753373192237),(2082,68915524037109542349537449),(2083,10884056434532395089986),(2084,9150409306713055330424),(2085,1144041314113142950),(2086,9150296695278269636637),(2087,828762948898046100),(2088,55617339998828423864926358),(2089,1139536614974136489),(2090,9150301217023463555192),(2091,9150598490336890331256),(2092,10330568524683647590420),(2093,9150598493085333971064),(2094,9150233644883486449689),(2095,614081130122143145027645145104),(2096,9150202119684417191952),(2097,106394622611933829993824288),(2098,7010609525906457469073),(2099,8523413676736011075719),(2100,716156463525953590),(2101,76773025234156882953797758),(2102,68914417101837637952241694),(2103,138554371514557),(2104,9298190461722317652132),(2105,115460939186863923771949118),(2106,9482450709936640147618),(2107,3800466176182080241686),(2108,3579082729299630088217),(2109,1148555360644874399),(2110,1139514621653581852),(2111,1148555357825917087),(2112,252559716987521837668862337028),(2113,9445746376272105455773),(2114,9408956494009484279928),(2115,1540340480276619346),(2116,127004733988935),(2117,77077839584549018143350918),(2118,631424986385772032009985843350),(2119,1062975419631083653),(2120,9150598490336890790008),(2121,1135033014340387012),(2122,9298226478422225559700),(2123,9371662145907978174590),(2124,1391629878721429524),(2125,9297983259302731743356),(2126,51510140682737881346405992090455752726),(2127,3456787025699210404754584362781139278877630486),(2128,9150409317707030757496),(2129,9335092958717185171618),(2130,77078356169914583492591688),(2131,8080394567646874599564),(2132,311998672742772290377899892766),(2133,77378041649884595097936025),(2134,564556275143456272935235666085),(2135,77378263064862168268914716),(2136,837766848812695697),(2137,9482766000939929952343),(2138,139104932864183),(2139,59546533366499309020938384),(2140,720662261975318589),(2141,123615875086315979421130761),(2142,76473708499910564120289311),(2143,37480611401557445557133340),(2144,76772656299278158145814654),(2145,1855500640340590612),(2146,77378189259863233014259869),(2147,115461677160245397711233118),(2148,9445872481460993532066),(2149,963883583378350223),(2150,1148557008569884834),(2151,77380661434362019100475554),(2152,77379997238971629097549984),(2153,1076487319904108719),(2154,77380587363624858380664977),(2155,3579091711206292094993),(2156,633893309607878884370223120414),(2157,1387212592636002324),(2158,77380587336600511837364369),(2159,1391626030229389320),(2160,2576140874392338483305826174320684),(2161,136354743648329),(2162,1031448572972146821),(2163,1040455772025315463),(2164,15302197369),(2165,109962438058056),(2166,92369446707228),(2167,837770697103425672),(2168,139649252049017),(2169,125359358943328),(2170,92919671881752),(2171,77077544414110445611589794),(2172,92369178271768),(2173,98967321780276),(2174,1130507972356915350),(2175,126455112474726),(2176,8523233532751117623432),(2177,9445561728687785894041),(2178,1040457420286337199),(2179,1071983718800367782),(2180,9150296695277598482455),(2181,6789226075725002752162),(2182,9335092933428417732770),(2183,571989052797316509404851404935),(2184,626465668708074813820261269534),(2185,126459139006564),(2186,8707894651362471190696),(2187,139104060399804),(2188,127001042673703),(2189,1153060609606852813),(2190,77077249176143169047486504),(2191,10330361346455935041543),(2192,77379554395491928366112820),(2193,1153060609606844625),(2194,10404391531424638009371),(2195,1148544913941913775),(2196,9335083938325132976273),(2197,11363464594523139973161),(2198,5030503095523285124472701176701048),(2199,67103463518288104782012566),(2200,11363433067675876753413),(2201,1026907584579575838),(2202,123156577591392),(2203,1144040760464621689)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2735175,get4 s2735175 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2735175 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x43aa89cc6a91275 0x1aa44ac50eb8d4e 0xeb488c875ea277 0x2a9c53b85f5176e) (w 0x1aa44d0513d914e 0x45063098652a27f 0x98c8a086a91c1d 0x15d466a4e0fa1d6)) (q (w 0x450e38583bc99ab 0x290a8a2c4e1094d 0x1d7a8a3ca3b0d12 0x1c2c36d83c3087a) (w 0x13140a486810d06 0x29dc5538bb70b5a 0x35cc0d151498bea 0x34dc18b4d738e26))) (q (q (w 0x4c2554425884a 0x444a69bc019003a 0x1c0c3a751138d36 0x1c2c1c490f6a297) (w 0x43de16884630776 0x40fa8a6c69b12ed 0x1a3c4dc503f86b6 0xb244f383baa29f)) (q (w 0x19c41478749084a 0xf1c1c182a90cda 0x281a212cbf3086e 0x14f47bf44378d1e) (w 0x2a4654881a293cf 0xdfc0a79099072d 0x16340a78a90a2a3 0x299e53381a29523)))) (q (q (q (w 0x1ff477c85c30b55 0x1a7c4db4ef99076 0x455639688e2a2a7 0x3fc419880431ca5) (w 0x197425b8b950cd2 0x45662c988a2a2af 0x455c8adc6ab1419 0x457e0988236a2bb)) (q (w 0x13840c1808d1fb5 0xf4471c516185b2 0x459622c8c5ca2c7 0x17ac2fa85f71791) (w 0x459e55c87149793 0x45a64d590b51369 0x192c8b5c7c30345 0x45be2fb815522db))) (q (q (w 0x45c62f58d551701 0x43528b9cc231585 0x37428bac26521b6 0x348a8bbc0850ada) (w 0xb648874d238e5e 0x504098904913ee 0x405c691902ea21f 0x443a691c43311de)) (q (w 0x348c0a081311a42 0x10c6734d2191de 0x197425b8b951fe2 0x13045be8c3a99cf) (w 0x324482d86529a47 0x28ac3c08ac712a2 0x26948ae8d2aa02f 0x92c2c088eea05f))))) (q (q (q (q (w 0x28ac3c090170cb2 0x2dfc8174581848a 0x45760aa8d72a21f 0x236639588d91549) (w 0x162c8bcc7951a31 0x158c41e8bb70942 0x45ee2fa8d8b0c96 0x45f649c917312a9)) (q (w 0x2eda8bfc6a9221d 0x157c2798e610b16 0x9c8ba44f380fa 0x13cc2b9917b11b6) (w 0x192c02691731352 0x2bec0d481a31e82 0x1f243d08a77154e 0x2a4445888a7115e))) (q (q (w 0x24ec8b884570e26 0x264c4d08959131e 0x457433985a922fe 0x22646785175a21e) (w 0x320c44cc40b1fbe 0x1e847888fbd11be 0xfb438988b10f92 0x26444d5896113a6)) (q (w 0x45748ba893f021e 0x4352788d10f0e22 0x236c48e84570866 0x91435489591276) (w 0x45d61298257049a 0x24fc46f8fdf1905 0x94c8ba896107da 0x1c44788824d04ae)))) (q (q (q (w 0xa2c1df4f11a21e 0x339c8745175851a 0xa0e141864aa303 0x304c410c8210eb1) (w 0xe6c1cb8fdd0df6 0x45ec77c8027105a 0x3d04325804d0ac6 0x2bec0d481a30c8e)) (q (w 0x1f243d08a77154e 0x1c4c45888a7115e 0x45c44d48a910d4e 0x1aa44c989a1131e) (w 0x3c4433985a90eea 0x276a8b8d10f22ba 0x1ec0a7877522f6 0x2bec7de81a90346))) (q (q (w 0x22bc3e48a77154e 0x1ab438988b1114e 0x443c33991711322 0x12845db4f119e22) (w 0xde41e15171893e 0x9148c08996a307 0x247421986a7123a 0x9c7df518184a6)) (q (w 0x45fc8c04fbf87e2 0x3e6a788cf11221e 0xb548c14f9b8a7a 0x10c46788395204e) (w 0x43e4887517f8816 0x1a7c4954f119e22 0x2d40a08214a303 0x16bc29d883ca307)))))) (q (q (q (q (q (w 0x461637f837f1532 0x3da8c3c0d10481 0x462606882410a92 0x3a248c5c1470b41) (w 0x46363968593173e 0x1d3c59e82d521f9 0x3c4489a518f892a 0xa2c87e5191a21e)) (q (w 0xf0a87ec74f231e 0x43f48bf828d0516 0x1d4c3669132a31f 0x113c49c8cf1062e) (w 0x5548c7845708aa 0x435249cc7810292 0x44ce3c0897512d6 0x20e041915711d5))) (q (q (w 0x25ac50286cd204d 0x1d4c04189752266 0xe5c1ca82970816 0x21403f807b230a) (w 0x1e043398939034a 0x448406a40839f7a 0x33c4233870b156a 0x24f422b90fd0866)) (q (w 0x1e042d4814902aa 0x25d446e493992ba 0x694042807f1362 0x20e3c080831272) (w 0x5548c784571275 0x1c1474449398292 0x20f255ac7810e9e 0x16bc29d805109ea)))) (q (q (q (w 0xe5437f837f1532 0x39440108ab50816 0x24e43398457231e 0x10f486a4ab58f02) (w 0x24742d6843314c6 0x92c123860911b6 0x68c0d28ab51276 0x263c8b989a91272)) (q (w 0x1e843e4808312b2 0x229c5538a771162 0x2352041c7810e26 0x68c0aa893b00fe) (w 0x914134827b0352 0x22c43e491910106 0x2262041d10f0e26 0x22664e98961021e))) (q (q (w 0x24e624990c90931 0x24e412290230345 0x27347de87811132 0x26444d5896107da) (w 0x22c43e487a10106 0x3c4488787110e26 0x2942041d10f21f2 0x2d4417a48999e0e)) (q (w 0xd3e1a78316956b 0x29dc55386db1601 0x192c26288790d06 0x228a783c5f5076e) (w 0x3c46382872d160e 0x4242795c2d11e55 0x27c74485070b26 0x1dfc4b450918972))))) (q (q (q (q (w 0xe2458a8f5e92d3 0x115c3fa83bb2092 0x43264c282d1079a 0x409c3a6833105e5) (w 0x3b0c1e0870708ee 0x11de68582d1079a 0x2834477884f1dd5 0x2944783856d0ae6)) (q (w 0xf3416f85a9045a 0x1d364b4898505a2 0x294045865d1e55 0x120c13e90ef208a) (w 0x10cc218842119e2 0xb441e68d0b0e9a 0x25a48648a2b130a 0x15cc830427d8b52))) (q (q (w 0x41d478382f90ada 0xb7c39c827d15c6 0x28ac4c282d1079a 0x554126827d92d2) (w 0x25a451590c912a2 0x2bd466e86ba8e9b 0x1d3c8a587070cfe 0x1748504cdd85a2)) (q (w 0x43bc5a983bb1ebe 0x108467884730906 0x45cc16883cd19ba 0x25a44c287811a16) (w 0xf9c71c474d8e9a 0x20c3a689d712d3 0x19741558c3a8e9b 0x1a0c5458c1c99bb)))) (q (q (q (w 0x298c3ac843d0db6 0x29dc2fa91490df2 0x154455a4c1d954e 0x2a2c1cb8af50522) (w 0x2ad616883790e16 0x3314795809f094d 0x1c2c1c58ab515ea 0x129c57a4ab5851a)) (q (w 0x40fc68344ab8956 0x3bae34d894a95eb 0x17fc2c587270b99 0x103420887fe8b9b) (w 0x3d7e29384c29e0f 0x11da62bcfe918ad 0x1e840d1814922fe 0x91438988b10f92))) (q (q (w 0x457449e44779a16 0x9141e6819308ee 0x6920c9c7811a16 0x1e840388ab51942) (w 0x41d445882f90f92 0xb4423b87130eea 0x308c1164477879a 0x3a7a116c3cd18ae)) (q (w 0x11dc4da89c3183a 0x8b40c982d10b52 0x20c2d483cd18ae 0x45cc4ed41938e9a) (w 0x25d462f90d8845b 0x11de12287810c76 0x11dc4bac6a71391 0x1c4c45887c90346))))))) (q (q (q (q (q (q (w 0x1e0431d90d888ef 0x11dc811815512ea 0xd2c7df44778c76 0x298c0288395072e) (w 0x16c454c8b010b1a 0x39644ed85f50b5a 0x68c0d282531242 0x1ef255ac9d3021e)) (q (w 0x75c776823b0262 0x2af480c8ffd0b26 0x197482984b71776 0x460c35389c913e6) (w 0x94c46f89211fbe 0x5244b0824504ae 0x273455a8155127e 0x229c53b8aa708ee))) (q (q (w 0x1c4c45887c90f42 0x304c41688208f7b 0xe5c77c8fdd0df6 0x3d0401385630736) (w 0x17d48bd864b0c8e 0x2a9c53b88b10f42 0x1c4c4578afb114e 0x8b64b0822c9043)) (q (w 0x192c7a084f31041 0x8b42fa87bd0352 0x2ad40aa814f02b2 0x2a9c57d8477139a) (w 0x22bc3e487a114ee 0x274c38988b1114e 0x1d340c9810f1356 0x7320c9c0830ce6)))) (q (q (q (w 0x12aa0e6c5c90f96 0x138466e8e690b2a 0x1a9c4828b4f1d5a 0x20c0c9890111f6) (w 0x118c1c483c2845b 0x13ce1688c1c88ef 0x229a2e4c37d0729 0xeea3a6c71309e6)) (q (w 0x1b6c21e86850e16 0x16c45808a63098a 0x1ef653b8aa70b5a 0x298c36d8c9b0b55) (w 0x1a9c48248218ebe 0x8b45b5891092c3 0x20e04181931202 0x1c4c36d8f7b1a69))) (q (q (w 0x3b840ad8aa71dae 0x3a7c0c9c15b14f2 0x8640f681cc845b 0x16341c087eb0b5a) (w 0x1f41f88f43058e 0x68c78e834300ee 0x29dc7b783b112fa 0x22bc40c87c90f42)) (q (w 0xdec38988b1114e 0x7360ad83ab021e 0x904007800d0321 0x3bc2bf9041017e) (w 0x10c467880cf18c6 0xdd44ae90d50866 0x16347a141918f02 0x2f244b885ad03db))))) (q (q (q (q (w 0x10f42228191136a 0x91449e88dd0326 0x1c403b807d0102 0x2a9c4be81a31ce6) (w 0x22c445387c914ee 0x56c1d5810f0b52 0x19cc04182df039a 0x64e8b989c28323)) (q (w 0x7344ae87130322 0x64616f80830ce6 0x1fac2c686b50f61 0xc7c1f882c71e86) (w 0x3c741a180271f26 0x29dc7b783b112fa 0x229c40c87c90f42 0xdec59987131162))) (q (q (w 0x7360ad83ab021e 0x2c0210cc7812241 0x3e244b886b5a232 0x8644da8bc9156b) (w 0x68c7398245127a 0x229c3e48a77154e 0x51a609c15b1162 0x169c38285951dca)) (q (w 0x317e25b87811cd2 0x7344d88c130e25 0x644339808305be 0xb7c0e6895d0326) (w 0x7320c8c0830ce6 0x56c1bd8b331b2a 0x64c60989b08327 0x22c440c87c912fa)))) (q (q (q (w 0x308c62d4c138ce6 0x237460989c30eea 0x263c4ae842700fe 0x25f40d182450326) (w 0x1c4c45888190f92 0x19cc388819107da 0x646041815b0756 0x27da0c9c1311889)) (q (w 0x11140f648dd8262 0x29dc75a89710b5a 0x7b60ad83ab021e 0x56c53b8aa71569) (w 0x339407c497d8bea 0x2af439683370da2 0x1e0486a87530e9e 0x233c3ae4337930a))) (q (q (w 0x3dbc30486d19032 0xcdc21e871f12a2 0x26143c090d50e9e 0x8fc0e18380866f) (w 0x17ac55e80cf1e86 0x29e40f689510762 0xcec402880b203a 0x10c46788fa51262)) (q (w 0x23bc1ba83370866 0xeac0878673130a 0x694038837b05be 0x2040ad81a3048a) (w 0x56c0d2807700fa 0x404a19bc7811596 0x39cc21e8ac71f4a 0x29e453b8aa71ede)))))) (q (q (q (q (q (w 0xcdc3e087bf168a 0x2b2c4c2863b06f6 0x111c75a43378f02 0x68c80b87bf0c12) (w 0x2b2c19b8a0d0b02 0xcde0ad863b0f02 0x15241af901f047d 0x20e440143818a96)) (q (w 0xcec18d83670d5e 0x1b6c37786f70736 0x198440288930522 0x1b5c4be82f50d06) (w 0x445c27884e10d82 0x15741c080190b06 0x2af407780f70172 0x27dc1698d5d0192))) (q (q (w 0x10cc8c1819306ea 0x93449888ef12a2 0x1c4122825304ae 0x56c33981a50346) (w 0x28ac4c2875505be 0x25f43df431b866e 0xc6e19b8a2b0636 0x261418d917314a1)) (q (w 0xc6e041819112d2 0x26fa19bc7711385 0xc6e0c8831b12d2 0x2dfc18d8191205d) (w 0x24147668b4e8323 0x2ccc14889110d4e 0x64447f80831222 0x2a9c531913c8107)))) (q (q (q (w 0x16c20c8c5f5114e 0x5941d8831b80b2 0x20e5bf808286cf 0xe06381871f20e5) (w 0x19fc2a8801909d5 0x16945fa84bd0d02 0x1974382872f0e5a 0x1c7c6da8f8e8d5f)) (q (w 0x2a9c6cb87030e0e 0x1aba401c71f14ee 0x18e241cc7051cd2 0x43b449849698b26) (w 0x6400e84a4956b 0x2fd626084bd0a32 0x36fc00e84a90b49 0x304e28c80190026))) (q (q (w 0x2492622d1351455 0x12842d54c638d4e 0x1a9c4a2449f893e 0x32868718a0c9937) (w 0x339603b84cb14d1 0x1ef26aed15b1349 0x3f3c6cac1550c12 0xb441e68c571a16)) (q (w 0x1b3441c4d978b52 0x291c13a874f12ae 0x24844e68fdf1073 0x43ac4abc5a91b2e) (w 0x258a6cbc713114e 0x9d449c4db5a2ae 0x255c6da8d969b7f 0x229c041811f022a))))) (q (q (q (q (w 0x10cc71a49578e26 0x1ef422b80e89b2f 0x3f7c71a40e98012 0x6648bd44f389e6) (w 0x29dc08c812102b2 0x22bc57d88a7154e 0x47c8764db58e26 0x255c27981151b2e)) (q (w 0x45408f8713114e 0x409c86a44f38106 0x10cc10a8f6114da 0x13cc6cb893092af) (w 0x13ce041811f022a 0x1fd61e682350fe9 0xf343fa8d951291 0x10cc89a897305a2))) (q (q (w 0x47c08a89cd1252 0x229c27987810106 0xf340744d958e26 0x17d45538a7705a2) (w 0x229c08f892121da 0x11ec7b040e98e26 0x315c0048751204e 0x16a416883cd1006)) (q (w 0x10cc2fa8aa714ee 0x11ee5cc85ac8013 0x43ac401c4f11b6a 0x1c4c4538a77022a) (w 0x45433980090bea 0x25d2004c713114e 0x19cc07480091006 0x1c4c4538a77022a)))) (q (q (q (w 0x13cc0418d950bea 0x25440aa827c8013 0x3a651590c9182a 0x221213eca7708f5) (w 0xd942b980eb0f5e 0x28346738d2117d2 0x97410a80af0d56 0x5540cd819912a2)) (q (w 0x26945158083022a 0xd7a075c43301d2 0xb54373836d01a6 0x24dc88b8da91146) (w 0x409c3558a0d19ce 0x9c410a80b9016e 0x9f43df8bef11de 0x10cc07489a501d6))) (q (q (w 0x261449890b31456 0x13cc3c0800913ae 0x260418115023e 0x447a069c6a71361) (w 0x56467240e982b2 0x182488889b481d7 0x229a0ccc95d1792 0x24f40aa87130f7a)) (q (w 0xf34168895d1f6a 0x1d344da41998332 0x164c7f941998332 0x26ac0cc90fa86cb) (w 0x3cfa004c009137e 0x9d4523874f12ae 0x2ee20ccc4330f02 0x13ce396847b8b26)))))))) (q (q (q (q (q (q (q (w 0xb7c7a18b992005 0x56c1d883ab021e 0x20647b7844506f6 0xa4c002474d9162) (w 0x24bc48e8293852e 0x43c20584330726 0x42ba14bc37b0756 0x200e89a863b0f02)) (q (w 0x17d41b386a903d9 0x1d341f682971006 0x260421e8445087e 0x20643d08a771ede) (w 0x45438988b1114e 0x48408f837b0756 0x1e0441c42978232 0x1647c448038866))) (q (q (w 0x56c53b897103da 0x233c44c48398bea 0x1d547b78a971032 0x417244cc5f502b6) (w 0x13c4fb81a72306 0x2f124abcf430096 0x9740c989571732 0x2264222844712a2)) (q (w 0x43c0ad88390f7e 0x28ac2fa837b0756 0x19cc2d482df1006 0x1e046df48398866) (w 0xdb481049578866 0x9744778a47891e 0x10f4223895117de 0x28ac219815b1132)))) (q (q (q (w 0x9f43df898512ae 0x26944ab8a2b0bea 0x2614498883907da 0xeac08a8673052e) (w 0x48408f800902b6 0x7b213ec0830232 0x29dc0ad89710636 0x9a410c80d283db)) (q (w 0x29dc5538e73127a 0x229a10cc713114e 0x26d418dc71312fa 0x10cc52342198432) (w 0x8644df483984ca 0x2472004c00904fa 0x2dfc0044219a302 0x9f648d91728013))) (q (q (w 0x6644ed4899926a 0x226472c8a2f131a 0x43c1bd82928333 0xfb44ab42938756) (w 0x3964517898d1006 0x76c00e48039132 0x6641d588029133 0x47c00481150b52)) (q (w 0x1b9c65841998106 0x40845268d1505aa 0x23cc0eb81d50172 0x95c107821512aa) (w 0x10cc4c68245049a 0x1fd616887f49007 0x339c49b8a9d0ea1 0x10cc4c6825d0fea))))) (q (q (q (q (w 0x1442b18f7e8feb 0x2adc3258f41034e 0x45f467b81551d56 0x19cc2d488030fea) (w 0x2aba3faca111496 0x12c80188710b12 0xfb441c88f29007 0x200c7a182df17de)) (q (w 0x27f44c6825d0326 0xd0c21e84330f92 0x3dbc0ad837b0762 0x200e458881913b6) (w 0xd9c32585631079 0x45f467b824d156e 0x1fd44ed837b1006 0x29dc57d86a71422))) (q (q (w 0x229c45788190f92 0x294449a87131162 0x2408a86730b52 0x20c08c8121023e) (w 0x47c13e41998332 0x1fd677690e884fb 0x43c4c88f930f49 0x20e60ad8c249007)) (q (w 0x20c0cc8e5904f9 0x373c0d3419996fe 0x143c289863084fb 0x246e35389be8c63) (w 0x3bb45dd8eb706c9 0x1a9c4d889eb0cba 0x244e18083022a 0xcda1b2c199137e)))) (q (q (q (w 0x260cc83650012 0xcde00486a71221 0x17fc1b2c58b0b59 0x24147468b4e926f) (w 0x24440418115066e 0x59c2d540838012 0xcde0f9878682cf 0x5863c6816113bd)) (q (w 0x36123c3c58d1f29 0x291e7a0864b1a5a 0x40aa041cb7f0105 0x5b48054b9987a6) (w 0x33c449c4bc987a6 0x30563c083cf069a 0xd348ba8cf1164d 0x1f743c083cf0bd6))) (q (q (w 0x37d2612c87104f2 0xe0438787510cba 0xe0616c83c3087a 0xe0438387810e9d) (w 0xe0600b917f09e2 0x315e1e7917f1271 0xe042cf4cb19fce 0xe041e78b608703)) (q (w 0x22c43d081151962 0x2a9c61282d9002e 0x4b409e8713114e 0x1e0462b438184f2) (w 0x261413c8c1498af 0xa2c28b43818702 0x77445387bd0c72 0x1f743c087130c12)))))) (q (q (q (q (q (w 0x5cc4598b631286 0x5240d781ab02ee 0x20a28bc3ab0b52 0x309400b827918ae) (w 0x22c445387a1154e 0x4b409e81150e26 0xf3c0df4c158106 0x28344fb809104f2)) (q (w 0x4f428b8381182a 0x1f721c0c083025a 0xf3c50545178bd6 0x229c38988b304f2) (w 0x52428b85ad14ee 0x16842d385891fc6 0x20821c0c0830702 0x10f422b89490c12))) (q (q (w 0x282e1df83c10e16 0x3056096813d1111 0x282c612c2d12269 0x229c5538a77079e) (w 0x30943de4a0b8e26 0x5240b989490c12 0x1c4c1e788a71416 0x20c1c08a2b145e)) (q (w 0x26fc5cc90fa8703 0x32e2505c3810106 0x24f438985890c12 0x52468081731d12) (w 0xe044e189bf1416 0x32407843818106 0x23c04890ea9417 0xf9470789429733)))) (q (q (q (w 0x220c43889810f02 0x250e38988b11032 0x3ba612c3e50105 0x34f42c28c578196) (w 0x167c8ab8cf108fa 0x164c812874f1e5a 0x77439d80190e5a 0x5c61287810cb2)) (q (w 0x16a40da81b31286 0x20c09c813d025a 0x102c2f58b268367 0x3c7413c87810fba) (w 0x24e20dac88310e2 0x2e640df447d8f02 0x2a9c0d981b504f2 0x1c4c45888a70f42))) (q (q (w 0x4f409681150702 0x102c67441b38106 0x1cb4223874f036b 0x1cec82d88a312a2) (w 0x1e043ee865903ba 0x6cc52889d704f2 0x6ce0418381022a 0x1e044b181dd17e9)) (q (w 0x24e62d085930b4e 0x6ce04181b304f2 0x32c16b80891911 0x33c42c28a970b62) (w 0x1d3c734844702c6 0x1cb42c99025127a 0x1cec2f58ff32082 0x1e043ee865903ba))))) (q (q (q (q (w 0x4b409e888b16ae 0x270c4ae80830b52 0x32e1c081b31356 0x39cc49e82631271) (w 0x1c4c4538a77154e 0x270c4df89ab0196 0x32e04183810366 0x620d9c54b0cf9)) (q (w 0x3e9249cc5270a96 0x8e445884930f42 0x1e043ee871306f6 0x8e60ca89f71106) (w 0x2a641ca840b08f9 0x22c445387a114ee 0x111c0da49438e26 0x29444eb895108fa))) (q (q (w 0x5c0b885171286 0x4f40d581af0472 0x5242d48115025a 0x29dc28b85ac8357) (w 0x258a0dac149114e 0x1c4c4fb87810982 0x16542c485a7036a 0x111c54b41b58b42)) (q (w 0x1c4c52889d712a2 0x145c2d68a77114e 0x16842c481b502e2 0x52404183810356) (w 0xdb424b41ab8196 0x6b40d785851a1e 0x3cc47348cf1017e 0x33843a78f2d0b42)))) (q (q (q (w 0x41043968593204a 0x19640ee873b1fe6 0x25745ab87810fba 0x20c2d480cb0356) (w 0xd0c40040bf8702 0x31c469387870eae 0x23e47ec858d02be 0x229c53b881906f6)) (q (w 0x22c43d08f1d063e 0x3d6a065cb330e26 0x1034065899b07ca 0x3c74494804b02e2) (w 0x7cc08a8139182a 0x25243d08a27032e 0x22c440c898115a2 0x5946a740cb8e26))) (q (q (w 0x252476a91348357 0x1c4c45888191302 0x3b1450141ad8196 0x6b40b588890d4e) (w 0x22c440c89811292 0x3b2c50141ad8e26 0x32c0d681710d4e 0x20644c0894915a2)) (q (w 0x28bc4e687131162 0x20c05f89b51456 0x12942cf40bf8702 0x14640d6c4a90197) (w 0x640d7c013003a 0x8e6813888e836b 0xe0608d81230f25 0x2fa28bc4c30b3d))))))) (q (q (q (q (q (q (w 0x3c1a05fc0830402 0x3d2c4d243818702 0x167a3abc91115fe 0xb044b848f98b26) (w 0x68c5fe8f1c9287 0x2c9e2218fb695a3 0x47c5abcb470345 0x2e661bd815b04a6)) (q (w 0x2d1453b8a990729 0x3b6460ac7c10f7e 0x2444612c155023e 0x305660a81a29913) (w 0x3052658cb9913ad 0xeea60ac155023e 0x58c4a14cb98e1a 0x3dbc7c388169287))) (q (q (w 0x13244cb4ce582c6 0x29dc0b185b11286 0x339e34a8a109287 0x33a61ec82a10741) (w 0x343e47780811419 0x11be184830d08dd 0x1464690c5930e1d 0x29a2696c28d051e)) (q (w 0x51c2d24d4f8992 0x7400980190952 0x36163658bf50a32 0x8ba672c44719c9) (w 0x365608f82532132 0x430a6cbc3d10e2d 0x1a2c4ce4da992e2 0x30963048c249b6b)))) (q (q (q (w 0x29c26dfc05f0a09 0x56c5684a71827e 0x38d622e8ec89c1f 0x299228bce890a2d) (w 0x12a42cf4ecb84f2 0x2fd428c8013003a 0x1b2c3ee8611118e 0x6406547dd9d7a)) (q (w 0x4f4096873b0a32 0x258c32c90250e0a 0x315a065c2790ec6 0x9e40ee40898112) (w 0x1ba63748e348ec7 0x1b9c16b84e70d09 0x3b2c3ee9122918f 0x45cc88947dd8e56))) (q (q (w 0x1a9c21b4c57a29a 0x10dc6969172886f 0x1b2c6c285931cd2 0x396456c87dd18ae) (w 0x18e262bc72b1d7a 0xe82696c64f04d2 0xf6458182a90e0e 0x1a3c4bd4e35885a)) (q (w 0x186c374895f19e2 0x1554327495f961e 0x3b2e26c85750cfa 0x51a76ac5750c9d) (w 0x3b548ac4ed78202 0x16544284ee19cd2 0x283458385072122 0x34ac296869d134a))))) (q (q (q (q (w 0x3be64719123146e 0x1d4a065c7630195 0x1c1c2168ce90dae 0x15ec3274ce991c6) (w 0x31066208f6e9e63 0x12927a5c3c51a25 0x34f4096836d0112 0x3b942d08e8919e2)) (q (w 0x164c47c874f1e5a 0x1cec2c288a30e5a 0x261413c87630cb2 0x322664489308113) (w 0x34f63818ecb1e21 0x28fc69e8ef90e95 0x109a69eca370d0e 0x11fc32c4c27984e))) (q (q (w 0x3be63a791231d97 0x167c39d8ecb12d9 0x3b2e77c87050a2e 0x174a77cc68d132d) (w 0x12a22e9cbf51b0a 0x446c00c8f2d8a32 0x167c8af88d10e0a 0x281a2e9cbf50ba6)) (q (w 0x267a7adc6ab0d26 0x3d867ad89970d22 0x6926c4c3cd1b11 0x19c1204f7b822a) (w 0x15942af850c80cf 0x7ac0fa85cd0c8a 0xbc3ca878d148e 0x1e845ae8f1d0726)))) (q (q (q (w 0x1e1c3eb88af15f6 0x229c53b837b06ce 0x7ae38988b11032 0x173649682531219) (w 0x15947c3c5e10c99 0x6e42ca8e3a8acb 0x12927c7cec50b42 0x3e3c2d3817102d6)) (q (w 0x22d45b24f8f9d8a 0x22d62238163152e 0xd607a83330069 0x2722199c25320b1) (w 0x421c27f4a9782b6 0x2d9658380a30b12 0x308c7cac68f133d 0x440a7d2c9591352))) (q (q (w 0x10b483e4fb5879e 0x3e963548fa49f7f 0x26a27ecc787066d 0x3e967d286a91586) (w 0x309447e80a30a0d 0x1b2c159866e984b 0x33c13280351bf6 0x12dc1b68c251276)) (q (w 0x2fa44cb855d11b6 0x102c2fa86a70c96 0x2474218895919e2 0x1c4c4578afb0866) (w 0x3e3a01ac42d131e 0x7ac78e8997022a 0xdb422d849715da 0x92447e88db1276)))))) (q (q (q (q (q (w 0xd4122825304aa 0x263c38988b10f42 0x33c4219842d123a 0x102c2fa89591342) (w 0x31941fb844a806b 0xf3c24b41eb9c86 0x1aa401a43f784ee 0x409c1b683f6806b)) (q (w 0x19be0b98cf887ef 0xd687480351f49 0x12dc576cdad0e9d 0x29c2612c6a7132e) (w 0x944014cc99992 0x69c199878717d2 0x20643e48a7715f6 0x17d445888a7115e))) (q (q (w 0x1a9c389815b0756 0x33e657d8be89007 0x3092401c8031cb5 0xd601a90e90d52) (w 0x2572612c8c70031 0x136c8064dad9b9a 0x2d9447c885b09fe 0x12dc4f28ec50146)) (q (w 0x1a9c32589970aba 0xd601a913489b7 0x265a5b2c6091169 0x15a47c34dcd8d4e) (w 0x354c66c885a9c87 0x5740b04cd984b6 0x21bc2f4415d93be 0x17a61ed8d8e82c3)))) (q (q (q (w 0x3eb2437c30d1cc9 0x29dc141407b80f6 0x22bc57d88a7154e 0x354e6c58a4a8507) (w 0x3fc23cfc79f1e81 0x79625b81e51d8a 0x79447e88030105 0x198434790ff0cba)) (q (w 0x1dd435389971352 0x200e874863b006a 0x267c4c88db10105 0x23f42d68c6502b6) (w 0x7e426d858b0e4e 0x2fa4323864b11b6 0xa0c53b8aa715f6 0x43a439c88a7115e))) (q (q (w 0x2e044d489a11326 0x18ec01a85a90eea 0x1e7c4018713123a 0xd42d487751702) (w 0x4e42d340358c76 0x43fc32e81e48507 0x1aa401a44dba1d6 0x115c437888e806b)) (q (w 0x15dc8064727879e 0x3094254479f8afa 0x50c2d28cc30b26 0x439487691390326) (w 0x9345dd842d1e66 0x43e432e808304a6 0x43ac26d90ff096e 0xd489d82450d1e))))) (q (q (q (q (w 0x2544344035a1d2 0x197478c8a1089b7 0x3462401d1370d5a 0x21be32586470bb6) (w 0x33c26c7c13d2181 0x396e79a82f9059a 0x399616981090329 0x396a75cc4b71d71)) (q (w 0x3eea72dc0a106ea 0x1dd46d7415f82be 0x3c663848bba9b5f 0x2b32799c1391d19) (w 0x98455f8f811b1e 0x245a6c7c0a707ca 0x23de47b82531cb2 0x1e527c3c15b1d1d))) (q (q (w 0x234a7c7c1210232 0x1dd472c849506ea 0x20ec3f84fa588be 0x3eee25b85009077) (w 0x161a7efc2a91b0d 0x3ae4866873b1cf2 0x9dc3ba9113086e 0x18ec8b983e52022)) (q (w 0x20c4864fe3806a 0x3f8c35390f49fcf 0x3f8e3478fe7006a 0x27444a688b51485) (w 0x3ae457d82869fd3 0x1c4c4f78a11115e 0x151c0b884ee850f 0x29c75c8503157e)))) (q (q (q (w 0x444c21b8fe9096e 0x41b27f4c3e50b52 0x98455f8acd027a 0x208c05388b51296) (w 0x25127f8c3e513f6 0x451428148b5916a 0x337405389e5096e 0x239467c88ae9fe7)) (q (w 0x3fcc45a8e5b0e26 0x1a6c01a83e51fe2 0x3fcc4e448b58d4e 0xa1c7f488b513e6) (w 0x3f9c01a86a721ea 0x2842143c68f1fc6 0x33dc6c788b58d4e 0x16a47f182870bea))) (q (q (w 0xa1e3478fe7006a 0x22c449687c91f0d 0x453c52c87130d1e 0xa1c0cb80091cb2) (w 0x48408c874c99f3 0x7345218713022a 0x33e434789d11372 0x65c004803505be)) (q (w 0x149c3344287850e 0x33e62c1874d8a52 0x363e76682891fe5 0x2e527f1c2ed1219) (w 0xaa421683d919a2 0x23ec8518b4e9fd3 0x23ee3478fe305da 0x3f8e8898fe9086d))))))))) (q (q (q (q (q (q (q (q (w 0x2b6418dc31b13dd 0x23ee01a88fb1fc6 0x3b34353896b2145 0x27ca7f4cfe30552) (w 0xa1c01a8fe911f6 0x23ee347890c850f 0x13bc00c8f19160d 0x3ae447c85030a8e)) (q (w 0x24b275cc4b7014e 0xa5c5214f198d1e 0x3c6434781cd1cb2 0x453c75c88fb04a6) (w 0x444c21b8a591fc6 0xd416f87110b52 0x1a6c7f84297850e 0x27ba52cc5f513e6))) (q (q (w 0xbb41f28a592022 0xa5c1438245006a 0x3e9447b4a59a29a 0x3efc12b824d048a) (w 0x2d3c18d82530722 0xd44f98a590106 0x251218dc297050e 0x1a9c4b588e51cb6)) (q (w 0x23de1f2824904aa 0x6dc79a8e6505f1 0x2f4050837516b6 0x85410787510d96) (w 0x318c09c84330d5e 0x414c6c783e511ee 0x3fa432e8cdd0106 0xd42d482970636)))) (q (q (q (w 0x23ea143c287048a 0xa5e88984371d72 0x290a18dc0130951 0x45486d46af99ce) (w 0x23de3818f370ea2 0x91478c81491d1d 0x38c472c8539061e 0x10dc25b8425229e)) (q (w 0x3f5a29cc3cd2226 0x2d4c52cc3170712 0x47c0d1814916b7 0x1b3481383cd04a6) (w 0x409c1e68b5a99cf 0x162467b85ac96b7 0x5242d48eed046a 0xdd434788ec846b))) (q (q (w 0x68c1228257091e 0x2d6c0a48235022a 0x409c6738f190866 0xf344538a770d9a) (w 0x1c4c45887c90a72 0x12dc212914f052e 0xd41439113086e 0xa4447b42358b52)) (q (w 0x10948a786690ce2 0xa5e8898437096e 0x1096144828f1729 0x22c43d08235052d) (w 0x10dc21282870e26 0x205211ac0352226 0x2d3c05390ef089e 0xb441d582df15de))))) (q (q (q (q (w 0x4434004429793f6 0xa1c01a8297032e 0x2bd2004d14d046a 0xaa4041429788c6) (w 0x2cda29ccecd1b1e 0x40a400b8083052e 0x414c29c84eb00d6 0x341c756865d0aa2)) (q (w 0xd414382350012 0x164c44b40098b52 0x141c03084fc806b 0xa1e5908914846b) (w 0x43fa14bc1830785 0x11cc6ff46718d1e 0x32a44bc70d19e2 0x32e3c087630fba))) (q (q (w 0x33a421684b315d9 0x4b483547dd8f02 0x2bd665181bf11ef 0x16c2548c1191521) (w 0x261a590c15909a2 0x9cc7d449878b1a 0x257e4af8c56966f 0x39a25adc7811c69)) (q (w 0x3abc2834c579e7a 0x165415588870126 0x12dc7348c5711f2 0x1a3c5129113086e) (w 0x307a673c0090ce2 0x1b42754dff86ea 0x43ca718c67d0cfe 0x30a43c94e5b8012)))) (q (q (q (w 0x368445349199232 0xa5e16c82969853 0x368616883c71f31 0x339c2d480cb0105) (w 0x1f7487440cb9cb6 0x32e72d89fb0196 0xe9a07ec0fd066d 0x1a9c5014e5b8cce)) (q (w 0x336a747c0091ccb 0x257a5aac4c116aa 0x339c00480bf0eea 0x28488040bf9d1e) (w 0x11f439d85850842 0x2d6c05f447d8cb2 0x2fe0658e8f21d6 0x14e432e81e50105))) (q (q (w 0x79605f80cb19ce 0x2fc29c80092269 0x13f2004c0cb19ce 0x4cc2548eaf09c2) (w 0x247298e6911f2 0x14e436681e50562 0x3b3425b82890cd2 0x339c065865d017e)) (q (w 0x2fe3488a3e8013 0x3be450240cb941a 0x36d44cf41e5940e 0x1a643528a308a73) (w 0x28da0f2c1e50a72 0x391471145398d16 0x10fc3ae495f8382 0xa145194b5b8e52)))))) (q (q (q (q (q (w 0x44fc353869b1412 0x339e30b8b88850b 0x292c4e983d11c49 0xf5435589a09b6b) (w 0x336a711ca090e36 0xa145224e8f828a 0x274c50c8a3d1b6a 0x2aae04e8aaa850b)) (q (w 0x29126dac68f0509 0x29126dacdb50e36 0xa144e983d10d1e 0x3a2442c42859b6a) (w 0x16642c88ec710b3 0x362a6dac9d31432 0x3a045224eb99582 0x2b046f54eb99d72))) (q (q (w 0x3ae45248e93148a 0xa146da85eb0d66 0x61c2f58b889583 0x2a9c6a985fd129e) (w 0x289c3aa8713114e 0x274c50c82851582 0x2b062b68ade850b 0x26826dace231489)) (q (w 0x28f438d83d50d26 0x369442c43d589ba 0x36d42c883d518e6 0x274c50c8285148a) (w 0x178c20a8bd4850b 0xafa42cc25307ab 0x184c32842bf857a 0xafc68b83b09b6b)))) (q (q (q (w 0xafe1bd81190242 0x19fc33e806d05b5 0x144c28a858485b7 0x388c73491229c47) (w 0x193c75cc5930e5a 0x812133c65304ce 0x164c2d085d707fe 0x194c396874f0e5a)) (q (w 0x1a5450b420584ce 0xe6c19081fa84cf 0x1a56307820487ff 0x24c0c64ef98f02) (w 0x2d4c1dd838b05f2 0x11cc2418cf10592 0xde45a34f198e9e 0xb540a483bb033e))) (q (q (w 0x197c8c64b478472 0x1a5c50b4f359cd2 0x266408f807f168e 0x249c4738907143a) (w 0x9ec1228b031366 0x9a413c8f19216a 0x11cc218840b1df2 0x1cb43c0874f19e2)) (q (w 0x20c2c98f348d2f 0x1e043968b030d2e 0x18444ad469784f2 0x2d1e7088a1c92b7) (w 0x3c6677c8a010d4e 0x254279ace111261 0x38444884f999c22 0x30548b489be9f4b))))) (q (q (q (q (w 0x3cd47cc86091f4a 0xeac31d874f0816 0x9143c0872d1606 0x305678c827904d2) (w 0x2460a8e1114a1 0x1e04396895b1e32 0x2614004896e982b 0x3be460a90b50d2e)) (q (w 0x1a5c23f874e8d2f 0x287234bc7810e5a 0x342c4cc83d10d52 0x305677c878112de) (w 0x342c78cc6a91331 0x2d1c77c896f0f02 0x2d1e34b8ef9182a 0x17ac4df8c8912a1))) (q (q (w 0x2c0c3298d972282 0x2d1c3a7840b0d2e 0x30560cb872d0f02 0x244475c83f719e1) (w 0x1a5c6cb8659130a 0x1cb43c0874f0862 0x22448843f7982a 0x241fb40898f02)) (q (w 0x1e043968ee5168e 0x342c1e2831487ef 0x1d2c21890d0862b 0x20c3c081e50e9e) (w 0x1a5e3c08d0b062a 0x10b415690270925 0x36125a3cd87078a 0x2d1c772874b03ba)))) (q (q (q (w 0x1a5e3c083f70d2e 0x247348e810195 0x1e045a380830e0a 0x7747884b478d2e) (w 0x20c00481e5216a 0x342c34b8b47062a 0x42d44c241e58f02 0x199c57643158012)) (q (w 0x1e046c3842d0ea6 0x1a5e2a78dde8ccf 0x1e047708c5f0aea 0x2046a74b478a1e) (w 0x174c51f8b47141a 0xfdc3c086670106 0x20600490b51222 0x2451b868b1419))) (q (q (w 0x1e0469e4667a16a 0x20c51f8667216a 0x2b1c0aa90bd0102 0x9ec47789110c76) (w 0x2418a81e5048a 0x2c542484667a16a 0x10b4481872f0d17 0x199c6be83c51e96)) (q (w 0x23bc0aa90bd0102 0x2485a8ac71222 0x9ec12287810c76 0xeea040c31503ca) (w 0x409c24883770f1e 0xe0c2168781055a 0x40d41e2882f1b0e 0x7961e28d130e72))))))) (q (q (q (q (q (q (w 0x15143a98d931be9 0xefc184843105ba 0x3c3c081811fae 0x2872007c38b002a) (w 0x285485a82dd8d46 0x3e040800f1332 0x462a18ac4d70b69 0x2852333c5911df6)) (q (w 0x199c16ec99905ba 0x20400790b512ae 0x77428c400f83ca 0x199c219827512da) (w 0x1e0400d896f0a8a 0x367463984a48d47 0x3bec7658f231b4a 0xfdc3c085910a8a))) (q (q (w 0x1a8c00783d105ba 0x3e1fb808103ca 0x3bec63b86150ba5 0x101a16eca1d0b22) (w 0x174c30a87770b32 0xb72203c5911df6 0xfdc20390b51e32 0x794351800f0f02)) (q (w 0x2802007c08107ee 0x225c73481e58d4e 0x1e3e3c08d0b079a 0x1b3439790270d15) (w 0x101c3c787530e9e 0x1e047ef82dd0d46 0x3c1e6808107ee 0x1a6c50e42dda16a)))) (q (q (q (w 0xb740408a15216a 0x10b44b68ce8880f 0x25b400e468b8f02 0x16641de861508e6) (w 0x342c333838b0302 0x151434586a32106 0xfdc3c082dd080e 0x3e00783cd0102)) (q (w 0xf342398b5319e1 0xb7630a83148103 0x383218ac4492079 0x32544b744078c2a) (w 0x32440ee81ae8b33 0x9e41fb878115d2 0x18e2333c00f079e 0x33c47da834d02f6))) (q (q (w 0x77432c85850452 0x3acc1fb87810ca6 0xf3c417866704f2 0x242cc43f7801e) (w 0xf5c0cb808907ee 0x3e333800f079e 0x7428c84a50a89 0x2262bf8f130032)) (q (w 0x183c044873b0b09 0x1e045af865303ba 0x32440da408984f2 0x9e404484070d2a) (w 0xf9c57340898f02 0x2e621ebc99113ae 0x138c33e43f7882a 0x60425244078dc6))))) (q (q (q (q (w 0x105475445998312 0x1b1c3618f4c8c73 0x69c01281a28ccf 0x23540b5801e8d17) (w 0x136a00fc0a3013a 0x7c4a288e502d6 0x7e0e081bb1c8a 0x1086397842112c9)) (q (w 0x44aa26dcbf50b3d 0x12a42da46a38826 0x31f410a478f894e 0x225e63e8492905f) (w 0x4040c6490384ea 0x259601d8bac92af 0x12aa573c37b1881 0xb4417b898b0136))) (q (q (w 0x1a02255cbc907a6 0x13744c5c28b051e 0x244d94b4792de 0x2d7e0178f4296a7) (w 0x2f26264856d076d 0x5c00886a710d1 0x5c7ac48698036 0x3d9260ac28f0516)) (q (w 0x21d430645218a42 0xa24766914c8c1b 0x21a6347886912f6 0x43d243ac2551c0d) (w 0x2e544bb4c418d22 0x216c348869f12d6 0x5c008801b1882 0x33b2620c28f0512)))) (q (q (q (w 0x36b262fc95d07b6 0x312a644c95d085a 0x1b64625c28f0512 0xa2c33f4c958cd6) (w 0x1d8435d4ce9851e 0x30544c587150b22 0x2614348897b19d2 0xc44147828d0d4e)) (q (w 0x131c2d8428d89e2 0xa241858c949317 0x10fc6cc430b851e 0x2f365e6871c992b) (w 0x3222674c5551afd 0x27da644c95d07b6 0x5c008801b10d2 0xf9c5e6868090d3))) (q (q (w 0x1a7c4bd8959033a 0x21a421288670d0e 0x4400d828d12d6 0xc44147828b002e) (w 0x219e3c18aca851b 0x19fc34081110d75 0x25cc188828f0516 0x1a1c4434311851a)) (q (w 0x5c008801b0622 0xc4418589768623 0xa3614689731d02 0x25aa185c30b2299) (w 0x1a3c353897b15f2 0xa344fb828f0516 0xa2e00b801b0022 0xc2a188c8570bcd)))))) (q (q (q (q (q (w 0x4414689f70012 0x1d02146c0170036 0xc2e36084d52172 0x21da42bc6191b05) (w 0x4400b828d0516 0xbfc27f40118036 0x440d640178b6a 0x19f41ab86ee835b)) (q (w 0x33c63e428b8d02 0x69c0388016851b 0x22bc0a487c915f6 0x124a00bc5b91162) (w 0xbfe3b6849719de 0x2f94209829b0811 0x21a637d88468813 0x25ae2639047058d))) (q (q (w 0x3a5a4bbc6151d2d 0x9e45704af98c1e 0x2f3637c85ae95c3 0x812676c7311a41) (w 0x3b4c5d542058ee6 0x37aa677c4fd0ee7 0x105c3a04d0b8dbe 0x168a689c8011eea)) (q (w 0x1a465f4d21827a 0x34f61c183c50e6e 0x353e047809b10ed 0x49a6bec1190f15) (w 0xeac0878d271ede 0x15ec75781ae9b07 0x77432c8611035f 0x2345054d878ca6)))) (q (q (q (w 0x2d1453f8ffe9417 0x451c76d86ae9b2f 0x1d143608d970522 0x1c4c4548a7f082a) (w 0x393451d4d998bc6 0xa443608d990cc6 0x178c20a8d970e8a 0x198e38988a914fe)) (q (w 0x30d65288c351385 0x9f26cbc5df0c99 0xab4729427d810a 0x1e6c50889a91baa) (w 0x29423cdc9c3073e 0x1e6e61a879b0e36 0x169c7468047056d 0x12dc4f88e68986b))) (q (q (w 0xade61a8043056e 0x30b261ac69f1351 0xdec6134d998582 0x2df60238b7c984f) (w 0x2db61c882b716d9 0x36b607c854d01dd 0x56c5d98bfd034d 0x37561b68c7c97fb)) (q (w 0x425c0df88f70375 0x4f401c81c091ef 0x2f2247bc26311ee 0xcb46664df58bee) (w 0x1cfa666c309061a 0x1e8453b88c3179a 0x1a1c51d4e07900a 0x17cc2af83b69c1b))))) (q (q (q (q (w 0x3aa65b781a69ca7 0x2db65288c4716d9 0x3d0a759c6911421 0x10c2d14eb98232) (w 0x1e6a023c591008e 0x3ca470645a396da 0x15542da479b9d66 0x15542dd4b6d8cfa)) (q (w 0x3ca445a4ecb8aa2 0x1540d34ed38b46 0x439c6ee4ee180ee 0x31b62718c6c9df3) (w 0x3b4c789c9ef0b45 0x2bd657a8fe09da7 0x1ab432e8f2b1351 0x4044708a110d5e))) (q (q (w 0x1a3c52146af90e2 0x3c66034806b18d2 0x3c6435782ab21e1 0x10541cd46af93de) (w 0xb9c83a4f19823e 0xf348138fef091e 0x168c76986ae85cf 0x33dc5f488f28d5f)) (q (w 0x3fbc862824504e2 0xf344c6863b0f0a 0x85419782e697d3 0x21c41bc8b2485cf) (w 0x4540218131072e 0x2fa4517827505ce 0x22bc57d8711131a 0x22c43d08f19126a)))) (q (q (q (w 0x2452989c30e26 0xb9e1e682911442 0xb9c196905118f9 0x3c6449a898d079a) (w 0x270c38988b10f42 0xa44510800914a6 0x45482742e7a1e2 0xf140aa82470346)) (q (w 0x296a197cdb1126a 0xb9c1e283ab1a5e 0x296c0f0832e94b7 0x168c35782e71442) (w 0xaa478942e79da6 0x1abe2ca8de0865f 0x16947a185892005 0x20647b783b10686))) (q (q (w 0x45408c81211162 0x1a3c5998713096e 0xa444fe89ef116a 0x270c1bd82df02b6) (w 0x296e10e85b093fb 0x3b4c510832f13f9 0x43c42d182e713b6 0xb7c40142e78b46)) (q (w 0xa02197c9a915ee 0x2d8c57a40438086 0x652140c3e513b6 0x23dc7228803846e) (w 0x10c14083ab07ca 0x2bac45a49fd84f2 0xc9e1938ccc95d7 0x9e41f289fd0375)))))))) (q (q (q (q (q (q (w 0x4fc57582b893fb 0x21c404781bf00d6 0xeac19389fd025a 0x9e447b80430502) (w 0x24541f285a31da6 0x15bc479404385ce 0x425c050895519ee 0x28447cf8b910382)) (q (w 0x9b41f28139159a 0xc9e84e83ae8503 0x270c33182811269 0x1c4c4578afb05da) (w 0x28bc510800914a6 0x24542d18ed30086 0xcc4197404385ce 0x191a140c3910566))) (q (q (w 0xcbe49a85e30492 0xa044e183db0375 0x168c02182e7122a 0x17dc15e8d7090e3) (w 0xcdc3c38c711a4e 0x29dc1c986a30356 0x2ccc1bd88190f42 0x276c45888a70cc6)) (q (w 0xf6c1e787131386 0x21c40108039036e 0xb9c48a82911496 0x2452980431352) (w 0x3b4c51085a3145e 0x4e433189348357 0x28840048a53050e 0xb9c48a85a31da6)))) (q (q (q (w 0x168c0218280866f 0xec410b90328cc7 0x2ecc67086a3075e 0x21c60a483ab06f6) (w 0x21c44ed83cf0381 0xa4452586630072 0x10c4d482e7122a 0x22c43d08819066e)) (q (w 0x28840048a530e26 0x2bda331c5a31da6 0x21c648a83db16aa 0x10ac47bc7850925) (w 0xebc21e832f07b6 0x2d8c4aa8cf71532 0x198c4e18871212e 0x22bc40c8a7715f6))) (q (q (w 0x1c4438988b1114e 0x294c02182e7122a 0x3b4c51085a30012 0x28bc19b81ab0292) (w 0x33dc2f18df88357 0x9141368261126a 0x245298a2f0356 0x24542d18ed31442)) (q (w 0xe441241ab85ce 0xa1c1ed8c9d1c8a 0x6ac13c898d1386 0xa020d5c2e7122a) (w 0x168c02181ab16fa 0x6ae30787008087 0x3482140c62317e9 0xec54f42878972))))) (q (q (q (q (w 0xa0c72281c10b42 0x1a4c520426f84de 0xb9e75f89b68507 0x4a197c5f51b79) (w 0x30ea19bcd9d09ae 0x32d42d845a38cba 0x198e0ad8a77146a 0x263a412c4bd0b4d)) (q (w 0x4d40dc48718d3e 0x3861ae80e0826b 0x1c8452f8aa9178d 0x1da66358768931b) (w 0x26e24fecb7f1381 0x5fc3c74a9f8d26 0x51a575cb49030a 0x3b5c2d04af5801a))) (q (q (w 0x19b4296896495ef 0x26da4b2c2ab0cd6 0x29fc5538bc71d32 0x27f4390887b10f2) (w 0x15745e382e6964b 0x27f43908b250c8a 0x2d8e5d7864485cf 0x95c5f785731b9d)) (q (w 0x2ebe78789be9723 0x26c232bce790cad 0x34248554be98d32 0x31a48a94c6b84da) (w 0x3e244f484c50576 0x56c2fa86931372 0x233474c915298e3 0x17d44fe872110c6)))) (q (q (q (w 0x3dfc08a8fbc996b 0x233c2ef8e5f0b42 0x162c262881905ce 0x16b47c48c710b12) (w 0x25f445b87bf196a 0x26ec27886931372 0x17d41f3898f13fa 0x3fac0ad8baf1386)) (q (w 0xb9e4df83e911fe 0x26c44df83e717bd 0xf9c43842e785ce 0x3a8454f4871937e) (w 0x2c94322856d1362 0x263c1e88871136e 0x26cc5d789c307ce 0x2fa2438c9bf05ce))) (q (q (w 0xb04608893d1aea 0xb8c0cf42c18b22 0x93453e88cf0f92 0x5240c2893d1822) (w 0xb044dc84e90b72 0x3a2408a81311116 0x178c48f8591166a 0x168c4db419f93fa)) (q (w 0x35fc02389b10d4a 0x17ac4ae8aeb0bd6 0x67c43885fd127a 0xfa447f82e71366) (w 0x26fc7f583e7131e 0x263c54f8baf1386 0x26fa0cfc9bf07ce 0xcba0cfc19f0e36)))))) (q (q (q (q (q (w 0x3e8452e42c18816 0xb9e0eb823e85c7 0xb8a2d1c4c71f11 0x37aa352c5f502b6) (w 0x375465d48718db6 0x3a4c4da491f991a 0x1afa0cfc9bf033e 0x17565f0870f0baa)) (q (w 0x1c3a3ddc1e90f75 0x40408285b70b9e 0x19742c885a1127b 0x29f68b5864c9387) (w 0x34a46bc8d70e25 0x38254fc9eb1e52 0x1dc3c640e18ab2 0x19745d54b2580fa))) (q (q (w 0x2f7e4f58baf896e 0xec41d787eb2059 0x2cfe2fe8b3e97d3 0x1e4071802b0351) (w 0x3bb425b90928057 0x2e0e2b98b8281c7 0x30a2638ca9f137d 0x111c0a987131d0a)) (q (w 0x26fc54f8b529853 0x317265ac73913fa 0x1dd48674c5da19a 0x31763ba8c5c9977) (w 0x33362fe824d0c95 0x1bac37784dd21a5 0x342604e8e3a8dd7 0x26ca614c5fd1851)))) (q (q (q (w 0x259c17c4a9f953e 0x1a9c6c789b092cf 0x111c7514d21a29e 0x367627485b89a4f) (w 0x36f61c58181077d 0x32925a5c4b71695 0x4f46534ca5827a 0x67e388819e994f)) (q (w 0x3b1c5c48101094d 0x3f742254dcf8eee 0x1c843ae8deb0696 0x2bd26eac7fd105a) (w 0x1142eb4af5802a 0x67c63840458b3e 0x378612b8f1698e3 0x2fda523cdc5148d))) (q (q (w 0xdb61b68d1518fa 0x1dac768835b1749 0x373c59a4bf78e56 0x38ee2c88e891b9f) (w 0x1d822afc55f1bf9 0x1c841ea410b8216 0x39e6201834e87ab 0x364a74cc35b0ddd)) (q (w 0x414a2ccc4b90b32 0x4846be4ea18cba 0xff4194834e9afb 0x4840138b32869f) (w 0x15f450543fd987e 0x34542288fd09417 0x47c4934ebf84b6 0x5443c64ec7920e))))) (q (q (q (q (w 0x244fc41518296 0x3b4e2708fd49da3 0x1e5a39ac59b0e69 0xee61c183a30772) (w 0xb54642835b0785 0x1c3c5ec904a8f2f 0x6c32e83830b2a 0xee2642c30d0626)) (q (w 0x2f842008c850266 0xe0c32e85950e1e 0x100609983a68773 0xc5c156866b066a) (w 0x6c1c1865d05aa 0x1d9474c4be18772 0x40408383c30e1e 0x19fc34085510706))) (q (q (w 0xe9a642c65d17c2 0x3c4e156866b066a 0xc5c3cb810d17e1 0x2f843408c851e26) (w 0x197400a801b0772 0x109460a410d8706 0x19b461d84a48773 0xb6425382b117c3)) (q (w 0x43432e867f0cfa 0xac40d64c158772 0x16743364be197c2 0x118c38782ad1e26) (w 0x1e5c1e186bb0eca 0x2f8416c868100d6 0xee408683830cba 0x4345f043b9982a)))) (q (q (q (w 0x3f52086c0110cba 0xee4086879789d2 0x33b400c410d8cba 0x1ac34043b98dc6) (w 0x32165fa8668982b 0x357223bc477062d 0x1b3c6424ceda1d6 0x11dc32e81ad0032)) (q (w 0x1ac16c8011224e 0x1c342cf4477835a 0xb642738ee29abb 0x32147868b0c89cf) (w 0x1afa771c65d17ea 0x43a2189c6bb0626 0xe245a146bf896e 0x29c76183c105f2))) (w 0x6b2761c4ab07a6 0x6ec6518f0d825a 0x1e27 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,28317776298909169624835092882556359134184931999748),(4,16979533911),(5,1805979735667294212),(7,16980385975),(8,163),(9,119860593524869),(11,7647000798269594476052468138770457),(12,119860593524871),(14,119860593524883),(15,55616491349508640773226512),(21,693328631907169929454030012421),(25,124521868339641412000743429),(26,140202430685341),(30,846764701413228677),(31,1026920232118362265),(33,17047003262),(34,619037123106298518987569537158),(35,14429757573),(36,9298190447976543060101),(51,67102725648525156399890567),(61,123615875086324775648419849),(64,76471531784136808924979350),(65,1139537711398584407),(68,139103322169497),(89,45199187740554295383354310704821764100),(95,136354877866057),(99,9961593115210722435078),(101,136354878521464),(105,109963243364404),(106,69823804974946434722029711),(109,7600914342913118437519),(110,51177427936563469212387987540404125700),(112,131402243891334),(113,1135033013870600340),(116,10330568516987066195975),(117,3468379739159299039239),(121,4422080338314117699579800034803847),(126,1033125767164584837124),(127,129660319644891343849947155),(133,77682892826202086195781779),(134,127008962437301),(135,1491011),(136,17114800353),(147,19949194611137382822494212),(148,9150292209824074612856),(151,846777897163399315),(154,5903665252851260653701),(155,115460939060763134205345854),(168,14647012049144898576388),(174,983027757818548728225922801668),(175,14647106643980540108804),(176,307041169708493860410606764060),(179,56826403581734248630999351744270606340),(180,212945636025492529259076435972),(199,963870386419859607),(200,113949781466451338357882935),(201,846764701547470995),(204,76473081297118850762317849),(206,1121527164602957921),(207,16711581748),(213,123709756727446),(214,9798992004),(215,1013429776953229513),(217,1040455772763971782),(218,14631420108),(230,299612320325443395514253123604),(237,1126021967331434643),(238,140752589545632),(240,2302073),(241,544953148775776264),(242,117661166936150),(243,232751467765222564116929134614),(245,945882304302626810206836080670),(246,8376949633909195151582347344945156),(249,548888),(252,2515281262251981717995589676318748),(256,16980582553),(258,1148557008301703387),(259,218259904036963),(261,71635791567149200395419796),(265,8228094621026117386380),(268,125355601133596),(276,9445872500153832145056),(278,69820152100722944894230553),(279,11363649242107862130708),(282,114362699776135),(283,1212563),(284,8523224525002107011222),(307,1035945570160263241),(311,8301863584571713593492),(318,240188780329932554224498057238),(319,626473226191561373581543989405),(320,8449613206687204286623),(321,138553901154345),(322,7181353014),(323,115462211051653),(325,1144041314113405126),(326,6973598930423556219023),(329,421967749017621098016838501415330152333316),(331,8523251546600273862791),(334,11363649242107861958661),(335,10773348923201055662084),(343,1062975419295572101),(345,810742502202318980),(346,905331838540906661),(347,110512999563429),(348,1026919682631049348),(351,540419908405385789073630399235132445892629),(352,57126431012789236640964640),(355,10847144907794660253702),(365,8781690634856698331304),(366,1013428127752904905),(369,38388006882169101574660118),(370,1040449724912705683),(371,67103463518288104782012558),(374,12148088985),(383,633902378396380561943664279712),(384,1026930679424852100),(386,5152356029419381379832756267360411),(387,1806001728584532012),(389,940910600928002083761643561082),(391,77075810226505036154028182),(392,14942295096402295488540),(393,9372081034555299676359),(394,1720444884831559711),(395,102266259734690),(397,65894242622850079749456006),(398,8744680039376146169992),(403,6287858970060702717543058422087702),(407,38388006895682650913603616),(409,84628386433217747979804692),(411,8043748802220925706402),(414,1396146124343336982),(415,208915598762076),(416,1720444882952527919),(419,14093884496541143916583),(420,846776246755074196),(422,9445561728687785902230),(423,105016045478050),(425,569517405582540486678446145689),(426,93702598165064096694992915),(434,1540282755714834454),(435,103374594981762691779411975),(438,53500944983690584966439052),(448,262463237855265752723526688774),(455,837769598330101906),(462,837771247731761301),(470,13909417040410885677094),(475,29319919505397767626555414),(476,77077839584555615481380999),(484,631424381885793091214239760504),(485,16711606453),(490,38388006895683748143300637),(491,1153021568218480680),(507,37782510923150869070585881),(508,1270082716897075218),(509,130870721258093759498174490),(510,84629271732816998652125189),(511,6247685326002871438342724295802900),(512,846776247694688403),(514,100067639189659),(515,1148544913740849359),(516,14020912673430744506413),(524,17614096554156082120650568836170743836),(525,6247289199093131545702422945169428),(527,9408852888674442166429),(528,9334908288042517389459),(529,77075699505508196780597405),(530,15369576611),(531,84628017435285879810891796),(538,3481969),(539,15436677241),(553,140200551743650),(560,860288145685758111),(561,1148522920622260386),(562,77077212197062438848536726),(563,8523220018653901873302),(564,9445881510650212442287),(567,1144019320927789214),(568,224307217989731),(571,5172586446448372684998147017162884),(573,1126021967331451037),(574,2854839789553266182383613595678464117132492953),(589,8523224525001905701000),(590,1459221259950268420),(591,188022797295683),(593,213861857525859),(594,887298196832829572),(595,896305396087570564),(596,950348591616016516),(597,8523220013705361375385),(599,1459221259681832964),(600,12027736550504854511622),(609,1026932878649892996),(617,12027736546106405347334),(618,16913375373),(621,125908712833230),(626,8191322758109539254407),(627,9408879933364500881543),(629,963883583378350214),(630,549710364806472495737670254724),(631,1035945575865442438),(633,1139532766213562525),(636,8707894637619850805385),(646,15053020595190753755202),(648,923326993851793540),(651,125358420099272),(652,119860593524899),(656,269902968640626434001976442908),(658,126941195970631135958433804),(668,1117018059967357001),(671,1860056470931497033),(673,7933005284632488460420),(674,1761476),(685,77077544328550300773507217),(687,12986944720490987782175),(688,77379628132933025953734813),(690,12986944719391476154397),(695,12986944728737324982289),(704,76473708580975357479624729),(711,1751949738842415122),(716,8523364146487838040226),(721,846789373845033079410140831769),(739,1801492083522560018),(740,1387141674538803220),(741,1878030185027371028),(742,8486204919017993150497),(745,77380587539281739475484824),(746,9372081020809457844379),(756,103366241026201),(774,2150173131189928875084353894891550),(792,1008928926440464542),(793,1144037465621446814),(795,1031423831812808851),(796,11363757329598631878681),(811,77380661308245834894655648),(813,100616656642183),(815,15436906723),(817,124830114288837714772418585),(819,51177813408810595619684113652467777542),(823,828762947891486873),(824,15436415097),(828,619042261483807790925434208406),(829,15790975927630359339028),(837,1261025489527685125),(842,1153060607929049303),(843,1004417080006090885),(848,125908510998661),(849,11363757328498919055401),(850,38388006895679900456771609),(855,13154820243),(858,7748727289401961281181636551303190),(860,126045163959114853190877234),(861,139654017376430),(862,60755311558116503454924933),(863,110514140414073),(872,1400689311288639550),(873,138554371768524),(874,138554371768492),(875,130307430383788),(876,138554371571884),(884,1153061707440578735),(885,9372022475663905243337),(886,16040902799),(887,139654017433774),(896,122060489285782),(908,140754199945369),(915,571985124415605576113379786897),(922,1017933924859789459),(923,140200014946454),(925,140754468610253),(934,125909249695949),(939,74960817199948342495608856),(944,9482775003198496850098),(945,140752589545625),(947,77380661420840224095264902),(948,633902378359342955308560679056),(952,17114833145),(953,1135033015347060932),(955,14899929286),(963,1540282755446136851),(964,67102393472023290916814995),(965,1769950938648330244),(966,1787965337157812228),(967,8191322731717166416004),(968,124824616366432827151122451),(969,1823994134176776196),(970,1842008532686258180),(971,1040455773166428295),(972,1751958533056086060),(973,139652406165607),(974,12987079838376688615455),(975,8043721778971679006760),(976,3547445),(977,2039961),(978,178283314408939000453610389508),(979,3350793),(980,3350797),(981,3318031),(982,3481873),(983,3547409),(984,1769972931565568044),(985,14352044320389790793794),(986,1585320401457348681),(987,3252501),(988,139100503318676),(989,86321931657268),(990,8377207150223629689048501349703702),(993,2892057),(995,3514649),(996,3547417),(997,3219739),(1000,3318043),(1001,3350811),(1002,2892061),(1003,66526292500535),(1004,3514653),(1005,3547421),(1006,9335079445720622080169),(1007,3547423),(1009,3318049),(1011,3252517),(1014,3252519),(1015,3285287),(1017,631418941461381932449369677974),(1018,945866433941897337),(1019,14499618272979467206722),(1020,14794766178158820032578),(1021,1783483730447679532),(1022,14942340130748496445506),(1023,1819512527466643500),(1024,1842030525603495980),(1025,7896026205551422767238),(1027,2039991),(1028,3121461),(1030,140202431144134),(1031,6789122479188067024919),(1033,3137847),(1034,855786745887121574),(1036,3547447),(1037,128452353245149422426816524),(1038,1482899),(1039,905324692319305875),(1040,7748727289405614060789395989651518),(1041,69823878703367138647023751),(1042,15369609364),(1047,6420196608762025509004),(1048,3252549),(1050,3252551),(1052,819741999438700567),(1053,2679079),(1054,30830486416546749686530052),(1055,16711606425),(1056,3449161),(1057,3481929),(1058,1787978535861379090),(1059,563017031751532604),(1060,14610298737421724516418),(1061,124826092304153396034289690),(1062,126035128804232467466305562),(1063,9150490359409638965264),(1064,74960817064825511073480744),(1065,1878068121400131634),(1066,17181909173),(1067,123709488029855),(1068,37783433305411991298613273),(1069,756685010740740136),(1070,62870636653085369849487502),(1072,3449175),(1073,3514711),(1075,16711950505),(1076,563016480049299507),(1077,1134987379439861884),(1079,1010265461440143036156815343645),(1080,1720506457818898526),(1082,12986944728737324965905),(1083,963850593599782998),(1086,1878069772278267964),(1088,1855536379099480096),(1089,819735405523927094),(1091,1035908187637710950),(1092,1008886589873487968),(1093,810728206269186100),(1094,3416421),(1095,8523251547150365327510),(1096,110511791440006),(1099,77378263046842276631543965),(1100,9224371949235441213587),(1102,1860053722890649650),(1103,125908041670792),(1104,1466516),(1105,1117012568181407864),(1106,118210788761747),(1109,9408771818932743168154),(1110,38387896201690914952200230),(1113,9150409303414520447096),(1114,139651399532665),(1116,15385147558008749203476),(1117,4686035992508094652447),(1122,15237582613719651172374),(1123,1040455772629491847),(1128,15369216133),(1131,544953148775759880),(1132,140754603188397),(1134,9150292207624044707960),(1136,125907571474579),(1137,1153060609606844620),(1147,628949711434202872629452800160),(1148,1794244),(1149,126454038732824),(1153,77379554345954532427841693),(1159,554659404659050867546205044872),(1164,8215069157966257656968425051930630),(1165,136351522037812),(1167,77378041681403195285545105),(1179,1540300897656692758),(1180,1076480171736342663),(1182,8338914727846705537171),(1185,1022598924939274769736325849119),(1195,7895918115861831000198),(1197,9445881521098324664503),(1199,487803992264968770081652883496),(1200,109961364316184),(1201,140754468765844),(1202,9298190461721445212293),(1203,68915560930593840873668740),(1204,9371950409823261671582),(1205,1182078345683406479799258878105598260983160838),(1206,1153060606586691772),(1208,15237433991081509568534),(1210,109963377582134),(1211,1013428127752904839),(1212,37782658542159797328248864),(1214,124830113842983000930181145),(1215,139654017458353),(1216,11437553330685045284895),(1217,1026940575633997924),(1219,1540282755445891091),(1221,12617996332616364138518),(1222,38388006913698149270216735),(1226,8449437547607555735699),(1233,1711437685778645052),(1239,77075810226508334890238102),(1246,16711491737),(1249,1040457422702567571),(1250,7416419872882549883013),(1251,756688860038086696),(1258,11437553313092724842521),(1263,983027757818548728225922727940),(1265,60755274673633356132974724),(1266,125907571515539),(1267,274854729019115365490221441030),(1268,103374594981762691779313686),(1269,125356406153268),(1271,139653278580857),(1272,8449559153044570308740),(1273,125356540370998),(1275,1116972980930379896),(1277,15302459513),(1278,136901278269492),(1279,138553766936697),(1285,61964864567030737729060999),(1293,981902380337037398),(1300,1008926177124515936),(1306,15237433991081509568537),(1315,65803925514002631188444720421774032925),(1318,1144034165945630846),(1322,31133418946815949248544841),(1323,12618036870511105556559),(1324,6789226073525979463830),(1325,103366367625806230646415382),(1326,1720444885033271358),(1327,14093884498192558907423),(1328,6383316631413488566420),(1329,1720444882952806462),(1330,140202833739936),(1331,28412966809682178847457300),(1332,28412966809682178847457288),(1333,3579060201952221798408),(1334,108313439240333),(1335,12618009843414641926166),(1336,103366241173657),(1337,99517748977817),(1338,1148536116574019782),(1339,3383639),(1340,3383607),(1341,18740379584583234373206036),(1342,29319845686869884097708052),(1343,3416445),(1344,3121505),(1345,37783433354953239219109920),(1346,37783433323428041827393568),(1347,28318010464902690997973752619012672195767316824068),(1348,131401304367238),(1349,130857387319462),(1350,1720444885033345086),(1351,26297162157928485549711380),(1352,3468379728164182761491),(1353,232759024547822918320613670929),(1354,13023973324872827199510),(1355,7379517332449589927959),(1356,1540282755446104086),(1357,109963377033257),(1358,2056340),(1359,98964167376948),(1360,1396149973036736534),(1361,11437373172956055117855),(1362,140754603188460),(1363,3383679),(1364,3137917),(1365,905324690440110213),(1366,1013428127551529110),(1367,115462211010693),(1368,118210990350469),(1369,11363464594523139842073),(1370,136350717411356),(1371,12618009843414641926169),(1372,141303955292256),(1373,1134995625105686558),(1374,105014904504479),(1375,828749752879464584),(1376,38387896242242555669454880),(1377,17114833084),(1378,14429888665),(1379,1116981226327769118),(1380,141303955308668),(1381,17181909161),(1382,7416419872882147139732),(1383,101715094208552),(1384,18135916674775919785852948),(1385,55616233081574214498320414),(1386,9408555634605287456910),(1387,140754603188412),(1388,17114833077),(1389,15302459560),(1390,3137889),(1391,38387896242242555669512224),(1392,140202833854617),(1393,141295700902008),(1394,2548021),(1395,26296424243129542303227924),(1396,7416419880578728534151),(1397,8523395679379462021252),(1398,140754468503740),(1399,101708449775640),(1400,29319919527919614859411478),(1401,29319919527919614859722784),(1402,810733705035423879),(1403,7748443244663047118980),(1404,1013430327111729287),(1405,3514721),(1406,1040449725517078678),(1407,101712878960664),(1408,115465033918161135642271766),(1409,140754468946101),(1410,101716972601368),(1411,14094541001),(1412,77380661434329030999867565),(1413,999917328266420359),(1414,127008962543780),(1415,140204712927420),(1416,88520953937948),(1417,6789090952340601815068),(1418,102266461036706),(1419,1396146124410445839),(1420,13758963860),(1421,1387138925356941332),(1422,756688860037414952),(1423,101715093651496),(1424,12618036868861837647879),(1425,262470492037476332793191841836),(1426,14647043593583743614985),(1427,17614339905927684190041041413173665798),(1428,103366442524819),(1429,896315842521899142),(1430,9445881484811152122009),(1431,3088693),(1432,2531449),(1433,544965795038658580),(1434,1761428),(1435,1013431975439212689),(1436,1139534412930949280),(1437,855785096552300691),(1438,9445872479810987868322),(1439,314474552489432272435614580767),(1440,112713432350856),(1441,105015844151461),(1442,3416373),(1443,127007083225174),(1444,8523395679379461947524),(1445,125907571548307),(1446,112713432014995),(1447,125354527105048),(1448,139654017433777),(1449,1139528365549494324),(1450,1031425481885515909),(1451,18135842874288826065534996),(1452,963858841211764822),(1453,1720444882952609847),(1454,3449209),(1455,2068969201561778894193766430818310),(1456,950360688727212182),(1457,37783433305411993916276796),(1458,69824827285535),(1459,703187724824897537175839735820),(1460,101166009729078),(1461,16711606441),(1462,8523413693781193121990),(1463,1265541735216627734),(1464,8080520668986331078804),(1465,4686035998005518393373),(1466,37783433305389451108917273),(1467,14020097521897922011165),(1468,138003609215111),(1469,1391681012522254396),(1470,1351813),(1471,2072825),(1472,9371909852130196578344),(1473,12986944728738600034321),(1474,114362699776009),(1475,7416419867933875028113),(1476,14899929238),(1477,38388007008281438160666684),(1478,846777896760828064),(1479,1720341),(1480,3579091711206292111377),(1481,5152286701149998147341654684778638),(1482,125909249630372),(1483,92369177878552),(1484,29319661129369800717606937),(1485,1605779),(1486,1794196),(1487,137454121574547),(1488,3137879),(1489,38387896242240905932324934),(1490,1153061709319880926),(1491,5829855722268025618455),(1492,1711436585126035539),(1493,1135033015347019972),(1494,9298226478423836270728),(1495,1135034115059974345),(1496,37783433305410893599178784),(1497,1387141674270367780),(1498,828762948898160788),(1499,12618144956902162448454),(1500,9224371956382669463709),(1501,1139536614974398665),(1502,1396149973036736550),(1503,38387896215219308503482400),(1504,1126024165750956215),(1505,38388006895682650443800607),(1506,28412966863738020437475350),(1507,1711436586065633372),(1508,31133418946813199529541654),(1509,1135026966690889852),(1510,1540298698364862486),(1511,37782916796576829731733536),(1512,100615985537171),(1513,1585320401322975264),(1514,37783433305411993916112928),(1515,1544788004811014176),(1516,1148555905367113890),(1517,28412966809694825110355993),(1518,139651399532585),(1519,76170849950328528802095156),(1520,8449626698791435518086),(1521,3121433),(1522,1711436586065240109),(1523,9445561724838622781597),(1524,970638686314141785788682256390),(1525,15302197321),(1526,9150233644879191466009),(1527,10330613552982870114321),(1528,945865335302799494),(1529,1031427681043259561),(1530,125908712800453),(1531,1153061709319749794),(1532,8523296573793340145704),(1533,103915996954786),(1534,215419702752330945951726510088),(1535,15302459433),(1536,1585320401322582033),(1537,1148554809681158351),(1538,1148518522441425049),(1539,109960827248721),(1540,6936696433977102311557),(1541,100066833014838),(1542,1121500773102297238),(1543,1139536614974136484),(1544,38388006895662306659917849),(1545,8412697195593711812756),(1546,1040455769877831815),(1547,12987070831177568067609),(1548,3800421137435417001991),(1549,1540298698834763846),(1550,124830114095222515898785879),(1551,7010609525906457485457),(1552,1013428127148531847),(1553,1148557008704086178),(1554,8523413695430057648263),(1555,215423631761244696245591810068),(1556,4686017983607143129113),(1557,136903560593494),(1558,1396146124611698710),(1559,1261123346532343830),(1560,12987079838376689066057),(1561,114362968252552),(1562,139649252048997),(1563,103374594950228148538884118),(1564,2039989),(1565,125909249327237),(1566,138551887888425),(1567,10330415389651463372805),(1568,10939588632),(1569,1148554810150936802),(1570,136354475606112),(1571,2039977),(1572,1031448573240713380),(1573,15369609379),(1574,1013428127551512736),(1575,936859236566343813),(1576,125359358738473),(1577,14430011540),(1578,113260906135695),(1579,15369576612),(1580,77378263046846124922241169),(1581,77380661141591754940874897),(1582,1148557008570015906),(1583,10939998260),(1584,122060220211335),(1585,109961632751644),(1586,1720444884832018526),(1587,12986944727638752878617),(1588,127008962560166),(1589,77380661123572958384857241),(1590,1040455223410835663),(1591,1040455223679312073),(1592,14429880372),(1593,118210789040275),(1594,14430027926),(1595,74961592138865116760277112),(1596,1148555359034204343),(1597,6789217058628868120709),(1598,103915527094429),(1599,140204511600799),(1600,15975024496765919461384),(1601,9445579743635178774673),(1602,1062975421309206734),(1603,9445872513899875303634),(1604,139099160911924),(1605,14093884498192089145375),(1606,77378041681410892001181853),(1607,100617461989529),(1608,1153045213423935648),(1609,5760439563852157033776580529463316),(1610,1720444884026351671),(1611,1153045214363574432),(1612,1711436586065633340),(1613,109961766969374),(1614,1013411081496985736),(1615,9372081014208897974367),(1616,136354744303736),(1617,828750302635278469),(1618,115458989695109),(1619,10268778629),(1620,846777897163571353),(1621,9445863470413112533152),(1622,9445561727587401851025),(1623,1026930678283837492),(1624,5030488228151267792194312981422105),(1625,1153060605177274516),(1626,16980017204),(1627,8523251547150365376687),(1628,950363987329343654),(1629,9408979025751919280290),(1630,75564874335441879278280861),(1631,1148519072331612326),(1632,515043812170821170972993831044),(1633,626450254497965287935378170004),(1634,127008760733831),(1635,76472859954220312709824660),(1636,107764757471385),(1637,1031448570488758405),(1638,12987079838375883300889),(1639,636364051308962899783836639368),(1640,1022420481855627428),(1641,1022418282630906004),(1642,1013423729102028959),(1643,1013430327111630998),(1644,4219238902654275056262650025615400),(1645,8449437547608159715461),(1646,127008962322565),(1647,1040445876621869191),(1648,963870386419851397),(1649,67102172214685994126139542),(1650,38386604753960420403027993),(1651,140202833797270),(1652,1076487318964658377),(1653,139100570427549),(1654,16644636840),(1655,9298190461722586300612),(1656,139100905914530),(1657,136354877866025),(1658,6752265019837868179496),(1659,1144031963700273247),(1660,8449626722434090123464),(1661,8449626694393858932872),(1662,1720444885033402430),(1663,93701196901639459355156502),(1664,6752319063033396625460),(1665,7896021713497137275014),(1666,14093884498192089202719),(1667,1071983720276615337),(1668,7785431311701242953865),(1669,1720444885033271375),(1670,138551887888505),(1671,9150485859658302169097),(1672,846777897163571333),(1673,556765093148058399595943209412217467682845),(1674,102266460979345),(1675,14647012062339038109700),(1676,15053020599039849799746),(1677,12986944727639021322271),(1678,125906632220841),(1679,1139531116677685405),(1680,8449419526610902523956),(1681,15369781381),(1682,38388006895683750760792096),(1683,314470019017617724775464173599),(1684,136354743648297),(1685,16644866089),(1686,633902075205676965250714943649),(1687,105011816611870),(1688,1148554257240096798),(1689,77078171589914098054824056),(1690,13909236883231651323929),(1691,124809201172684),(1692,67102393472023290447011975),(1693,140204712845471),(1694,140200014946439),(1695,14094344349),(1696,14429888669),(1697,14093884489946423025695),(1698,1153045214564843677),(1699,1148536116574019785),(1700,14094344325),(1701,9150589481488032718968),(1702,1148544911861473446),(1703,7895967656007152246870),(1704,1761301),(1705,210023767433310),(1706,140204712902839),(1707,9445881487010175377565),(1708,539803519761609985081052635269),(1709,53199119357155448965939336),(1710,1605811),(1711,104465887043734),(1712,1585320401323008032),(1713,1720444882952609823),(1714,88521222373392),(1715,11437260579116744433689),(1716,1265581322467524670),(1717,115758115495227372037423126),(1718,208924121587772),(1719,1711437685778587708),(1720,38085074311364760144543774),(1721,544953148775776276),(1722,968389382095757447),(1723,1711436584052031547),(1724,5030552625516973389041000359534712),(1725,9150553421901131186296),(1726,14499438108649850052614),(1727,127008492937417),(1728,1040457422434017446),(1729,6287762397439232959580875475959812),(1730,626469297182805269617078141080),(1731,1153061707440529568),(1732,9445881487010645278889),(1733,210015244607582),(1734,1071983720075550921),(1735,1040457421494231193),(1736,9297861653862831333392),(1737,127008023060630),(1738,250093206342352544623625445398),(1739,12987070831176628936736),(1740,11437445226701668032534),(1741,11437229051169768464409),(1742,1040449725516660871),(1743,1026938370905522217),(1744,1040435979809628329),(1745,1148548762098712766),(1746,968389382095954055),(1747,122060220711062),(1748,232759023551541112353339916308),(1749,74961333834901890245099640),(1750,7637744768020833730696),(1751,1148557009174118559),(1752,12282405021),(1753,1117012568180719693),(1754,1013430326641557663),(1755,1040449725382860936),(1756,11474446839726003904543),(1757,9408965504507206557855),(1758,968375087236694163),(1759,936859236700577927),(1760,138004683088070),(1761,122408425186410819356295234),(1762,119688342092277903713206338),(1763,8228216240753963761694),(1764,1148518521434742934),(1765,15827450544176243048456),(1766,109962438058024),(1767,122060220416132),(1768,29319919473846178935898120),(1769,126459138850857),(1770,4259615217133082459089990270190542307224633374),(1771,968389382498754719),(1772,936859236700397703),(1773,936859236700397701),(1774,8523413684433464918150),(1775,114362699792517),(1776,10330613570575056158737),(1777,7674750867053080666247),(1778,2576128490155799620174094440783916),(1779,38387896273767753061204000),(1780,15302303785),(1781,1720444885033402462),(1782,7564011834922329342097),(1783,53198639737299335484866695),(1784,7895918079571503816727),(1785,139654017458350),(1786,31133418915280302805082134),(1787,3456759802610970293228846808983953707041439748),(1788,544988887534764064),(1789,7674638256168252850309),(1790,12986944721041146249247),(1791,7010609525905987723409),(1792,9150287690829337993309),(1793,981886983952621719),(1794,37783433354953239218593817),(1795,93394131737687874263891990),(1796,12986944728737324933137),(1797,828750302635163781),(1798,139653278580839),(1799,26296350433634148407255060),(1800,139104932864184),(1801,140204444491960),(1802,828750302635278483),(1803,1035950524204638342),(1804,60754721230774898969837608),(1805,7416419879479216906373),(1806,6198822165229935296552),(1807,138554371571901),(1808,6789217058628868055173),(1809,120410550632592),(1810,17114800312),(1811,14056855885013754445856),(1812,1540298698834763798),(1813,125355600846888),(1814,38388006895683748747452445),(1815,37782510954696409440813088),(1816,8781690634858846077128),(1817,6789122479188067098757),(1818,1153060608197173417),(1819,57430433512784046031290513),(1820,16980582584),(1821,14899929250),(1822,8486470663288422318214),(1823,6789122482486937452679),(1824,828749752879423623),(1825,1585320400316006429),(1826,828750302635262087),(1827,309514329740872988338164072470),(1828,8449491592453157101716),(1829,1139548160047677613),(1830,129757876101284),(1831,129757876101316),(1832,6752265023136403062824),(1833,29319661214948090383171606),(1834,815243901531111464),(1835,12618036868861838041110),(1836,17114833053),(1837,71637304308265030409142420),(1838,1121527164602982497),(1839,1720444882952806479),(1840,465523892125557326400555437718122614956036),(1841,8707894651362471149736),(1842,123158725075040),(1843,1148555360644874430),(1844,15369650377),(1845,8227964015537009361036),(1846,29319919527921814218211350),(1847,4612122917624860639254),(1848,572025880273862718),(1849,14094852773211485429791),(1850,12617964804669589348377),(1851,1148541614736162970),(1852,860284847150874779),(1853,1585320401255948368),(1854,15301812291),(1855,122060489285767),(1856,16980582625),(1857,1720444884026613847),(1858,554009278781251606),(1859,1126026915805282482),(1860,1720453),(1861,12986944727638283100185),(1862,15369576596),(1863,1031425481885761669),(1864,10330613559580208341014),(1865,2040033),(1866,115465033918161135172050969),(1867,122060220809351),(1868,139654017433791),(1869,1585320401456848913),(1870,29319845718422569682706454),(1871,3375225),(1872,1139537714687090857),(1873,38387453493361538668937248),(1874,62871706577752443885592712),(1875,13490167941),(1876,16624574865262901811396616),(1877,1540281106178498585),(1878,1040457421293019305),(1879,1013429776953188487),(1880,3448953),(1881,139651399532647),(1882,15237433991081979469849),(1883,1148544913740783817),(1884,16948995716527066676862577939511820292),(1885,130307430326444),(1886,140204713017569),(1887,53500944979185885357678734),(1888,846764701413228697),(1889,571989053424550852704483877014),(1890,13490135173),(1891,7895909108658213396501),(1892,9445881514501254799550),(1893,131406069620886),(1894,127008962584740),(1895,1387207095547764756),(1896,68177841807427),(1897,1040455772226904199),(1898,1153045214564835529),(1899,6641530511650326749316),(1900,10330415389101976133654),(1901,129757741654180),(1902,614073876825560952273103782008),(1903,69521425950599287018160262),(1904,10330505465492771381255),(1905,571997517196726894896272965764),(1906,140754468946077),(1907,8523224517304988532871),(1908,1031427680908943508),(1909,125354929758238),(1910,125908175888532),(1911,15385147558008279416877),(1912,14647165178680061501444),(1913,13909236889828251287559),(1914,118211594215559),(1915,7674638254518985408648),(1916,8523413684433464918167),(1917,1761413),(1918,9371986445218155643015),(1919,118211594543254),(1920,1855516035382657044),(1921,1121499673456427156),(1922,11437260579116945760281),(1923,14905446626656480772125),(1924,2576128491667288936085707345477676),(1925,8523395679382683246727),(1926,84122639843460),(1927,2089209),(1928,9335183041156771029112),(1929,828750302635278470),(1930,9372022460269601341576),(1932,11363757328497979400217),(1933,950360688592978068),(1934,1387141674270367764),(1935,792726454291079303),(1936,15906668685),(1937,14430085321),(1938,1585320401456799761),(1939,127008023060575),(1940,15369691337),(1942,65894242622850078675615876),(1943,114362968252614),(1944,1153045214564819145),(1945,125907571548313),(1947,15235317908),(1948,14698111124),(1949,125908511432852),(1950,125908242997412),(1951,16845930644),(1952,1585320401457225760),(1953,252559716987521837668862312452),(1954,7895945109968381460552),(1955,1071983720276877513),(1956,6789217067426303516838),(1958,51177306242105847302383458256748167174),(1959,14093884489946423287870),(1960,14093884498193632993367),(1961,17114800309),(1962,107764556144805),(1963,591805162583386717836973244550),(1964,8523413693230765883526),(1965,15436677161),(1966,262474421489161483201370275844),(1967,1026935627428962436),(1968,15436677288),(1969,8191322730618124664967),(1970,262472305979671133941301526556),(1971,905323041642455173),(1972,1040455773166289031),(1973,119687567288493311217205314),(1974,9150233644878654414855),(1975,11437373172956055117849),(1976,12618144951404268347417),(1977,130857387704359),(1978,37782953658532082238308398),(1979,529900603873446858035872211110),(1980,1387190602537803812),(1981,1261089810957910024),(1982,130857387704455),(1983,262474119257666047147497807878),(1984,828750302635253896),(1985,10330316306611169271816),(1986,1013411081496887429),(1987,84628017354219986402648089),(1988,103367843486942513972305945),(1989,1711437685778645084),(1990,1711471770773463141),(1991,15089733919008555704326),(1992,129757741858853),(1993,103374594950219900188172295),(1994,126455112474664),(1995,968375085223272584),(1997,2251609936497299083896645445173292),(1998,815244452427931781),(1999,101165607100566),(2001,1400689311490039870),(2003,1387177408666705956),(2005,1010265462141159845005571407904),(2006,15089828501747556081668),(2007,1711436585125765173),(2008,2150175605558518084890695901233196),(2009,1720444885033345118),(2011,262474118076930293647676858374),(2012,7268863929742976516229),(2013,1031438677367636104),(2016,115465033918169381509677135),(2017,38219645829515324900525405569062936712),(2018,14462814841979846115358),(2019,208924121587804),(2020,127008761233447),(2021,115461750888651257893732446),(2022,1711436585125773371),(2023,88517128732700),(2025,1148518522240049302),(2027,828762948696899734),(2028,6936816843472422781061918690951172),(2029,59847953106111429574983815),(2030,1720444882952626235),(2032,824246703007907988),(2034,631424986090556572836222460054),(2035,9334863232799689334808),(2038,1031423831812882568),(2042,828762948696793238),(2043,100617461948569),(2044,7010591510957521100935),(2045,76473782489586229948162196),(2046,981897982156128310),(2048,88521356574736),(2050,1148522921024987298),(2051,77380661141591755410653344),(2052,465521071705446415068332007572),(2054,981897982156013608),(2055,53199193144132843315757192),(2058,1585336894332592145),(2059,9335169504513593442334),(2061,10330320810210796642311),(2062,10330568523584068886553),(2067,105015642783906),(2070,10847144917140509089798),(2072,67102393472023290715431047),(2075,6936804533563708219540),(2076,77379554336947332837556383),(2077,8264965591174996852832),(2078,1720444884831682607),(2081,11363685274753373192237),(2084,9150409306713055330424),(2085,1144041314113142950),(2086,9150296695278269636637),(2090,9150301217023463555192),(2091,9150598490336890331256),(2092,10330568524683647590420),(2093,9150598493085333971064),(2095,614081130122143145027645145104),(2097,106394622611933829993824288),(2098,7010609525906457469073),(2099,8523413676736011075719),(2100,716156463525953590),(2103,138554371514557),(2104,9298190461722317652132),(2107,3800466176182080241686),(2108,3579082729299630088217),(2109,1148555360644874399),(2111,1148555357825917087),(2112,252559716987521837668862337028),(2114,9408956494009484279928),(2116,127004733988935),(2117,77077839584549018143350918),(2118,631424986385772032009985843350),(2119,1062975419631083653),(2122,9298226478422225559700),(2125,9297983259302731743356),(2127,3456787025699210404754584362781139278877630486),(2130,77078356169914583492591688),(2131,8080394567646874599564),(2132,311998672742772290377899892766),(2134,564556275143456272935235666085),(2136,837766848812695697),(2139,59546533366499309020938384),(2141,123615875086315979421130761),(2143,37480611401557445557133340),(2147,115461677160245397711233118),(2149,963883583378350223),(2150,1148557008569884834),(2155,3579091711206292094993),(2158,77380587336600511837364369),(2159,1391626030229389320),(2160,2576140874392338483305826174320684),(2161,136354743648329),(2162,1031448572972146821),(2164,15302197369),(2165,13423149177),(2169,125359358943328),(2171,77077544224957611994587298),(2173,98967321780276),(2178,1040457420286337199),(2179,1071983718800367782),(2180,9150296695277598482455),(2181,6789226075725002752162),(2185,15436906617),(2186,8707894651362471190696),(2190,77077249176143169047486504),(2194,10404391531424638009371),(2195,1148544913941913775),(2196,9335083938325132976273),(2198,5030503095523285124472701176701048),(2199,67103463518288104782012566),(2200,11363433067675876753413),(2202,123156577591392),(2208,1153045214363123871),(2209,1022421581367271574),(2215,126455917781044),(2216,26296092093637178211598355),(2218,1153060608130375884),(2221,136352864600105),(2223,1286291),(2224,8523301086194899755143),(2225,16980582583),(2226,1153061709319626935),(2227,16711123040),(2230,29319919473846178935914516),(2231,29319661219429147404869652),(2232,1540300898059345987),(2233,140204712976546),(2235,29319919442325929816432660),(2236,262472608100405034158728986628),(2241,846764701413154949),(2243,67103020796430335752716433),(2244,512564606734553706001419346056),(2245,7748443244663047078020)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2735175 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c5e096813d0359 0x3cae25384a50a05 0x30da761c2d11d85 0x22c440c8051009e) (w 0x40b261bc8a714ee 0x18ba269c4d31076 0x6b2317c50f0a26 0xea415883a3070e)) (q (w 0x3cd600884529077 0xecc34580591b05 0x20640ad8d3520b2 0xec269ac8b10f92) (w 0x37aa6c1c3af205a 0x8fa1a5ca5d0696 0xdb407c423f83aa 0x3e663ba91649e97))) (q (q (w 0x812374c77b0dd1 0x9ac60442058c22 0x2d560a28b5484d7 0x3fd24adc73112b5) (w 0x11442104c09830e 0x11462cb8af88843 0x134a2cbc4e316d9 0x5cc39344d380b2)) (q (w 0x2be62638e528e4f 0x277a1b6c27106d9 0x9348b749df893e 0x394e08c915096db) (w 0x36a20aec49f02b9 0x14740fc4da982b6 0x14766c58dd483f3 0xb444f18f9d13d5)))) (q (q (q (w 0x3d224f1c0a71d86 0x36842279027162a 0x269a227c01105a2 0x1a3c5204da18d52) (w 0x2a601c80a89bab 0x351240ac4631029 0xc8c5d94d458ef6 0x22c43d084131346)) (q (w 0x3e2a7a4c8a914fe 0x1c847ba8d130bce 0x344e3d9886d0a1a 0x13f2693c5fd1a4d) (w 0x67426c86e71be6 0x3e861e2910a9f3b 0x2aca7d2c721178d 0xfc41d74ab3882a))) (q (q (w 0x4ec1a443f387e6 0x3ea634c8a028277 0x842505c0b91415 0x185c74b4211816e) (w 0x444c79484369f6b 0x3d267a487129f7b 0xaac2608f370cd9 0x28c09f81c09f7f)) (q (w 0x1e1c09340a387b6 0x29dc61b868b0346 0x78c45888a70f92 0x178c2fb824d0e26) (w 0xc9436284189fa3 0x10663a1873f07e6 0x202a7eac009134d 0x1a445204dcb9b96))))) (q (q (q (q (w 0x3f8e62389a69fbf 0x3fa632e8d231dc5 0x3fae50786ab1fc5 0x283a09ac09d0269) (w 0x21544fe4fef8d32 0x3fc631d916693fb 0x39a27f1c69f1fc5 0x2c541794ff38b26)) (q (w 0x3fd61ec82a91a3a 0x2c027ffc25711e1 0x1ac5c946778cee 0x154406a835b09d6) (w 0x32ac1bb435b8d76 0x125c24983290ed2 0xf7c38d432988b2 0xf7e6868a4e86ef))) (q (q (w 0xf7c4ff8d8f1ba9 0x30da1bbc377149e 0xe0458d43df809a 0xc7433443819766) (w 0x3dac437431d896a 0x49e093878d0f2a 0x1c6c3b4cda1149d 0xf8c3b44b1b86ee)) (q (w 0x3c6a1bbc3771636 0xf8e09f8ca50072 0x1daa3b4c383077d 0x10c45844b1b890e) (w 0x68c03d81a89613 0x143468c8d9680f7 0x32967d585f30bda 0xd2a655c1390381)))) (q (q (q (w 0x2f3464c4d978bea 0x2e1e13b8b869f57 0x26ca6ecc4e11bb1 0x12fc2d3500398e2) (w 0x30be2c88c2ea017 0xade2cf82b71e79 0x21f643d86f910f9 0x246a4e2c2a31389)) (q (w 0x2df44f8491b833e 0x3b3425b8bab160e 0x263c34f89b70cba 0xc4c5cf888a9e7b) (w 0x33747568ff31da6 0x3cf44f5865d1a0e 0x26fc041891b1362 0x341e8018197033e))) (q (q (w 0x3cf60cf90fb137d 0x278c657500385be 0x67c4df8d010556 0x257468388ff0956) (w 0x34a4f1d003131e 0x400c4c789e31d86 0x26fc4ae8d0711fe 0xa94255498f833e)) (q (w 0x67c4f589be8957 0xa94833888a93c7 0xe2c4f18ea112ca 0x25741df830f0e16) (w 0xaba187c2d1131e 0xcac27c80ab0076 0x12ac179849b06e2 0x3ab403590f7054a)))))) (q (q (q (q (q (w 0xc3c65780ab85a2 0x67c4df895d131e 0x222c1c58cbe855f 0xabc41190f7138a) (w 0x263c4ae830f0156 0x26fa055c3cd05a2 0xd7a157c19f01a6 0x1dec4ad430f8dca)) (q (w 0x12ae2f18e8a8937 0x13e618b8bd91781 0x26fa055c0ab1e79 0x3d72411c19f229e) (w 0x147c39f495b8d16 0x256a28fc5df0c8a 0x93455b8155130e 0x32644db495b8bee))) (q (q (w 0x263e0aa85b092bb 0x1dec20f891f0651 0x26fc055914e8653 0x25f447f40ab833e) (w 0x27aa20fc0ab1356 0x229c20f89c59b1e 0x26d40cf89bf1046 0x1c4c79e8c711366)) (q (w 0xabe157819f137e 0x107e0cf8e9f137d 0x3cf434d8d21136d 0x25724d9c19f137e) (w 0x198c226865d07e6 0x26e43f68fd11052 0x360c53f8afb0c8a 0x22bc29b84cd0df2)))) (q (q (q (w 0x2a641a180591152 0x28d438985b10b5a 0x26cc47f815b1d6a 0x17cc20f8a7914ee) (w 0xb7c05589ab135a 0x2d4c4e082af1e7a 0x26d40cf89bf0b52 0x1fc4347902c883f)) (q (w 0x1be42c5851f0ffa 0x3ad42d885ad00b2 0xb7c4d689bb12e2 0x23fc0ad841f1e7a) (w 0x229c53b88a914fe 0x26d438988af15f6 0x2d4c4e080ab1356 0x25760cf89bf0b52))) (q (q (w 0xf7c093868f06a9 0x78c0d1868b0fe2 0x26ec2ef863f0ffa 0x107c79e82df135a) (w 0x1f2440c88ff02b6 0x1c4c4578afb1162 0x2d4c4e080ab1356 0x17b40cf89bf0b52)) (q (w 0x360a3f8c9b512ba 0x113441587ef0d1e 0x3a1477983b10686 0x106437d86f90e4a) (w 0x26b44dd864d04a6 0x107c1578f3d05be 0x22c440c88ff02b6 0x22bc57d88a914fe))))) (q (q (q (q (w 0x270405589ab0e26 0x67c4df85a916a6 0x26d44ae85ed0bee 0xf7c04342af8fe2) (w 0x34640f1868b0f4e 0x3004157856d0c82 0x26ec4ae85ed0fe2 0x56c79e82df135a)) (q (w 0x2bec45887c911fe 0x26ac4da8713115e 0x21e0cf89bf0156 0x67c4df89c51e79) (w 0x453c48d89b1010e 0x26fc54f819f137e 0x32d44e04087833e 0x21c2bd8f2e8157))) (q (q (w 0x67c4df80d317be 0x21e41180ab0e72 0x3fcc26d85951115 0x27ac26c84e119ba) (w 0x67c4df90fb01a6 0x67c4df914f010e 0x2ae28c8336810f 0x3c0a069cccf17f5)) (q (w 0x286a095c3870256 0x286a0cfc5290a8e 0x19640ee8529040a 0x359c4a342af9d7a) (w 0x3c7220fc43d08be 0x18445704519882a 0x1e9e5fd80868c83 0x21a3f8c69b1429)))) (q (q (q (w 0x4cc4ca442d885a 0x3fd417d805f10d6 0xaa468e8b1516aa 0x27fc1ec80091312) (w 0x25dc00c48238012 0x1cc43b5445188a2 0x9342fb827c90d7 0x31f41b6900e9117)) (q (w 0x260c01a8a3a91ff 0x246e36d85551ea2 0x257601a862d1305 0x25de309861d1305) (w 0x265631486231305 0xec40d282e1072d 0x267440c87c90f42 0x1e1448d83e7119e))) (q (q (w 0xdec79087511472 0x28544ae89771446 0x15244c185cf132a 0x3b60768ebe85c3) (w 0x96c1048e3718f9 0x150481e8b228413 0x31f22a0ca5d0eb6 0x2af411f445b88b6)) (q (w 0x34ca2e7cd1506e6 0x2fd4586475b8c4e 0x13742cc85029237 0x25de221908092bb) (w 0x3c324d5cd9d0359 0x26b62c885a11df6 0x38824d8c1791b39 0x1c6404341b18362))))))) (q (q (q (q (q (q (w 0x26ce0488e3e8e33 0x26cc4dac16b0359 0x50409881ac936f 0x26ee0a08aae9373) (w 0x27524dfc7211715 0x27164a289c19b72 0x3de242ac855010d 0x184c5dc49e38522)) (q (w 0x286e0bf8b8893d7 0x2c2c50d89bb0359 0x76c2a149bb8b22 0x194a50dc7310c42) (w 0x204c52f4a9f84ea 0x18843804aaf93aa 0x2b8672281ac8e03 0x12dc5a9c65d19dd))) (q (q (w 0x21a25aad0e90ce2 0x21a655984150bc6 0x36945c5c38b0359 0x16446c98aab06a6) (w 0x256c41e435382f6 0x192c7a0853700a2 0x29dc2fb8e6f156e 0x69c4578afb114e)) (q (w 0x93445887c90d16 0x43a42279112907b 0x2cbc434444f878a 0x155c11d48698e26) (w 0x6040d6495b847a 0x1741e04aab8312 0x6ac19b4bb980be 0x3f825e0c18118e6)))) (q (q (q (w 0x211a5efc16d025a 0x36c40434bfb8e42 0xc8e191839a98e3 0x12a2657c4131346) (w 0x2df62d0881d16fa 0x208e50f88231b41 0x32d674e82491c5d 0x2662667c009142d)) (q (w 0x2450a4cef9b3e 0x1ec4413844a9a03 0x34763bc86ee9a0f 0xacc32e90711619) (w 0x1bbc2ac885c9a43 0x3fa242ec3091be6 0x398c36c850f0a26 0x2bec79288df10ba))) (q (q (w 0x3d4442c88cd1242 0x122c4ed87210bea 0x1c5438d87790912 0x1b6c4ec8087188e) (w 0x82a244c65d033a 0x82e530866b066a 0x273424483e91201 0x1c543c1871b1396)) (q (w 0x3b3425b8f54866b 0x311c60544898e36 0xcd619a84891392 0x12262748ef91b39) (w 0x3ff45fa86af1dc5 0x12242cb88831386 0x217632e8c470b22 0x197442e80471875))))) (q (q (q (q (w 0x23e47fe4047866a 0x197425b8bbb1f3a 0x11c3be89cd0ee2 0x311c4c88a9b0e2a) (w 0xcd60358240808f 0x348a39ac7350039 0x4647a6477d8cba 0x1b64731485d872a)) (q (w 0x270e2a585829107 0x44ba54dd12709f1 0x2a9c7a84c0b8c4a 0x11e40380469a67) (w 0x393c198877d0565 0x367e7f88a2c9b1f 0x16c2435c61110d5 0x64c0d64bd797ae))) (q (q (w 0x1de45654da1a306 0x311c34f89909b73 0x6b2023c047139e 0x2a0a710cea722be) (w 0x3672717c7230bda 0x4e41374e37830a 0xca613a832884df 0x32da023c807008d)) (q (w 0x2aac4d54e3f88aa 0x2c9457c88489357 0x32920cdc1190336 0x3292727c79515f6) (w 0x11645844e8b8f2a 0x37a66f480869613 0x6b2445c1551115 0x704722816d012a)))) (q (q (q (w 0x115c7fc40958376 0x3a7e12a83d49d3b 0x266a4afc95f0b4d 0x20c5004c5198a2) (w 0x17c78a4ead941e 0xeac6348ddd06ae 0x168202fc65d008e 0x311c61a48a5914a)) (q (w 0x30d60218ecd1476 0x2f72200c3870801 0x17b41b24bdd986a 0xb341b482f286cb) (w 0x2f7462389a8986b 0x262e4c58e6097bb 0x3dbc1d890a90729 0xdec0ad88171016))) (q (q (w 0x3b0e80580129d7b 0x6ea78acdb917b9 0x132c2d84f21936a 0xd540924f2f82ca) (w 0x17643918b62824b 0x1a0c49c850496c7 0xd8437b4f3d8a06 0xb7c3888afe86c3)) (q (w 0x5e40d64f558e36 0xb6c35d805e9ef3 0x17e32e80470756 0x24ea16dc6e31d91) (w 0x3e764a58ec98d3e 0x2d227bccf791691 0x2efa7bccf7902de 0x2efe2fe84470492)))))) (q (q (q (q (q (w 0x3f4662d900518b1 0x2e5e3d18f55172d 0xee61dc85131dc5 0x3b8e27186290eed) (w 0x3b327f0c3091a41 0x1a7c48584b71b1e 0x2e5c482871b07ba 0x363e7aa87a311fa)) (q (w 0x44522adc4d90ab5 0x31245864f558656 0x31266628cde961b 0x11c1d58f571885) (w 0x2ffe5ff899c9887 0x97c7208c7b1e41 0x4fe09f808684bf 0x267263dc69f132d))) (q (q (w 0x1a7c4d34cdf8d86 0x37c60ad8df09e43 0x15ec2ba8eaf0635 0x138466285028637) (w 0x4e0098f2c9d5f 0x3cb602e80691e79 0x396a61ccc39010d 0x6ca2cec70d0b3a)) (q (w 0x1b7c75141b38a8e 0x3cf66e288491cb7 0x138e2718ef91d95 0x19fa586c65d1619) (w 0x21a1adc68106b6 0x640094ecb8286 0x17b42ed8e6c8027 0xc5c3728bdc9cdb)))) (q (q (q (w 0x1b6c02383ef192a 0xa2c1ab8f76992b 0x8ba1abc6ef16a2 0x2a546664ef9a1be) (w 0x2a560a985fd088e 0x3dde467881913a9 0x2c342948c4f0565 0xc244418e63096a)) (q (w 0xe447878c4700be 0x17e32e8b7f1872 0x2e7225ac38d0e69 0x19f41458761020a) (w 0x251a082c59b0e2a 0x206443089d51f12 0x33dc86388cf1196 0xe74081823b0e1e))) (q (q (w 0x30e46c783ab0202 0xd742d0804717ba 0x122c628819d0d76 0x1374623877908ea) (w 0x1c6c02f8105098a 0x742cd84b50e2a 0x67602f8c50820b 0x138425385931d11)) (q (w 0x1de400881b50516 0x3772082c1050e2a 0x19f4623854b1892 0x11c1d5810509b2) (w 0x3bd44678136820b 0x111c08084a51032 0x2cd42a28e8913aa 0x20343118bdd12a6))))) (q (q (q (q (w 0x2dfc61c8d8f008e 0x3c8209bc5b50bd6 0x1524341850505d6 0x28e409b8bcb0aaa) (w 0x16d457e871b16fe 0x22940c5413789ba 0xeac28a8dd71e5a 0x2bf46c78047032e)) (q (w 0x311c76442eb89ba 0x188c5ee8aaf1296 0x4dc1758d37101a 0x30e426e85b50bd6) (w 0x1c241478d8f008e 0x3ebc4d08fb6826f 0x1b0c1d88409045e 0xb8440c87a114fe))) (q (q (w 0x120407788cf1192 0x311c5a88deb0676 0x2f7436d8df30b0e 0xd411885050d06) (w 0x63c02e806900c6 0xdec1d586730292 0x4dc38a871b008e 0x17ac270804b00be)) (q (w 0x34dc2d08147022a 0x65c00681050e12 0x30e41c880151b1e 0x34741ae823a845f) (w 0x138434184750916 0x10f4245823a8463 0x8c415d8065115a 0xdec3aa87210c66)))) (q (q (q (w 0x8c62f580471872 0x8c4147c77917b9 0x1c6c38a85d1045e 0x41469b805f026e) (w 0x23545c8893a845f 0x2346f88cf7155e 0x1bbc1ae806f0482 0x3e72118c4e10d06)) (q (w 0xaec0328c110482 0x11d42458c510462 0x11c7878bdd188e 0x17c09b87150e36) (w 0x8bc0828c391b1e 0x63c23d918a8463 0x54006822f0462 0x30e41c881970756))) (q (q (w 0x1c243818d8f008e 0x41469b805f026e 0xdec5ba8218845f 0x1c846c780471872) (w 0x311c1478c510433 0x8bc710805f0e2a 0x25243048aae845f 0x2abc7ce42319426)) (q (w 0x363c023823119ee 0x17c08281371872 0x36fc341413797ba 0x35c12085550a92) (w 0x3c3c23a848b026e 0x1c547108f2d188e 0x8bc26c85150e36 0x122c4ad81368463)))))))) (q (q (q (q (q (q (q (w 0x40c6238f0f08ea 0x168474481470202 0x363c0cb822f0462 0x1c543848c390722) (w 0x3f8a082c1050e36 0x2dfc0828a3916fe 0x282c710410580be 0x2e444a9893311e2)) (q (w 0x56c2fa8b651b2a 0x122c5648f23143e 0xdec4d387150e36 0x367c6c780471872) (w 0x2dfc51c8c4716fe 0x3aba09bc10500be 0x12cc2cf8e210e12 0x676623819c845f))) (q (q (w 0x3c3c117821917b9 0x674623810500be 0x2dd202fce93026e 0x8c00587cf07f2) (w 0x7fc0a9814d02ae 0x1f640d481a316ce 0x10542f1880b0f8e 0xdec1d5810f1566)) (q (w 0x94c61c811f008e 0x4471d41059b1e 0x67636f8de4826f 0x86602f869d1405) (w 0x1b0457586231909 0x288c3a0865d0efa 0x1e8446184150432 0x2524771872112e6)))) (q (q (q (w 0x29e47878bdd13aa 0x2dfc6cf8ab3100a 0x363c61c804706f6 0x3faa10cce931426) (w 0x8645bf810500be 0x8be68b8aa08433 0x3be2118cbf50a89 0x9348b64085810a)) (q (w 0x31ec2b680851276 0xdec71b8d9d0292 0x4c434e8924810b 0x17ac08a8085035a) (w 0x363c0238dcf0b42 0x442c88c3900be 0x311c02f8bff1df6 0x138c7f08d1c810b))) (q (q (w 0x197472e87150efa 0x30e41c880470756 0x2160428c4716fe 0xb341b490ad1869) (w 0xf9c803428f8612 0x86404242e18ef2 0x12248af8888810b 0x24a42c88efb188e)) (q (w 0x11c1d5865d1d26 0x280c6238bea85d7 0x19621cec2eb00be 0x16442cf8efb1ebe) (w 0x11d63c1827500be 0x185c48b8aaf17b9 0x11d409b85eb0c32 0x363c02382eb073a))))) (q (q (q (q (w 0x2145bf8d9f1872 0x17c61540858432 0x202478e4085810a 0x2c940d341378e82) (w 0x2f745b2894e8433 0x1e0c1f382e12072 0x102c20a892f04ea 0xb8604280471872)) (q (w 0x1f241d88ee11e85 0x4dc46181191032 0x289c4d082e11ada 0x43c33986b70606) (w 0x56c5bf837b0756 0x363c0428c39008e 0xec41a18fb685d7 0x29ec0d187bf14f2))) (q (q (w 0x1e1bd80070232 0x17c34e8c4718f5 0x412c2a883b88607 0xc341c7830918d2) (w 0xe445bf800d1a42 0x17c7ab80151872 0xeac32e80850b52 0x9c46ad430d808e)) (q (w 0x205c3e38bef11ca 0xc3415d80650762 0x346628d211eaa 0x41472e89251eae) (w 0xeac16f8e931406 0x2dfc61c837b0722 0x363c042815b0b52 0x17c502865d008e)))) (q (q (q (w 0x2f947d840658606 0x22dc43c8f410c96 0x17d43528445087e 0x39bc78a872112fa) (w 0x1944cb88671406 0x30e41d5810f1412 0x363c042815b00be 0x17d44404105808e)) (q (w 0x363c0238f1512fa 0x177c0cd438f810a 0x2bec0d381a317a6 0xaec1d888170f8e) (w 0x26744d08e5d061a 0x43c2b68e6f071e 0x56c61c837b0756 0x2140828303008e))) (q (q (w 0x3a4c4cd419b9b1e 0x325420987b0873b 0x1efc5a28aa71e3a 0x1fac6be81a30f82) (w 0x12c6628d8319f6 0xaec1a18f590cfe 0x43c3398f6f0762 0x17c61c837b0756)) (q (w 0x363c042815b0b52 0x412a1dcc65d008e 0x2f943fd833b1b72 0x33ec2628c95179a) (w 0x29fc32e8c690cfe 0x206446788631022 0x68c08c878d00e2 0xeac08781a700ee)))))) (q (q (q (q (q (w 0xee440b87c70d16 0x30e4008819b073a 0x214082804702b6 0x16540d644759b1e) (w 0x11d41698cdd0b42 0x205c3e381a3022a 0x44023815b0772 0x66c1ce8d8f010a)) (q (w 0xb8409081368773 0x1ac435b8a2705d6 0xb866c78c39008e 0xee4175c8671445) (w 0x440cd839d05c2 0x44920cdc1050606 0x277c2c687910446 0x1f4461382950526))) (q (q (w 0x43c3fd87ff057e 0xaf47b78a770756 0xdec0ad8a790762 0x414355819a8447) (w 0x47c86f8ab2820b 0xa4e62389a08337 0x176459188610b45 0x147c21f88cb17ca)) (q (w 0x3d4445b88790c8a 0x25f42fa86a5088a 0x15b41d5810f0e42 0x1a475f80f6852b) (w 0xc3466280c919f2 0x300c48e893b11b6 0xa545ee8f151886 0x17c32e8e5d0db6)))) (q (q (q (w 0xa4c12280110b52 0x30e4129863b0d56 0x95c1268085008e 0x37fa149cd8f020a) (w 0xa3c3528c7d087a 0x252c4758f1507ce 0x95c149899d1256 0x30e41c88253049a)) (q (w 0x2140828011008e 0x2672147c6ab1b1e 0xa4e14786ab05d6 0xc14098820b2011) (w 0x2d14559892918fa 0xec40d688110b2a 0xd6c15d82d3059a 0xf9c3c189651292))) (q (q (w 0xdec1c883ab1596 0x16a402f8b7f1872 0x11c6c7808502b6 0x2d941ce865d0022) (w 0x82e04280470eaa 0xa4c1058f0f17b9 0x41412286ab051e 0x47c20a8136820b)) (q (w 0x41634e81048417 0x311c4cb406580ca 0x19602f810500ca 0x2dfc032805f1879) (w 0xb4c63e8da0820b 0xd6c49988f10dce 0x94c12b895306ae 0xe3c5b283e7048a))))) (q (q (q (q (w 0x4144d38f150eaa 0x44023865d1cba 0x363c04285a91fe2 0x1945078d9f0ada) (w 0x28e2023cb7f00be 0x19450780470d3a 0x1d02023c05f16fe 0x88a02fc4132086)) (q (w 0x1961bd8ab30d46 0x21a042c43d15cd 0x2aa46b7410587c2 0x27542238fa28447) (w 0xa4e2ca831a851f 0x12dc7f98e690a0e 0xaf6343892a852b 0x168215fc0b92019))) (q (q (w 0x21a022c72d008a 0xf7404342e18856 0xc0e3b38dde85d7 0x2672182c51322a9) (w 0x4e44af430d8d0e 0xc321abc8fd15fe 0x1a444cb8b1901c6 0x38e023899f0e72)) (q (w 0x11c4cf84b70619 0x13fa186c0471ec2 0x265c262808d0f3e 0x2e042c486911746) (w 0x151447c859f1332 0x38c0a0885b061a 0x457c1ab825711b6 0x266c023899f0e22)))) (q (q (q (w 0x3c3c4d487211d26 0x329c70e430d848a 0x39044e381bb0382 0x23f457f893b11b6) (w 0x2474129824904aa 0x266c3888245061a 0x38ec5c0430d9d26 0x24742f18de70bd6)) (q (w 0x267c36e899b12b2 0xd5e4d48721008e 0x68c4cc8d330f7d 0x33621adc149030a) (w 0x15cc46d80c91d7e 0x1a4456f89970aba 0x11c4cf89591702 0xe3e4d48e931336))) (q (q (w 0x35d42f58ac1132d 0xd6c1c785911c76 0x11c4cf86dd12b2 0x4e447e81150e42) (w 0x26a4071814110b6 0xc341ab915f1336 0x26421adce931e1e 0xd6c49d89c1100e)) (q (w 0x4e40a188fd010e 0x26a4186835701c6 0x38e749899b1e1e 0x269a186cf771a85) (w 0x2e92071c0e316fe 0xd5e3138a750aa2 0x167c3108bf51d75 0xd5c5528bf711b2))))))) (q (q (q (q (q (q (w 0x1dd400489990b22 0xd5e07189a512b2 0x18ac49d82491bf1 0x26a44d385e30bd6) (w 0x23f44e385a086b7 0x269c2c88e9710d2 0x21c72a85a0871f 0xd5c07189a5071e)) (q (w 0x26941ad85911d2e 0xd6e4d4835701c6 0x1e347a686c91091 0x1c8c08d81231de6) (w 0x211c78e87450df2 0x1e841bd84151dde 0x46e4548a7f1162 0x45458e833311f9))) (q (q (w 0x30dc5e987a4871f 0x78c6008117023a 0x2bec2f1815b04a6 0x7021cec713115e) (w 0x207c6848cc91636 0x267487584b71dda 0x26944ac8b050d36 0x19121dcc8fd01c6)) (q (w 0xf7608d85630be6 0x264c1ce83b9010e 0x22bc57d85e31342 0x26941ab89a70e26) (w 0x37e21cec11501c6 0xf862f182490bee 0x117c08a8a9d0739 0xd5c4d383e11276)))) (q (q (q (w 0xee21cec0e3134a 0xccc043838f153a 0x1e843e4839d0a32 0x24ec22f87131162) (w 0x26941ab89a707c2 0x14dc60d439d81c6 0x29dc20a811b108e 0x2c7c12f411b914e)) (q (w 0x236c08d8087071e 0x37e432288fd04aa 0x24ec1ce85eb182e 0x22bc3e48afb07c2) (w 0xd6c4cc87131162 0x264c1ab89a70bc6 0x26a407189a51342 0x23f4051899686af))) (q (q (w 0x9142b688db010e 0x19145c1811b182e 0x2bec4d089931bf2 0x178c07189a5115e) (w 0x3ca436a85328237 0x2e407c83730966 0x15742b988db04e2 0x26a41ab891d1cb2)) (q (w 0x2d3474b885a86b7 0x192c2f585911d4e 0x30cc2be88db04ae 0x1c4c4578afb06b6) (w 0x38c4d28357123a 0x6a408a8b1886b7 0x5fc3c4437384ae 0x78a0bfc45f0c56))))) (q (q (q (q (w 0x5fc49d824d02a6 0x9c4046809910b6 0xd6c038837311b6 0x247438988b10f92) (w 0x38c4d289a906ae 0x5fe12e817e86b7 0x38c4d2835b21d5 0x265c19b877686b7)) (q (w 0x403431386a712b2 0x62a1b9c0e3134a 0x85c5c481db1cfe 0x1cc448e81970756) (w 0x24ea0edc3730c42 0xd6c1b981db006a 0x76e4d48357123a 0x5bc42d8ec521d5))) (q (q (w 0x164409c8f630b6e 0x5be13680e3134a 0x403409c8b1921d5 0x23f40b786270c42) (w 0x26a41ab891d03b6 0x25aa0b7c0e3134a 0x26844c989971286 0x23f409c87f483b7)) (q (w 0x147c0ed84f1107a 0xebc37c85890886 0x16b41b285b113d2 0x58c3c38a9906ce) (w 0x22c440c89a10bee 0x229c53b88a914fe 0x269c38988af15f6 0x76e07189a51cb2)))) (q (q (q (w 0x21c4ce81431dd9 0xfcc7e686671932 0x13346c141439326 0x209c41587f70fde) (w 0x162428f8143089a 0x16b402c83430df2 0xd942d889e91532 0x1e8440c89a11326)) (q (w 0x2bec4548a7f1162 0x29dc3c381db115e 0x5bc4cc8713114e 0xd5c48e8e59134e) (w 0x50e07189a51352 0x403442d81d312b5 0x6e458c81350122 0x302c47e80918272))) (q (q (w 0xeba09ac14902b6 0x206409a8a990286 0x1c4c4538a771162 0x97422f80e3134a) (w 0x5bc4cc81db1276 0x50e1ab891d1352 0x23f469a863f0831 0x29fc4d0899314e2)) (q (w 0x3a142f685f31152 0x21c21583af06f2 0x1c4c45888191542 0x38c4d28e59134e) (w 0x19d426941b9923a 0x206437d8bcd0762 0x1c4c4538a771162 0x13c40a185f30372)))))) (q (q (q (q (q (w 0x5bc4cc80e3134a 0xc2a1adc3571352 0x23f43349059022a 0x19c479984b70cba) (w 0x22c43e4863f21d2 0x269c38988a914fe 0x97407189a51cb2 0x10621b9c1db1276)) (q (w 0x35c41a183b106f6 0xdcc423873f064a 0x26844c981b906b6 0x22a453f88b11032) (w 0x269472c89a70e26 0x24744d481db01c6 0x50c2f685f306ae 0x117c09a816f1332))) (q (q (w 0x26640ed893b04ba 0xd5c48e89a902de 0x38c87589a4826b 0x23f209ac1350287) (w 0x35c46d80db0056 0x394412080c10192 0x2662015c02110b6 0x269469d80d78012)) (q (w 0x3b41b640db81c6 0x9746d08d570306 0x37ec728820881db 0x31f424280cf01ea) (w 0xafa0b7c25d12b2 0x90475f80f50c5a 0x5bc6d081830192 0xd412e845912b2)))) (q (q (q (w 0x1884791900c82df 0x26947cc8d5501ae 0x4e404a40d781c6 0x2564c888fd15de) (w 0x20f20c1c6bf0b4d 0x33620dcc71302aa 0x40343cf80b906da 0x6e449d803517a2)) (q (w 0x26841388095130e 0x178c48e84f112b2 0x269c38988a714ee 0x26944c8814301ae) (w 0x4e40c141db81c6 0x76c46d8f2511fa 0x2bec2f585e3123a 0x35c4d38713115e))) (q (q (w 0x38c4d289910286 0x6e64c381b883b7 0x3a6c46d8271012a 0x76c316893b012b) (w 0x229c4578a7715f6 0x38c4d289a10e26 0x269c2f1891d09e2 0x17ac4c8814301ae)) (q (w 0x3a9c5a6885a83b7 0x1644313900d1b4a 0x24740ed89990c42 0x50c06b89a70bc6) (w 0x3a9c55541db9322 0x261c41e42bf9712 0x33d449d88fd0bee 0x29dc4d081491ca2))))) (q (q (q (q (w 0x2521abc713114e 0x229c53b84f11342 0x269438988af15f6 0x3c9446d409581c6) (w 0x90442d88fd0192 0x97401a8bd10122 0x2bec22c80951276 0x26641ab8713115e)) (q (w 0x178c48e81db057e 0x50c27880d7134e 0x32607189a51322 0x16341bf811901fd) (w 0x70c02587951f5a 0x8f442d802b11fa 0x97401a8bd10122 0x18fc2fb8ca51276))) (q (q (w 0x264c1ab80c90c7a 0x21c27884591342 0x22c43d787c91b62 0x266438988af15f6) (w 0x178c48e81db057e 0x26440a180d7134e 0x3d2a015c0e3134a 0x236c3cf8091816a)) (q (w 0x1c408c879500e6 0x97401a81a70346 0x17dc652893b1f5a 0x25644d089930c7e) (w 0x22c43e485e3123a 0x269438988af15f6 0x3b1447e802101c6 0x1e7c04c809080e7)))) (q (q (q (w 0x24ec46d8d65006a 0x23f403980951e4a 0x22bc57d802b1d8a 0x76c15f89990e26) (w 0x21c07189a512b2 0x269c2f1891d1b62 0xae4c8814301ae 0x1c4c4538a770371)) (q (w 0x2d34380833680e7 0x3a9c42d818118e6 0x26444ac85911b4a 0x3732048c0e319da) (w 0x3554310900d1e46 0x25607189a51f32 0x3f4c77a89c71141 0x2662c8817b1b92))) (q (q (w 0x34f40c08d4910b5 0x23f443480871abe 0x38c4d285910132 0x247404a89a708b2) (w 0x4472048c9910122 0x191c124893b0c5a 0x30ec66f40958bd6 0xe2c196885b0e8a)) (q (w 0x296439382d9082a 0x21c7e98dc92286 0x3fdc0b98ce3211a 0x92412a893b11b6) (w 0x35544d38959048a 0x5cc5c3409988b2 0x15b449d88db132e 0x191c32685f70ae6))))))))) (q (q (q (q (q (q (q (q (w 0x2bec4548a7f0132 0x38c4d28713115e 0x32668880868133 0x211c67a840b082a) (w 0x264383871f1fa6 0x38c4d28d55134e 0x48c0b385ac8133 0xde442383950df2)) (q (w 0x269c0438fd3082a 0x92406d8c0502e6 0x17ac04a86470c62 0x18ec47e8aef0132) (w 0x22c43d0802b1322 0x22bc57d88a714ee 0x269404889990e26 0x336c715409581c6))) (q (q (w 0xe0c39b8e551ca2 0x21a404383c51a7a 0x319c49d80db134e 0x1c4c4578afb012a) (w 0x2444cc802b1322 0x386204ac0e3134a 0x3f4c0db86bd0716 0x38cc46d409984da)) (q (w 0x24ec2fb8647049e 0x22bc57d8cf502e6 0x26467640d78e26 0x2bbc136813901ae) (w 0x2664015899111fa 0x25448e80e3134a 0x18b47f240998122 0x36e316918681af)))) (q (q (q (w 0x15742b68cd9132d 0x3d414680ec81ff 0x2e41b6825d02de 0x394469c40ed92b2) (w 0x149c2d3814110b6 0x3fc32285eb01da 0x11644ac80b906da 0x269438988af15f6)) (q (w 0x3b65e8825d01c6 0x270c01d8f3f0edd 0x2d46ac8dfb01de 0x36c2e78e510282) (w 0x3b4806862d01a2 0x97401a8c0111b6 0x2bec04c8c671276 0x1c4c04a88af123a))) (q (q (w 0x116401580911332 0x256431d81351322 0xae4d480e3134a 0xee03e81210349) (w 0x26a2048c77b153d 0x256015899b14ca 0x15ec2ba8ff32019 0x2664d28ced21d2)) (q (w 0xac4cd80e3012a 0x266c0718098812b 0x3abc05440db8056 0x12dc766865d0a0e) (w 0x38c4d290e90ce2 0x266c04a827904f6 0x269487580db0056 0x178c48e402b81c6))))) (q (q (q (q (w 0x86c57786471f3e 0x22bc57d819716ca 0x1c4c4538aa714ba 0x2e0407189a51332) (w 0x2560a4802b0eaa 0x365c28f8fdd1645 0x26844c989991702 0x2bec4538aa70eaa)) (q (w 0x1cfc4238325115e 0x269438988a914fe 0x2a6015872101c6 0x36e52e8de50a39) (w 0x2dc4853842f0179 0x269205ec51304ba 0x3b609c80e30306 0x3e52077c11b0e25))) (q (q (w 0x38c4d281751b26 0x26645c080ee81ff 0x2694015875501fe 0x3be076891d01c6) (w 0x5cc57489c70375 0x984077899115de 0x14f405440ef832e 0x2547378bd71bce)) (q (w 0xac2fe87211332 0x2a61e78352812b 0x38b44ce8b1d1e75 0x2a44c88447131a) (w 0x24ec2fe8249012a 0x3b448e85e301de 0x3ca487440958056 0x3b607189a50153)))) (q (q (q (w 0x147c1b2805913cd 0x28d47c48f511f66 0x26844cc8b8102b6 0x29fc39084f10eaa) (w 0x229c5538a771152 0x269438988af15f6 0x2644076802b01c6 0x24ea076c09511fa)) (q (w 0x16640c38017049a 0x16444ac8d9309ba 0x5e07189a50ce2 0x2f448b08ea710b5) (w 0x24ec46d891d133e 0x1cc7928c171f66 0x268400b89991702 0x229c55384f10eaa))) (q (q (w 0x23f438988af15f6 0xac07189a5012a 0xa4c328401781da 0x18e2015cff31cd2) (w 0x2d5204acf0515ca 0x38c4d2867109c2 0x207415940ed8e72 0x2eac01c86cf10b6)) (q (w 0x3b3432e85070cd2 0x43a43388099096e 0x5c4cd80ed134a 0x266200bc0e30e72) (w 0x269400b8fd50152 0x2666e6801781c6 0x1a8425f90a71825 0x2a612d80b518a6)))))) (q (q (q (q (q (w 0x21a039c5f700e5 0x8c3c640ed9a82 0x2d9c0ac814f1ed6 0x1f640d181a9182e) (w 0x22e433d87c110f6 0x21a077c5e3023e 0x1b145e740ff981a 0xe1c043411b8ad2)) (q (w 0x1c8c2ec8bd48247 0x3ecc5548b76826b 0x59e09e900a8287 0x103c1be8d6f10b9) (w 0x29220b7c72117ca 0xf6c04341738012 0x5ee2f4808682eb 0x21a0c1c1791b25))) (q (q (w 0xe8404341b98542 0x86e1d2808683b7 0x21a146c3a3010d 0x10a40434293883a) (w 0xafe1d380868543 0x51a192c3a9010d 0x4cc04341478722 0x5160a280868267)) (q (w 0x21a196c39f010d 0xa9c043435387b2 0xd5e1e38086854f 0x21a1adc383010d) (w 0xaa4043436d870a 0xab615680868553 0xfb2158c2b1010d 0xe4415943738722)))) (q (q (q (w 0xae61c882b88567 0x10121c1c439010d 0x1cdc04343858722 0xe3e6028086870f) (w 0x21a1cecc59010d 0x334c043439f99a2 0xe8e69f80868743 0x21a1d2cd03010d)) (q (w 0x207404343a78f72 0xebe40f80868753 0x21a1dccad9010d 0x386c04343c5995a) (w 0xf667748086878f 0x21a1edcf03010d 0xe444f843e19606 0xfce558808687db))) (q (q (w 0x21a202cbb5010d 0x18dc0434419958a 0x10a65f88086883b 0x21a176c2ed010d) (w 0x3d4c043442b9656 0x11d67b380868873 0x21a01fc03f010d 0x3fb4043447b94e6)) (q (w 0x122672480868903 0x21a211c423010d 0x2fcc043412f825e 0x12d659c80868917) (w 0x21a25fccc7010d 0x33ac04344cd9966 0x138e81b808689b3 0x21a1e4c3c9010d))))) (q (q (q (q (w 0x38d40434519a1ca 0x6661c881988a3b 0x3f9a299c3911b09 0xe442e945378722) (w 0x166e3ee80868af7 0x3b5a041c3910105 0xd2404345a38722 0x174e65480868693)) (q (w 0x21a2f4c6af010d 0xe4457b46319652 0x18f669e80868c6f 0x21a086c10d010d) (w 0xe444b3466797c2 0x19ee1c88af48ceb 0x21a351c83b010d 0x3e8404346af9d1e))) (q (q (w 0x28e05180868d77 0x21a35ec769010d 0xe4415b437786ee 0x1afe78d8086856f) (w 0x21a09dc13b010d 0x323c04343e387c6 0xf2e1e580868d93 0x21a367c823010d)) (q (w 0x34c043444f889e 0x1006200808681a7 0x21a0d8c1b1010d 0x4ac04346d596fa) (w 0xe461c88eac8257 0x21a380cfd1010d 0x1674043425f84be 0x167668b81a4810f)))) (q (q (q (w 0x28021a6c34d112d 0x1a4c4cc470f8d5a 0x1cd60908df68e4f 0x285a39bc1212261) (w 0x285a3b0c0470d26 0x1a4450047678d22 0x1df63438a148ed3 0x1d863b08acb1331)) (q (w 0x1a6c50b8baf1429 0x1dec32b47898d1e 0x6d230dc61b08b2 0x8a63c0822903ba) (w 0x22bc35b8afb07b9 0x43c2f18713108e 0x24421eec4150756 0x376c4fb46578222))) (q (q (w 0x1a1c51f408d811a 0x2c645ce88a28d6f 0x1dec58c90851daa 0x15d40d741118222) (w 0x13f42708666835f 0x3bb23c8c5e90cba 0x18421586670e12 0x1862f484fd0a0e)) (q (w 0x29423cfc3a10cd9 0x17dc3048a2b161e 0x15742b9905e8f4b 0x1ee475f88ee8f73) (w 0x1ee612e89850ae6 0x13742da87091d6d 0x1f4675388dc8b6b 0x351a23ac27908e9))))))) (q (q (q (q (q (q (w 0xdc25347dd8b22 0x165418d84fd0cf6 0x39a425b82951d1a 0x4c428844a79fe6) (w 0x3c8c5e044fd9d4e 0x3bec0d6401b8036 0x6c2c88da50a23 0x183c4bd8e3a8037)) (q (w 0x318428247ef98de 0x377c2d08101110e 0x15d430a8c6d09ae 0x6d226bc591155a) (w 0x164458384d70fde 0x1fbe6f18c7489af 0x16e23fac687146d 0x11440c581ab0156))) (q (q (w 0x335c00c40ab85ba 0x2aa00cc4df155a 0x6e791801b0b22 0x40455681ab0039) (w 0xfcc0d6401d9e46 0x3a240a340ab9842 0x164400e801b0156 0x12940bc80188037)) (q (w 0x3b140968c410b3e 0x3c8c26b8591032e 0x4c422881ac8033 0x164400c801b1d4e) (w 0x662c885a11e46 0x29dc4b886b50b61 0x4fc0dd401b954e 0x5d413083c7136e)))) (q (q (q (w 0x2ae124879c803b 0x2c22080c129036d 0x1c242cf41298eea 0x3a3438d832d172a) (w 0x67c3344179896e 0xbbc38485070a06 0x315c15b88f90b3e 0x5e60bc84b70e36)) (q (w 0x28740238727142d 0x328a0c5ca1d137a 0x3bb4387419f99c2 0x6ae0c5813f0d7e) (w 0x99a16ec4c10911 0x280416e88771dce 0x10741d08d4f172a 0x99e0c5813f0552))) (q (q (w 0x6ae13381ab1331 0x99c4cc86ad0315 0x6f4035850284cf 0x6f41588876837b) (w 0x12dc4f28eed1a12 0x25bc0d582671402 0x1bec3a041ab827e 0x1094684889e837b)) (q (w 0x178c45c426793ca 0x151c00942dd882a 0x12dc33485030a52 0x109468485930e12) (w 0x99e734826713ca 0xbbe2b982550c99 0x22f21d0c1791439 0x272a1e3cf8b1d62))))) (q (q (q (q (w 0x374220ec8391be2 0x3ffc48944898bea 0x16542c9801289af 0x141e27085008027) (w 0x28d47c4867703d9 0x2a9c53b85f502b6 0x368a326c1210b73 0x37c45d3462d8c5a)) (q (w 0x120604984808cef 0x1ad639085f51505 0x1c3e5288b6512a1 0x2dba393c0271f59) (w 0x27da3cec1a30576 0x12dc753915f046a 0x1fde5158ff3035e 0x28fc40ec6931349))) (q (q (w 0x27dc3c88481103f 0x99c25b8425028e 0x16546918ff3035e 0x12dc2cf85a70e12) (w 0x13fa3c8c7f71456 0x35e42e7854f011a 0x4a046c57701a2 0x2342cf8e211416)) (q (w 0x91425b84251696 0x9344a8825711de 0x24443c882531262 0x2a9c580408d84ce) (w 0x2d2c0d640d194ee 0x1fde2b98b6c8b9f 0x3b2c25b83ed0b3d 0x50442882df0282)))) (q (q (q (w 0xfb625b85a70262 0x2a6442787371eb9 0x17dc53587f71d56 0x1cde0388a4502aa) (w 0xb74527819919e5 0x47c03881a90f82 0x1bb412147f79222 0x17ac5288daf219a)) (q (w 0x213c2b98f250912 0x40c39b89510fee 0xdc0a385a301f6 0x1efc53b8b45084a) (w 0x28fc3e488851c86 0x1f0416e8a4f0332 0x47c038808d0352 0x99c48883ed1262))) (q (q (w 0x27c47081ac8207 0x40c34980170126 0xb745278199147e 0x1c404681a90f82) (w 0x24441f68931023e 0x17a44fb410384ce 0x28fc32e8519198a 0x90e08184b70d26)) (q (w 0xd4c4fb81330f3d 0x5c240809f0552 0x12dc21281030486 0x40e7948a1c802f) (w 0x51c0304017802e 0x99c25b8425006e 0x28ac7f981af07da 0x2e6c25b85a7002e)))))) (q (q (q (q (q (w 0x4cc0d64017896e 0x90e79d83f3006f 0x10947f981af00c1 0x2a3c4eb43ed896e) (w 0x167c08a858916c2 0x12dc035806d0b4e 0x24447948a1d011a 0x199a036c4c504ce)) (q (w 0x10ac2148f370b2a 0x140c25b842500da 0x2072036c017096e 0xcb47668a3f06a6) (w 0x152c009406d80da 0x13847be8501063a 0x165425b84250cce 0x207c1548b94865b))) (q (q (w 0x1b47768f37065a 0x3ba036c017096e 0x3a47c740ef8236 0x1be4579407b80f6) (w 0x2e7c23b40e99506 0x39d47d689d70042 0x131432e89f5179a 0x24c208dc6f90e3e)) (q (w 0x105447790011b42 0x21e43a28c010816 0x46c42f8a7714fe 0x1054077411b949e) (w 0x27d41328f4b1262 0x30044778a451222 0x46c39f88c115f6 0x17cc2fb850d12a2)))) (q (q (q (w 0x38bc35a8a5101d2 0x24445278a4513ea 0x97441740e9898a 0x2ff44eb40ef9b76) (w 0x31f4477846700fe 0x39ac205825d11fe 0x269448880ef0426 0xedc03a917881df)) (q (w 0x1d60aa85f714d6 0x1f2443c807b1949 0x29445db886514ee 0x394c03a895101de) (w 0x2694382870d0b12 0x840a08fbf1dda 0x17644988b4b035a 0x131427080e90bc6))) (q (q (w 0xc7429885290d82 0xa44287851b0a26 0x19747668bab0cd2 0x29144fa84b7084a) (w 0x1b45278017011a 0x24443c88f29143a 0x3be40f80e984ce 0x158475e87550f09)) (q (w 0x68c205843d0f8e 0x275c0ad8e0f14f6 0x2d2c0a081ad0cb6 0x23452282dd1262) (w 0x1e440368a4f0c76 0x3ca450e82671222 0x3cdc08a80ef042e 0x1c9c652411b896e))))) (q (q (q (q (w 0x1f0443d81a90346 0x23452289f50236 0x1e447948a1d149e 0x3cdc08a82671222) (w 0x46e25b8291172a 0x143c29484ef1f75 0x41248a14213975a 0xf341098669211e)) (q (w 0x3ca400b84b708ae 0x3bc32d80ef01d2 0x202c0908e4e81df 0x84e7298bb31c1e) (w 0x1f1c57d868b1d15 0xe5c1a18734863b 0x205c4058aa10762 0x84c2078413063a))) (q (q (w 0x84e0ad837b1ca6 0x3bb440881150b95 0x306416285890762 0x275c1bd815b0426) (w 0x29144fa811b01de 0x1e440368a4f011a 0x3a451f82671222 0x2692077cf29143a)) (q (w 0x27dc03a81410092 0x27d4025800109a2 0x5547378a3f148a 0x1e4452780ef12a2) (w 0x287407482671222 0x1265a5808d1e52 0x299c1db802522f1 0x962fb815514d6)))) (q (q (q (w 0x177c3628ba920f1 0x218c590831c80eb 0x1247008bd68237 0x28fc527808d09a2) (w 0x99c488815501d2 0x1e4407789510bee 0x3eea024cf29143a 0x13140908b6d0aba)) (q (w 0x212402480250f1a 0x27d408d88c100ea 0x17dc0368017148a 0x25440aa90771cde) (w 0x2874527808d01de 0x99c48887911e52 0x23454880e9147e 0x17dc133891100da))) (q (q (w 0x28743c880ef12a2 0x2a0403a40259e52 0x299a024c5f71e82 0x15748b640e98242) (w 0x23407484c51f76 0x1b43c88121002e 0x2542074c2671222 0x56c0aa89d70cb6)) (q (w 0x27dc133891101d2 0x28fc40e80211696 0x2444012806d0332 0x200443740e984ce) (w 0x102c5618a5081df 0x1bfc37c839518ca 0x15747dd84c50b56 0x29dc55388850c96)))))))) (q (q (q (q (q (q (w 0x1f043df87c9168a 0x28fc3c88017011a 0x2444012806d0332 0x115c60f411b84ce) (w 0x84e20583cd06ea 0x2b8c7e180811b11 0xfbc63290b114a2 0x1f4c2ae81d107f2)) (q (w 0x80c437864b0b8a 0x2a9c3ec8afb03f6 0x84c1cd88051016 0x9c011807911de) (w 0x6a44a8814913ae 0x46c80e81a31f0e 0x29144fa84b7084a 0x4840018739002e))) (q (q (w 0x3a4498881d0b52 0x24440128199147e 0x99c046806d0f22 0x191c3ea81fe8047) (w 0x1dd422f876a8103 0x3a6528872b12a2 0x8c2fa85f70bd6 0x8e08180250f22)) (q (w 0x40e2fa86dd1601 0x2a9c53b85f51601 0x63c10b80e88237 0x99c79480251aaa) (w 0x29dc553810314a2 0x1e4404681a30f7e 0x3ca450e8199147e 0x99c488802500da)))) (q (q (q (w 0x3a0c0b040e98292 0x21e44318f41119a 0x1b7406885ad15e2 0x2942081d0770bea) (w 0x24c42c481031cb2 0x3a408a811f1dda 0x23452289f50292 0x66451f87910e72)) (q (w 0x99c488802500da 0x6d2074cf29143a 0x3eb40d141fb8aee 0x29442fa821390de) (w 0x47c7c389d71aaa 0x1b40468a4513ea 0x99c4888023004a 0x1efc3c88f29143a))) (q (q (w 0x1ee44a842c590f2 0x40c0d68155019a 0x16fc2c581b52306 0x158c0fc912904e2) (w 0x191c792864b11de 0x39642198a510bea 0x21e416289311696 0x5c0468a4513ea)) (q (w 0x66451f87910e72 0x99c488802500da 0x40e0748f29143a 0x275c0da80d904fd) (w 0x1b2c279825d0482 0x254438f843d02b6 0x31947a780d11f96 0x29442fa86dd1d2a))))) (q (q (q (q (w 0x2a9c53b8e590866 0x178429181fc81b3 0x1f6c21a88490dee 0x221443f834114ae) (w 0x7ac68c86f907f2 0x1b747418c6510de 0x1f3c6aa8a510bea 0x2c3c689d7105a)) (q (w 0x56c0aa8fad0f26 0x29144fa8159029e 0x17d436e80d083d7 0x35542058cb083f3) (w 0x7ac0fc8a511586 0x109406c8931023e 0x28fc3c88023011a 0x2444012806d0332))) (q (q (w 0x3a47948a1d04ce 0x3660818aa714ee 0x3e6431285331549 0x161a074ce590eea) (w 0x26942a483cd1bfe 0xcec67886930a02 0x16ac22589d7098a 0x1be4394843d02b6)) (q (w 0x3a546328f4f01a2 0x294431786330dba 0x29dc2f58a1d0c76 0x40744a84103954e) (w 0x1f247c389d701d2 0x3964498886f110a 0x1e543c688290206 0x109453b8b21130e)))) (q (q (q (w 0x23452289f5096e 0x28fc3c88023002e 0x2444012806d0332 0x17ac7948a1d04ce) (w 0x47c10940e981b2 0x29144fa8e591262 0x1efc011802500da 0x3ca450e80e910f2)) (q (w 0x3642f582671222 0x6d2011c08d0f22 0x7a489481610b7e 0x51c77641038e72) (w 0x5400681030026 0x3eec1338e170a9e 0x15742b180230c5e 0x3d04792864b11de))) (q (q (w 0x17ac07488790c8e 0x3ca450e819901b2 0x1b43c8863b004a 0x2444522808d002e) (w 0x358a00ac26713ea 0x38c4d240178bfa 0xb0c5de40238132 0x154550408d888a)) (q (w 0x12dc15b4055977a 0x2154521868d1476 0x2944023886701c6 0x643c08a210012) (w 0x2c3c23f8a648133 0x3667098205035e 0x19ec2ca83030951 0x228c39d8b19160e)))))) (q (q (q (q (w 0x45cc67882050dd2 0x26145878e590772 0x65c06c872b0f02 0x45cc3478cce81b3) (w 0x26406c800912de 0x2d6415740998032 0x1e0431d8009120e 0x384a074c65701b3)) (q (w 0x3a413c90a507d2 0x13c431d801901b2 0x1d8c1828a4c81b3 0x245413c8c9104ce) (w 0x2663c0809901b2 0x99c3b183050369 0x3663c082791922 0x38c074c6931219))) (q (q (w 0x24488804710ce 0x36600c80d9120e 0x23bc467807f1901 0x1824223827b0eba) (w 0x405c2c0815b03ba 0x26431d8a1d1146 0x1cb438f801901b2 0x27f42168aed0966)) (q (w 0x1c142d081150e72 0x1fe011878107c2 0x6403f800919dd 0x1e042168aed096e) (w 0x10b457684b70b36 0x1a24667407f8f02 0x1adc51b40e39a02 0x153c4338dc101c6)))) (q (q (w 0x3b542aa88e30032 0x4425387810a1e 0x65c3c081dd04ea 0x15ea071c07f01b2) (w 0x34b432c41039fe6 0x6663c08305035e 0x1d543c080e30206 0x6406c81970132)) (w 0xe380fe 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,28317776298909169624835092882556359134184931999748),(3,144296672407940112621859237044169738469395),(4,16979533911),(5,1805979735667294212),(7,16980385975),(8,163),(9,14161658060),(10,136354811420792),(11,1720444883153936415),(12,15101255881),(13,124830113842981351662739478),(14,110511590154292),(15,55616491349508640773226512),(17,1376296),(18,1135043460908785784),(21,8449622217734413893792),(25,124521868339641412000743429),(26,140202430685341),(27,81922609938484),(29,10330505473188882989061),(30,846764701413228677),(31,1026913084554551348),(33,17047003262),(34,76472749431397802812129414),(35,2040039),(36,37782510923162962289221657),(42,1396149973036736519),(47,114859316620756203868667949),(48,8449545644995540959284),(50,562197647966791730944219014152751562432537),(51,67102725648525156399890567),(54,1117018615159128116),(57,309521583738535051881183698969),(58,114852564986305196763373593),(61,1012719580152844824450391343129),(63,1139534414272192564),(64,240188780772595860250367836180),(65,1139537709519003701),(66,57729417890313586323169300),(67,8744788131264694026292),(68,139103322169497),(70,11437553313092724973575),(72,140202833854621),(74,37781219506949420338094105),(76,139103322054782),(81,905311496300535860),(84,532376483951837459755289419909),(85,12987079838376688607261),(89,45199187740554295383354310704821764100),(94,8080390062947131588740),(95,136354877866057),(99,9961593115210722435078),(100,846777896961876020),(101,136354878521464),(104,15237582622516214161430),(105,5213094308322544459683273301360692),(106,69823804974946434722029711),(107,77078245304819051872379030),(108,139103322054680),(109,4259615217133082459089990270190542307224551454),(110,51177427936563469212387987540404125700),(112,131402243891334),(113,1139534414273126455),(116,126454038077464),(117,3468379739159299039239),(118,14429691956),(119,58488181990143065298188617976775966749),(121,4422080338314117699579800034803847),(126,1033125767164584837124),(127,1121500773102043188),(128,5030493192002897036437608471773304),(129,77380587539275142069944373),(130,136901614182452),(133,77682892826202086195781779),(134,127008962437172),(135,1491011),(136,1148541613527695480),(141,15237582622516415488022),(145,12013690932),(146,421998989709006407024954881336051130081284),(147,3925075450783618357533252707112160277534130180),(148,1148557005549920429),(149,1121499671577124916),(151,846777895552704564),(153,10000425012),(154,4612122919274396745760),(155,37783433354932895636430868),(157,846766900167876660),(159,10268876852),(161,38388006922706997926600733),(162,10000310324),(163,5756068780064155664437),(168,14647012049144898576388),(174,119998505593084561550729220),(175,14647106643980540108804),(176,307041169708493860410606764060),(179,13758570629),(180,212945636025492529259076435972),(183,63144577096415980023006917350217949190),(185,68177841971287),(186,12416393268),(188,1121522215659577430),(189,103364831682612),(191,1148536113151058067),(193,1040449724912705671),(197,117658012811350),(199,963870386419859607),(200,113949781466451338357882935),(201,846764701547470995),(204,76776124624974674088542409),(205,37780887443024900887068680),(206,2576140874392338474293129160089644),(207,64684320570944889677881477),(213,8449572657244570042420),(214,9798992004),(215,123709689569481),(216,6789090952890425581620),(217,127008761323727),(218,14631420108),(220,95119098552372),(222,1711436585125773363),(230,299612320325443395514253123604),(237,846777896962129972),(238,140752589545632),(240,2302073),(241,544953148775776264),(242,117661166936150),(243,232751467765222564116929134614),(246,8376949633909195151582347344945156),(249,548888),(252,15237582618668124790806),(253,981899631423725713),(256,16980582553),(259,218259904036963),(260,470474342650882534234549002381),(261,37783433354930146722947097),(264,6936754982421794078865),(268,983009018693486852242999001106),(269,828760198978109492),(273,1724948484660699196),(276,1139534415414132896),(278,69820152100722944894230553),(279,983018085378861543177628884996),(280,125908712874190),(282,114362699776135),(283,1212563),(284,8523224525002107011222),(287,67102393593621030745907342),(289,1031442525657808948),(303,6789117975588439728180),(307,15369576601),(309,846763051877277829),(311,1013411082101039257),(318,240188780329932554224498057238),(320,8449613206687204286623),(321,138553901154345),(322,7181353014),(323,115462211051653),(325,1144041314113405126),(326,846777896961998900),(327,38388006922683905430773785),(329,12685107252),(330,1031448023216177288),(331,8523251546600273862791),(334,11363649242107861958661),(335,10773348923201055662084),(336,12684992564),(339,92919806599220),(340,125905424130100),(342,125905692565556),(344,125905155432500),(345,774711505958502453),(346,905331838540906661),(348,1026915284114505781),(350,125354795393052),(351,846774597487591476),(352,57126431012789236640964640),(355,10847144907794660253702),(365,9445881510652964102334),(366,15385147560757058314260),(368,12684861492),(369,38388006882169101574660118),(370,1040449724912705683),(371,67103463518288104782012558),(373,16711622708),(374,11342651444),(375,1585320401322614801),(383,633902378396380561943664279712),(384,1026930679424852100),(387,1806001728584532012),(389,940910600928002083761643561082),(390,38387453493340096380002329),(391,77077544251975361669415054),(392,14942295096402295488540),(393,9372081034555299676359),(394,1720444884831559711),(395,102266259734690),(397,68010121084113462272213138),(398,583945312973940147264935068014817856077830),(401,11363685274753373151252),(402,846777896022474804),(403,6287858970060702717543058422087702),(404,9408852888675381690525),(407,38388006895682650913603616),(409,84628386433217747979804692),(410,67102725648525156399825031),(411,8043748802220925706402),(414,1396146124343336982),(415,208915598762076),(419,14093884496541143916583),(420,846766900167999540),(421,1720444885033271343),(422,633882730879772462562254495894),(423,105016045478050),(425,12416524340),(426,93702598165064096694992915),(427,101717107875892),(429,12282388532),(432,1657421977034260560),(434,1540284404982276118),(435,103374594981762691779411975),(438,12550823988),(441,9150418326557834805301),(443,138548733771828),(448,6247244621162348395399592877989894),(449,139100905775156),(450,100067571884085),(451,140200014692404),(455,1148518520964980788),(456,69823362190011879207272501),(462,77378263046835679427436596),(463,1022420481855488052),(464,1031441975901880406),(465,14094147636),(466,7896012694752540540980),(467,139100503048244),(468,1204276),(470,13909417040410885677094),(471,905324691446718516),(475,29319919505397767626555414),(476,17114832948),(482,9445561717141839945780),(483,572025880273846364),(484,631424381885793075820741197876),(485,16711606324),(490,38388006895683748143300637),(491,1153021568218480680),(492,1031427680103465012),(493,1121499673254854708),(494,309521583406448604964677025821),(495,1697904891965546503),(496,140754468945972),(497,828746453270700084),(502,125909182521396),(505,118210989957172),(507,37782510923150869070585881),(509,130870721258093759498174490),(510,84629271732816998652125189),(511,6247685326002871438342724295802900),(512,103365100068916),(514,828762947757178932),(515,1148544913740849359),(516,14020912673430744506413),(524,14429659188),(525,6247289199093131545702422945169428),(526,963870386418819095),(527,767599901274002901406551785497),(528,1139513522008613011),(529,77075441242078467832651828),(530,15369576611),(531,84628017435285879810891796),(532,945865334027501620),(534,16980090932),(538,3481969),(539,15436677241),(540,17114800180),(551,125356607479860),(552,1013428127752880263),(553,140200551743650),(557,860291443549528221),(560,860288145685758111),(561,1148522920622260386),(562,77077212197062438848536726),(564,9445881510650212442287),(567,1144019320927789214),(568,224307217989731),(570,1013420427345698868),(573,97867072217140),(574,2854839789553266182383613595678464117132492953),(581,1031427681043161140),(589,140202833830071),(590,1459221259950268420),(591,188022797295683),(593,213861857525859),(594,887298196832829572),(595,69219305113083285563703349),(596,950348591616016516),(597,12987070831176628543513),(599,1459221259681832964),(600,12027736550504854511622),(602,1139534412125569076),(607,76472859954209867215044660),(609,1026932878649892996),(614,1153060605177004084),(617,30830486416546752706707495),(618,16913375373),(619,9297843639466133823521),(620,139100570230836),(621,125908712833230),(625,6936804529715081805876),(626,8191322758109539254407),(627,9408879933364500881543),(629,963883583378350214),(630,549710364806472495737670254724),(636,77077359874610465344946338),(638,7564070382816996794502),(643,8523332621290378952839),(646,15053020595190753755202),(648,14429601926),(651,125358420099272),(654,1153060608197074996),(655,114860939934234693262360653),(656,269902968640626434001976442908),(658,126941195970631135958433804),(667,9334737104521325355032),(668,1117018059967357001),(671,1860056470931497033),(672,519972560685230347577418159904106148741164),(673,7933005284632488460420),(674,1761476),(685,9408879922918737567889),(687,12986944720490987782175),(690,12986944719391476154397),(695,12986944728737324982289),(701,77380587539281739475255349),(711,1751949738842415122),(715,1040455773166649551),(716,8523364146487838040226),(718,983009018435182891766537846788),(721,5756068781163868618805),(730,9408879931166014693577),(732,1022576859423557065249462099972),(739,1801492083522560018),(740,1387141674538803220),(742,8486204919017993150497),(743,1031434826123624580),(745,846777896962039860),(746,9372081020809457844379),(774,2150173131189928875084353894891550),(781,1148541613930635424),(790,9408911459111648346271),(792,103366442246196),(795,7748335156072899706933),(796,11363757329598631878681),(798,140200014569524),(800,140202833830041),(806,8376949632397779478530741355356181),(815,15436906723),(817,124830114288837714772418585),(823,828762947891486873),(824,15436415097),(826,68915560881052593691852853),(827,7895918115857535262743),(828,619042261483807790925434208406),(829,702645114753835061),(837,1261025489527685125),(842,1153060607929049303),(843,1004417080006090885),(848,125908510998661),(849,8449455563653923258420),(850,38388006895679900456771609),(855,1031425481684066356),(859,136354877866085),(860,126045163959114853190877234),(861,6752310066280509227060),(862,828762947891413044),(863,950360687451996212),(868,100616321048628),(871,1135024762164027444),(872,1400689311288639550),(873,138554371768524),(874,743183008891191348),(875,130307430383788),(876,138554371571884),(885,9372022475663905243337),(887,139654017433774),(896,77380661123565261669146676),(903,9372062969021512474679),(908,140754199715892),(934,125909249695949),(939,74960817199948342495608856),(941,9408956492909435781240),(944,140754200215638),(945,140752589545625),(947,126458199195721),(948,117661166788694),(952,17114833145),(953,1135033015347060932),(955,14899929286),(958,125358687707222),(963,1540282755446136851),(964,9298122895633547206742),(965,1769950938648330244),(966,1787965337157812228),(967,8191322731717166416004),(969,1823994134176776196),(970,1842008532686258180),(971,1040455773166428295),(972,1751958533056086060),(973,139652406165607),(974,50474682335956451327131668),(975,8449491592452016078900),(976,3547445),(977,2039961),(978,76473708522428562257141791),(979,103915527094324),(980,3350797),(981,3318031),(982,3481873),(983,3547409),(984,1769972931565568044),(985,14352044320389790793794),(986,1585320401457348681),(987,3252501),(989,86321931657268),(990,8377207150223629689048501349703702),(993,2892057),(995,3514649),(996,3547417),(997,3219739),(1000,9150490370406702170232),(1003,66526292500535),(1005,3547421),(1006,140202162643145),(1007,3547423),(1009,3318049),(1011,3252517),(1014,3252519),(1015,7933036810931808010375),(1016,125358687854678),(1017,631418941461381932449369677974),(1018,136354743648359),(1020,14794766178158820032578),(1021,1783483730447679532),(1022,14942340130748496445506),(1023,1819512527466643500),(1024,1842030525603495980),(1025,7896026205551422767238),(1027,2039991),(1028,3121461),(1030,140202431144134),(1031,6789122479188067024919),(1033,3137847),(1034,77075920911479125554020514),(1036,3547447),(1037,128452353245149422426816524),(1040,7748727289405614060789395989651518),(1042,15369609364),(1048,3252549),(1050,3252551),(1052,819741999438700567),(1055,16711606425),(1056,3449161),(1057,3481929),(1058,1787978535861379090),(1060,14610298737421724516418),(1061,124826092304153396034289690),(1062,126035128804232467466305562),(1063,9150490359409638965264),(1064,74960817064825511073480744),(1065,1878068121400131634),(1067,123709488029855),(1068,37783433305411991298613273),(1073,3514711),(1075,16711950505),(1076,4612231007312170688537),(1077,1153061707440677054),(1079,1010265461440143036156815343645),(1080,1720506457818898526),(1082,12986944728737324965905),(1086,1589839394113216572),(1093,29319661219451688064376857),(1094,3416421),(1095,8523251547150365327510),(1096,110511791440006),(1100,9224371949235441213587),(1102,1860053722890649650),(1104,1466516),(1105,1117012568181407864),(1109,9408771818932743168154),(1113,9150409303414520447096),(1114,139651399532665),(1116,15385147558008749203476),(1117,4686035992508094652447),(1122,15237582613719651172374),(1123,1040455772629491847),(1128,15369216133),(1131,544953148775759880),(1147,628949711434202872629452800160),(1148,1794244),(1149,126454038732824),(1151,467990302249242398642647695496),(1153,77379554345954532427841693),(1159,554659404659050867546205044872),(1164,8215069157966257656968425051930630),(1165,1040457422635384996),(1167,77378041681403195285545105),(1179,1540300897656692758),(1180,1076480171736342663),(1182,8338914727846705537171),(1195,7895918115861831000198),(1198,8523364146486898344072),(1200,109961364316184),(1201,140754468765844),(1204,9371950409823261671582),(1206,1153060606586691772),(1208,15237433991081509568534),(1210,109963377582134),(1211,16948995741288587545664319651470974980),(1212,37782658542159797328248864),(1214,124830113842983000930181145),(1215,139654017458353),(1216,11437553330685045284895),(1217,1026940575633997924),(1219,1540282755445891091),(1221,465523892125557326400481637227177852452868),(1223,12617996332615759814681),(1226,8412719718539650654308),(1233,1711437685778645052),(1237,8523364151434700537988),(1238,14429659270),(1239,77075810226508334890238102),(1240,1040449725516685447),(1241,7416419867934277705863),(1242,716156463525970052),(1243,60755311558117602966560900),(1244,10537312390),(1245,999917328266420381),(1247,4686036004055584063548),(1248,38388006895662307666550809),(1250,4056873148170755160627972030242841),(1258,11437553313092724842521),(1263,119998505593084561550655492),(1265,1387199404939075637),(1269,9224385467181551575197),(1271,139653278580857),(1273,125356540370998),(1275,1116972980930379896),(1277,15302459513),(1279,138553766936697),(1285,61964864567030738534408327),(1293,631415616657173125778357067908),(1300,1008926177124515936),(1306,15237433991081509568537),(1315,65803925514002631188444720421774032925),(1322,31133418946815949248544841),(1325,103366367625806230646415382),(1326,1720444885033271358),(1327,14093884498192558907423),(1328,6383316631413488566420),(1329,1720444882952806462),(1332,28412966809682178847457288),(1333,3579060201952221798408),(1334,108313439240333),(1335,12618009843414641926166),(1339,3383639),(1340,3383607),(1341,18740379584583234373206036),(1342,29319845686869884097708052),(1343,3416445),(1344,3121505),(1345,37783433354953239219109920),(1346,37783433323428041827393568),(1347,28318010464902690997973752619012672195767316824068),(1348,131401304367238),(1349,130857387319462),(1350,1720444885033345086),(1353,232759024547822918320613670929),(1354,4685909887870237401113),(1355,7379517332449589927959),(1356,1540282755446104086),(1357,631419243951253399769156255906),(1358,2056340),(1359,140752589668509),(1360,1396149973036736534),(1361,11437373172956055117855),(1362,140754603188460),(1363,3383679),(1365,118209782145156),(1367,38388006882151508784439321),(1369,11363757328498918924313),(1370,136350717411356),(1371,12618009843414641926169),(1372,141303955292256),(1373,1134995625105686558),(1374,105014904504479),(1375,828749752879464584),(1377,17114833084),(1379,1116981226327769118),(1380,141303955308668),(1381,17181909161),(1382,7416419872882147139732),(1383,101715094208552),(1384,18135916674775919785852948),(1385,55616233081574214498320414),(1386,9408555634605287456910),(1387,140754603188412),(1389,15302459560),(1390,3137889),(1391,38387896242242555669512224),(1392,6789122479188067106948),(1393,141295700902008),(1395,26296424243129542303227924),(1399,101708449775640),(1404,3579060206902842753046),(1405,3514721),(1406,1040449725517078678),(1407,101712878960664),(1411,14094541001),(1413,999917328266420359),(1415,140204712927420),(1416,88520953937948),(1417,6789090952340601815068),(1418,102266461036706),(1419,1396146124410445839),(1420,13758963860),(1424,12618036868861837647879),(1425,262470492037476332793191841836),(1426,14647043593583743614985),(1427,17614339905927684190041041413173665798),(1430,9445881484811152122009),(1431,3088693),(1432,2531449),(1433,544965795038658580),(1434,1761428),(1435,1013431975439212689),(1437,855785096552300691),(1438,9445872479810987868322),(1439,314474552489432272435614580767),(1440,112713432350856),(1441,105015844151461),(1442,3416373),(1443,127007083225174),(1444,8523395679379461947524),(1446,112713432014995),(1447,125354527105048),(1448,139654017433777),(1449,9298199470571108483268),(1451,18135842874288826065534996),(1453,1720444882952609847),(1454,3449209),(1455,2068969201561778894193766430818310),(1457,4612122919274396909628),(1458,69824827285535),(1459,703187724824897537175839735820),(1460,101166009729078),(1461,16711606441),(1462,3579060207449779937300),(1464,8080520668986331078804),(1465,4686035998005518393373),(1467,14020097521897922011165),(1468,138003609215111),(1469,1391681012522254396),(1471,2072825),(1473,12986944728738600034321),(1474,114362699776009),(1475,905324690440110225),(1476,14899929238),(1477,100617327526020),(1478,846777896760828064),(1479,1720341),(1480,3579091711206292111377),(1481,5152286701149998147341654684778638),(1482,125909249630372),(1483,16710705176),(1484,29319661129369800717606937),(1487,137454121574547),(1488,3137879),(1493,1135033015347019972),(1496,37783433305410893599178784),(1497,1387141674270367780),(1500,855785096552194183),(1501,1139536614974398665),(1502,1396149973036736550),(1503,38387896215218206508572701),(1505,38388006895682650443800607),(1506,28412966863738020437475350),(1507,1711436586065633372),(1508,31133418946813199529541654),(1510,1540298698364862486),(1512,100615985537171),(1513,1585320401322975264),(1515,29319919527919614054105110),(1516,1148555905367113890),(1517,28412966809694825110355993),(1519,100616052613267),(1521,3121433),(1522,1711436586065240109),(1523,9445561724838622781597),(1524,970638686314141785788682256390),(1525,15302197321),(1526,9150233644879191466009),(1530,125908712800453),(1532,8523296573793340145704),(1533,572025880273715260),(1536,1585320401322582033),(1539,109960827248721),(1540,968375087236792479),(1543,1139536614974136484),(1546,1040455769877831815),(1547,12987070831177568067609),(1550,124830114095222515898785879),(1553,1148557008704086178),(1554,8523413695430057648263),(1556,4686017983607143129113),(1558,1396146124611698710),(1559,1261126095311413270),(1560,12987079838376689066057),(1565,125909249327237),(1567,10330415389651463372805),(1568,10939588632),(1570,136354475606112),(1572,1040455772696813703),(1573,15369609379),(1574,1013428127551512736),(1577,14430011540),(1578,113260906135695),(1581,77380661141591754940874897),(1582,1148557008570015906),(1583,10939998260),(1585,109961632751644),(1586,1720444884832018526),(1587,12986944727638752878617),(1588,127008962560166),(1589,77380661123572958384857241),(1591,1040455223679312073),(1592,12282208308),(1593,118210789040275),(1594,14430027926),(1595,74961592138865116760277112),(1596,1148555359034204343),(1598,103915527094429),(1599,140204511600799),(1601,9445579743635178774673),(1602,1062975421309206734),(1603,9445872513899875303634),(1604,139099160911924),(1605,14093884498192089145375),(1606,77378041681410892001181853),(1608,1153045213423935648),(1609,5760439563852157033776580529463316),(1611,1153045214363574432),(1612,1711436586065633340),(1613,109961766969374),(1614,1013411081496985736),(1615,9372081014208897974367),(1616,136354744303736),(1618,1010265462141159845005101645856),(1621,828750302903738504),(1623,114859316629765052390809620),(1626,2535541389237231520466240014622742),(1627,8523251547150365376687),(1628,950363987329343654),(1629,9408979025751919280290),(1630,75564874335441879278280861),(1631,1148519072331612326),(1632,515043812170821170972993831044),(1633,626450254497965287935378170004),(1634,127008760733831),(1637,1031448570488758405),(1638,12987079838375883300889),(1639,1139537163924217958),(1642,1013423729102028959),(1648,963870386419851397),(1650,38386604753960420403027993),(1651,140202833797270),(1652,1076487318964658377),(1654,16644636840),(1656,139100905914530),(1660,8449626722434090123464),(1662,1720444885033402430),(1663,93701196901639459355156502),(1664,1139536064412590180),(1666,14093884498192089202719),(1667,32038858770779428822024222),(1669,1720444885033271375),(1670,138551887888505),(1671,9150485859658302169097),(1673,517250301749823222766139490851979375624238),(1674,102266460979345),(1675,14647012062339038109700),(1677,12986944727639021322271),(1679,1139531116677685405),(1681,15369781381),(1682,38388006895683750760792096),(1683,38387453493353840409575455),(1684,136354743648297),(1685,16644866089),(1687,105011816611870),(1688,1148554257240096798),(1697,14093884489946423025695),(1698,1148541614937473181),(1701,9150589481488032718968),(1702,1148544911861473446),(1704,1761301),(1705,210023767433310),(1710,1605811),(1712,1585320401323008032),(1713,1720444882952609823),(1715,11437260579116744433689),(1716,1265581322467524670),(1717,115758115495227372037423126),(1718,208924121587772),(1719,1711437685778587708),(1721,544953148775776276),(1723,1711436584052031547),(1725,9150553421901131186296),(1726,14499438108649850052614),(1727,127008492937417),(1728,1040457422434017446),(1729,767611684168060962188527058950),(1731,1153061707440529568),(1733,210015244607582),(1734,1071983720075550921),(1736,9297861653862831333392),(1737,127008023060630),(1739,14093884498192760496175),(1740,11437445226701668032534),(1741,11437229051169768464409),(1743,138555176222816),(1744,6936696435076882374790),(1746,968389382095954055),(1747,122060220711062),(1748,28412966742131483441569812),(1749,74961333834901890245099640),(1750,7637744768020833730696),(1753,1117012568180719693),(1754,1013430326641557663),(1755,1040449725382860936),(1757,9408965504507206557855),(1758,968375087236694163),(1761,122408425186410819356295234),(1762,119688342092277903713206338),(1763,8228216240753963761694),(1764,1148518521434742934),(1765,11400231966485950660616),(1768,29319919473846178935898120),(1769,126459138850857),(1770,138553901154425),(1772,1040445876621942919),(1775,114362699792517),(1776,10330613570575056158737),(1778,2576128490155799620174094440783916),(1779,38387896273767753061204000),(1780,15301247017),(1781,1720444885033402462),(1782,7564011834922329342097),(1783,53198639737299335484866695),(1786,31133418915280302805082134),(1787,3456759802610970293228846808983953707041439748),(1790,12986944721041146249247),(1793,981886983952621719),(1794,37783433354953239218593817),(1795,93394131737687874263891990),(1796,12986944728737324933137),(1797,828750302635163781),(1798,139653278580839),(1799,26296350433634148407255060),(1800,139104932864184),(1802,828750302635278483),(1807,138554371571901),(1808,13490167942),(1809,120410550632592),(1810,17114800312),(1811,14056855885013754445856),(1812,1540298698834763798),(1815,37782916796576830470152224),(1816,8781690634858846077128),(1819,1040449725516734599),(1820,16980582584),(1821,14899929250),(1822,8486470663288422318214),(1823,1040432681274720431),(1825,1585320400316006429),(1826,828750302635262087),(1827,309514329740872988338164072470),(1829,1139548160047677613),(1830,129757876101284),(1835,12618036868861838041110),(1836,17114833053),(1837,38386973864497126689980448),(1839,1720444882952806479),(1840,465523892125557326400555437718122614956036),(1842,123158725075040),(1843,1148555360644874430),(1844,15369650377),(1846,3579078225696647258134),(1847,4612122917624860639254),(1848,572025880273862718),(1849,14094852773211485429791),(1851,1148541614736162970),(1852,860284847150874779),(1853,1585320401255948368),(1854,15301812291),(1856,16980582625),(1859,1126026915805282482),(1860,1720453),(1862,15369576596),(1864,10330613559580208341014),(1865,2040033),(1867,122060220809351),(1868,139654017433791),(1869,1585320401456848913),(1870,828762947891486855),(1871,38388006895683748143276049),(1872,1139537714687090857),(1873,38387453493361538668937248),(1874,62871706577752443885592712),(1875,13490167941),(1876,16624574865262901811396616),(1877,1540281106178498585),(1881,139651399532647),(1882,15237433991081979469849),(1883,1148544913740783817),(1884,16948995716527066676862577939511820292),(1888,846764701413228697),(1889,119860593066117),(1890,13490135173),(1891,7895909108658213396501),(1893,10537312308),(1894,127008962584740),(1895,1387207095547764756),(1896,68177841807427),(1897,1040455772226904199),(1898,1153045214564835529),(1900,10330415389101976133654),(1901,129757741654180),(1902,614073876825560952273103782008),(1903,69521425950599287018160262),(1904,10330505465492771381255),(1906,140754468946077),(1909,125354929758238),(1910,125908175888532),(1911,15385147558008279416877),(1912,14647165178680061501444),(1913,13909236889828251287559),(1915,7674638254518985408648),(1917,1761413),(1918,9371986445218155643015),(1919,118211594543254),(1920,1855516035382657044),(1923,14905446626656480772125),(1924,2576128491667288936085707345477676),(1925,8523395679382683246727),(1926,84122639843460),(1927,2089209),(1928,9335183041156771029112),(1929,828750302635278470),(1931,10268876934),(1932,11363757328497979400217),(1934,1387141674270367764),(1935,792726454291079303),(1937,14430085321),(1938,1585320401456799761),(1939,127008023060575),(1940,15369691337),(1941,7416320781044350500996),(1942,8523377657286786998407),(1943,12617996332615961337863),(1944,1153045214564819145),(1946,17114325164),(1947,15235317908),(1948,14698111124),(1949,125908511432852),(1950,65799361919845607571282826844671819808),(1951,16845930644),(1953,252559716987521837668862312452),(1954,7895945109968381460552),(1955,1071983720276877513),(1956,4686036011199792324653),(1960,14093884498193632993367),(1965,15436677161),(1968,15436677288),(1970,262472305979671133941301526556),(1972,1040455773166289031),(1973,119687567288493311217205314),(1974,9150233644878654414855),(1975,11437373172956055117849),(1976,12618144951404268347417),(1977,130857387704359),(1978,37782953658532082238308398),(1980,8523395679379461972100),(1981,1261089810957910024),(1983,262474119257666047147497807878),(1984,828750302635253896),(1985,10330316306611169271816),(1986,1013411081496887429),(1987,84628017354219986402648089),(1988,103367843486942513972305945),(1989,1711437685778645084),(1990,1711471770773463141),(1991,15089733919008555704326),(1992,129757741858853),(1993,103374594950219900188172295),(1995,968375085223272584),(1997,2251609936497299083896645445173292),(2002,1711437685778587740),(2003,1387177408666705956),(2004,1008916274606768169),(2005,940937797626606989540978032662),(2006,15089828501747556081668),(2007,1711436585125765173),(2009,1720444885033345118),(2010,1148541614467727495),(2011,262474118076930293647676858374),(2012,7268863929742976516229),(2014,15436800121),(2016,115465033918169381509677135),(2018,14462814841979846115358),(2019,208924121587804),(2020,127008761233447),(2023,88517128732700),(2025,1148518522240049302),(2027,828762948696899734),(2028,6936816843472422781061918690951172),(2029,59847953106111429574983815),(2031,138553901154377),(2039,1135017065582485545),(2041,15369724105),(2045,76473782489586229948162196),(2058,1585336894332592145),(2061,10330320810210796642311),(2062,10330568523584068886553),(2067,105015642783906),(2072,67102393472023290715431047),(2077,8264965591174996852832),(2085,1144041314113142950),(2086,9150296695278269636637),(2090,9150301217023463555192),(2091,9150598490336890331256),(2092,10330568524683647590420),(2093,9150598493085333971064),(2097,106394622611933829993824288),(2098,7010609525906457469073),(2100,716156463525953590),(2103,138554371514557),(2109,1148555360644874399),(2111,1148555357825917087),(2114,9408956494009484279928),(2116,127004733988935),(2117,77077839584549018143350918),(2122,9298226478422225559700),(2125,9297983259302731743356),(2127,3456787025699210404754584362781139278877630486),(2139,59546533366499309020938384),(2141,123615875086315979421130761),(2143,37480611401557445557133340),(2149,963883583378350223),(2155,3579091711206292094993),(2158,77380587336600511837364369),(2160,2576140874392338483305826174320684),(2161,136354743648329),(2164,15302197369),(2169,125359358943328),(2178,1040457420286337199),(2179,1071983718800367782),(2180,9150296695277598482455),(2185,15436906617),(2195,1148544913941913775),(2198,5030503095523285124472701176701048),(2202,123156577591392),(2208,1153045214363123871),(2221,136352864600105),(2223,1286291),(2225,16980582583),(2232,1540300898059345987),(2233,140204712976546),(2235,29319919442325929816432660),(2241,846764701413154949),(2244,512564606734553706001419346056)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2735175 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9ec6ef867b1981 0x15d40ee854f04ea 0x1e040cc89631daa 0x3640cb80990eaa) (w 0x266071807f0032 0x3b547728697028d 0x40c38285950636 0x10947348ff31d1a)) (q (w 0x3640cb807f0132 0x102c568407f8f02 0x9a41d5841d048a 0xd7c1b48cec8133) (w 0x10f453c83b10576 0xc5c0d18a7b0f7e 0x1b34397801101b3 0x2643a9874f1d02))) (q (q (w 0x18542ab8555083a 0x9141bd807f0756 0x38e3c081dd04d2 0x3a04366872f01b1) (w 0x1fc3c087530e9e 0xd7a06cc01106f6 0x11cc2418cf10f3a 0xdec1d5841d01b2)) (q (w 0x3660088269048a 0x3bec081c5a30b75 0x15342a5854701b2 0x9d43b180e30c9e) (w 0x36608a878103ba 0x1c142c880990e9d 0x1fc08a80d90a2e 0x2663c081dd0a1e)))) (q (q (q (w 0x24c206cc24515a1 0x36408f8ec70012 0x1074205847f1c22 0x168438285910e9e) (w 0x77413a82690132 0x2663c087630756 0x3665068e571439 0x193c2d085470205)) (q (w 0x185477d8591153e 0x3a044888009120e 0x2663c087630132 0x27ea071c3e50045) (w 0x28042c8869509b6 0x3d82081c7810012 0x40c506804710ce 0x1a9c081c09900fe))) (q (q (w 0x1a542bd90e28333 0x66404487810e2a 0x3842044c0990206 0x40c5f590e307ce) (w 0x2b2c7b041eb8332 0x7f603f8781008e 0x3a8413c8acf08f9 0x1a443558a3f0106)) (q (w 0x7ac0fe8ced143a 0x26403f87810022 0x2260cc80890206 0x2663c087611439) (w 0x32240ba813f097d 0x8a2081c08904f2 0x1e041f0872d085a 0x35a20ccc08904d2))))) (q (q (q (q (w 0x254468781a10f4a 0x7ae00486771222 0x10f40f589fb1439 0x76c24881150086) (w 0x91413d8e11099a 0x12d41a9851d162a 0x10b4587810300fe 0xf84397871f0e0e)) (q (w 0x440cc87810112 0x280435680988207 0x3a04387407f80fe 0x40c011807f0012) (w 0x664044842d161e 0xea422884a480ff 0x1fc2a28efb12da 0x1e041f087050022))) (q (q (w 0xc9203fc089085a 0x6d2044c353054e 0x111c53d40998d96 0x2ef2081c24d02a6) (w 0x111453c8aa7068e 0x2a60a080a88333 0x179a0f5c6a90045 0x8a0fec80110e6)) (q (w 0x1bac6c642058916 0x422c34042138b2e 0x345c52342298cfe 0x6a40d1856500fa) (w 0x272a13fc7c715f6 0x1df2157c07f001e 0x28040238a1702f2 0x5e60238a170d22)))) (q (q (q (w 0x62a15bcd6b0eb9 0x5d40d58a150d36 0xbec01141ab8832 0xb1617083248587) (w 0xa3217dc42d0519 0xaa401143038e16 0xc16620897a8553 0xc6e3dd82e10691)) (q (w 0x4ea196cb471e55 0x23c0d6413b8562 0x124c1b68b428563 0x9b418d847b0932) (w 0xb7c676431b82ea 0xb5e16b86848683 0x26140ba87850739 0xb021a3c42d04c2))) (q (q (w 0x6ac49882550bc6 0x29442168a4f05c2 0xb041a388ee8583 0x18ec4c282a1157a) (w 0x5ee130817a8583 0x8a1a3c7070519 0xd021cec2ed1a56 0x8c1ce8341802a)) (q (w 0x8c354843905da 0xbb40f543e185da 0xfa600481aa87cb 0x1b6c26282d7062d) (w 0x349c1db82ad0d46 0x1a442b68adb147e 0x17d4144830309e2 0x99c69542ad82c6)))))) (q (q (q (q (q (w 0x275c12482ad141a 0x8c51589511262 0xbec1b682ed0402 0xf8402183e902ea) (w 0xddc0d583a70692 0x254452f89d68403 0x2744645894c855b 0x24c2156c2ad008e)) (q (w 0x2bec61885e30f46 0x17d434882ad119a 0x99c1ce42ad8356 0xab615687a3141a) (w 0x5d4156871b1455 0x8041f083490086 0x8041ad85d28403 0xbb4874420182ea))) (q (q (w 0xf640f542ad8402 0x3c7a0f5c201055a 0x138c58a81ad171a 0xd2414481750112) (w 0xf6c1b6812b04da 0xfc09d8ae08113 0x5d43c2812b0112 0x7ac18d826d07c2)) (q (w 0xfe0ba81eb09b2 0x39140dd83a50519 0x9e40d585a902ea 0x6b201fc17b007e) (w 0xe672281c10072 0x2264a48b651399 0x254449885e3177d 0x28ba095c72113ae)))) (q (q (q (w 0x6b2044c1ab0112 0x2b347228475075e 0x200a09dc17504f2 0x6ec72281ab0b52) (w 0x5d412f827902ea 0xf8c72280ac82f7 0x5ec13c8175193a 0xf8c158413b8276)) (q (w 0x4ec0ba8c9d0752 0x168415a86be8277 0x99c511417b8b4e 0x28dc1338cec83d7) (w 0x21ec53f87450d86 0x178c2fb82019706 0x28ac498895111de 0x9dc176871907ca))) (q (q (w 0x6ac0ba8b2d092e 0x10b41bb82e10816 0x317c15084530276 0x178c10042ad807e) (w 0x1aa4515893111de 0xddc170840b0e32 0x3454011813b085a 0x1db42f58293162a)) (q (w 0x114c3d382ad06a2 0x80601f82a118be 0x29441608b3f12a1 0x15cc12a86a913ae) (w 0xa4e21683770bc6 0xa4c4778bfb11e5 0x10b41bb840b0bc6 0xbb438c8023156a))))) (q (q (q (q (w 0x1c64622429385c2 0x80409d829305da 0x28c6764201807e 0x80417682770e32) (w 0x8061608a2a8147 0x222149c015146d 0x44d2044c13b0eaa 0x28bc3bc8a2b05da)) (q (w 0x22609d80a30112 0x17dc0b185e31969 0xf944a889d71262 0xb8420581ab0ef2) (w 0xfc051842d06ee 0xebc7ad40898112 0x8c722819f035a 0x16a4243817505da))) (q (q (w 0x4ec3c280470356 0xfc21680890146 0x7041f180ac8113 0x5d400e825f1c8a) (w 0x28c044803f090e 0xd04695401d85da 0x38fc17686708113 0x5d401f8c5f0f4e)) (q (w 0x2542051c01d06b6 0xe1c1c7814914de 0x2b60ba81ab1c4a 0x4ee2f1871b1261) (w 0x1c8452883c90a71 0x7401f842d06ee 0x804055895084bf 0x29dc57d80ad0086)))) (q (q (q (w 0x97c3a188b71182 0x74364840b1262 0x10b41bb80a30276 0x13240ba803f05c2) (w 0x5b401c40ab8356 0x5d438c80ff090e 0xa8462f90270d92 0x283201cc01d007e)) (q (w 0xfc15082ed02f6 0x2b601c80a302ea 0x38fc01c80ab147d 0x5d401f8c5f0f4e) (w 0x2b4051801d06b6 0xe605180391456 0x6b40ba81b11939 0xe400e816d02ee))) (q (q (w 0xe413c81750376 0xe613089b2803b 0x7201fc08f0045 0xbfc733401d827e) (w 0x321c3a5408f8ef2 0x2ae34889d08147 0x2492056cb8f0731 0x99c4e440ff8d22)) (q (w 0x178c3a2413b939e 0xb7443d413f882a 0x5ee33a802282eb 0x1e8c50689b1017d) (w 0x1d2c24387508357 0x80617b80228363 0x6ae0d589b1086d 0x1fd212fc2672225))))))) (q (q (q (q (q (q (w 0x97c51f87a304ce 0x6ae3d189b10356 0x6ac19683051e55 0x97e2d481971f2e) (w 0xab62d482e50659 0x28a2158cb411451 0xcda15ac6290c46 0x137c2c88f23008a)) (q (w 0x3f601780fc808b 0x285a160c6d11541 0x1a9c51f42d7808e 0x2449342e58d22) (w 0xbde5b5802285db 0x164474b8efb0f1d 0x28bc00c8a1085f7 0xc0e00489ca85ff))) (q (q (w 0x17dc755868b1cc1 0x1082182c24d02aa 0x186415a431b871a 0xcb612d8a0a856b) (w 0x16d21a0c1411d85 0x9c448f43498c4e 0xdde3958cba86a3 0x1b521c3c35b0d75)) (q (w 0x109401542898512 0xe3e0088f788057 0x24f21cec0470ead 0x96c6d04107820e) (w 0x82622d820884b7 0x38ba14ac4250529 0x121c06943a58bb2 0xe9e13288fe81a7)))) (q (q (q (w 0xc2a024c24d0091 0xfac011430b8e72 0xdbe1b780228753 0x8a1b8c3710045) (w 0x6e401142a38546 0xda61b480228373 0x8a1bac3750045 0xf3401143af87ce)) (q (w 0xd4e1a980228793 0x8a1b5c36b0045 0x29401140a18142 0x29e0538022814b) (w 0x8a04dc09b0045 0x22c0114097812e 0x24e04980228117 0x8a153c2a70045))) (q (q (w 0xd5c01143cd87a6 0xb26164802286af 0x8a165c2cb0045 0xb4c01142cd859a) (w 0xb46168802285a7 0x8a152c2a50045 0x27c01142ab8556 0xba61748022813f)) (q (w 0x8a167c2cf0045 0xbcc0114105820a 0xbc6178802285e7 0x8a17cc2f90045) (w 0xb7c159402385ea 0xb7e16f83728567 0x36a003c14d000d 0x1ac42a040db9b16))))) (q (q (q (q (w 0xbd62ec8d1a829b 0xaca1b9c2a90cd9 0xace33686690662 0x1a021d4c3a90e35) (w 0x29c28143d385a2 0xf6e0718c6a87b3 0xf8616883c90781 0xb2463e43e388ae)) (q (w 0x2da41e0848f07cb 0xeac1e4818708ae 0xc14126855e87cf 0x29dc45887c900e6) (w 0x1c4c4578afb114e 0xfa66578d06860b 0x3d0a1f5c3af0e2d 0xfbe02c84c90076))) (q (q (w 0x4840d28027072d 0xb442708c6887f3 0x34346ea89ff0d52 0x165454d83128833) (w 0x2eac0d68513173e 0x3b3425b82ab054a 0x1aa4634865d0cfe 0x27fc68689891baa)) (q (w 0xeec15190268627 0xc4a20ec3c90402 0x2432189c2d10832 0x24c220cc0470f46) (w 0x1f42210c2550866 0x10962c885a11b4a 0x10ae16883c9197d 0x11c50b83a10ed1)))) (q (q (q (w 0x8d40f243a1943a 0x1654691874d0952 0x312c25e859f0e12 0xe8625e85450742) (w 0x223a21cc3c90775 0x409c1e484eb00d6 0x4424534445187a6 0x3d2229c5eb0c3e)) (q (w 0xb1202dc0f900b6 0x2d9464d42c59d96 0x7943bd88b512ea 0x287438789d688cf) (w 0x119e3c1877b08ce 0x1b0432e8f910159 0x1c846b78741146e 0x22743308206815b))) (q (q (w 0x14bc02085890986 0x103c10a85a10ff6 0x26c7c244738816 0x6fc0bb81ac88eb) (w 0x2ee40d644779f02 0x7640d6447b88ee 0x2dc16a82d9062e 0x239410a820f0982)) (q (w 0x92c08a85a50d0a 0x9d411381a50cba 0x24940298051140a 0x102c4e48a071406) (w 0x268c0ae878d0d36 0x3dd426283f900ea 0x2a640e785891646 0x3dc4755898f130e)))))) (q (q (q (q (q (w 0x1f240088155203a 0x20644c087a10fbe 0x3ecc53b849f1162 0x1fec6f586df0db6) (w 0x2f941a583070f9e 0x354c4548a7f0e42 0x2a9c3048d630eaa 0x326c4b08713114e)) (q (w 0x1d6004891280a7 0x14c0aec0091a19 0x10f4385882080a7 0x1ef40a483c1077e) (w 0x7665538a7705a2 0xb5623b803f0359 0x229c1e786a903b1 0x2d944e486090e26))) (q (q (w 0x10dc02986a7128a 0xa8e15182f080a7 0xb6616781890781 0x1bec10f82210eb9) (w 0x6b20ffc39503fe 0x1bac2a58c491bbe 0x88626e8f470cba 0x11f608c837f072d)) (q (w 0x15e02880570349 0x11fe7538a1b1019 0xac2240c1711369 0x289426e8349101a) (w 0xac6354868f014e 0xd2604f80930359 0x121e50186911449 0x1a1c5124489808e)))) (q (q (q (w 0xb4c341448b808e 0xb3c6e4449189c2 0x43cc515417782ee 0x30ea24fc2670f46) (w 0x28a2252c65d0556 0x1f742c8880d160e 0x12a426f84288953 0x168a214c59112e6)) (q (w 0xebc38d44a99d12 0xfc0718ad2896b 0x38c0538ad2897f 0x6ae2c881aa8987) (w 0xae418b83890839 0xbe4100836f06d2 0x382c23b441d85a2 0xace38482b288ef))) (q (q (w 0xc5a264c5911c79 0x118c1c483c10592 0x1a340f54463935e 0x3ea41d48047144a) (w 0x7ae0238a250752 0xbe2202c2a90809 0xa4410044cd86de 0x28ac24f8e6489b3)) (q (w 0xe2c7e941eb83d6 0xdbc04d82a2893f 0x1c341c584f9035a 0x10ac0bb82d10e16) (w 0x1ec47e242a381c6 0x1b0c2048faf09c7 0x13ce20785c889df 0x144e2d7853b0b59))))) (q (q (q (q (w 0x10ac16886e51515 0x5b424f42a38546 0x127e0458dee82db 0xace25b82b30b3d) (w 0xe1a28bc68f1449 0xa8615087a70592 0xe1e22c83c905b1 0x2a9212fc28704bd)) (q (w 0x31741bb86210132 0x1fc00789c88133 0x185c7da8ede850f 0x1b941b7831686ef) (w 0x1dac3b684950e66 0x9ee13d87008a33 0x1ddc3b6855106ed 0x6d21bbc6170b22))) (q (q (w 0x5b430d847b02ce 0x126c22c83cf04f2 0xb6c43581b482cf 0x63433d88a088f7) (w 0x1c1c1c58c7f18f2 0xb4421583290782 0x11640b380110792 0xf3c23a82d482cf)) (q (w 0x6d20c6c27917be 0xce216ad1410c3a 0xdc615280b706e2 0xf3e36682a50cd5) (w 0x26e01f809b0359 0xd5c16781890d79 0x2e406681b48313 0x6d202dc05b01ee)))) (q (q (q (w 0x16c066c57f0af2 0x3de0b88a8880b7 0x123c1b783690845 0xca20b8c45f04ba) (w 0x158c6fe43298792 0x8942f881ce8847 0x1b341b841cf8456 0xdc61ba8022844b)) (q (w 0xbe224dc37520c9 0xdd4052849b07ca 0x102c76743e58792 0xdd405282c28a3b) (w 0xb841a981708a47 0x35cc85d88d682e3 0x125c1b489028a63 0x94c721453384ea))) (q (q (w 0xce429485828a73 0x14ee05b80f91b5a 0x19fc34084e901c1 0x7ac48440e198aa) (w 0xf6425d82ac8a83 0x360416984dd014e 0x10ac38583d28977 0x1c2c09484f887a7)) (q (w 0xb4421584691972 0x11a63ba84590792 0x8a22a5c52311bd 0x11641e083d300d6) (w 0x10ac38583c905a2 0x10ac3838c7880d7 0x153e16682f88a9b 0xb4c04581851fb5)))))))) (q (q (q (q (q (q (q (w 0x1e1c7a1455189d2 0x3a6a2abc4431e5e 0x4e4407455f8bee 0x15de08c89768ac3) (w 0x11b4067836b06bd 0x2eea1b5c6e5059a 0x177c6b0446d8cba 0x15ee22c89d88af3)) (q (w 0x35da2c0c01d1215 0x16743fd4583881e 0x13960c284e48b0f 0x22e04580970359) (w 0x127a2cbcf292225 0x2a40da81ad0172 0x127e138890e8153 0x166e4e688691241))) (q (q (w 0x176031805d121d 0xb0a178c2b905e1 0x96a2cec09f0556 0x448b945af8aa2) (w 0x314c4f1866c8b6b 0xe1474345c597ea 0x16442e287310bae 0x197420389750cba)) (q (w 0x2cc47de8d7f13f6 0xf0c2748b8a8b8b 0xf0e1688aab0b7a 0x6b43b2838b0cf1) (w 0x2aac1e187970cfe 0xb444fd84a50cba 0x3ef46bf85910b8a 0x6b41698f688787)))) (q (q (q (w 0x2fd43988e870246 0xaa432e84070cda 0x35fc1e189fb094a 0xcda1e1c5911f7a) (w 0x3a9c23f8543169a 0x166c48045c58022 0x172668b8c2c8b37 0xf0a0a0c1410d41)) (q (w 0x26405143c38d52 0x442c8872b0eea 0x28e5fa8c528133 0x7840d1811513f6) (w 0xf0c313862102a6 0x172e6de89aa83c3 0x2fd433682a509f1 0x444fd91270cba))) (q (q (w 0x2aac59d81ac8ba7 0x17c679189048bd3 0x23ec5a784dd16a5 0x283c053825e8c37) (w 0x16442f880e30132 0xf0c3138621036a 0x3c342d0425f8d4e 0x1a3c50389fb094a)) (q (w 0x17c60d586a70b22 0x29c7cb8ec50359 0x17c60d580e30be2 0x17c448284b30c35) (w 0xf0c3138621036a 0x1aa412f87390d4e 0x174c0f089c884bf 0x18843138591086e))))) (q (q (q (q (w 0x1a9c1e187551b8e 0x13f42d141e184be 0x140c796809f0b42 0x12cc2c884dd1b26) (w 0x7842cb85d38022 0xf0c3138621036a 0x786354825f032e 0x2c6427e857d0fdd)) (q (w 0x245c46a84b30b8a 0x94c12b824d1b8e 0x18840da862b0eaa 0x246a27ec0110c4e) (w 0x188421b89fb0552 0x97c27e81e10c4e 0x2c1c35483c30d4e 0x189c31081b50b22))) (q (q (w 0xac42e941e18786 0x189c31081b50a2e 0x185c35381e11406 0x280c21486a90786) (w 0xf0c30b86a703c2 0x97e14f847c83c3 0xeb2158c2a50585 0x350c22386db1ee6)) (q (w 0xeb64538aa70bfa 0xf0e1ca90bf072d 0x3a8c87085f91cb5 0x13f63cd8a428853) (w 0x36aa2e2c6911209 0x3c8c7448d4b008a 0xcde19b8daa808b 0xb9434382931419)))) (q (q (q (w 0x197c08345f1947e 0x3c8c7948107836a 0x19ec0a384c91dfe 0x438a30dc5910b46) (w 0x3f7c507461d8146 0xc5c1c483bc8c43 0x6d21dec01108c2 0x18a414044618c46)) (q (w 0x89621d82248503 0x3bfc79484b3020d 0x19ec2d181470992 0x16442a28b351d12) (w 0x332c0114107808e 0x412c0d691050556 0x51e168865d0f2e 0x36b402d80b50359))) (q (q (w 0x6d202dc08b04e6 0x415c02d80f90172 0x168202dc08b04e6 0x9ce67380f98952) (w 0x26c42f8443b8b22 0x45da254c591135a 0x2722264c5fd049a 0x25322d1ca0f138a)) (q (w 0xa042d184c90d32 0x1a4c6e944c99e52 0x11c40384c90b47 0x2cd408a85451c76) (w 0x2dfc02380e90022 0x189e3498a248993 0x132625a80470992 0x115c0c3825d0699)))))) (q (q (q (q (q (w 0x1e841e1462f8022 0x192c7518885088a 0x3c3c27e43c386f6 0x186a264c4c9008e) (w 0x2cd42cf8e890b32 0x1666264808889fb 0x13f6008859109f9 0x36f230dca9512a1)) (q (w 0x17c40a3c14705a2 0x191e3aa86338792 0x6b21e1c6dd0785 0x582327c9b90d42) (w 0x17bc2fc84e51b66 0x16444fa8a450bd6 0x343c2a88a3e82c3 0x15b45228dd10786))) (q (q (w 0x462405443c3941a 0x8941ba808b157a 0x2a60088d1f04ba 0x17c462982811e15) (w 0x16440b08dd1022a 0x546878a0d0ada 0x61405488ef04ae 0x97468f81930c9e)) (q (w 0x5421981e90e72 0x15b432389d70c36 0x2a65158015141a 0x26e40d68fb918a5) (w 0x3284791833682c3 0x347c0c98161001a 0x36008843304ba 0x1b845a287290835)))) (q (q (q (w 0x111c18688110582 0x275c1bd89d502a6 0x328459a8425022a 0x291400689510bfa) (w 0x2a451581e90e72 0xc6018849c801b 0x3c1c421839b09ee 0xc5c0d4833b0f8a)) (q (w 0x131407d831b164a 0x3c2c2de8831035a 0x16442f58dc31b8a 0x2a6008811f04a6) (w 0x6b4067831b062d 0xdd42a89189121e 0x37440388d0f04ca 0x35ec1e78abd0152))) (q (q (w 0x202c2f884a50cba 0x94c4fa8a4504fe 0x28342b68661023e 0x2a60088a2b002a) (w 0xb2418b8cf11c95 0x30241e087070712 0x441e48457030e 0x3ec05489d681f7)) (q (w 0x28ac00689310bc2 0x3c1c1ff87fa8153 0x3cf42248441043e 0x1dc0a581511232) (w 0x94c6e88ed900fa 0x1e843e485fd023e 0x15b466688850fb6 0x40c31989d680fb))))) (q (q (q (q (w 0x28ac3aa80a912a2 0x2a60068931023e 0x11600885910089 0x7c41ca40fb9942) (w 0x111c40881e7168a 0x47c1bd89d502a6 0x13f403e8a0c8297 0x25442fe814b13ae)) (q (w 0x17844fa8a4501f6 0x3449882530bb6 0x28ac48885990152 0x264528400d8992) (w 0x2142006c4c9001a 0xb4420e8dbd013e 0x116c11e407d8022 0x193c6bd81d30326))) (q (q (w 0x1644785825d094a 0x28fc87180998022 0x25444dd8a0d0d22 0x17ac2f189310bfa) (w 0x37ac0ce8a5c8153 0x21e453f8aa717ca 0x28a07dc72110f6 0x154431486231372)) (q (w 0x178c49885f10132 0x3c9447789c112a2 0x27d42ef85d901f6 0x2a9c4384099948a) (w 0x33c16688b706be 0x102c63e845b1ade 0x441ba855104b6 0x23bc04c8a370d6e)))) (q (q (q (w 0x27044a880fb1e4a 0x17642ef89f5148a 0x193a04cc5e31262 0x32820a5c65d0f2e) (w 0x36f40a5815180fa 0x15cc56f8a3f05a2 0xd444a888ef049a 0x2644eb83c90c5e)) (q (w 0x1c842f189310152 0x1e140448a4f0022 0x28ac488800d0eaa 0x12940d640898992) (w 0x2a62c88f0b0133 0x2c940a5cd17034d 0x2d404b83a6830b 0x25e008825d2306))) (q (q (w 0x74c0c982090419 0x2d6008825d0262 0x8420cec25d07cd 0x32820d4c42f04e2) (w 0x178c49881411d4e 0x1324515800d149e 0x6b40338da68283 0x117c0bf825d1af6)) (q (w 0x4841cb40678c56 0x2ca018c49d0062 0x1a4425880010186 0x1eb4421803109ee) (w 0x37843e087c5168a 0x13c412688ef1a1e 0x2262059c15306f6 0x135405c8c850e62))))))) (q (q (q (q (q (q (w 0x33e424f80f50116 0x17c432e840701c2 0x16a4059827106ea 0x1ea451589511262) (w 0x17a2059c66109e2 0x2e61e4838708b2 0x212441988350165 0x17ac2fd850d0f66)) (q (w 0x15b44a889f5148a 0x70c11340b39456 0x127c39885d70182 0x12f429a875b1146) (w 0xdd47c78c530a1a 0x23bc0388077022a 0x1f7c6f081a70346 0x2cc32588850f92))) (q (q (w 0x164449889f5148a 0x13c44a88153049a 0x1de8718a2b0ada 0x11fc45185d30be1) (w 0x177c03b8a0d0fba 0x244405c89d70bb2 0x224528814100ce 0x3452785e31262)) (q (w 0x1de00884c91456 0x29ec20784431645 0x54c2868f8f15a2 0x3e3c2098ad08113) (w 0x2260a9850d0112 0x1aac50680251a55 0x36264800d00ee 0x1de03f800f13ad)))) (q (q (q (w 0x28fc626828f158d 0x2d242dd89d709da 0x168407c8c770cf6 0x1644488863b1d12) (w 0x3403b8a4f0032 0x185411840b38022 0x18dc5c440c38c1e 0x17c487184a50186)) (q (w 0x342c88019141a 0x168474b89b881c3 0xb442e540f58b22 0x275c1e48687147e) (w 0xd044a88a37155e 0x185430786190186 0x293c2c880f50bd6 0xdbc447414180ee))) (q (q (w 0xf240ce8457030e 0x24440a080e083e3 0x2ca070c00d14a2 0x32059c00d0186) (w 0x4419441418876 0x1dec54f81408413 0x3407081418c2e 0x3840598d2881c3)) (q (w 0x340618a5101ea 0x340a080e11a56 0x32341b790268167 0x41c05940e18022) (w 0x6d42938544820f 0x9d40ee8659192e 0x340598783020e 0x3a240d58f0c801b))))) (q (q (q (q (w 0x32059c5910b42 0x3600687a30952 0x40c871828112a1 0x3e42db8afd141a) (w 0x24c408f85910b3e 0x16d452840f99222 0x28da07cca2b01f2 0x4fc50686c31e52)) (q (w 0x1e8443d88c317a6 0x3e45278ab305ba 0x28ac129800d06f6 0x3e64888931023e) (w 0x11a41e4814702a1 0x41e00880f913ae 0x230403e8afb20c5 0x343aa8b77028e))) (q (q (w 0x28320a0c3c904a6 0x129451b807d12f2 0x294405c83c9001a 0x41c52784150282) (w 0x28ac12980f913ae 0x1f62f889111262 0x4fc50686c30525 0x1e8443d88c317a6)) (q (w 0x47c1298f1d1172 0x45430e40f9882a 0x3c2c2f586290786 0x97468f819302c2) (w 0x221440c89d512a2 0x1ce40f4800d17a6 0x396452885910866 0x16bc4774107941a)))) (q (q (q (w 0x506126825712a2 0x1a434186db0619 0x364c26e8e2112a2 0x17c40a08107008a) (w 0x28ac72c8a510866 0x17c40a390e2808b 0x275c1e48425141a 0xef2022ce59008a)) (q (w 0x6740c3836f06d2 0x11448841078792 0x30fc0a5404580fa 0x66400387fb164a) (w 0x21e420784130f92 0x15b45e98bb1110a 0x188c2e941418e42 0x6b20a5cd7f1a96))) (q (q (w 0x154404b8d7b016a 0x95c0a040b591de 0x340a58a0d016a 0x27044a889f5148a) (w 0x1f42f886731222 0x2d65158045149e 0x2544477809700cd 0x3282033c24d04ae)) (q (w 0x18ac0bf814b0152 0xecc1a281ce8283 0x2c943e687fb0886 0x29fc77781a70b06) (w 0x46440c87c90fbe 0x2f4c53e888510f6 0x52e0a9837b0ada 0x35fc23f85d30eb5)))))) (q (q (q (q (q (w 0x5044a8814b141a 0x7a44fa8a45001a 0x19c52880111222 0x244405a8a510be2) (w 0x28ac0228a4f00fa 0x28dc3618a8280cf 0x29440a387210bfa 0x50634e8a0c816b)) (q (w 0x8020a5c3c902a1 0x1c2c0a582ab1996 0x3405a80b90856 0x17c4168824d0792) (w 0x19c4eb810712a2 0x244403e8045149e 0x2dec78e40459456 0x103c20987fa80cf))) (q (q (w 0x2d600a8d2880fb 0x11405a915b0089 0x2a346498c64808b 0x51c4a88a3f048e) (w 0x1f6c55383c910ae 0x19c46188b713ae 0x3452887210e86 0x293c20a8911023e)) (q (w 0x24c4139804500ee 0x3b6205cc0450b22 0x1e843e4811f03fe 0x22dc55388c30fb6) (w 0x254412384150e8a 0x1e8478e89d710ae 0x1d144618911023e 0x1dc52784150d86)))) (q (q (q (w 0xdda0a5c00d008a 0x29443bd854d08b2 0x1e8478e89d70296 0x28dc36187451186) (w 0x244408f800d0172 0x1dc5278931082a 0x372c78e400d808a 0x3d205cc415023e)) (q (w 0x11450690e30186 0xc5a006d15b001a 0x4455e40f58022 0x5460088be68297) (w 0x1e9a0bfc01117b1 0x4463e419d8022 0x73e0088c828357 0x316a0f4c01119e1))) (q (q (w 0x4459e41ff8022 0x87e00888908423 0x4372112c011204d 0x4461142318022) (w 0x9c60088cc2848f 0xd4211cc0110471 0x441a742738022 0xa4e0088e78851f)) (q (w 0x34a155c01109f1 0x441e240d38022 0xb7600884a68593 0x9ba030c01100c1) (w 0x441a6426f8022 0xca60088542862f 0xbea047c011011d 0x4415142fb8022))))) (q (q (q (q (w 0xcde00884508547 0x14ca0b8c01102e1 0x441f243458022 0xd3e0088518869b) (w 0x25721a8c01107b5 0x4420e43778022 0x9ee008827a870f 0x118a150c0110541)) (q (w 0x4440a43a78022 0x11400c800c8023 0x116096809a801b 0x321d9c267146d) (w 0x52c249400d8952 0xef60a8825d06de 0x3d6a1e0c4b50019 0x341e083c3808e))) (q (q (w 0x9d40708344878b 0xf964ca894a87b7 0xf9e5598809027d 0x3a21ffc0470505) (w 0x3ca42d140e9808e 0x341e283c1008e 0x22c2ca80ac801b 0x34424f88b7100a)) (q (w 0x33c1af86db0dce 0x125420581ab059a 0x3c9412e88ef06ea 0xb8c07d8951087a) (w 0x27d41bd89c102b6 0x28fc2fa863b148a 0x28340068a1d0d22 0x23bc43c8f248117)))) (q (q (q (w 0x275c1e4827303b2 0x177c2f189310116 0x20c52787850bb2 0x18ec34885f5147e) (w 0x345068a1d14a2 0x14fc6f2408b9222 0x82c57388050d8e 0x47c2ee85e51566)) (q (w 0x13aa067c37b0e42 0x3a64377835d066a 0x6ce0d98e310516 0x1752067c415019d) (w 0x4840f64273870a 0x102c6b78137116e 0x1c84171843d092a 0x1a0a171c6c302b6))) (q (q (w 0x388c2c289390a8e 0xcd632e87730e9a 0x6c41287bf1ef5 0xcd432885eb20b6) (w 0x2d944a8815b1a1e 0xcd6468915f035a 0x16c30981b31b69 0x6b4169833506ea)) (q (w 0x2344065915f0cba 0x33c4988b6512a2 0x28345158077149e 0x29140068a1d14a2) (w 0x2d945638ca113ea 0x22c488800d143a 0x1b9c19b408b94a2 0xb44825867f0612))))))))) (q (q (q (q (q (q (q (q (w 0x283405f80cf8cba 0x20246b741b3801a 0x682184c4151566 0x6cc87141a184a2) (w 0x1aac506808b13ae 0x20c2f8408b941a 0x6ce0068a1d149e 0xe1c43c8f25109d)) (q (w 0x542fa83c903b2 0xcd60068a1d14a2 0x974477837505c5 0x270407d89511e4a) (w 0x17c4339833513ae 0x1e144988015146e 0x17d42ec85df0bc6 0x287452289f50c76))) (q (q (w 0xb8e5288739001a 0x1fd419bc7390049 0x213c0a481a08783 0x1f241c383bf00e2) (w 0x275c46183c905a2 0xc241058d6f06f2 0x1b0c390811f082a 0x138414541a1946e)) (q (w 0x2f44f587d10e06 0x25440d785750b26 0x17ac3048651166e 0xa2e753827514a2) (w 0x75c17390310fa1 0x416c4518b37017a 0xb044a8843d19aa 0x3450e815b155e)))) (q (q (q (w 0x75e75382750e42 0xf241c380931c41 0xa2c0eb89d705cf 0x29144fa8f650a36) (w 0x28ac528800d143a 0x204c67e43099262 0x298417943799ede 0x89423c89570212)) (q (w 0x24c1dd83bf08ae 0xe1c04f88510716 0x341e482d107b6 0x10240fe410984ea) (w 0x111421f87a114fe 0x37ac16088cf1192 0xc2428486df0c0a 0x24c408489d702b6))) (q (q (w 0x291419b8a370342 0x2944390800d143a 0xb8c1e08a3f1456 0x7f6488808b0366) (w 0x12cc58c82350fa1 0x5408489d703ae 0x17742ff81af1262 0xf0451f81fd0b7e)) (q (w 0x3450e82e31456 0x294404581b31222 0x32dc2ce8b8a83fb 0x3b4c825845506d2) (w 0x34aa171c2d10cba 0x22c0d981fd066e 0x13cc0aa844a8117 0x3984090803b1e3a))))) (q (q (q (q (w 0x1fe4415834b14ba 0x9642b884f683fb 0xc41f78b251dc2 0xec41aa8d831566) (w 0xdec0ad8f6f088a 0x182435580cf13ae 0x1f2440c8a3f03fa 0x2a9c53b88c30f42)) (q (w 0x20c43f688bd1082 0x27d43fc87e11092 0x283445b853f148a 0x28dc0068a1d14a2) (w 0x2bec61889110282 0x6cc39087431182 0x2874506808b14a2 0xc840024031801a))) (q (q (w 0x2ecc21f81210232 0xdec0338f6f088a 0x33c25689d71036 0x29144fa86ab1756) (w 0x22fc39c800d143a 0x1d0c46187a11032 0x1b1428d8a510e42 0x28dc32e8a0d0ace)) (q (w 0x275c0ad801a800b 0x5065288a1d019e 0x28fc018869d0009 0x283404581b31222) (w 0x37943708378800b 0x104c20786051e12 0x277c5d08dea8063 0x111401d86df00fa)))) (q (q (q (w 0x50416087bf1bca 0x33c4eb815b0062 0x287452289f50d56 0x283451f8a510e42) (w 0x244451b8413001a 0x283434e80050366 0x3edc02589b88283 0x56c0cc83b108e6)) (q (w 0x33c5d589d706f6 0x1ce40068a1d148a 0x104c2078a510e42 0x197420a893104ea) (w 0x22dc28d86ab147e 0x30c451588c31032 0x1b1439f88c115f6 0x28745068a510e42))) (q (q (w 0x6cc0458911001a 0x14506814121c6 0x2c6478481d6800b 0x454515843f0536) (w 0x6644be8f6f1766 0x287452289f500ce 0x9451b8721001a 0xcd451541418e72)) (q (w 0x5044eb81098212 0x22dc48881a11262 0x2f1c46187a11032 0x1c8439c8025146e) (w 0x9451b869f14a2 0x342c06d41418e72 0xc620989d50062 0x34ac084c1091221)))))) (q (q (q (q (q (w 0x1054498803113ae 0x22dc40c8aa70282 0x9451b8bc71186 0x28744888a4513ea) (w 0x29443908739001a 0xc651f81b30116 0x25f4515828b03ad 0x684498810913ae)) (q (w 0x2944488800d143a 0x146c0d98739004a 0x1c84362873f116e 0x1a7c0d9808b14a2) (w 0x6cc39c8025146e 0x160028031147e 0x1e2c0e482991e31 0x112c68388270f96))) (q (q (w 0xd2c1fa815b02b2 0x24dc755898714ba 0x1e8453b8aa71096 0x29144fa88c3116e) (w 0x28742c585ff0e42 0x1ae403e4031801a 0xb0449b844510be 0x17fc390837b02b6)) (q (w 0xd2c68341098b16 0x29dc5538eab14ba 0x1aac06741418bfe 0x1d0c51b810913ae) (w 0x291450680311f4a 0x6cc390808b1222 0x28740028a51147e 0xc45e34109801a)))) (q (q (q (w 0x1c8439c8025146e 0x22c48880050212 0x17c2002ca510366 0x1600280318ce6) (w 0xd3c3b686e50355 0x8a2045c77b04ea 0x438c7c7865d0096 0x18fc57c8e0f0a1a)) (q (w 0x56c5068a4513ea 0x24c2084c00d143a 0x1b0c34f820b0116 0x33fc38284db146e) (w 0x1dec16d886b0ed6 0xaec21e81091456 0xdec51f83b11ede 0x3450e89d702b6))) (q (q (w 0x181c69841098bd6 0x27d45158f650116 0x68649885eb148a 0x72631f82191ed5) (w 0x4640e486ab0341 0x2d143e38f1d1566 0x27d40848811102e 0xdec51f8a0d148a)) (q (w 0x3450e89d702b6 0x23bc6878f828213 0x45410a87c7016e 0x2b9c4a8842f102e) (w 0x10f422f8f351ede 0x24c404582750343 0x177c2f286ab1456 0x28fc50685eb0212))))) (q (q (q (q (w 0x3450e89d702b6 0x23bc14883708213 0x37845d982d3198a 0x457c3df8805035a) (w 0x438c32e84a50cc6 0x56c50685e31262 0x3450e891113ae 0x9d425e909483af)) (q (w 0xa44498866d0cd6 0x3c745d98ab3022a 0x438c32e8663100a 0x283450e81d71456) (w 0x275c1bd8739001a 0x6cc50686ab1222 0x28fc0d980050212 0xdec84f41099222))) (q (q (w 0x1ec00341d782b6 0x75c40b87c70392 0x18fc2f985f70a1a 0x104c207815b0bbe) (w 0x24c40488a2a80f7 0x29144fa807b0bd6 0x28340028755143a 0x105400689d71222)) (q (w 0x262a03dc1b30212 0x2d143e3886307f2 0x3eda048c811102e 0x110c12680eb1116) (w 0x2441d88f6f03ae 0x56c1bd856d0bbe 0x1e620e4c413081e 0x21b47b781d70886)))) (q (q (q (w 0x56c1bd85e70122 0x146c8428a9e8123 0x724515877b0122 0x103c209893100f6) (w 0x27d44eb8109082a 0x143aa8a1d148a 0x6cc488800d141a 0xa5c5fa8d5c80f7)) (q (w 0xd45e881ad09ce 0x28dc4a8865d11a2 0x24c4035869f1116 0x3450e856d0bc6) (w 0x1422c8a0d1222 0x28ac35581668123 0x140d98a0d0122 0x14355806a8123))) (q (q (w 0x1ea035c00d141a 0x28da03dca3f0122 0x3c7464c8115104a 0x1f434e82068213) (w 0x10f41a1847b0212 0x1e8453f88531ede 0x16b4432885f1032 0x275c1bd815b178a)) (q (w 0x28fc0068a1d148a 0x170c51580910ef6 0x1ec2ec87230b82 0x28fc0d98911141a) (w 0x21ac066407b800a 0x343c122843d0caa 0x47c0cd8ad115ce 0x3450e815b06f6))))))) (q (q (q (q (q (q (w 0x28740ad81a08123 0x1aac0454109801a 0x24449882750212 0x13d40d24091941a) (w 0x19c3e0885f179a 0x228a084c15b1172 0x6ac37182150a5e 0x169c54e8dbb0ede)) (q (w 0x45412e803508be 0x275c07c89310337 0x28742fb89510bd6 0x3450e8109001a) (w 0xd0c27140f993ae 0x3bbc75a8a350b06 0x21ec43c824d14fe 0x15b407c86451c8e))) (q (q (w 0x143aa8a451456 0x1ec51f81b3141a 0x24444eb815b06f6 0x38a207cc00d143a) (w 0x56c45c806710be 0x45441290e280cf 0x2442f5908500ce 0x283400280f90ef6)) (q (w 0x275c03d8a3f0366 0x19e0068a1d1222 0x1194371805d04b5 0x14ec0bf80f50ede) (w 0xa441ba836b00e2 0xdec1cb8427034a 0x66c12e845f02b6 0x2d143e38de111de)))) (q (q (q (w 0x25440eb8811102e 0x1d545228a2b0bee 0x275c0ad8005141a 0x102c0068a1d1222) (w 0x6cc20a89310826 0x3a1c369405d8bd6 0x1cc42c983850672 0x15fc05b81a90522)) (q (w 0x2d144778397019a 0x25441b788110496 0x117c79a8f6f14f6 0x56c1bd808b087a) (w 0x35140068a1d13ae 0x1efc5a280648123 0x291404884270f82 0x275c39c800d143a))) (q (q (w 0x343c3e38f828123 0x254405b881711de 0x10f422f8f351ede 0x45410a852b08f6) (w 0x1dec13a8d450122 0x283400285eb00ba 0x287448889d702b6 0x24c4207840b001a)) (q (w 0x155a02ec1b3082a 0x28d40eb803b00ca 0x1f243d08a771d6a 0x56c44288791032) (w 0x22201dc413081e 0x3ac229858b098e 0x23bc687824b1526 0x56c5068a4513ea))))) (q (q (q (q (w 0x25440068a1d13ae 0x196842851b0c3e 0x4c416f837500b5 0x421403281ff1bda) (w 0x143bd89110c22 0x2fb40f3405b84ea 0x117c79a8951016e 0x70c295847b087a)) (q (w 0x351408a820f042a 0x1dec13a805b0122 0x17401d87b51456 0x143aa8a4513ea) (w 0xdec03d8a3f141a 0x287448889d702b6 0x24c4207840b001a 0xee0d98067082a))) (q (q (w 0x1a4401d806b147d 0x134c7b7403b941a 0x1a7c46188190762 0x1b0c0ad837b0e8a) (w 0x23bc427837080b7 0x2bec1d88c010576 0x230c46082911032 0xdec3a2869f1766)) (q (w 0x3450e89d702b6 0x164754405d8d86 0x3eba032cf7f00a2 0x13c22681a717c6) (w 0xdec1d88f6f0686 0x218c7d5406782b6 0x19c408881714fe 0x56c1bd8b571f1e)))) (q (q (q (w 0x96c7b640678d86 0xc743e3804b034e 0x104c0eb8007102e 0x194033840b081e) (w 0x18fc3fc850d1056 0x56c52289f50bbe 0xdec36183e71262 0x25442f985ed13ae)) (q (w 0x19e0068a1d0bee 0x156c451832d04b5 0x205c57d8c0111de 0x2914205841303ae) (w 0x275c4a880350eaa 0x172035c00d143a 0x19c035805b1c0e 0x1d542f985f70d3e))) (q (q (w 0x24c40ad8a3f09e2 0x28741bd86c307ce 0x13ba02dc9d7001a 0x28d475a80678686) (w 0x225444987a114fe 0x6ac12d407b9136 0x12c12b88ef06d6 0x28fc5228f7f00ca)) (q (w 0x4dc392844c8123 0x1fac3f68d7d1052 0xdec7b78d83067a 0x38a464c40cd82b6) (w 0x204440b8a7f10c6 0x336361815b019a 0x2bec2be8f2511dd 0x75c1a488170a02)))))) (q (q (q (q (q (w 0x33420584130326 0x133c45186f70966 0x24429a853d0ac6 0x13c44fa84c50d3e) (w 0x9742ef85d902b6 0xf9c4988951006a 0x275c03d837b0d86 0x29140068a1d0eaa)) (q (w 0x29fc0338f6e80f7 0x219442f88190f42 0x291403d8bdb0b62 0x28744eb815b0eaa) (w 0x20645f44067801a 0x22145b68d7d0d3e 0x1942118563099e 0x196126815b06f6))) (q (q (w 0xedc02785630111 0x9340328bdb14d6 0x27d42ec85df00ce 0x275c0ad84f1148a) (w 0x172033c00d143a 0x17636187451012 0x124737806517ad 0x19c02e806b049a)) (q (w 0x1b0c1f3893100b6 0x29144fa8025146e 0xdec5278a3f09e2 0x3450e89d702b6) (w 0x11ec20a80848093 0x2a7c79881151262 0x293c01d89110222 0x1dec0068a1d0106)))) (q (q (q (w 0x2e1405c405b800a 0x12cc12282751262 0x3450e815b1b0e 0x184484281af0ef6) (w 0x275c0248a2b00b6 0x293c01d80051222 0x3450e8a3f0106 0x16e1a483868093)) (q (w 0x10ac1c5805d8792 0x140128d2b00cb 0x12451f80830076 0xbe2002c00d143a) (w 0xc4002402586ea 0x1974168867e800b 0xee15282aa8063 0x1266f087c31c11))) (q (q (w 0x19e12e81ab091d 0x2c82035c70b01a9 0x37dc3c9881710c6 0x22dc402805f0ffe) (w 0xdec09081190b72 0x10fc22285f50e42 0x95c80d407b8d4a 0x16345af8970810b)) (q (w 0x275c37083950726 0x7640688a990b5a 0x221443c87a114ee 0x28fc1db864b0996) (w 0x27d452886910bea 0x28342b6800d143a 0xda40f484928113 0x1dd4596826108be))))) (q (q (q (q (w 0x37d42da8a3e8123 0x2b3c044809112a2 0x3450e8a4f000a 0x6b2044d15b141a) (w 0xb3416980f50636 0x129432e8683181e 0x415417481b68173 0x98425280b90d06)) (q (w 0x294404889508173 0x3c02066c5f50bee 0x1a4451f837b0036 0x28340068a1d14a2) (w 0x24c421090b681a3 0x7d42ca88ef0b4a 0x6dc618809b0142 0x6c82a83cf10f2))) (q (q (w 0x293c00284a50cba 0x28743488a3f048a 0x3448718115001a 0x29440028a4f019a) (w 0x346506800d143a 0x3444eb82d10cdd 0x28343488a3f000a 0x9ac45981b681a3)) (q (w 0x23bc09c84330142 0x92412789d71262 0x2944068895116ca 0x3450e8a4f000a) (w 0x413449840d1848a 0x6b206ace590122 0x2e4341812d05a6 0x35406840b9894a)))) (q (q (q (w 0x432a068c005149e 0x34206acb930aa6 0x456c0028089159e 0x70409e90548113) (w 0x652068c261157e 0x9dc5c38dd91f02 0x405432588ef0aba 0x3342f888c510f2)) (q (w 0x254422383ab143a 0x3ae52780a701a2 0x1d7c15d90890b65 0x29dc55383b514c6) (w 0x120c10840f994f2 0x2a72084c48d06d2 0xb4c0d681b1025a 0xe7417c82b90662))) (q (q (w 0x540cb8ec50212 0x145278acf014e 0xb4c26c83988213 0x7040cf89f7022a) (w 0x3e440281091f02 0xdec1d58a1d019a 0x2b3c0688951088e 0x345278089014e)) (q (w 0x1d3a07cc5f1000a 0x2b8c2f8872b048e 0x3e652780f914a2 0x4264eb83870be1) (w 0x140538acf01f2 0x22207cc089002a 0x4aa044c0f9016a 0x438a07cc26104da)))))))) (q (q (q (q (q (q (w 0x2a043da412d894a 0x92098c5e316ee 0xed447780258576 0x233c07d8819202a) (w 0x2f0c52f84470bbe 0x27d40db905512a2 0x28fc0968b63148a 0x4c449881390d22)) (q (w 0xdec2fa8a0d0ada 0x3450e83ab01f2 0xda40d540fb800a 0x4f60a883bd026f) (w 0x23bc52f8add0add 0x283400280fb0142 0x3ee0068a1d0bea 0x275c45980e1062d))) (q (q (w 0x4f44a880fb04da 0x28fc09681311262 0x1d542fa86910f0a 0x3450e8739000a) (w 0xc3a07dca0d0c76 0x3d2096c369059a 0x4b4033815186de 0x19e22f823303aa)) (q (w 0x25440028acf01a1 0x4b60068a1d0bee 0x178c12a871f1761 0x74c54489310ede) (w 0x5ac477823d0482 0x1404d803f0142 0x28342b6812d02d7 0x254422f82610bd6)))) (q (q (q (w 0x29440068a1d0bee 0x2240028acf01f6 0x29dc7148742825b 0x1ed443d887914fe) (w 0x2ec45588a28337 0x415401e820d0356 0x44a01ec26100ce 0x74c0d58ad500d6)) (q (w 0x6dc04d85950326 0x341308035007a 0x6b201ec0050272 0x1a0433e82d30216) (w 0x162464c8a370cba 0x29dc26285ad0df2 0x21ec43c83b714fe 0x19e2b6856f049e))) (q (q (w 0xdd424d854f0355 0x125c09b849280d7 0x6dc03588ef00ce 0x178c498826d0272) (w 0x140068a1d0336 0x2dc03388ee80d7 0x6ac1b7821506a2 0x3384035845d1e6a)) (q (w 0x24c41368139036e 0x2874151819b0bc6 0x19e4a88005001a 0x197411482e90cd5) (w 0x1be464c830b146e 0x21e453f8a770b5a 0x284477856f10f6 0x9b44a88067007e))))) (q (q (q (q (w 0x178c4988139007a 0x283400285f10336 0x3ec528800d143a 0x145678089025a) (w 0x4fc2b98e26807f 0x9dc49888ef0bc6 0x19e002824504da 0x2bc2ae80f111dd)) (q (w 0x2bec5b386491706 0x4fc46188c10fb6 0x24c403185e30492 0x3e0408a8139032a) (w 0x19c0e08477037e 0x28dc4a886c30bee 0x2874002801501a2 0x22401f80a7001a))) (q (q (w 0x29b201fc005159e 0x64c2d2820d085e 0x32aa033c1d30b2a 0x456c01f406b84da) (w 0x27da01fc03f016a 0xe404e90551c2a 0xe9a044c26101a2 0x25440b189d70252)) (q (w 0x24652781490122 0x124c24b836903d1 0x8ec2e88c84813b 0x1d241ae86e70482) (w 0x90205dc65d03d2 0x123c5a885590aaa 0x35405c809d0176 0x98432e83cf0296)))) (q (q (q (w 0x58c4a880bba1c6 0x28740488691147e 0x1431d8149149e 0x6da06aca0d001a) (w 0xcc429d40f18136 0x1d4404d88ef1262 0xe2c122824f0492 0xdbc32589510e0e)) (q (w 0x21e422b83bf0862 0x76416883e10472 0x1a4451f80d513ae 0x18ec50681490ada) (w 0x2445288a4f019a 0xfc0068a1d000a 0x24c2048c005159e 0x1e142fa8131027a))) (q (q (w 0x287439c863b14a2 0x21f452a40cd801a 0x19a06ac56d0c8a 0x4e40db809b0142) (w 0x1413085e31262 0x17ac0b58abe80cf 0x15b4130803f0292 0x283404880cd08be)) (q (w 0x8f207dc005159e 0x32140d6862503be 0x1a040af82d30042 0x1314263865d1092) (w 0x1b1406b85ab146e 0x1c7c37c86c10d86 0x29fc53b87430e8a 0x2d8c322887b10f2)))))) (q (w 0x33422f80cb01f6 0x283452289f50ada 0x2b3c048806704c2 0x287401f8149000a) (w 0xd7801a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,136349643374645),(3,17614339893547377029035551396993376275),(4,16979533911),(5,1805979735667294212),(6,14429388853),(7,16980385975),(8,9408681751889541693606),(9,14161658060),(10,136354811420792),(11,1720444883153936415),(12,15101255881),(13,124830113842981351662739478),(14,1253428),(15,55616491349508640773226512),(17,792724804889280552),(18,828742055156318247),(21,1031448024625782944),(24,1071983720276615208),(25,124521868339641412000743429),(26,140202430685341),(27,81922609938484),(28,905324690842787975),(29,631418639377591055574262652968),(30,42374172975214650293018385212468797480),(31,9150125545845562974230),(33,17047003262),(34,84122639867944),(35,2040039),(36,3579091728798478155793),(41,7379409268052054433845),(42,1396149973036736519),(43,1261046930004410375),(45,571997214337983601444141834280),(46,69823878703366586608558120),(47,114859316620756203868667949),(48,1031438677367619636),(50,77077544423125891940786216),(51,41209800226409735790589004890128162856),(53,101165607100552),(54,1117018615159128116),(57,309521583738535051881183698969),(58,684615321202122776),(59,139104865755256),(61,1416267478904515311245225428804333319221354517),(62,14610384314609596538926),(63,16980385847),(64,240188780772595860250367836180),(65,1139537709519003701),(66,10330613544186575724551),(67,8744788131264694026292),(68,9150490385250780389496),(69,77077544409626638401380392),(70,11437553313092724973575),(71,9408960995957629452448),(72,614078710351862363374295097384),(73,110510113611816),(74,37781219506949420338094105),(75,716158662146564136),(76,1040457417802956840),(77,84122438541352),(78,9445872480910969143336),(79,110510113595432),(80,84122371432488),(81,1031444175865364628),(82,110510650499112),(83,110511187370024),(84,69823915691447919261663272),(85,126456051605558),(86,517280378028273757202491876472712233132082),(89,1761433),(90,136352931708969),(92,344406966219644540602551439666729435725864),(93,190088477691856420356503930446631791696580760713109544),(94,8080390062947131588740),(95,136354877866057),(97,125909182701783),(99,9961593115210722435078),(100,846777896961876020),(101,136354878521464),(102,42208019359362778449537139468677849128),(103,76775312972732982241976360),(104,9150413810312816951416),(105,77681158607042338127675444),(106,309516143240291884674029527100),(107,5030532805780557402390230850773032),(108,846825948168123464490605592598),(109,519972560685161018099072178292426002497566),(110,51177427936563469212387987540404125700),(112,77378299940335371718729768),(113,12416393256),(116,136899398541336),(117,22655661831982836360693980528399657081227826167830),(118,14429691956),(119,58488181990143065298188617976775966749),(120,55616491349509745386078248),(121,4422080338314117699579800034803847),(122,12483674284),(123,8818259823696691724431),(124,614073271550881794282256007265),(126,1365185175439756402694),(127,109961632604188),(128,5030493192002897036437608471773304),(129,38386973688841894594027540),(130,136901613223976),(131,968374535870193704),(132,614087175046281024861683228712),(134,127008962437172),(135,1491011),(136,1148541613527695480),(141,15237582622516415488022),(145,12013690932),(146,421998989709006407024954881336051130081284),(147,3925075450783618357533252707112160277534130180),(149,614073271440214840638880809057),(151,846777895552704564),(152,38388006895683749485649949),(153,10000425012),(154,4612122919274396745760),(157,819739251532431414),(158,1153022670348197928),(159,14020088505352818434077),(160,68623971457932995414067003657977954329),(161,38388006922706997926600733),(162,10000310324),(163,76775312972733530924048424),(165,12819202207),(166,519972560685230348484112524615078029770796),(168,102266461077544),(174,109959485268055),(176,7932946716396520358022),(179,9408879932813133389864),(180,212945636025492529259076435972),(182,140200014717075),(183,63144577096415980023006917350217949190),(184,1148505326690402344),(185,68177841971287),(186,13023964319322235707412),(187,1148518520562180136),(188,16711860310),(189,68915560867525301866242088),(191,140204578291884),(193,1040449724912705671),(194,8052809881137044397161287738605572),(196,968374534258720808),(197,117658012811350),(198,123707340300328),(199,963870386419859607),(200,113949781466451338357882935),(201,846764701547470995),(204,15237582629110666403887),(206,12685000756),(207,64684320570944889677881477),(213,12685000861),(214,9798992004),(215,123709689569481),(218,14631420108),(220,95118829191208),(222,1711436585125773363),(230,299612320325443395514253123604),(231,1153024871049191569),(235,51510140682745134901323681514771431449),(236,1022608294705032899583736995880),(237,846777896962129972),(238,140752589545632),(240,17114521721),(241,544953148775776264),(242,117661166936150),(245,15033639008),(246,8376949633909195151582347344945156),(248,8523364136589683040296),(249,548888),(252,15237582618668124790806),(253,981899631423725713),(256,828753601908244520),(258,1031427681042202664),(260,1148541612319809576),(265,76775312972739580318597321),(269,828760198978109492),(271,13490094214),(272,9371986446866886238354),(273,1724948484660699196),(274,12819292332),(278,69820152100722944894230553),(279,983018085378861543177628884996),(280,9445872477612367143057),(282,114362699776135),(283,1212563),(287,67102393593621030745907342),(289,1031442525657808948),(303,6247705145132758196074212579500036),(307,15369576601),(311,123707407442073),(312,76470978332270053733671060),(313,76776087722471078929588277),(317,9445881507351677247540),(318,240188780329932554224498057238),(319,583945645280939089262663028902021004730388),(320,1031446924644360351),(321,138553901154345),(322,7181353014),(323,139103322046536),(324,90719642501172),(326,846777896961998900),(327,12819341489),(329,105015240130715),(330,125909182521480),(334,11363649242107861958661),(335,10773348923201055662084),(336,103916130172968),(337,1148544910854660136),(338,125905692565544),(339,90718635196456),(340,125905154768936),(342,69823399088004176815374468),(343,139103322161238),(344,8449437544859045003304),(345,1031434824445239337),(346,1004420928095117408),(347,314473645684251962642765398038),(348,1026915284114505781),(350,125354795393052),(351,846774597487591476),(353,828759099466383400),(354,101166076895284),(355,10847144907794660253702),(356,1153022670348099636),(357,96218475716648),(358,127005338427432),(359,100616522227752),(360,127005875298344),(361,127004801294376),(362,9445746398264686805151),(363,136903559790678),(364,7932955736791659372584),(366,8449622206186521821237),(368,12684861492),(369,76775312972725834342653992),(370,16644882505),(371,69823878703366587346755624),(373,16711622708),(374,1139528363938881564),(375,1585320401322614801),(376,4624845004766120367278489736749096),(377,828759099600830504),(378,12987070831177366765599),(379,16711606312),(380,828759099600601128),(381,14899929234),(383,1144032511308595272),(384,1026930679424852100),(385,1139528365683712054),(386,2535600813986079145012858234069017),(387,1806001728584532012),(390,38387453493340096380002329),(392,14942295096402295488540),(393,9298199445277173030952),(394,1720444884831559711),(401,11363685274753373151252),(402,846777896022474804),(403,6287858970060702717543058422087702),(404,968384434159108228),(407,38388006895682650913603616),(409,84628386433217747979804692),(415,208915598762076),(416,119860593139845),(418,9445746380121402744872),(419,1130506872912248884),(420,110510717607976),(422,7416446902176291364904),(425,12415565864),(427,101717106917416),(429,12282388532),(432,1657421977034260560),(434,1540284404982276118),(435,103374594981762691779411975),(436,11879702568),(438,12550823988),(439,11879686184),(441,1031448572635545640),(442,11879456808),(443,1040449724912951432),(448,6247244621162348395399592877989894),(449,139100905775156),(451,69823878626805392272171048),(455,1040453574142926980),(456,69823362190011879207272501),(463,1022420481855488052),(464,15369609302),(465,14094147636),(466,4612172460519565484064),(468,16711360552),(470,113949781912324194813009951),(471,16711622696),(473,1117003218775113828),(476,17114832948),(481,16711745577),(483,572025880273846364),(484,12416639016),(485,16711606324),(486,101717107744808),(487,1139536614974136360),(489,1148544911861538856),(490,38388006895683748143300637),(491,1153021568218480680),(492,905332389907210280),(494,309521583406448604964677025821),(495,1697904891965546503),(496,1040435979809374248),(497,1040432129908064296),(498,8412719718539650170910),(500,4237560836700894989827100340695559871381356564),(501,17181909032),(502,125909182521396),(505,118210989957172),(507,37782510923150869070585881),(508,93097618525725993520513029),(509,130870721258093759498174490),(510,84629271732816998652125189),(511,138555176222761),(512,103365100068916),(514,8449437548705657290792),(516,14020912673430744506413),(524,16710942744),(527,767599901274002901406551785497),(529,1585320400450224159),(532,1416241615949065265644263189088346606219395104),(533,1148544910854864936),(534,16980090932),(538,3481969),(539,15436677241),(540,855784546461073448),(551,125356607479860),(560,1004420928229703839),(562,77077212197062438848536726),(563,9482639881464035328158),(566,1139537714687353033),(567,1144019320927789214),(568,224307217989731),(570,1013411081496862760),(574,1387137824704372755),(576,87421443301508),(579,126458871218272),(580,136904231682144),(581,136904230871136),(584,1071983718397173800),(589,7010609525905182302248),(591,554659404659050865896937603208),(593,213861857525859),(594,127008962027560),(597,12987070831176628543513),(599,1459221259681832964),(602,2039848),(605,8523427204579470811176),(607,5645379300722706022430),(609,7416280250844042297374),(614,828757450333159464),(617,30830486416546752706707495),(619,9297843639466133823521),(625,38085074311363110877102110),(631,63144577093940101420364839379964117022),(633,1387177408666705940),(643,8523332621290378952839),(646,15053020595190753755202),(648,14429601926),(649,1540278906820091926),(651,126458870571104),(654,1387212601091858452),(655,114860939934234693262360653),(656,269902968640626434001976442908),(657,905324691178266664),(658,126941195970631135958433804),(664,1012671525351515131394750840849),(667,9334737104521325355032),(668,1585320400315981849),(671,1860056470931497033),(672,15033171992),(677,60755311657199536903094288),(687,1585320400987086865),(688,6789122481387425824791),(690,12986944719391476154397),(699,1137427850138715038540824165224344636293718020),(700,1585335794821341216),(701,1148556456263385142),(704,125351036878872),(705,1711436584052023349),(707,381133864561177880724290206187597267533828),(711,1751949738842415122),(715,126458267246713),(717,554652149480711595650594553909),(721,15436906537),(730,17114833127),(738,109961364168728),(739,1801492083522560018),(740,983018085378830016879719030788),(742,8486204919017993150497),(743,1031434826123624580),(745,571994192540037984423254597672),(760,16644882552),(774,2150173131189928875084353894891550),(784,138553901777020),(787,126458870366249),(790,9408911459111648346271),(792,103366442246196),(796,11363757329598631878681),(798,140200014569524),(800,140202833830041),(806,8376949632397779478530741355356181),(807,1031442522705117318),(850,38388006895679900456771609),(855,1031425481684066356),(871,1135024762164027444),(875,130307430383788),(876,138554371571884),(885,9372022475663905243337),(887,139654017433774),(947,126458199195721),(952,17114833145),(953,1135033015347060932),(958,125358687707222),(964,9298122895633547206742),(969,1823994134176776196),(970,1842008532686258180),(975,8449491592452016078900),(976,3547445),(977,2039961),(981,3318031),(983,3547409),(986,1585320401457348681),(987,3252501),(996,3547417),(1003,66526292500535),(1005,3547421),(1007,3547423),(1009,3318049),(1011,3252517),(1014,3252519),(1016,125358687854678),(1017,631418941461381932449369677974),(1018,136354743648359),(1021,1783483730447679532),(1022,14942340130748496445506),(1023,1819512527466643500),(1024,1842030525603495980),(1027,2039991),(1030,140202431144134),(1033,3137847),(1036,3547447),(1052,819741999438700567),(1055,16711606425),(1058,1787978535861379090),(1060,14610298737421724516418),(1062,126035128804232467466305562),(1063,9150490359409638965264),(1065,1878068121400131634),(1067,123709488029855),(1068,37783433305411991298613273),(1076,4612231007312170688537),(1079,1010265461440143036156815343645),(1082,12986944728737324965905),(1094,3416421),(1104,1466516),(1114,139651399532665),(1117,4686035992508094652447),(1122,15237582613719651172374),(1123,1040455772629491847),(1131,544953148775759880),(1147,628949711434202872629452800160),(1148,1794244),(1149,126454038732824),(1179,1540300897656692758),(1200,109961364316184),(1204,9371950409823261671582),(1210,109963377582134),(1215,139654017458353),(1217,1026940575633997924),(1223,12617996332615759814681),(1233,1711437685778645052),(1243,60755311558117602966560900),(1244,10537312390),(1245,999917328266420381),(1247,4686036004055584063548),(1248,38388006895662307666550809),(1258,11437553313092724842521),(1269,9224385467181551575197),(1271,139653278580857),(1273,125356540370998),(1275,1116972980930379896),(1277,15302459513),(1279,138553766936697),(1306,15237433991081509568537),(1315,65803925514002631188444720421774032925),(1325,103366367625806230646415382),(1326,1720444885033271358),(1339,3383639),(1340,3383607),(1341,18740379584583234373206036),(1343,3416445),(1346,37783433323428041827393568),(1347,28318010464902690997973752619012672195767316824068),(1355,7379517332449589927959),(1356,1540282755446104086),(1358,2056340),(1360,1396149973036736534),(1361,11437373172956055117855),(1363,3383679),(1365,118209782145156),(1367,38388006882151508784439321),(1369,11363757328498918924313),(1371,12618009843414641926169),(1372,141303955292256),(1373,1134995625105686558),(1377,17114833084),(1379,1116981226327769118),(1380,141303955308668),(1383,101715094208552),(1387,140754603188412),(1393,141295700902008),(1399,101708449775640),(1404,3579060206902842753046),(1405,3514721),(1406,1040449725517078678),(1407,101712878960664),(1413,999917328266420359),(1416,88520953937948),(1417,6789090952340601815068),(1419,1396146124410445839),(1420,13758963860),(1425,262470492037476332793191841836),(1427,17614339905927684190041041413173665798),(1431,3088693),(1433,544965795038658580),(1434,1761428),(1435,1013431975439212689),(1442,3416373),(1447,125354527105048),(1448,139654017433777),(1453,1720444882952609847),(1454,3449209),(1458,69824827285535),(1462,3579060207449779937300),(1464,8080520668986331078804),(1465,4686035998005518393373),(1467,14020097521897922011165),(1468,138003609215111),(1475,905324690440110225),(1479,1720341),(1480,3579091711206292111377),(1482,125909249630372),(1483,16710705176),(1484,29319661129369800717606937),(1487,137454121574547),(1496,37783433305410893599178784),(1497,1387141674270367780),(1500,855785096552194183),(1502,1396149973036736550),(1503,38387896215218206508572701),(1507,1711436586065633372),(1508,31133418946813199529541654),(1510,1540298698364862486),(1512,100615985537171),(1513,1585320401322975264),(1515,29319919527919614054105110),(1522,1711436586065240109),(1532,8523296573793340145704),(1533,572025880273715260),(1536,1585320401322582033),(1539,109960827248721),(1546,1040455769877831815),(1547,12987070831177568067609),(1550,124830114095222515898785879),(1554,8523413695430057648263),(1556,4686017983607143129113),(1558,1396146124611698710),(1559,1261126095311413270),(1560,12987079838376689066057),(1585,109961632751644),(1587,12986944727638752878617),(1591,1040455223679312073),(1592,12282208308),(1593,118210789040275),(1594,14430027926),(1602,1062975421309206734),(1605,14093884498192089145375),(1608,1153045213423935648),(1612,1711436586065633340),(1613,109961766969374),(1614,1013411081496985736),(1615,9372081014208897974367),(1616,136354744303736),(1618,1010265462141159845005101645856),(1621,828750302903738504),(1623,114859316629765052390809620),(1628,950363987329343654),(1630,75564874335441879278280861),(1634,127008760733831),(1638,12987079838375883300889),(1639,1139537163924217958),(1642,1013423729102028959),(1650,38386604753960420403027993),(1652,1076487318964658377),(1664,1139536064412590180),(1666,14093884498192089202719),(1667,32038858770779428822024222),(1670,138551887888505),(1673,517250301749823222766139490851979375624238),(1675,14647012062339038109700),(1682,38388006895683750760792096),(1685,16644866089),(1687,105011816611870),(1702,1148544911861473446),(1704,1761301),(1705,210023767433310),(1715,11437260579116744433689),(1718,208924121587772),(1719,1711437685778587708),(1721,544953148775776276),(1727,127008492937417),(1728,1040457422434017446),(1731,1153061707440529568),(1733,210015244607582),(1736,9297861653862831333392),(1737,127008023060630),(1739,14093884498192760496175),(1740,11437445226701668032534),(1741,11437229051169768464409),(1743,138555176222816),(1748,28412966742131483441569812),(1755,1040449725382860936),(1758,968375087236694163),(1761,122408425186410819356295234),(1769,126459138850857),(1770,138553901154425),(1779,38387896273767753061204000),(1780,15301247017),(1781,1720444885033402462),(1782,7564011834922329342097),(1786,31133418915280302805082134),(1793,981886983952621719),(1794,37783433354953239218593817),(1798,139653278580839),(1800,139104932864184),(1807,138554371571901),(1819,1040449725516734599),(1820,16980582584),(1827,309514329740872988338164072470),(1830,129757876101284),(1836,17114833053),(1839,1720444882952806479),(1842,123158725075040),(1846,3579078225696647258134),(1848,572025880273862718),(1849,14094852773211485429791),(1851,1148541614736162970),(1853,1585320401255948368),(1854,15301812291),(1856,16980582625),(1859,1126026915805282482),(1864,10330613559580208341014),(1865,2040033),(1870,828762947891486855),(1871,38388006895683748143276049),(1874,62871706577752443885592712),(1875,13490167941),(1881,139651399532647),(1883,1148544913740783817),(1884,16948995716527066676862577939511820292),(1888,846764701413228697),(1891,7895909108658213396501),(1893,10537312308),(1894,127008962584740),(1896,68177841807427),(1897,1040455772226904199),(1901,129757741654180),(1902,614073876825560952273103782008),(1909,125354929758238),(1910,125908175888532),(1911,15385147558008279416877),(1912,14647165178680061501444),(1913,13909236889828251287559),(1915,7674638254518985408648),(1918,9371986445218155643015),(1923,14905446626656480772125),(1925,8523395679382683246727),(1927,2089209),(1928,9335183041156771029112),(1929,828750302635278470),(1931,10268876934),(1932,11363757328497979400217),(1934,1387141674270367764),(1937,14430085321),(1939,127008023060575),(1940,15369691337),(1942,8523377657286786998407),(1946,17114325164),(1947,15235317908),(1948,14698111124),(1949,125908511432852),(1951,16845930644),(1953,252559716987521837668862312452),(1954,7895945109968381460552),(1955,1071983720276877513),(1956,4686036011199792324653),(1960,14093884498193632993367),(1965,15436677161),(1973,119687567288493311217205314),(1975,11437373172956055117849),(1976,12618144951404268347417),(1978,37782953658532082238308398),(1983,262474119257666047147497807878),(1984,828750302635253896),(1987,84628017354219986402648089),(1988,103367843486942513972305945),(1989,1711437685778645084),(1990,1711471770773463141),(1991,15089733919008555704326),(1993,103374594950219900188172295),(1997,2251609936497299083896645445173292),(2002,1711437685778587740),(2003,1387177408666705956),(2006,15089828501747556081668),(2007,1711436585125765173),(2009,1720444885033345118),(2011,262474118076930293647676858374),(2016,115465033918169381509677135),(2019,208924121587804),(2020,127008761233447),(2023,88517128732700),(2025,1148518522240049302),(2027,828762948696899734),(2028,6936816843472422781061918690951172),(2039,1135017065582485545),(2041,15369724105),(2045,76473782489586229948162196),(2058,1585336894332592145),(2062,10330568523584068886553),(2077,8264965591174996852832),(2090,9150301217023463555192),(2092,10330568524683647590420),(2100,716156463525953590),(2103,138554371514557),(2109,1148555360644874399),(2111,1148555357825917087),(2114,9408956494009484279928),(2125,9297983259302731743356),(2155,3579091711206292094993),(2161,136354743648329),(2169,125359358943328),(2179,1071983718800367782),(2185,15436906617),(2195,1148544913941913775),(2198,5030503095523285124472701176701048),(2221,136352864600105),(2225,16980582583),(2232,1540300898059345987)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2735175 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3547e985eb0fe5 0x9840068a1d019a 0xf8451f8067000a 0x52406b89d708ae) (w 0x28340028acf007e 0x1b0c4df40d78122 0x33c528843d146e 0x1a4451f82a307c2)) (q (w 0x275c0068a0d000a 0x35c4a885f702c6 0x5240068a1d0122 0x58c0844091807e) (w 0x2874068801512a2 0x34600280a7001a 0x24206bc26d0201 0xfc0028acf01a2))) (q (q (w 0x2d450686ab007f 0x14fc43c403f807e 0x17842ed864b0ffa 0x15b42fa81f71e0e) (w 0x148ad8ace8123 0x176c222842881f7 0x104404881f70bc2 0x2462b685f5081a)) (q (w 0x12940208f3f1ff5 0x41540784041842a 0x3c600281390326 0x380c1ac8515093d) (w 0x2dc0db840301ea 0x9b405083750936 0x23bc43c9014816f 0x111c05b8163118a)))) (q (q (q (w 0x83c02080f112a2 0x24c41368139042a 0x1452289f50122 0x17d431d803f0816) (w 0x28743488a3f01f6 0x2465068a51001a 0x1b6c26280b921c5 0x28fc002811b0b62)) (q (w 0x25442fa8a0d0d22 0x3450e8aa71ce6 0x52405d40b994ee 0x2a9c73989510172) (w 0x28fc07d887914ee 0x30c4002863b0d22 0x28745288a0d0122 0xa4c7604091801a))) (q (q (w 0x124c24c893108de 0x1e1420a80f9019a 0x102c0028091149e 0xeac07d863b007e) (w 0x3b72048ca51141a 0x4e47fd80410e0e 0x38424940b985a2 0x7dc49880b90f0a)) (q (w 0x21e4618864b048a 0x1a4451f80cf03b2 0x18ec506840b0ada 0x275c50e8a510bea) (w 0x3401f80050122 0x24650686ab01f6 0x102c3aa8ae315ad 0x2e60488a4f007e))))) (q (q (q (q (w 0x9b4205912d00cd 0x2b3c01f84151262 0x3dc11f4067800a 0x28fa05dc4650ede) (w 0x158400680d9007a 0x17ac3da887914ee 0xe3404d80670176 0x5fc07a81d5197a)) (q (w 0x123c24d836906de 0x244506840b08be 0x2e420a893104da 0xf60028acf007e) (w 0x2c8c3ef80c5044d 0x93c2af8af9110a 0x8540e180b711de 0x17642ef8139041e))) (q (q (w 0x18ec5068a4513ea 0x19e4a885f704da 0x110c32e8fc90769 0x1cfc5e38f75146e) (w 0x28fc37c84c5098e 0x3641b285ad0b62 0x21e440c8a7f14ee 0x19c3da888510f6)) (q (w 0x27d44eb837b02c6 0x104c2078a0d0816 0xfc05c84151262 0x25442fb8005159e) (w 0x19e0068a1d007a 0x23bc0a4824f1791 0x26c24d80d7147e 0x5b422c81770546)))) (q (q (q (w 0xf44a885f700ce 0x28342058005159e 0x2e420a89310122 0x1aac0068a1d007e) (w 0x19e05a803d941a 0x1404480b5159d 0x540844089807a 0xf40028acf014e)) (q (w 0x23bc12780ea8123 0x344006808912a2 0x24401e8005159e 0x1a417840b594a2) (w 0x3e04247819508de 0x9dc1ba8b87033e 0x29c04883ab016a 0x22401f840b159e))) (q (q (w 0xf40068015000a 0x5601e80151a56 0x102c00a8ac3149d 0x29c6554015807e) (w 0x24c4136803d159e 0x1401f8015082a 0xf340ec401580ce 0xfe78b81c0807b)) (q (w 0x4154033c4bf1e25 0x28ac23a8279042e 0x25a40564089959e 0x1e8453f865303ba) (w 0x322c05f88cf1192 0xdec0068a1d14a2 0x28ac03b8a4f04f2 0x2464a88005002a)))))) (q (q (q (q (q (w 0x438c2cf87091909 0x77484285270a52 0x9e432c86530c82 0x24400280151456) (w 0x293c20a8a0d08ce 0x540448a2b00ee 0x24600689d7000a 0x361a056c2231915)) (q (w 0x2b452880b58ef6 0x25440488267146e 0x275c0068a1d0112 0x293c20a800504f2) (w 0x24c400a8a2b00ee 0x28ac567826e8113 0x2b61b78f348123 0x2de282897f05f1))) (q (q (w 0x1400a80910111 0x18040e3884c8113 0x2e637191068123 0x28ac044818d0009) (w 0x28343558015802a 0x1434f83b28113 0x293a002c089002a 0x9e405a401580ee)) (q (w 0x19ac1b786d88113 0x178c5d840bb8586 0x3e1c4e840bf882a 0x24b2062c0470832) (w 0x2a5c48240cd81fe 0x314068c69103f2 0x192c44288790f92 0x1a4447240c58bea)))) (q (q (q (w 0x3acc52140d791da 0x253408f810281b3 0x386023841913a2 0x1b744e4830d1289) (w 0x38607085c50d22 0x28444aa88391be9 0x33407089151486 0x33944a440e1808e)) (q (w 0x15045178929139a 0x14006817901c2 0x249c0988a0081c3 0x15b45b640eb9442) (w 0x3c608f8047129a 0xf5452180d51421 0x3ac06684150bc6 0x3de0028047001a))) (q (q (w 0x249c500856d017d 0x301a07cc5f50e42 0x91407080c504ca 0x11c0068179019a) (w 0x11c06c800522c6 0x3160028489000a 0x288450f80f901d5 0x17d407b862081c3)) (q (w 0x340708005008e 0x386002804701b2 0x1402380c5090e 0x1e8c00240c5848a) (w 0x35a062c0c501d7 0x115c118809d21ae 0x27443bf83d101e2 0x47c44287c91f0e))))) (q (q (q (q (w 0x1a442b685370c96 0x340bc85f5008e 0x1a442e640d7800a 0x11c06680c501ae) (w 0x1efc7c340c5800a 0x241412980d11392 0x3140238a0722c6 0x11c0068179019a)) (q (w 0x1402380d9000a 0x3462448004818b 0x2740e784310295 0x314243409d875e) (w 0x3160708005008e 0x31412985c50b99 0x121c0028047019a 0x3160758005008e))) (q (q (w 0x12066c6911259 0x12aa06bc0c50ee2 0x241c50f856d02ea 0x366006818b1d8e) (w 0x1a4448683f71481 0x65c5cb40e1808e 0x35c06c800501c2 0x2ae00280470156)) (q (w 0x14023800d0ecd 0x178c0ba8bd281b3 0x11c4868a41023e 0x17ac04740e18d22) (w 0x10542f1845901aa 0x94c2e6891307a2 0x31402380e1048a 0x35c06c80ab000a)))) (q (q (q (w 0x33400280ab107e 0x2412055c005008e 0x343d18a0107ee 0x35c5078925000a) (w 0x301c05f40cd8156 0x41ec047871f04ca 0x17dc4a2846b07a2 0x2a047c2530bd6)) (q (w 0x1f3c1cc8203005a 0x5540e887a10fb6 0x1bec392814f02b2 0x21647238081110a) (w 0x94c0478c17026a 0x27740028905023e 0x178c20a800d1402 0x281c34983a88017))) (q (q (w 0x27240058005008e 0x2ac5078925019a 0x2e06880d7018a 0x206002800d02f1) (w 0x29e46cc8ac907d5 0x290c0ad8f870f7e 0x3832047c9db008e 0x290c047891504ce)) (q (w 0x3ba047c0470bea 0xd0c55388851aa6 0x36a453d87bf0f92 0x56c7c3840d0822) (w 0x1efa055c11f1732 0xf5a05fc1a303f2 0x11c4e8877f0d26 0x43c05589d9000a))))))) (q (q (q (q (q (q (w 0x31620c80048157 0x14066caff1c71 0x3563d1891481a3 0x316062869301a1) (w 0x314068c7a31225 0x1404780ab000a 0x332047c00b0102 0x94c20c80d10d26)) (q (w 0x12047c005011e 0x23e04780ab9e1e 0x11c17b91630505 0x276a047c08f000a) (w 0x178c20a83f7065e 0x3362fa8142818b 0x3c3c062841901aa 0x316040808f000a))) (q (q (w 0x106406680ab01a9 0x20400280c504a6 0x201c0024081811e 0x1a4c49640818102) (w 0x1ec05f408f808e 0x3c3c3bf89351266 0x24b40ad808f07d6 0x1ee4978923008e)) (q (w 0x1ec055c8071241 0x23d413382bc80f7 0x1ec0028047125a 0x34493800b000a) (w 0x204c7d9407b8102 0xaec2fa89330762 0x1c7417c80430efe 0x2941ba85231e1e)))) (q (q (q (w 0xdec0ad808f075e 0x1e8c47a8047125a 0x23d412b88d30156 0x204493807b0f46) (w 0x2e0058005001a 0x2acc6cc8ab907d5 0x1f043df8b4514f2 0x56c1bd8047144a)) (q (w 0x2ae4349809c80f7 0x2060238a251b3e 0x36641d883af0049 0x204559880514f2) (w 0x9444a4807111d2 0x3e1c80e81a5048a 0x47c1bd815b00f6 0x2732012c047144a))) (q (q (w 0x284c4948025100e 0x14006800b0a82 0x361d78e108017 0x12012c3c30009) (w 0x12005c00b1d26 0x1c243b9407b896a 0xacc6e940818b3e 0xb3c74e408f9d4e)) (q (w 0x25c04ecbd1035a 0x96012807a812f 0x943498047011d 0x1603d800b000a) (w 0x2762005c9eb035d 0x9fa012c95316ca 0x19340e6407b84a6 0x23e0028713114e))))) (q (q (q (q (w 0x64c05188c70c9d 0x2dc432e83cf04e2 0x28c139820e8147 0x1ea055c65d0b22) (w 0x172203dc3ab021e 0xeac08787fb1f6e 0x3160208300817f 0x2a840e58d170f99)) (q (w 0x2d6c21f83fb0bde 0x20641d5810f0e52 0x47c5d9802f1852 0xdec3d083950232) (w 0x39ec2c740cd800a 0xa7c3f284a310a6 0x1b7c2fc875881a3 0x35e0c383e281ab))) (q (q (w 0x33e06783c9028d 0x25a06cc6a70009 0x24b447680978792 0x3ae6678a4081c3) (w 0x287a077c2ed1265 0x138c11740f19cb2 0x29fc2c18eef0ff6 0x35c48b40f786f6)) (q (w 0x253206bc92d1242 0x161a07cc9d1020e 0x3ee3d087c909e6 0x276a07fc2af143d) (w 0x542007c07f001e 0x123c1c4807f86d2 0x4061e484570776 0x115c080851d0775)))) (q (q (q (w 0x276c16882690792 0x5040ac816e8207 0x1c845f28a77126e 0x274472689ce8213) (w 0x44e0de83948217 0x276a08dcf0b0359 0x285a094c9cb03c2 0x2762096ca4303c2)) (q (w 0x78450f41318626 0xb4460e413594a6 0x16a4075808f13b2 0x4de0028713114e) (w 0x48408c864301a1 0x1c8478e8bb317f6 0x2bec45887a11152 0x3d241bd8713115e))) (q (q (w 0x3e449640d1800a 0x3d4451340f9942e 0x14842c141398d66 0x7844aa41439f5e) (w 0x177c1824147928e 0x28f44f68a2518ce 0x33620780cc8297 0x53e50c81e11495)) (q (w 0x27620a8c0091459 0xc8c08941598606 0xe2c7eb415f8826 0x3d1c4e7416b8302) (w 0x5b64e489d11396 0x239c4768f4711d5 0xc540b4416f91ca 0xe6c37d837f004e)))))) (q (q (q (q (q (w 0x2a9c45887a1072a 0xe520bac04d114e 0x21ba0bbc37d081a 0x5dc40087ff1b86) (w 0x5fe08f82530a72 0x39637986f501c9 0x17207fc0ff1425 0x6bc6db405d9b7a)) (q (w 0x2814511818198de 0x61e0b68031142a 0x5bc01880a51409 0x2852018c16d030e) (w 0x173a0b7ca3b03c2 0x2940114187894a 0x65658c81b48317 0xad20cdc6290c46))) (q (q (w 0x644a48d7f1e46 0x31cc1a48376833f 0x27744f081a189ba 0x281a0d1c10f13da) (w 0x1488980d91e52 0x1c0468a868353 0x5fc0bb8b3307fa 0x1f2440c811f04a6)) (q (w 0x22bc57d88b10f42 0x1e1bd80050e26 0x58405484e91df9 0x318c219825d0326) (w 0x27241d68945000e 0x7844fd80cf0cba 0x236002869b0e26 0x30b415d8d8107c9)))) (q (q (q (w 0x2aac4f9416193aa 0x93406b8ea71e52 0x5247488161185e 0x20646c98d7f1e46) (w 0x1a6c38988b10f92 0x2360d1808d000a 0x27fc7a38ce90dd5 0x140f0808d141e)) (q (w 0x188c2e981b4811b 0x254c0b0cd7f0c52 0x364046417793aa 0x524617408d8352) (w 0xa1c501417f9b26 0x27540cf41b1941e 0x1438988b11032 0x43cc6398220833f))) (q (q (w 0x13740f08019139a 0x2340d88005033e 0x362a046c0d90352 0x23451e8a091e4e) (w 0x36438988a7154e 0x9340a3408d800a 0x784508816102fe 0x22c43e480d9000a)) (q (w 0x234002812d0e26 0x5fc0078a2e82ff 0x140f0808d026a 0x61c6128270801f) (w 0x102c08a825d16e2 0x1c5d98397124e 0x11b476683cf0522 0x28640d186610cba))))) (q (q (q (q (w 0x22c43d08a01142e 0x30a44a3837b0e26 0x1406c87f1000a 0x1a6c1718a14800f) (w 0x1c50089cb0792 0x3c50f8a1701b2 0x61a003c0050eaa 0x3fa046c65d1da6)) (q (w 0x2882003c00f000e 0x2e7c0d6417f8b6a 0x5bc32e84a51da6 0x67e510872b0d36) (w 0x285c50f800702fd 0x2f40d74007801e 0x3bc59b86511d4e 0x45408f8abb0bd6))) (q (q (w 0x56c5b2801b004a 0x1c4c45383ab039a 0x16a4075813702a2 0x426c1f0400f800a) (w 0x327c1c38457013e 0x5641e481d905c6 0x1d5438988a7001e 0x3e00285a901d6)) (q (w 0xa4426b83750315 0x75c0458bb302a2 0x78c2d8821d0bd6 0xd0c7a18f9300b2) (w 0x30b421e80ef0576 0x3dbc090811f0232 0x3b440b981cd02b6 0x29dc45887a11032)))) (q (q (q (w 0x3c5298713114e 0x3642d480eb0722 0x6e00280070012 0x1974893803b1d99) (w 0xb441e480651972 0x294c00d81590af6 0x16a40758391001e 0x14003800901b2)) (q (w 0x3adc371862c800f 0x6e1898158801f 0x14599831f1e39 0x143898b2f0077) (w 0xb640b585108117 0x22c4e882250792 0x31205ec3191aa2 0x10cc12e82150146))) (q (q (w 0x27542c889450b4a 0x45408f8819124a 0x2844389808b1162 0x22e06c800503c2) (w 0x2724051c0cf13f5 0x22c00281e1018b 0x22e06c8007017a 0x22c43d08d510075)) (q (w 0x4de00380050e26 0xddc4e6824d127d 0x1f246b981a500e2 0x6400287131162) (w 0x2e3c0a8cd930292 0x10e20acc59102c2 0x564045416b844a 0x22e09b8007017a)))))))) (q (q (q (q (q (q (q (w 0x1c4c458881902ed 0x283c00285a9026a 0x2f4045813101b2 0x6d2045c007000a) (w 0x124415c86e708da 0xb341a481ad0046 0x2dc4020819306d2 0x251c12e843304e2)) (q (w 0x3d12020c31913aa 0x4d65d980bd8522 0x3b1c02080f11441 0x20643d0803b022a) (w 0xe4400387131162 0x22c075808301b2 0xe2c02d403b800a 0xb441e4816b05c6))) (q (q (w 0x20c18c87551396 0x20c01d89cb033e 0x3ac06c8391000e 0x27fa01dc0050116) (w 0x3bc7a1804b030e 0x48408f8119185a 0x27e417e81cd02b6 0x1c4c458881901d6)) (q (w 0x3d2020c005143e 0xf240328011224e 0x10400d401185a2 0x22c07583910076) (w 0x1e00280d9000e 0x1c00dc6a90009 0xee2be81fa800f 0x3fa020c68f0009)))) (q (q (q (w 0x104003405b8012 0x20e0f082fe800f 0x272045c6731ba9 0x324416a409d8792) (w 0x38dc4dc40f18ca6 0x164400289fb0156 0x3c7420581f104ba 0x24944a281f11392)) (q (w 0x1d544348a01140e 0x1438988b10f42 0x24b40b089268157 0x28f40b08a18826f) (w 0x345c0278c2c82b3 0x13cc40c80bf01f6 0x1f63d08f1d00fa 0x165a07dc159129d))) (q (q (w 0xa740a48f451b26 0x1f2407d807d07f2 0x29fc65780d90346 0x22c43d0837b1152) (w 0x1c4c45387210332 0x145998291000e 0x272c1e4813c82b3 0x251a0b5c13702c2)) (q (w 0x1e140b5415182a2 0x18ec39c871102a2 0x21a40ac80f90eaa 0x36400380ab000a) (w 0x35e06b89268157 0x12542058d6f01a1 0x18ec39c87110f0a 0x1c4c4548a7f0eaa))))) (q (q (q (q (w 0xdd40d380d1800a 0x10f461688e5009e 0x97402a8157010a 0x28244928945017e) (w 0x3d243e4881910d2 0x6644588aa7019a 0x1438988a70e42 0x4de09b891682b3)) (q (w 0x26ea0b9c62908c1 0xdd406841778336 0x15421e808511ce 0x30b402781a7048a) (w 0x1c4c45887c91032 0x3baa068c00502ae 0x140688f3b02ee 0x21a407d80bf026e))) (q (q (w 0x2a9c0668f491032 0x229c39081991162 0x4840ac80050e26 0x36400380ab022a) (w 0x251408389c88157 0x68449f40cd9402 0x1c443c2816b128e 0x35c06680f9000a)) (q (w 0x1ce405580d181b2 0x1c00288690c76 0xbd459140ab8eaa 0xc541428be50af2) (w 0x270412680170846 0x1c8406c81a30156 0x229c55388a914fe 0x1c38988af15f6)))) (q (q (q (w 0x13cc1f44017800a 0x35bc7788fa68157 0x42406d8d071092 0x29dc8b88be501aa) (w 0x22bc57d87210a3e 0x17d452e80ab0242 0x2a9c31d81391b2e 0x1e844548a7f114e)) (q (w 0x23c00287131162 0x36400b813900e6 0x1c4c4538aa70c76 0x284200bc005000e) (w 0x249a047ca0103c2 0x3d1206ac93503c2 0x2ccc14880d90d36 0x23c0968161000a))) (q (q (w 0x1400b814701b2 0x138c02a80be81b7 0x1c9464c80bc80ab 0x22c43d0840f1f4e) (w 0x4d207dc8a914fe 0x39a083c4130812 0x2bc12b857306c6 0x6ac6f6821511ce)) (q (w 0x41c02a833b162e 0x1ebc3d0814f01f6 0x6d412e88a914fe 0x20641bd841f001e) (w 0x4b404787131162 0x3540a38a21006a 0x4840b0800510d2 0x1c0a380db022a)))))) (q (q (q (q (q (w 0x36400b808f025a 0x15dc0d34055800a 0x366c6b383fd1ae6 0x1f2402a824d02a6) (w 0xdec38988b11032 0x15606c81a3000a 0xf241688d8100b9 0x2be046806480bb)) (q (w 0x154094805d1442 0x35406c808f025a 0x140038869002e 0x35634d816e80ab) (w 0x17dc31f833f01ed 0x3d0c7c98367034e 0x48408c8c2d0686 0x7343eb8f6f02b6))) (q (q (w 0x22c43e4881906f6 0x229c53b88a914fe 0x6aa06dc0050e26 0xd04080870720fe) (w 0x274215803504ba 0x24944a28bf91392 0x3e3a073ca071422 0x32947d68531010a)) (q (w 0x27401080e104ae 0x27b4496894d13a2 0x22c43e48869147a 0x1438988af15f6) (w 0xa94766402181b6 0x166c008c01100ca 0x3a92032c005126a 0x3861ba80a50076)))) (q (q (q (w 0x237c12b85311949 0x3c12e81b501c2 0x43c4ed845f006a 0x1438988af15f6) (w 0x10c1e4820081f7 0x2f441a480af0087 0x24fa07dc0fb05a2 0x1e52083c955015e)) (q (w 0x95c6528fad010a 0x3c0da80e111be 0x276c01a8d2f04ba 0x2e40ca400f821e) (w 0x2f441a48043006a 0x48408c800f05a2 0x22c43e480fb022a 0x1438988af15f6))) (q (q (w 0x2bc525400f820e 0x39c032800f13a6 0x1431d886901b6 0x1c00b80550042) (w 0x13141e9400f81b2 0x52c55b89d31496 0x36406d800f00e6 0x2bec4538a770c76)) (q (w 0x1540038713115e 0x3e0208005002e 0x29fc45887a102bd 0x2a641fc40179152) (w 0x18e40ba80dc8043 0x1e840268017082a 0x66403e40359162 0x5c45388b10e42))))) (q (q (q (q (w 0x2852021c0050e26 0x3e40688d93052a 0x15606c80d7019a 0x1ce434d80350086) (w 0x5243aa80d90346 0x1c4c46b80711ae6 0x15201ac005000e 0xe5c39e86fd0cca)) (q (w 0x9c0148f190736 0x1d5439c803507fa 0x235c0388d730292 0x223445887a10f92) (w 0x1400387131152 0x3346c980bc8053 0x5a406b80f908fa 0x1e840a481a30086))) (q (q (w 0xd600287131162 0x5444e5809711cd 0x35c07c80cd1b26 0x105401a83fd00f2) (w 0x29fc0148bfb1f4a 0x22a40a4804d0f92 0x1c4c6b988d71162 0xa606c8007000a)) (q (w 0x1dec01ac26901e1 0x23c0418a131442 0x3c014804d828e 0x285a014c00501b2) (w 0x5b4512894d10ae 0xcec29a86ef0062 0x39c46f580ab0c1a 0x2fec37886c50bba)))) (q (q (q (w 0x1a6c31c82511346 0x1e843aa81a3082a 0x2a9c4548a7f1162 0x140268713114e) (w 0x31c0728f8a8063 0x171c28585c31bd6 0x214c12c8bbd108a 0x1eac3f187ed058e)) (q (w 0x4013802d08e2 0x1ffc3fd83070006 0x664021829d1002 0x5c390837b1666) (w 0x22a453f87af1032 0x1e8427988a7154e 0x600287131162 0x64753809d1395))) (q (q (w 0x3e406880cd02a2 0x68c39c800101ae 0xc4002804d0eaa 0x364003800f0052) (w 0x28541e482e28003 0x58450940299396 0x6d2016ca251292 0x335454e801313d6)) (q (w 0x10e13a80319632 0xb400c8927128e 0xb459a8a00805b 0x45408f800f01b2) (w 0x3a9c04e40018002 0x143478000805b 0xe1c04f903a8003 0x115c1e483e105c6))))))) (q (q (q (q (q (q (w 0x28945018949139a 0x4047c68a04809b 0x2fe44e48269019e 0x1d540028a0700a6) (w 0x3b6c1f08a3080ab 0x9c0d281490216 0x212421e87e7053e 0x1b041488721029a)) (q (w 0x27b47268e7c804f 0x1b047e08027000a 0x35bc37f82910bca 0x2acc78c8bfb1346) (w 0x22a453f87c9082a 0x229c0a08aa714ee 0x22c43d084f3039a 0x1960028713002e))) (q (q (w 0x25344e8802d1259 0x1b147e0802680e3 0xe541cd89a30dfe 0x29dc4548a7f0f92) (w 0x5c0e688a7154e 0x1c4c45887a109e6 0xb440804027800a 0x64c1a4829480fb)) (q (w 0x1f603e8921139e 0x24fc48b808d1295 0x3f3c013840b00fa 0x9e00281cd00e2) (w 0x9c03ec69b0009 0x13cc0e688a70282 0x1c4c00b88b10f42 0x250200bc065000a)))) (q (q (q (w 0x5c0878923005a 0x1d54026805500ca 0x73438988a914fe 0x444e64017800a) (w 0x465128a03145e 0x281c50881671391 0x28c40b38a3a804f 0x1b043618edb0216)) (q (w 0x105478c81130522 0x22a453f88b10f42 0x2d40818954805b 0x1e840168fcf00e2) (w 0x5c00880271162 0x5e00281cd0e26 0x2fc025818721e5 0x24a47b78199087e))) (q (q (w 0x20645128a03009a 0x47c09088a71162 0x1c845f28755002e 0x1438988a914fe) (w 0x27ec0c98098805b 0x145038053124a 0x24ac005894a809b 0x1340158651153a)) (q (w 0x16244d182450816 0x3bcc7ba869b034e 0x17ac302804f0096 0x7b449b8c2d017e) (w 0x3dbc0ad8199087e 0x1f2440c837b0fae 0x2f944538a771162 0x1c4c4548a7f0e42))))) (q (q (q (q (w 0x5f41a4400b800a 0xf241f082e3070e 0xc6018892108ae 0x169c2f584fb0ca1) (w 0xf2404681d9070e 0x1c4018893f122e 0x2c02a87551f9e 0x22a453f88a7005a)) (q (w 0x48408a80050e26 0x3c0008017023e 0x1fa2005c0d9000e 0x1d0414f86c50622) (w 0x1be45f281d71766 0x13bc07b8ef30b86 0x56c61683431e86 0x20641bd87d71ede))) (q (q (w 0x22a453f88b10f42 0xc2016c0050e26 0x245a018c0f10ef6 0x3f3c0388031020e) (w 0x2c0168011004e 0x46408f8121022a 0x1c0078001002e 0x824492400181b2)) (q (w 0x2005ca111392 0x6450c40018082 0xac34d8a32802f 0x2a9c5258d8b0bd6) (w 0x9a438988a7016a 0x45048a27129e 0x600780d9000a 0x214c422800304bd)))) (q (q (q (w 0x20043fd84710fce 0x2f9418a81430d36 0x182c5a28a7f119e 0x25440888190c06) (w 0xdec22389d5155e 0x2732001c721000a 0x28945018a1300ba 0x140628a06804f)) (q (w 0xa450b402b8eaa 0x1d54002869b0032 0xd3415882248053 0x28c44768375014a) (w 0xaa016c3c9125a 0x1c00180270052 0x3640d18001001e 0xe840b740038082))) (q (q (w 0x1ce4041869b0f12 0x1c00280d9011e 0x289a001c003001e 0x3640018a09002e) (w 0x3bb44e74003801e 0xf240ec802c802f 0x1a6c029824b002e 0x15c0288115034e)) (q (w 0x17c3ff879309a2 0x11246c5898f0042 0x1624250858d0882 0x34143048b650dfe) (w 0x55410b87211ee2 0x2a9c4548a7f0f42 0x29dc45887c9203a 0x5e0028713114e)))))) (q (q (q (q (q (w 0x276c49082750169 0xb8c17389348043 0x24b2013c3c902ce 0x840138a430412) (w 0x407402080110016 0x1438988b10f92 0x296c0d3400b802e 0x460aa8f9300b2)) (q (w 0x143eb8eb90399 0xfe422180110d1e 0x2c1bd8f6f1b36 0x29dc3d0881902aa) (w 0x1c4c45887c9114e 0x3640008003000a 0x3f02000c00f000e 0x2001c6051cbe))) (q (q (w 0x84a000c0050d52 0x104485890d0cba 0x164406c890500fa 0x4483800503c2) (w 0x8d40c382dc800f 0x241425b8ff3035e 0x145a780d90002 0x1448488fb0002)) (q (w 0x24c283400b8002 0x1b0409f88f5030e 0x197425b86690ee6 0x2c38988a914fe) (w 0x44828739000a 0x140008b4f01b2 0x1d4002800111f6 0x1aa40028001000e)))) (q (q (q (w 0x27ec0024001800a 0x1294061838e800f 0x285405381808017 0x1a6c00089fb21e6) (w 0x99c500400f800a 0x3c00080050d4e 0x12ec0058a028023 0x14353800f0022)) (q (w 0x99c21b400b8002 0x1434d8a310002 0x634000400b8016 0x11d48348066801f) (w 0x2bbc007893f04f2 0x5ea007c001032e 0x11d464e8f1705a6 0x3c10b8053014e))) (q (q (w 0x7ac0cb800515de 0x26dc261400f8002 0x38c23a800701c6 0x1e00081eb04c6) (w 0x1e003807d1295 0x3c00388bb13fd 0x1e002800b0012 0x144f7808913f5)) (q (w 0x40f580070002 0x3e4ba8004800f 0x40dd8045037d 0x5e1698c148023) (w 0x3c5a010c2790001 0x8dc04d4017802e 0x38c0088017193a 0x197400081eb0042))))) (q (q (q (q (w 0x2d421b4007800e 0x12044a688bb1486 0x11d40c6801113a2 0x1c075827901c6) (w 0x1400585a903d6 0x12e415640078002 0x29c26e818307b2 0x5e06c808e8017)) (q (w 0x65c1c980fd0729 0x5c00240218002 0x5c13380d4802f 0xb0a00bc0050002) (w 0x9e07180a106ea 0xa6002815d002d 0xae3db87ed0249 0x861bd81650041))) (q (q (w 0x40cb83671fb1 0xbc4538a771032 0x1e841bd83950726 0xb600287131162) (w 0x3dac22685df0b05 0x30b41a1802d0bee 0xac41480211542 0xe4c1ca8d6d005e)) (q (w 0xdec000819703e6 0x29fc45887a11032 0x141ee87131152 0x2c9c6164021800e) (w 0x22c440c81631546 0x17dc1b380050e26 0x29dc458881906f6 0x140038713114e)))) (q (q (q (w 0xc9c0a480108057 0x20641bd802b1622 0x1c1ee87131162 0x24010840f0826) (w 0xa43398017000a 0x2822008c00101c6 0x4600280110d4e 0xac19381491625)) (q (w 0x22c440c837b0002 0x24ba014c0050e26 0x103c071802900d6 0x1c1ee80210826) (w 0x405380050012 0x24008826713fe 0x19cc0028001002e 0x3c15188b48023))) (q (q (w 0x3e00280010022 0x29c1c3869b0275 0x2bbc00784f104ce 0x1400081970022) (w 0x10f420588f6801f 0xf7452e802d1622 0x17d43aa863b0e22 0x1c4c4538aa716ca)) (q (w 0x4600080e3000a 0x3bc00bc7850279 0x16a43aa863b0e22 0x1c008802501c6) (w 0x400280090756 0xe02010c673001e 0x9c0c88291088a 0x1e84000819703e6))))))))) (q (q (q (q (q (q (q (w 0xdec458881906ce 0x229c5538d8b14ee 0x19cc00385f50e26 0x2bec43a88f1000a) (w 0x1c2fa8713115e 0xfa013c0050ce6 0x9c50780a70072 0x4401282610042)) (q (w 0x3c00083ab01c6 0x140048673000e 0x248409e80528023 0x1c443c280a3000a) (w 0x1400487550c76 0x2bbc3398007001e 0x8600081970022 0x2ddc45b803d12e9))) (q (q (w 0x3c2fa80050042 0x40088673000e 0xe478b801e8043 0x3a7c1ea893f048a) (w 0xe1c035892116e6 0x842788267014e 0x19cc003800f0bea 0x40cb801115de)) (q (w 0x1400480110262 0x2cc00281e5000f 0x2c3f8400f8002 0x14000800f04ce) (w 0x1421b8007800e 0x99c00391128017 0x6c00280010016 0x41c187508003)))) (q (q (q (w 0x1e000801c800b 0x3cec09982211ba9 0x34340008a1f03c2 0x3ac7668d0c8017) (w 0x2c2d482a90116 0x8a005c6a90002 0x6b2007c2d3198a 0x387c05d8631198a)) (q (w 0x393425283730a5a 0x41a982a90cba 0x137c04985028023 0x6e00084b70486) (w 0x2c004890712c2 0x1d1c743401d800e 0xa0405481230802 0x10dc32e8e4d0cda))) (q (q (w 0xaa45018c29128a 0x6c004808f0b22 0x30c17d401f8002 0x400f8b350266) (w 0x80200ec01d0016 0x7200fc2d3198a 0x1abc01b401d8d4e 0xd6c1ab8189080a)) (q (w 0x6c00e89750002 0x863478f44803b 0x2400e82a90cc2 0xafa005c0010016) (w 0x3b2c1c183a30e1a 0x1a9c005401d8002 0x1304140811a8017 0x1aa400540238b22))))) (q (q (q (q (w 0x96082871a8017 0x11c5208f291fdd 0x9e0058a4f096a 0x7c25a801b0195) (w 0xe7c192814513ee 0x2c21683530802 0x425a82a9004e 0x2c036915a803f)) (q (w 0x3d6a013c001003e 0x7c01380471e52 0x9e03680ca803f 0x168400280870b4d) (w 0x160008ecb0706 0xee432585f514a1 0x94c19987c9110a 0x275c49881150ada))) (q (q (w 0xd4c102801d064a 0x10b40368a0d0552 0x7600080771456 0x47658a9d0009) (w 0x56c08689d6800b 0x17d4348827d147e 0x2942014c0010ada 0x94c0148ae315ae)) (q (w 0x28ac00e80051262 0x283450e842d00ee 0x1c4888a4f00da 0x16000801f0016) (w 0x12005c001004a 0x12d200ec00b07fe 0x96002800701d2 0xec0ad8b9111d9)))) (q (q (q (w 0x1841e588f913a2 0x17d43498a07096e 0x11c3138001008e 0x9400586ab1d02) (w 0x74002801f02f2 0x7e34984b48017 0x11c00f87711485 0x16002801d0016)) (q (w 0x19b2005c00107d9 0x1439c8e4d20de 0x23ea00ec0010552 0x415489051d9a) (w 0x1aa400389110d4e 0x24200fc0071222 0x8a012c58b0bba 0x7464d83730802))) (q (q (w 0x280c5038c290cba 0x19843478f450036 0x82011c0010552 0x1984011808f0036) (w 0x86a00dc0010552 0xb12010c1230266 0x1a9c00d402386a6 0x4011401b803e)) (q (w 0x3e242698a348047 0xc2fa81f90d4a 0xa60ad8aa714ee 0xae0008ecb1e6d) (w 0x234c08a825720b1 0x249425b85230f3e 0x4154802306a6 0x45c7c98126805b)))))) (q (q (q (q (q (w 0xccc08e81e31f8e 0x1ce412985e30a72 0x1f2440c83ab021e 0x29dc4548a7f1162) (w 0x1c4c4578afb114e 0xb2017c00102b6 0xbc38988b10f92 0x7c00d86a7000a)) (q (w 0xaa476685168037 0x6e00d8e650002 0x1439c8011086d 0x27da008c01b0016) (w 0x1b64200832b001e 0x129400e83730a5a 0x1ce4172865d1c9a 0x1b450682a9000a))) (q (q (w 0x82007c0010022 0x1aa400740118002 0x1b142f28f8a8037 0x2834355800e803b) (w 0x3e000801b00da 0x6e000877b04f5 0x178c17783530a95 0x12dc5ca802b1242)) (q (w 0x22bc57d82a9000a 0x273438989750002 0x25d200fc6a9001e 0x2e00f800f0016) (w 0xbcc100828f1771 0x6b400082cf06ae 0xd5c10280110d5e 0x1aa4000835b0552)))) (q (q (q (w 0x434013400b8016 0x4005800f13ae 0x3e00080ec8017 0x182008c4b50015) (w 0x1439c84b70102 0x2c0238f5b0002 0x40ed40058022 0x46000828c8017)) (q (w 0xc9200fc00105d5 0x476540218002 0xae0008132804f 0x48a016c0010289) (w 0x41ad40318002 0xe6000836c806f 0x67201dc0010859 0x41dc403d8002))) (q (q (w 0x1060008de8807f 0xfca022c0010191 0x4097404d8002 0x1460008630809f) (w 0x1b3a029c0010c79 0x422740558002 0x16600080d280af 0x31c202ec0010511)) (q (w 0x4164405f8002 0x19600082e080c3 0xd1a033c00106a5 0x4153406b8002) (w 0x1c600081b880db 0x62203ac00102e1 0x4150407d8002 0x600085808103))))) (q (q (q (q (w 0x293a008c0650021 0xb5c50e40839b3e 0xd140568498810b 0x21e3bd806504ea) (w 0x5cc0268b0b0359 0x22659a8f230056 0x159408e8185148d 0x1ec08b8afb00f6)) (q (w 0x14402281ac80f7 0xac01681ac808b 0x22e0448ca08057 0x14046c007169d) (w 0xec36b8750811f 0xca463a4091800a 0x134033803b00a2 0x15541b4835e812b))) (q (q (w 0x1cbc5bc863501ea 0x133204bc0910e5a 0x22404b409980ce 0x254034809900c6) (w 0x1441a4804d035a 0x82026c0670076 0x204022402180da 0xde033803700fa)) (q (w 0x27cc0028c291dd5 0x1ea022c005006e 0x94c45888af0f92 0x253c48b89450e26) (w 0xb401040639852 0x2244fd4021835a 0xb6002808f008a 0x4200bc067002d)))) (q (q (q (w 0x1440104011804e 0x1401690f28043 0xb40028040805b 0x3002016c0050fe2) (w 0x2f1c47788c115f6 0x24c409585e300c2 0x1d541d58785001e 0x1c840038911146e)) (q (w 0x140338a2b149e 0x11401b89d6808b 0x140168a1d0082 0x1d3c23c82f8808b) (w 0x3bda028c0670076 0x3042ae88ef06ea 0x2bec1158ccd202a 0x1d7446788cd0fbe))) (q (q (w 0x1c4888153088e 0xb40078a1c80db 0x23bc03c8032801f 0x3cc2868795095a) (w 0x7140f78aa709fe 0x152414885db0bc2 0x1d7403f8535022a 0x2de40058bbf056e)) (q (w 0x1cb43978f1100d6 0x1a402887070e3e 0x137c026809508de 0x27d43aa8f230126) (w 0x17f44988253148a 0x19c010804b1456 0x1c48881530076 0x254401b89d7088e))))))) (q (q (q (q (q (q (w 0x22a005c0051942 0x11450e800b000a 0x14020802d001e 0x1df4042400b896a) (w 0x14020800a801f 0xb602a8a4e8017 0x2f5c1f884171f35 0x391c5428d251bce)) (q (w 0x17d412985e31cda 0x228400840338e42 0x28e201bc067004e 0x1160028a371a02) (w 0x242026c0051a55 0x2d4403f850f0e5e 0x24c24882f90132 0x328416980670eaa))) (q (q (w 0xec0108687147e 0xb4002800900ce 0x12d400585a9008a 0xea026c04d0077) (w 0x1402680470b46 0x1c04689108077 0xa44534047800a 0x93403640298e26)) (q (w 0x5c02789510692 0x28dc019893100ca 0x1d542788029148a 0x56c39087390bea) (w 0x43c005803b008e 0x5e00280670756 0x13600289fb146d 0xf1c02480611b21)))) (q (q (q (w 0x1ce42fa802900c6 0x19c1d5810f02b6 0x291401989308053 0xdc02686c30052) (w 0x1ce43aa8785002e 0x2c01d804702b6 0x1469583ab021e 0x28dc02b89ce802f)) (q (w 0x38144984029800a 0x1b0c34d89d700be 0x17d402380170052 0x2e01d87210016) (w 0x2e005801f0e35 0x28aa00bc00521e6 0x2c51180170916 0x5e00c800b800a))) (q (q (w 0x87a00fc0270085 0x16c01640278056 0x2442014c5a90c76 0x1dc0414007800e) (w 0x27ea014c63b0052 0x3282016c005002e 0xb47498017000a 0x143f880178016)) (q (w 0x3e0028017001e 0x3c2d4869b0089 0x7468940178e22 0x7c222843f1256) (w 0x24dc00189fb045a 0x28c453f8a77154e 0x1a3c45488a71296 0x273c0ad871316ca))))) (q (q (q (q (w 0x2c31d8a330002 0x140878017001e 0xe00280570d36 0xb4c27080b70921) (w 0x5200bc0930eaa 0x2c31d8083001a 0xc3fa400d8006 0x5c5064015800a)) (q (w 0x28dc20580210d3a 0xc0338015147e 0x174179401d800a 0xf424282cd0056) (w 0x283407880170042 0x322c56389510d3a 0x746b788b7154e 0x2c31d8015147e))) (q (q (w 0x3c4eb8a37001a 0x36002800300ce 0x34007ce930015 0x2c74980051a56) (w 0x3600185f08017 0x2c1e48017004d 0x14001800d1942 0x82001c0051a56)) (q (w 0x3c001400b8102 0x3600280d50007 0x2944002800313dd 0x1d44a540038006) (w 0x273c01780731256 0x23c34d80051466 0x784006800900aa 0x3cb401540098006)))) (q (q (q (w 0x2bf426e880d0b42 0x3e00185f10b22 0x56001803f149d 0x1fc07a82cb05f1) (w 0xe401080710692 0x4403280230062 0x123a008ca0d00ce 0x994030845f00b2)) (q (w 0x23bc427895106ea 0x12ac1778c670aba 0x178c00380670006 0xbe42b48360802f) (w 0x12441698f7f0db6 0x144c010804b0126 0x17c437c8bcd0816 0x10d45e387450d0e))) (q (q (w 0x21e443f8a7f14ee 0x178c1d2801710f6 0x1b0c008893104a6 0x3c50e815b002a) (w 0x1c4eb8a0d00ce 0x140048a45146e 0x2487186a70013 0x21c8794009800a)) (q (w 0x3e00280670006 0x46002800921e5 0x149200ac02901fd 0x1b142f280b10ad6) (w 0x4c79c8e76802f 0x5c28685351306 0x2c643ca8837095e 0xf7c08a8117004a)))))) (q (q (q (w 0x252c4548b5d00f2 0x94438981e31ae6 0x24ac475815b006a 0x28cc00089cf140a) (w 0x6002877b021e 0x2e40378d4d01bd 0x2009c2d309c2 0x6c00a800d0d36)) (q (w 0x24033800f0022 0x6353800303c2 0xac2f880930025 0x6401a8111031e) (w 0x6c3bd8197141a 0x19c0048a2b000e 0x487180010006 0x14c0054001800a))) (w 0x12d400180010792 0x50082 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h52 h56 h58 h59 h64 h96 h106 h108 h110 h120 h122 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2735175 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3525,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z695,Z4104,Z695,Z695⟩,(R u85 Z1482 85),Z2395⟩,⟨⟨Z159,Z3762,Z159,Z159⟩,(R u21 (R u1 Z836 1) 21),(R u96 Z1645 96),(R (R Z2644 u116 116) u123 123)⟩,⟨⟨(R u65 Z434 65),Z3924,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1049 21),(R Z1867 u116 116),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z554,Z4008,Z554,Z554⟩,(R u57 Z1251 57),Z2055,(R u96 Z3306 96)⟩⟩,⟨⟨⟨Z35,Z3602,Z35,Z35⟩,⟨Z737,Z4132,Z737,Z737⟩,(R u96 Z1530 96),Z2420⟩,⟨⟨Z184,Z3840,Z184,Z184⟩,Z920,(R u37 (R u1 Z1677 1) 37),(R u52 Z2661 52)⟩,⟨⟨Z473,Z3945,Z473,Z473⟩,(R u21 Z1082 21),(R u37 Z1913 37),(R u57 Z3106 57)⟩,⟨⟨(R Z587 u44 44),Z4028,(R Z587 u44 44),(R Z587 u44 44)⟩,(R Z1336 u122 122),(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),Z3339⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3654,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z775,Z4152,Z775,Z775⟩,Z1569,Z2444⟩,⟨⟨Z300,Z3878,Z300,Z300⟩,Z945,(R u106 Z1758 106),Z2753⟩,⟨⟨(R u106 Z503 106),Z3967,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u21 Z1133 21),(R u37 Z1972 37),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R Z617 u108 108),Z4048,(R Z617 u108 108),(R Z617 u108 108)⟩,(R Z1392 u123 123),(R u37 Z2278 37),Z3433⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3719,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u96 Z809 96),Z1591,Z2541⟩,⟨⟨(R Z352 u69 69),Z3904,(R Z352 u69 69),(R Z352 u69 69)⟩,Z992,Z1801,(R u56 Z2815 56)⟩,⟨⟨Z530,Z3986,Z530,Z530⟩,Z1182,(R u56 Z2017 56),Z3239⟩,⟨⟨(R Z665 u69 69),Z4083,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1435,Z2344,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3566,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z705,Z4108,Z705,Z705⟩,Z1496,Z2401⟩,⟨⟨Z172,Z3769,Z172,Z172⟩,(R u85 (R u65 Z862 65) 85),(R u96 Z1650 96),(R u52 Z2649 52)⟩,⟨⟨(R u65 Z443 65),Z3931,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1060 85),(R u37 Z1873 37),(R u121 Z2942 121)⟩,⟨⟨Z558,Z4014,Z558,Z558⟩,(R u121 Z1274 121),Z2064,Z3318⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3609,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z747,Z4136,Z747,Z747⟩,(R u96 Z1537 96),Z2426⟩,⟨⟨Z188,Z3859,Z188,Z188⟩,Z924,(R u101 (R u65 Z1703 65) 101),(R u56 (R u52 Z2665 52) 56)⟩,⟨⟨Z486,Z3952,Z486,Z486⟩,(R u85 Z1104 85),(R u101 Z1934 101),(R u57 Z3118 57)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4033,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R Z1340 u122 122),Z2170,Z3380⟩⟩,⟨⟨⟨Z87,Z3665,Z87,Z87⟩,⟨Z781,Z4158,Z781,Z781⟩,Z1573,(R Z2459 u64 64)⟩,⟨⟨Z331,Z3882,Z331,Z331⟩,Z967,Z1773,Z2770⟩,⟨⟨Z512,Z3972,Z512,Z512⟩,(R u21 Z1143 21),(R u101 Z1986 101),Z3199⟩,⟨⟨(R Z639 u5 5),Z4053,(R Z639 u5 5),(R Z639 u5 5)⟩,Z1423,(R u37 Z2291 37),Z3439⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3735,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u96 Z813 96),Z1597,(R (R Z2588 u116 116) u122 122)⟩,⟨⟨Z378,Z3909,Z378,Z378⟩,Z1018,Z1811,Z2852⟩,⟨⟨Z538,Z3993,Z538,Z538⟩,(R u96 Z1213 96),(R u56 Z2025 56),(R Z3259 u123 123)⟩,⟨⟨Z671,Z4087,Z671,Z671⟩,(R u96 Z1439 96),(R Z2354 u42 42),Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3574,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z721 u110 110),Z4113,(R Z721 u110 110),(R Z721 u110 110)⟩,Z1517,Z2411⟩,⟨⟨Z176,Z3823,Z176,Z176⟩,Z883,(R u96 Z1654 96),(R u56 (R u52 Z2653 52) 56)⟩,⟨⟨(R u65 Z450 65),Z3937,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1065 85),(R u101 Z1890 101),Z3052⟩,⟨⟨Z562,Z4018,Z562,Z562⟩,Z1288,(R u121 (R u106 Z2093 106) 121),Z3323⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3620,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z757,Z4141,Z757,Z757⟩,(R u96 Z1541 96),Z2430⟩,⟨⟨Z262,Z3864,Z262,Z262⟩,Z929,(R Z1737 u42 42),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u106 Z492 106),Z3958,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u85 Z1109 85),(R u101 Z1941 101),(R u121 Z3143 121)⟩,⟨⟨Z596,Z4038,Z596,Z596⟩,(R (R Z1365 u28 28) u59 59),(R (R Z2195 u44 44) u59 59),Z3401⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3674,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z788,Z4166,Z788,Z788⟩,(R u96 Z1582 96),(R (R Z2483 u108 108) u110 110)⟩,⟨⟨Z335,Z3895,Z335,Z335⟩,Z971,Z1785,Z2799⟩,⟨⟨Z517,Z3978,Z517,Z517⟩,(R u85 Z1159 85),(R u101 Z1996 101),(R (R Z3209 u110 110) u122 122)⟩,⟨⟨(R Z644 u5 5),Z4058,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u96 Z1427 96),(R u101 Z2317 101),Z3447⟩⟩,⟨⟨⟨Z141,Z3747,Z141,Z141⟩,(R u96 Z817 96),(R u96 Z1634 96),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z401,Z3916,Z401,Z401⟩,Z1036,Z1818,(R u56 (R u52 Z2860 52) 56)⟩,⟨⟨Z543,Z3999,Z543,Z543⟩,Z1220,(R u56 Z2030 56),Z3291⟩,⟨⟨Z681,Z4092,Z681,Z681⟩,(R u21 Z1449 21),Z2386,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3579,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z727,Z4127,Z727,Z727⟩,(R Z1521 u32 32),Z2415⟩,⟨⟨Z180,Z3830,Z180,Z180⟩,Z900,(R u96 Z1658 96),(R u52 Z2657 52)⟩,⟨⟨Z462,Z3941,Z462,Z462⟩,Z1076,(R u101 (R Z1904 u69 69) 101),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z566,Z4024,Z566,Z566⟩,(R Z1313 u58 58),(R u121 Z2106 121),Z3329⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3645,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z769,Z4146,Z769,Z769⟩,Z1545,Z2434⟩,⟨⟨Z288,Z3874,Z288,Z288⟩,Z934,(R u106 Z1753 106),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u106 Z498 106),Z3962,(R u106 Z498 106),(R u106 Z498 106)⟩,Z1128,(R u37 Z1961 37),Z3158⟩,⟨⟨(R Z613 u108 108),Z4043,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1375,(R (R Z2220 u108 108) u123 123),Z3417⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3701,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z801 u32 32),(R u96 Z1586 96),(R (R Z2487 u108 108) u110 110)⟩,⟨⟨Z346,Z3899,Z346,Z346⟩,Z982,Z1797,(R Z2803 u120 120)⟩,⟨⟨Z521,Z3982,Z521,Z521⟩,(R u85 Z1169 85),(R u101 Z2000 101),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z650,Z4063,Z650,Z650⟩,(R u96 Z1431 96),Z2332,Z3456⟩⟩,⟨⟨⟨Z152,Z3758,Z152,Z152⟩,(R u96 Z822 96),(R u96 Z1641 96),Z2632⟩,⟨⟨Z405,Z3920,Z405,Z405⟩,(R Z1040 u116 116),Z1848,(R u57 Z2924 57)⟩,⟨⟨Z547,Z4003,Z547,Z547⟩,Z1235,Z2046,(R u96 Z3297 96)⟩,⟨⟨Z690,Z4099,Z690,Z690⟩,(R u21 Z1467 21),Z2390,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3547,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z697,Z4105,Z697,Z697⟩,(R u85 Z1487 85),Z2398⟩,⟨⟨Z160,Z3763,Z160,Z160⟩,(R u21 (R u1 Z842 1) 21),(R u96 Z1646 96),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R u65 Z437 65),Z3926,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1052 21),(R (R Z1868 u108 108) u116 116),(R u121 Z2939 121)⟩,⟨⟨Z555,Z4011,Z555,Z555⟩,(R u121 Z1265 121),(R Z2058 u120 120),(R u96 Z3309 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3603,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z740,Z4133,Z740,Z740⟩,Z1532,Z2421⟩,⟨⟨Z185,Z3841,Z185,Z185⟩,Z921,(R u37 (R u1 Z1678 1) 37),(R u52 Z2662 52)⟩,⟨⟨Z476,Z3947,Z476,Z476⟩,(R u21 Z1083 21),(R u37 Z1915 37),(R u57 Z3111 57)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4029,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R Z1337 u122 122),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3341⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3656,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z776,Z4153,Z776,Z776⟩,Z1570,Z2450⟩,⟨⟨Z305,Z3879,Z305,Z305⟩,Z953,Z1761,(R u56 Z2764 56)⟩,⟨⟨(R u106 Z504 106),Z3968,(R u106 Z504 106),(R u106 Z504 106)⟩,(R u21 Z1140 21),(R u37 Z1974 37),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z618,Z4049,Z618,Z618⟩,(R Z1393 u123 123),(R u37 Z2281 37),Z3434⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3722,(R u65 Z125 65),(R u65 Z125 65)⟩,Z810,Z1592,(R u52 Z2554 52)⟩,⟨⟨Z375,Z3905,Z375,Z375⟩,(R u52 Z999 52),Z1808,Z2849⟩,⟨⟨Z531,Z3990,Z531,Z531⟩,(R u56 Z1192 56),(R u56 Z2019 56),Z3245⟩,⟨⟨(R Z666 u69 69),Z4084,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1436,Z2345,Z3473⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3569,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z718,Z4109,Z718,Z718⟩,Z1500,Z2402⟩,⟨⟨Z173,Z3774,Z173,Z173⟩,(R u85 (R u65 Z868 65) 85),(R u96 Z1651 96),(R u52 Z2650 52)⟩,⟨⟨(R u65 Z446 65),Z3932,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1061 85),(R u37 Z1879 37),(R u121 Z2943 121)⟩,⟨⟨Z559,Z4015,Z559,Z559⟩,(R u121 Z1277 121),(R u57 Z2076 57),Z3319⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3610,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z749,Z4138,Z749,Z749⟩,(R u96 Z1538 96),Z2427⟩,⟨⟨Z189,Z3860,Z189,Z189⟩,Z925,(R u101 (R u65 Z1704 65) 101),(R u56 (R u52 Z2666 52) 56)⟩,⟨⟨Z488,Z3953,Z488,Z488⟩,(R u85 Z1106 85),(R u101 Z1935 101),(R u121 Z3132 121)⟩,⟨⟨Z592,Z4034,Z592,Z592⟩,Z1341,(R (R Z2191 u44 44) u59 59),Z3388⟩⟩,⟨⟨⟨Z88,Z3666,Z88,Z88⟩,⟨Z782,Z4160,Z782,Z782⟩,(R Z1574 u32 32),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z332,Z3883,Z332,Z332⟩,Z968,Z1774,Z2796⟩,⟨⟨Z513,Z3973,Z513,Z513⟩,(R u21 Z1144 21),(R u101 Z1987 101),(R (R Z3205 u110 110) u122 122)⟩,⟨⟨(R Z640 u5 5),Z4055,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1424,(R u37 Z2296 37),Z3443⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3737,(R u65 Z129 65),(R u65 Z129 65)⟩,Z814,Z1598,(R (R Z2589 u116 116) u122 122)⟩,⟨⟨Z379,Z3910,Z379,Z379⟩,Z1023,Z1813,(R Z2853 u120 120)⟩,⟨⟨Z539,Z3994,Z539,Z539⟩,Z1214,(R u56 Z2027 56),(R Z3260 u123 123)⟩,⟨⟨Z672,Z4088,Z672,Z672⟩,Z1440,Z2382,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3575,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z722 u110 110),Z4124,(R Z722 u110 110),(R Z722 u110 110)⟩,Z1518,Z2412⟩,⟨⟨Z177,Z3826,Z177,Z177⟩,Z894,(R u96 Z1655 96),(R u56 (R u52 Z2654 52) 56)⟩,⟨⟨Z455,Z3938,Z455,Z455⟩,(R u85 Z1066 85),(R u101 Z1891 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z563,Z4020,Z563,Z563⟩,(R (R Z1310 u28 28) u58 58),(R u121 (R u106 Z2096 106) 121),Z3325⟩⟩,⟨⟨⟨Z61,Z3632,Z61,Z61⟩,⟨Z761,Z4142,Z761,Z761⟩,(R u96 Z1542 96),Z2431⟩,⟨⟨(R Z272 u5 5),Z3866,(R Z272 u5 5),(R Z272 u5 5)⟩,Z930,(R u106 Z1749 106),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u106 Z495 106),Z3959,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u85 Z1110 85),(R Z1957 u110 110),(R u121 Z3144 121)⟩,⟨⟨Z603,Z4040,Z603,Z603⟩,(R (R Z1366 u28 28) u59 59),(R Z2196 u59 59),Z3408⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3675,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z790,Z4167,Z790,Z790⟩,(R u96 Z1583 96),(R (R Z2484 u108 108) u110 110)⟩,⟨⟨Z336,Z3896,Z336,Z336⟩,Z972,Z1788,(R Z2800 u120 120)⟩,⟨⟨Z518,Z3979,Z518,Z518⟩,(R u85 Z1166 85),(R u101 Z1997 101),(R (R Z3210 u110 110) u122 122)⟩,⟨⟨Z645,Z4059,Z645,Z645⟩,Z1428,(R u101 Z2320 101),Z3449⟩⟩,⟨⟨⟨Z146,Z3749,Z146,Z146⟩,Z818,(R u96 Z1635 96),Z2594⟩,⟨⟨Z402,Z3917,Z402,Z402⟩,(R Z1037 u116 116),Z1825,(R u56 Z2862 56)⟩,⟨⟨Z544,Z4000,Z544,Z544⟩,(R u96 Z1222 96),(R u56 Z2031 56),Z3293⟩,⟨⟨Z683,Z4093,Z683,Z683⟩,(R u21 Z1452 21),Z2387,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3596,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z730,Z4128,Z730,Z730⟩,(R Z1524 u32 32),Z2416⟩,⟨⟨Z181,Z3832,Z181,Z181⟩,Z901,Z1659,(R u56 (R u52 Z2658 52) 56)⟩,⟨⟨Z465,Z3942,Z465,Z465⟩,(R u21 Z1078 21),Z1905,(R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨Z567,Z4025,Z567,Z567⟩,(R (R Z1314 u28 28) u58 58),(R u121 Z2109 121),Z3331⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3649,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z771,Z4147,Z771,Z771⟩,Z1546,Z2435⟩,⟨⟨Z291,Z3875,Z291,Z291⟩,Z936,Z1754,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z499,Z3963,Z499,Z499⟩,Z1129,(R u37 Z1969 37),Z3168⟩,⟨⟨(R Z614 u108 108),Z4044,(R Z614 u108 108),(R Z614 u108 108)⟩,(R Z1389 u123 123),(R (R Z2221 u108 108) u123 123),Z3424⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3703,(R u65 Z115 65),(R u65 Z115 65)⟩,Z805,(R u96 Z1587 96),Z2511⟩,⟨⟨(R Z348 u69 69),Z3900,(R Z348 u69 69),(R Z348 u69 69)⟩,Z983,Z1798,Z2806⟩,⟨⟨Z522,Z3983,Z522,Z522⟩,(R u85 Z1170 85),Z2009,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z651,Z4064,Z651,Z651⟩,(R u96 Z1432 96),Z2333,Z3458⟩⟩,⟨⟨⟨Z155,Z3759,Z155,Z155⟩,(R u96 Z823 96),(R u96 Z1642 96),Z2636⟩,⟨⟨Z406,Z3921,Z406,Z406⟩,(R Z1041 u116 116),Z1857,(R u57 Z2925 57)⟩,⟨⟨Z548,Z4004,Z548,Z548⟩,(R u57 Z1239 57),Z2048,(R u96 Z3300 96)⟩,⟨⟨Z692,Z4100,Z692,Z692⟩,Z1470,Z2391,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3563,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z698,Z4106,Z698,Z698⟩,(R u85 Z1490 85),Z2399⟩,⟨⟨Z161,Z3764,Z161,Z161⟩,(R u21 (R u1 Z847 1) 21),(R u96 Z1647 96),(R Z2646 u123 123)⟩,⟨⟨(R u65 Z440 65),Z3928,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u21 Z1053 21),(R (R Z1869 u108 108) u116 116),(R u121 Z2940 121)⟩,⟨⟨Z556,Z4012,Z556,Z556⟩,(R u121 Z1268 121),(R Z2060 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3606,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z745,Z4134,Z745,Z745⟩,Z1533,Z2424⟩,⟨⟨Z186,Z3854,Z186,Z186⟩,Z922,(R u101 (R u65 Z1692 65) 101),(R u52 Z2663 52)⟩,⟨⟨(R Z481 u42 42),Z3949,(R Z481 u42 42),(R Z481 u42 42)⟩,(R u21 Z1085 21),Z1931,(R u57 Z3112 57)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4031,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R Z1338 u122 122),(R (R (R u106 Z2168 106) u110 110) u122 122),Z3351⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3661,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z777,Z4156,Z777,Z777⟩,Z1571,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z308,Z3880,Z308,Z308⟩,Z956,Z1765,(R u56 Z2767 56)⟩,⟨⟨(R u106 Z505 106),Z3969,(R u106 Z505 106),(R u106 Z505 106)⟩,(R u21 Z1141 21),Z1983,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z619,Z4051,Z619,Z619⟩,(R u96 Z1421 96),(R u37 Z2285 37),Z3436⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3724,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u96 Z811 96),Z1595,(R Z2566 u58 58)⟩,⟨⟨Z376,Z3906,Z376,Z376⟩,(R Z1010 u28 28),Z1809,Z2850⟩,⟨⟨Z532,Z3991,Z532,Z532⟩,(R u56 Z1201 56),Z2022,Z3252⟩,⟨⟨(R Z669 u69 69),Z4085,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u96 Z1437 96),Z2349,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3570,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z719 u110 110),Z4111,(R Z719 u110 110),(R Z719 u110 110)⟩,Z1506,Z2404⟩,⟨⟨Z174,Z3776,Z174,Z174⟩,(R u85 (R u65 Z873 65) 85),(R u96 Z1652 96),(R u52 Z2651 52)⟩,⟨⟨(R u65 Z447 65),Z3933,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1062 85),(R u37 (R Z1888 u5 5) 37),(R u121 Z2944 121)⟩,⟨⟨Z560,Z4016,Z560,Z560⟩,(R u121 Z1280 121),(R u57 Z2080 57),Z3321⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3611,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z751,Z4139,Z751,Z751⟩,(R u96 Z1539 96),Z2428⟩,⟨⟨Z190,Z3861,Z190,Z190⟩,Z927,Z1712,(R u52 Z2667 52)⟩,⟨⟨(R u106 Z489 106),Z3954,(R u106 Z489 106),(R u106 Z489 106)⟩,(R u85 Z1107 85),(R u101 Z1937 101),(R u121 Z3137 121)⟩,⟨⟨Z593,Z4036,Z593,Z593⟩,(R (R Z1363 u28 28) u59 59),(R (R Z2193 u44 44) u59 59),Z3395⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3668,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z784,Z4161,Z784,Z784⟩,(R Z1577 u32 32),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z333,Z3885,Z333,Z333⟩,Z969,Z1782,Z2797⟩,⟨⟨Z515,Z3974,Z515,Z515⟩,(R u85 Z1156 85),(R u101 Z1988 101),(R Z3206 u122 122)⟩,⟨⟨(R Z642 u5 5),Z4056,(R Z642 u5 5),(R Z642 u5 5)⟩,(R u96 Z1425 96),Z2299,Z3445⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3742,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u96 Z815 96),Z1599,(R (R Z2591 u116 116) u122 122)⟩,⟨⟨Z382,Z3911,Z382,Z382⟩,Z1027,Z1814,(R Z2855 u120 120)⟩,⟨⟨Z541,Z3997,Z541,Z541⟩,(R u96 Z1216 96),(R u56 Z2028 56),(R Z3262 u123 123)⟩,⟨⟨Z674,Z4089,Z674,Z674⟩,Z1444,Z2383,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3577,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z723 u110 110),Z4125,(R Z723 u110 110),(R Z723 u110 110)⟩,Z1519,Z2413⟩,⟨⟨Z178,Z3827,Z178,Z178⟩,Z897,(R u96 Z1656 96),(R u52 Z2655 52)⟩,⟨⟨Z459,Z3939,Z459,Z459⟩,(R u85 Z1069 85),(R u101 Z1895 101),(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨Z564,Z4021,Z564,Z564⟩,(R (R Z1311 u28 28) u58 58),(R u121 (R u106 Z2100 106) 121),Z3327⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3635,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z762,Z4143,Z762,Z762⟩,Z1543,Z2432⟩,⟨⟨Z284,Z3868,Z284,Z284⟩,Z932,Z1750,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z496,Z3960,Z496,Z496⟩,(R u85 Z1111 85),Z1958,(R u121 Z3150 121)⟩,⟨⟨Z605,Z4041,Z605,Z605⟩,(R Z1367 u59 59),(R (R Z2217 u108 108) u123 123),Z3412⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3680,(R u1 Z102 1),(R u1 Z102 1)⟩,Z792,(R u96 Z1584 96),(R Z2485 u110 110)⟩,⟨⟨Z343,Z3897,Z343,Z343⟩,Z980,Z1791,(R Z2801 u120 120)⟩,⟨⟨Z519,Z3980,Z519,Z519⟩,(R u85 Z1167 85),(R u101 Z1998 101),Z3211⟩,⟨⟨Z647,Z4060,Z647,Z647⟩,Z1429,(R u101 Z2322 101),Z3452⟩⟩,⟨⟨⟨Z149,Z3752,Z149,Z149⟩,(R u96 Z819 96),(R u96 Z1639 96),(R u52 Z2604 52)⟩,⟨⟨Z403,Z3918,Z403,Z403⟩,(R Z1038 u116 116),(R u52 Z1828 52),(R u56 Z2863 56)⟩,⟨⟨Z545,Z4001,Z545,Z545⟩,(R u96 Z1225 96),Z2042,(R u96 Z3294 96)⟩,⟨⟨Z684,Z4097,Z684,Z684⟩,(R u21 Z1461 21),Z2388,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3598,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z734,Z4130,Z734,Z734⟩,(R u96 Z1527 96),Z2417⟩,⟨⟨Z182,Z3833,Z182,Z182⟩,Z903,(R u37 (R u1 Z1666 1) 37),(R u56 (R u52 Z2659 52) 56)⟩,⟨⟨Z470,Z3943,Z470,Z470⟩,(R u21 Z1079 21),(R u37 Z1907 37),(R (R (R Z3104 u108 108) u116 116) u122 122)⟩,⟨⟨Z576,Z4026,Z576,Z576⟩,Z1317,(R u106 Z2152 106),Z3333⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3651,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z773,Z4148,Z773,Z773⟩,Z1553,Z2437⟩,⟨⟨(R Z296 u69 69),Z3876,(R Z296 u69 69),(R Z296 u69 69)⟩,Z941,(R u106 Z1755 106),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u106 Z500 106),Z3964,(R u106 Z500 106),(R u106 Z500 106)⟩,(R u21 Z1130 21),(R u37 Z1970 37),Z3178⟩,⟨⟨(R Z615 u108 108),Z4045,(R Z615 u108 108),(R Z615 u108 108)⟩,(R Z1390 u123 123),(R Z2222 u123 123),Z3427⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3716,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u96 Z806 96),(R u96 Z1588 96),(R u121 Z2516 121)⟩,⟨⟨(R Z349 u69 69),Z3901,(R Z349 u69 69),(R Z349 u69 69)⟩,Z985,Z1799,(R u56 Z2811 56)⟩,⟨⟨Z525,Z3984,Z525,Z525⟩,(R u85 Z1171 85),Z2011,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z656,Z4079,Z656,Z656⟩,(R u96 Z1433 96),Z2339,Z3465⟩⟩,⟨⟨⟨Z156,Z3760,Z156,Z156⟩,Z825,(R u96 Z1643 96),(R (R Z2641 u116 116) u123 123)⟩,⟨⟨(R u1 Z408 1),Z3922,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1044 21),(R (R Z1865 u108 108) u116 116),(R u57 Z2927 57)⟩,⟨⟨Z550,Z4006,Z550,Z550⟩,(R u57 Z1242 57),Z2050,Z3302⟩,⟨⟨Z693,Z4101,Z693,Z693⟩,(R u85 Z1475 85),Z2392,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3564,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z703,Z4107,Z703,Z703⟩,(R u85 Z1493 85),Z2400⟩,⟨⟨Z164,Z3765,Z164,Z164⟩,(R u21 (R u1 Z849 1) 21),(R u96 Z1648 96),(R u56 (R u52 Z2648 52) 56)⟩,⟨⟨(R u65 Z441 65),Z3930,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u21 (R Z1059 u5 5) 21),(R (R Z1870 u108 108) u116 116),(R u121 Z2941 121)⟩,⟨⟨Z557,Z4013,Z557,Z557⟩,(R u121 Z1271 121),(R Z2061 u120 120),Z3317⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3608,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z746,Z4135,Z746,Z746⟩,Z1536,Z2425⟩,⟨⟨Z187,Z3858,Z187,Z187⟩,Z923,(R u101 (R u65 Z1698 65) 101),(R u56 (R u52 Z2664 52) 56)⟩,⟨⟨(R Z484 u42 42),Z3951,(R Z484 u42 42),(R Z484 u42 42)⟩,(R u85 Z1103 85),(R u101 Z1932 101),(R u57 Z3117 57)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4032,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R Z1339 u122 122),(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),Z3359⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3663,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z778,Z4157,Z778,Z778⟩,Z1572,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R Z326 u5 5),Z3881,(R Z326 u5 5),(R Z326 u5 5)⟩,Z959,Z1770,(R u56 Z2768 56)⟩,⟨⟨Z506,Z3971,Z506,Z506⟩,(R u21 Z1142 21),(R u101 Z1985 101),Z3193⟩,⟨⟨Z622,Z4052,Z622,Z622⟩,Z1422,(R u37 Z2287 37),Z3437⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3733,(R u65 Z127 65),(R u65 Z127 65)⟩,Z812,Z1596,Z2586⟩,⟨⟨Z377,Z3908,Z377,Z377⟩,Z1016,Z1810,Z2851⟩,⟨⟨Z533,Z3992,Z533,Z533⟩,(R Z1203 u32 32),(R u56 Z2023 56),(R Z3258 u123 123)⟩,⟨⟨(R Z670 u69 69),Z4086,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u96 Z1438 96),(R Z2351 u42 42),Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3572,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z720 u110 110),Z4112,(R Z720 u110 110),(R Z720 u110 110)⟩,Z1507,Z2409⟩,⟨⟨Z175,Z3795,Z175,Z175⟩,(R u85 (R u65 Z875 65) 85),(R u96 Z1653 96),(R u56 (R u52 Z2652 52) 56)⟩,⟨⟨(R u65 Z449 65),Z3935,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1064 85),(R u101 Z1889 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z561,Z4017,Z561,Z561⟩,Z1282,(R Z2086 u42 42),Z3322⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3613,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z754,Z4140,Z754,Z754⟩,(R u96 Z1540 96),Z2429⟩,⟨⟨Z247,Z3863,Z247,Z247⟩,Z928,(R Z1736 u42 42),(R u52 Z2671 52)⟩,⟨⟨Z491,Z3955,Z491,Z491⟩,(R u85 Z1108 85),(R u101 Z1938 101),(R u121 Z3138 121)⟩,⟨⟨Z594,Z4037,Z594,Z594⟩,(R (R Z1364 u28 28) u59 59),(R (R Z2194 u44 44) u59 59),Z3399⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3670,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z786,Z4165,Z786,Z786⟩,(R u96 Z1580 96),(R (R Z2482 u108 108) u110 110)⟩,⟨⟨Z334,Z3886,Z334,Z334⟩,Z970,Z1783,Z2798⟩,⟨⟨Z516,Z3975,Z516,Z516⟩,(R u85 Z1157 85),(R u101 Z1995 101),(R (R Z3207 u110 110) u122 122)⟩,⟨⟨(R Z643 u5 5),Z4057,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u96 Z1426 96),(R u101 Z2316 101),Z3446⟩⟩,⟨⟨⟨Z139,Z3746,Z139,Z139⟩,Z816,Z1605,(R Z2592 u122 122)⟩,⟨⟨Z400,Z3915,Z400,Z400⟩,Z1029,Z1817,(R Z2856 u120 120)⟩,⟨⟨Z542,Z3998,Z542,Z542⟩,(R u96 Z1219 96),Z2029,(R Z3263 u123 123)⟩,⟨⟨Z680,Z4090,Z680,Z680⟩,Z1447,Z2385,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3578,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z724,Z4126,Z724,Z724⟩,Z1520,Z2414⟩,⟨⟨Z179,Z3829,Z179,Z179⟩,Z898,(R u96 Z1657 96),(R u52 Z2656 52)⟩,⟨⟨Z460,Z3940,Z460,Z460⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1898 101),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨Z565,Z4022,Z565,Z565⟩,(R (R Z1312 u28 28) u58 58),(R u121 Z2102 121),Z3328⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3641,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z763,Z4145,Z763,Z763⟩,Z1544,Z2433⟩,⟨⟨Z287,Z3873,Z287,Z287⟩,Z933,(R u106 Z1752 106),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z497,Z3961,Z497,Z497⟩,(R u85 Z1112 85),(R u37 Z1959 37),Z3155⟩,⟨⟨Z612,Z4042,Z612,Z612⟩,Z1369,(R (R Z2219 u108 108) u123 123),Z3415⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3697,(R u1 Z103 1),(R u1 Z103 1)⟩,Z795,(R u96 Z1585 96),(R Z2486 u108 108)⟩,⟨⟨Z344,Z3898,Z344,Z344⟩,Z981,Z1796,(R Z2802 u120 120)⟩,⟨⟨Z520,Z3981,Z520,Z520⟩,(R u85 Z1168 85),(R u101 Z1999 101),Z3227⟩,⟨⟨Z648,Z4062,Z648,Z648⟩,Z1430,(R Z2325 u110 110),Z3454⟩⟩,⟨⟨⟨Z150,Z3756,Z150,Z150⟩,(R u96 Z820 96),(R u96 Z1640 96),Z2613⟩,⟨⟨Z404,Z3919,Z404,Z404⟩,(R Z1039 u116 116),(R Z1840 u44 44),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z546,Z4002,Z546,Z546⟩,(R Z1231 u120 120),Z2044,Z3296⟩,⟨⟨Z687,Z4098,Z687,Z687⟩,(R u21 Z1462 21),Z2389,Z3517⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3601,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z736,Z4131,Z736,Z736⟩,(R u96 Z1529 96),Z2418⟩,⟨⟨Z183,Z3835,Z183,Z183⟩,Z906,(R u37 (R u1 Z1672 1) 37),(R u56 (R u52 Z2660 52) 56)⟩,⟨⟨Z471,Z3944,Z471,Z471⟩,(R u21 Z1081 21),(R u37 Z1908 37),Z3105⟩,⟨⟨(R Z586 u28 28),Z4027,(R Z586 u28 28),(R Z586 u28 28)⟩,Z1328,(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),Z3337⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3652,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z774,Z4151,Z774,Z774⟩,Z1566,Z2439⟩,⟨⟨(R Z298 u69 69),Z3877,(R Z298 u69 69),(R Z298 u69 69)⟩,Z944,(R u106 Z1756 106),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u106 Z501 106),Z3965,(R u106 Z501 106),(R u106 Z501 106)⟩,(R u21 Z1131 21),(R u37 Z1971 37),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R Z616 u108 108),Z4047,(R Z616 u108 108),(R Z616 u108 108)⟩,(R Z1391 u123 123),Z2276,Z3432⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3718,(R u65 Z117 65),(R u65 Z117 65)⟩,Z808,(R u96 Z1589 96),Z2537⟩,⟨⟨(R Z350 u69 69),Z3902,(R Z350 u69 69),(R Z350 u69 69)⟩,Z989,Z1800,(R u56 Z2814 56)⟩,⟨⟨Z528,Z3985,Z528,Z528⟩,Z1180,Z2016,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z657,Z4080,Z657,Z657⟩,Z1434,Z2343,Z3467⟩⟩,⟨⟨⟨Z158,Z3761,Z158,Z158⟩,Z830,(R u96 Z1644 96),(R (R Z2642 u116 116) u123 123)⟩,⟨⟨Z429,Z3923,Z429,Z429⟩,(R u21 Z1045 21),(R Z1866 u108 108),(R u57 Z2928 57)⟩,⟨⟨Z551,Z4007,Z551,Z551⟩,(R u57 Z1245 57),Z2052,(R u96 Z3303 96)⟩,⟨⟨Z694,Z4102,Z694,Z694⟩,(R u85 Z1481 85),Z2394,Z3524⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
